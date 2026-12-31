module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeHull
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveLatticeEven
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeTies
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Lace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MachineFitTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeSpinPlay
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyKmanBridge
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price
import Mathlib.Tactic.MkIffOfInductiveProp

/-!
# Closure properties for the station hulls

Reflecting proof. This file packages a small test calculus for checking
ball conditions (`HullTest`: all the wallet requirements except for price
itself). We apply it to the input and output hulls, in particular the
slowness and tilt conditions, proving `HullLaw`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc

open Filter

section Test

variable [Zoom]
  {E : Type} [AddCommGroup E] [Module K E] [Prices E]
  {F : Type} [AddCommGroup F] [Module K F] [Prices F]

/-- Test for affordability. -/
structure HullTest (W : ℝ → E → Prop) : Prop where
  zero {p} : W p 0
  add {p x y} : W p x → W p y → W p (x + y)
  smul {p q x} {a : K} : Price p a → W q x → W (p + q) (a • x)
  mono {p q x} : W p x → q ≤ p → W q x
  close {p x} : (∀ q, q < p → W q x) → W p x
  limit {p s x} : Convs s x → (∀ᶠ n in atTop, W p (s n)) → W p x

namespace HullTest

variable {W V : ℝ → E → Prop}

theorem wallet (h : HullTest W) (hp : ∀ {p x}, W p x → Price p x) : IsWallet W :=
  { h with bound := hp }

theorem congr (h : HullTest W) (hv : ∀ p x, W p x ↔ V p x) : HullTest V := by
  rwa [← show W = V from funext fun p => funext fun x => propext (hv p x)]

theorem and (h : HullTest W) (g : HullTest V) : HullTest (fun p x => W p x ∧ V p x) where
  zero := ⟨h.zero, g.zero⟩
  add a b := ⟨h.add a.1 b.1, g.add a.2 b.2⟩
  smul a b := ⟨h.smul a b.1, g.smul a b.2⟩
  mono a b := ⟨h.mono a.1 b, g.mono a.2 b⟩
  close a := ⟨h.close fun _ b => (a _ b).1, g.close fun _ b => (a _ b).2⟩
  limit a b := ⟨h.limit a (b.mono fun _ x => x.1), g.limit a (b.mono fun _ x => x.2)⟩

theorem all {ι : Sort*} {W : ι → ℝ → E → Prop} (h : ∀ i, HullTest (W i)) :
    HullTest (fun p x => ∀ i, W i p x) where
  zero i := (h i).zero
  add a b i := (h i).add (a i) (b i)
  smul a b i := (h i).smul a (b i)
  mono a b i := (h i).mono (a i) b
  close a i := (h i).close fun _ b => a _ b i
  limit a b i := (h i).limit a (b.mono fun _ x => x i)

/-- Pull a test back. -/
theorem via (h : HullTest W) [Arcs E] [Arcs F] (f : Eye F E) :
    HullTest (fun p x => W p (f x)) where
  zero := by rw [f.zero]; exact h.zero
  add a b := by rw [f.add]; exact h.add a b
  smul a b := by rw [f.smul]; exact h.smul a b
  mono a b := h.mono a b
  close a := h.close a
  limit a b := h.limit (f.convs a) b

/-- Test by membership in a closed linear subspace. -/
theorem subspace {P : E → Prop}
    (zero : P 0)
    (add : ∀ {x y}, P x → P y → P (x+y))
    (smul : ∀ {x}, P x → ∀ a : K, P (a • x))
    (limit : ∀ {s x}, Convs s x → (∀ᶠ n in atTop, P (s n)) → P x) :
    HullTest (fun _ => P) where
  zero := zero
  add a b := add a b
  smul _ b := smul b _
  mono a _ := a
  close a := a _ (sub_one_lt _)
  limit a b := limit a b

variable [PriceGroup E]

theorem eq_zero : HullTest (fun _ (x : E) => x = 0) :=
  subspace rfl (fun h g => by rw [h,g,add_zero]) (fun h _ => by rw [h, smul_zero])
    fun h g => zero_of_price fun _ => h.price (g.mono fun _ e => by rw [e]; exact .zero)

variable [PriceSMul K E]

theorem cash : HullTest (fun p (x : E) => Price p x) :=
  { (Wallet.cash E).law with }

theorem tilt (s : K) : HullTest (fun p (x : E) => PriceTilt p s x) := by
  by_cases hs : s = 0
  · subst s
    exact eq_zero.congr fun _ _ => priceTilt_zero_iff.symm
  refine
    { zero := .zero
      add := PriceTilt.add
      smul := PriceTilt.smul
      mono := PriceTilt.mono
      close := ?_
      limit := ?_ }
  · simp only [priceTilt_iff hs]
    exact fun h => Price.close h
  · intro p f x hf h
    simp only [priceTilt_iff hs] at h ⊢
    refine Convs.price ?_ h
    obtain ⟨r,hr⟩ := PriceFinite.exists_price s⁻¹
    exact fun q => (hf (q-r)).mono fun n hn => by
      rw [← smul_sub]
      simpa only [add_sub_cancel] using hr.smul hn

end HullTest
end Test

section
variable [Zoom]

namespace HullTest

theorem lifts {A R B S : Type} [Reps A R] [Reps B S] [AddCommGroup B] [Module K B]
    [Prices B] [Arcs B] [Cart B] [AddCommGroup S] [Module ℝ S] [RepsCart B S] :
    HullTest (fun _ => Lifts (A := A) (B := B)) :=
  subspace (.const _) (fun h g => h.add g) (fun h a => .smul (.const a) h)
    fun hs h => .limit fun p =>
      let ⟨_, hp, hx⟩ := ((hs p).and h).exists
      ⟨_, hx, fun a _ => hp a⟩

theorem axial : HullTest (fun _ (x : KS2 → K) => KS2.Axial x) :=
  subspace .zero KS2.Axial.add KS2.Axial.smul KS2.Axial.limit

theorem axial_moment : HullTest (fun _ => MomentVec.Axial) :=
  subspace .zero MomentVec.Axial.add MomentVec.Axial.smul MomentVec.Axial.limit

theorem evenZ (r) : HullTest (fun _ => EvenZ r) :=
  subspace .zero EvenZ.add EvenZ.smul EvenZ.limit

variable [GenericTheory] [kProb2.Finite]

theorem evenZ0 (r) : HullTest (fun _ => EvenZ0 r) :=
  subspace .zero EvenZ0.add EvenZ0.smul EvenZ0.limit

theorem moment (r) : HullTest (fun _ => MomentVec.OK r) :=
  subspace .zero MomentVec.OK.add MomentVec.OK.smul MomentVec.OK.limit

end HullTest
end

variable [Request] [Design] [Block] [Loom]

theorem HullTest.mobile (C : Canopy) (r) : HullTest (fun _ a => C.Mobile r a) := by
  -- If immobile, occupation must vanish.
  have e {a} : C.Mobile r a ↔ (¬ (C.flag 0 ≠ 0 ∧ C.Fits r) → a = 0) := by
    unfold Canopy.Mobile
    exact not_imp_comm
  simp only [e]
  exact .all fun _ => .eq_zero

section
variable [Loft]

theorem HullTest.slow [PlayLaw]
    {E : Type} [AddCommGroup E] [Module K E] [Prices E] [Arcs E] [Gauze E] :
    HullTest (fun _ => Slow (E := E)) := by
  apply subspace
  · exact fun _ _ => Plays.const 0
  · exact fun hf hg i hi => Plays.add (hf i hi) (hg i hi)
  · exact fun hf a i hi => Plays.smul (.const a) (hf i hi)
  · intro s x hs h i hi
    refine PlayLaw.of_approx (by unfold slowRate; price []) fun p => ?_
    obtain ⟨n,hn,ht⟩ := ((hs p).and h).exists
    exact ⟨_, ht i hi, fun _ _ _ => (hn _).sub_symm⟩

variable [LoftLaws]

theorem LoftLaws.buffered {r} (hr : r ∈ acres) (ext : Bool) :
    Loft.tray.Buffered ext r :=
  fun i =>
    ⟨acres_tier hr, ⟨_, (valid i).basic, by cases ext <;> simp⟩,
      (valid i).fits.mono (by price []), (drop i).mono hr.1⟩

theorem HullTest.bank [FitTheory] {r} (hr : r ∈ acres) (ext : Bool) :
    HullTest (fun _ => Bank.Fits Loft.tray ext r) :=
  let h := Bank.solid_fits (LoftLaws.buffered hr ext)
  subspace h.zero h.add h.smul h.limit

end

/-! ## Spin and tilt -/

variable [FitTheory]

namespace Sheaf

def turnEye (wind : Word) (θ : K) : Eye Sheaf Sheaf where
  view := turn wind θ
  add := act_add _ _
  smul _ _ := act_smul ..
  price h := price_act h _ _
  arc h := arc_act h _ _

private def departure (wind : Word) (θ : K) : Eye Sheaf Sheaf where
  view x := turnEye wind θ x - x
  add x y := by rw [Eye.add, add_sub_add_comm]
  smul _ _ := by rw [Eye.smul, smul_sub]
  price h := ((turnEye ..).price h).sub h
  arc h := Gauze.arc fun e => by
    simp only [Eye.sub]
    exact (e.arc ((turnEye ..).arc h)).sub (e.arc h)

end Sheaf

theorem HullTest.tip (s : K) (w : Word) : HullTest (fun p => Sheaf.Tilt p s w) :=
  .all fun θ => (tilt s).via (Sheaf.departure w θ)

variable [Loft]

theorem HullTest.tipped : HullTest Tipped :=
  .all fun i => (tip (Loft.tilt i) (Loft.wind i)).via (Eye.eval i : Eye Bank Sheaf)

def Site.unturnEye (i : Site) : Eye Sheaf Sheaf :=
  Sheaf.turnEye (Loft.wind i) (-i.spin)

def Bank.unturnEye : Eye Bank Bank where
  view x i := i.unturnEye (x i)
  add _ _ := funext fun i => i.unturnEye.add _ _
  smul _ _ := funext fun i => i.unturnEye.smul _ _
  price h i := i.unturnEye.price (h i)
  arc h i := i.unturnEye.arc (h i)

theorem HullTest.spin [PlayLaw] : HullTest (fun _ => SpinSlow) :=
  slow.via Bank.unturnEye

/-! ## Assembly of the tests -/

attribute [mk_iff Sh.fits_iff_and] Sh.Fits
attribute [mk_iff Sh.regular_iff_and] Sh.Regular
attribute [mk_iff RResid.regular_iff_and] RResid.Regular

variable [LoftLaws] [GenericTheory] [KBridgeTheory]

namespace HullTest

theorem fits {r} (hr : r ∈ acres) (ext : Bool) : HullTest (fun _ => Sh.Fits ext r) := by
  change HullTest (fun _ x => Sh.Fits ext r x)
  simp only [Sh.fits_iff_and]
  exact
    .and ((bank hr ext).via Sh.eye_X) <|
    .and (.all fun i => ((mobile _ r).via (.eval i)).via Sh.eye_lam) <|
    .and ((evenZ0 r).via Sh.eye_W) <|
    .and (axial.via Sh.eye_W) <|
    .and (lifts.via Sh.eye_lam) <|
    .and (lifts.via Sh.eye_nu) <|
    .and (lifts.via Sh.eye_f) <|
    .and (lifts.via Sh.eye_t) <|
    .and (lifts.via Sh.eye_k) (lifts.via Sh.eye_ph)

end HullTest

variable [PlayLaw]

namespace HullTest

open Sh in
theorem regular {r} (hr : r ∈ acres) : HullTest (fun p x => Sh.Regular r p x) := by
  simp only [regular_iff_and]
  exact
    .and (fits hr false) <|
    .and cash <|
    .and (tipped.via eye_X) <|
    .and (.all fun i => ((tilt _).via (.eval i)).via eye_k) <|
    .and (.all fun i => .all fun j => .all fun _ =>
      ((eq_zero.via (.eval j)).via (Eye.eval i : Eye (Site → Word) Word)).via eye_ph) <|
    .and (.and ((eq_zero.via (.eval 0)).via eye_f) ((eq_zero.via (.eval 0)).via eye_k)) <|
    .and (spin.via eye_X) <|
    .and (slow.via eye_lam) <|
    .and (slow.via eye_nu) <|
    .and (slow.via eye_f) <|
    .and (slow.via eye_t) <|
    .and (slow.via eye_k) (slow.via eye_ph)

open RResid in
theorem residuals {r} (hr : r ∈ acres) : HullTest (fun p x => RResid.Regular r p x) := by
  simp only [regular_iff_and]
  exact
    .and cash <|
    .and ((bank hr false).via eye_pack) <|
    .and (tipped.via eye_pack) <|
    .and (spin.via eye_pack) <|
    .and (lifts.via eye_time) <|
    .and (lifts.via eye_stress) <|
    .and (slow.via eye_time) <|
    .and (slow.via eye_stress) <|
    .and (.all fun i => ((tilt _).via (.eval i)).via eye_stress) <|
    .and (.and ((eq_zero.via (.eval 0)).via eye_time)
      ((eq_zero.via (.eval 0)).via eye_stress)) <|
    .and ((HullTest.moment r).via eye_moment) <|
    .and (axial_moment.via eye_moment) <|
    .and ((evenZ r).via eye_sensor) (axial.via eye_sensor)

end HullTest

/-! ## The slice -/

open WGeo Mem Sh

variable [Book] [Through] [Prime] [Vapor] [Palette] [Script] [Lock.Foundry]
  [LoftLinks] [LaceTheory]

theorem HullTest.inputs {r} (hr : r ∈ acres) :
    HullTest (fun p x => Regular r p x ∧ Slice x) := by
  simp only [LoftLinks.slice_iff]
  have hw : r ∈ Prime.widths :=
    ⟨le_trans (by unfold baseTier; price []) hr.1, hr.2⟩
  have reg := regular hr
  have hf {p x} (h : Regular r p x) :
      Sheaf.Fits Prime.stem.can false r (x.X 0) := by
    rw [← LoftLinks.tray_zero]
    exact h.fits.X.site 0
  constructor
  · exact ⟨reg.zero, LaceTheory.slice_zero⟩
  · exact fun h k =>
      ⟨reg.add h.1 k.1, LaceTheory.slice_add hw (hf h.1) (hf k.1) h.2 k.2⟩
  · exact fun h k =>
      ⟨reg.smul h k.1, LaceTheory.slice_smul hw (hf k.1) _ k.2⟩
  · exact fun h k => ⟨reg.mono h.1 k, h.2⟩
  · exact fun h => ⟨reg.close (fun _ k => (h _ k).1), (h _ (sub_one_lt _)).2⟩
  · intro p s x hs h
    have hx := reg.limit hs (h.mono fun _ h => h.1)
    refine ⟨hx, ?_⟩
    obtain ⟨m,hm⟩ := eventually_atTop.mp h
    have ht : Convs (fun n => s (max n m)) x := by
      intro q
      obtain ⟨k,hk⟩ := eventually_atTop.mp (hs q)
      exact eventually_atTop.mpr ⟨k, fun _ hn => hk _ (hn.trans (le_max_left ..))⟩
    exact LaceTheory.slice_limit hw (fun n => hf (hm _ (le_max_right n m)).1)
      (hf hx) (fun n => (hm _ (le_max_right n m)).2)
      ((Eye.eval 0).convs (eye_X.convs ht))
      ((Eye.eval 0).convs (eye_nu.convs ht))

theorem makeHullLaw : HullLaw where
  fits_add hr hx hy := (HullTest.fits hr _).add (p := 0) hx hy
  fits_smul hr hx a :=
    let ⟨_, ha⟩ := PriceFinite.exists_price a
    (HullTest.fits hr _).smul (q := 0) ha hx
  fits_weaken hx _ _ hrs he :=
    { hx with
      X := (hx.X.mono hrs).extend he
      mobile i h := ⟨(hx.mobile i h).1, (hx.mobile i h).2.mono hrs⟩
      W := hx.W.weaken hrs }
  regular hr := (HullTest.regular hr).wallet Regular.price
  fits hr := ((HullTest.fits hr _).and .cash).wallet And.right
  inputs hr := (HullTest.inputs hr).wallet (fun h => h.1.price)
  residuals hr := (HullTest.residuals hr).wallet RResid.Regular.price
  residuals_weaken hx _ _ hrs :=
    { hx with
      pack := hx.pack.mono hrs
      moment := hx.moment.mono hrs
      sensor := hx.sensor.weaken hrs }

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.makeHullLaw

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave
