module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.CartanBridgeAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.Split
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Coord.LaunchSliceData
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Data.LaunchVacLambda
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing

/-!
# Spatial traces

CEFE on a slice, gauges and ADM data.

* `selector` reads physical Cauchy data (on Ω≠0); gauge invariant.
* `adm` lifts in a convenient gauge; `back` in the original gauge.
* `Normalized` fixes gauge, even through Ω=0, given the scale.
* `insertBoost` replaces ADM data and prescribes Lorentz frame change; in split
  variables, with Λ=0.

Contract `InitialAPI` also includes the auxiliary spacetime off-shell
geometry variant `exact_of_torsion`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE

set_option autoImplicit false

@[expose] public section
noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Set _root_.Filter
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise

open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open _root_.Matrix
open Cartan

/-! ## Slice equations and gauges -/

def unsplitSpAt (u : V 3 → RawSp) (x : V 3) (y : V 4) : ResSp :=
  unsplitSp (u x)
    (parts3 (fun z => (u z).I) x)
    (curl3 (parts3 (fun z => (u z).A) x))
    (div3 (parts3 (fun z => (u z).r) x))
    y

def cutSp (u : V 4 → Raw) (t : ℝ) (x : V 3) : RawSp :=
  (u (tx t x)).spatial

lemma unsplitSpAt_zero_iff {u : V 3 → RawSp} {x : V 3} {y : V 4} :
    unsplitSpAt u x y = 0 ↔ SliceCons u x y := Iff.rfl

structure ExactSp (u : V 3 → RawSp) (κ : ℝ) (x : V 3) (y : V 4) : Prop where
  normEq : (u x).I.dot (u x).I = κ
  cons : SliceCons u x y

lemma ExactSp.congr {u v : V 3 → RawSp} {κ : ℝ} {x : V 3} {y : V 4}
    (h : ExactSp u κ x y) (he : u =ᶠ[𝓝 x] v) : ExactSp v κ x y :=
  ⟨by rw [← he.eq_of_nhds]; exact h.normEq, h.cons.congr he⟩

lemma Exact.cut {u : V 4 → Raw} {t : ℝ} {x : V 3} {κ : ℝ} {Y : Current}
    (h : Exact u κ (tx t x) Y) (hu : DifferentiableAt ℝ u (tx t x)) :
    ExactSp (cutSp u t) κ x (Y 0) :=
  ⟨h.normEq, sliceCons_of_unsplit hu h.eqn⟩

def gaugeSpAt (h : Mat 6 6) (dh : Sp3 (Mat 6 6)) (a : RawSp) : RawSp :=
  (gaugeI h a.I, fun i => gaugeA h (dh i) (a.A i), fun i => gaugeR h (a.r i))

def gaugeSp (u : V 3 → RawSp) (H : V 3 → Mat 6 6) (x : V 3) : RawSp :=
  gaugeSpAt (H x) (parts3 H x) (u x)

def gaugeResSp (h : Mat 6 6) (e : ResSp) : ResSp :=
  (fun i => gaugeI h (e.1 i), fun i => gaugeA h 0 (e.2.1 i),
    gaugeG h e.2.2.1 e.2.2.2, gaugeH h e.2.2.2)

section
variable {u : V 4 → Raw} {H : V 4 → Mat 6 6} {t : ℝ} {x : V 3}

lemma cd_cutSp {k : ℕ∞ω} (hu : ContDiffAt ℝ k u (tx t x)) :
    ContDiffAt ℝ k (cutSp u t) x :=
  rawSpCL.contDiff.comp_contDiffAt x
    (hu.comp (f := tx t) x (contDiffAt_const.tx contDiffAt_id))

lemma unsplitSpAt_cut (hu : DifferentiableAt ℝ u (tx t x)) (Y : Current) :
    unsplitSpAt (cutSp u t) x (Y 0) = (unsplitAt u (tx t x) Y).spatial := by
  change unsplitSp _
    (parts3 (fun y => (u (tx t y)).I) x)
    (curl3 (parts3 (fun y => tail (u (tx t y)).A) x))
    (div3 (parts3 (fun y => (u (tx t y)).r.2) x))
    _ = _
  rw [parts3_slice (f := fun z => (u z).I) hu.fst,
    curl3_slice (f := fun z => (u z).A) hu.snd.fst,
    div3_slice (f := fun z => (u z).r) hu.snd.snd]
  exact unsplitSp_eq (u (tx t x)) _ _ _ Y

lemma cut_gaugeRaw (u : V 4 → Raw) (hh : DifferentiableAt ℝ H (tx t x)) :
    cutSp (gaugeRaw u H) t x =
      gaugeSp (cutSp u t) (fun y => H (tx t y)) x := by
  unfold gaugeSp
  rw [parts3_slice hh]
  rfl

end

section
variable (u : V 3 → RawSp) (H : V 3 → Mat 6 6) (x : V 3)

lemma gaugeSp_I : (gaugeSp u H x).I = gaugeI (H x) (u x).I := rfl
lemma gaugeSp_A (i : Fin 3) :
    (gaugeSp u H x).A i = gaugeA (H x) (pd i H x) ((u x).A i) := rfl
lemma gaugeSp_r (i : Fin 3) :
    (gaugeSp u H x).r i = gaugeR (H x) ((u x).r i) := rfl

variable {u H x}
lemma gaugeSp_congr {v : V 3 → RawSp} {G : V 3 → Mat 6 6}
    (hu : u x = v x) (hh : H =ᶠ[𝓝 x] G) :
    gaugeSp u H x = gaugeSp v G x := by
  simp only [gaugeSp, hu, hh.eq_of_nhds, parts3_congr hh]

end

/-! ## Physical gauge -/

def unitTractor (κ : ℝ) : Tcr := (1, 0, κ/2)

/-- Spatial legs in canonical frame. -/
def admLeg (h : Mat 3 3) (i : Fin 3) : V 4 :=
  tx 0 ((cholesky h).col i)

/-- Slice volume times Einstein charges in this frame. -/
def charge (κ : ℝ) (d : Data) (x : V 3) : V 4 :=
  let c := cholesky (d.h x)
  c.det • tx (d.ham x / 2 + 3 * κ) (-(c⁻¹ᵀ *ᵥ d.mom x))

def christSlot {n : ℕ} (h : Mat n n) (dh : Fin n → Mat n n) (i : Fin n) : Mat n n :=
  Matrix.of fun k j => 2⁻¹ * ∑ l, h⁻¹ k l * (dh i j l + dh j i l - dh l i j)

/-- Assemble Lorentz algebra element from boosts and rotation matrix. -/
def spinSlots (b : V 3) (R : Mat 3 3) : LorAlg :=
  (b, row3 (R 2 1) (R 0 2) (R 1 0))

def admGamma (h k : Mat 3 3) (dh : Sp3 (Mat 3 3)) (i : Fin 3) : LorAlg :=
  let c := cholesky h
  spinSlots (c⁻¹ᵀ *ᵥ k i)
    ((c * christSlot h dh i - fderiv ℝ cholesky h (dh i)) * c⁻¹)

def admASlot (κ : ℝ) (h k : Mat 3 3) (dh : Sp3 (Mat 3 3)) (i : Fin 3) : TAlg :=
  let l := admLeg h i
  (0, l, (-(κ/2)) • l, admGamma h k dh i)

def admA (κ : ℝ) (d : Data) (x : V 3) : Sp3 TAlg :=
  admASlot κ (d.h x) (d.k x) (parts3 d.h x)

/-- Read r from curvature in physical gauge. -/
def admFromA (κ : ℝ) (a : Sp3 TAlg) (da : Sp3 (Sp3 TAlg)) : RawSp :=
  (unitTractor κ, a, fun i => ((curl3 da + pair3 TAlg.br a) i).γ)

/-- Lift ADM data to CEFE slice fields in physical gauge. -/
def adm (κ : ℝ) (d : Data) (x : V 3) : RawSp :=
  admFromA κ (admA κ d x) (parts3 (admA κ d) x)

lemma adm_I (κ : ℝ) (d : Data) (x : V 3) : (adm κ d x).I = unitTractor κ := rfl
lemma adm_A (κ : ℝ) (d : Data) (x : V 3) : (adm κ d x).A = admA κ d x := rfl

lemma admA_congr {d d' : Data} {x : V 3} (hd : d =ᶠ[𝓝 x] d') (κ : ℝ) :
    admA κ d x = admA κ d' x := by
  have hh : d.h =ᶠ[𝓝 x] d'.h := hd.fun_comp Prod.fst
  have hk : d.k x = d'.k x := congrArg Prod.snd hd.eq_of_nhds
  simp only [admA, hh.eq_of_nhds, hk, parts3_congr hh]

lemma adm_congr {d d' : Data} {x : V 3} (hd : d =ᶠ[𝓝 x] d') (κ : ℝ) :
    adm κ d x = adm κ d' x := by
  have he : admA κ d =ᶠ[𝓝 x] admA κ d' :=
    hd.eventuallyEq_nhds.mono fun _ hy => admA_congr hy κ
  simp only [adm, he.eq_of_nhds, parts3_congr he]

lemma charge_zero_iff {d : Data} {x : V 3} (hd : d.ValidAt x) (κ : ℝ) :
    charge κ d x = 0 ↔ d.VacAtΛ (-3*κ) x := by
  let c := cholesky (d.h x)
  have hu : IsUnit c.det := isUnit_det_cholesky hd.pos
  unfold charge
  rw [smul_eq_zero, or_iff_right hu.ne_zero]
  constructor
  · intro h
    refine ⟨hd, ?_, ?_⟩
    · have h0 := congrFun h 0
      simp at h0
      linarith
    · have hm : -(c⁻¹ᵀ *ᵥ d.mom x) = 0 := by simpa using congrArg sp h
      have e := congrArg (cᵀ *ᵥ ·) (neg_eq_zero.mp hm)
      rwa [mulVec_mulVec, ← transpose_mul, nonsing_inv_mul _ hu, transpose_one, one_mulVec,
        mulVec_zero] at e
  · intro h
    rw [h.ham, h.mom, mulVec_zero, neg_zero,
      show 2 * (-3*κ) / 2 + 3*κ = 0 by ring]
    simp

lemma charge_congr [SecondAPI] {d d' : Data} {x : V 3} (hd : d =ᶠ[𝓝 x] d') (κ : ℝ) :
    charge κ d x = charge κ d' x := by
  have hh : d.h =ᶠ[𝓝 x] d'.h := hd.fun_comp Prod.fst
  have hk : d.k =ᶠ[𝓝 x] d'.k := hd.fun_comp Prod.snd
  simp only [charge, Data.ham, Data.mom, hh.eq_of_nhds,
    Coord.ham_congr hh hk, Coord.mom_congr hh hk]

/-! ## Selector -/

def RawSp.leg (a : RawSp) (i : Fin 3) : V 4 := (a.A i).e
def RawSp.mat (a : RawSp) : Mat 4 3 := Matrix.of fun j i => a.leg i j
def RawSp.gram (a : RawSp) : Mat 3 3 := pull (eta 4) a.mat
def RawSp.Spacelike (a : RawSp) : Prop := a.gram.PosDef
def RawSp.Inside (a : RawSp) : Prop := a.Spacelike ∧ a.I.Ω ≠ 0

lemma spatial_gram (a : Raw) : a.spatial.gram = sliceMetric a.metric := rfl

lemma TimeFrame.spacelike {a : Raw} (ht : TimeFrame a.cof) : a.spatial.Spacelike := by
  rw [RawSp.Spacelike, spatial_gram]
  exact ht.sliced.sliceMetric_posDef

/-- Future unit normal. -/
def RawSp.N (a : RawSp) : V 4 :=
  let t : V 4 := tx 1 0
  let v := t - a.mat *ᵥ a.gram⁻¹ *ᵥ a.matᵀ *ᵥ eta 4 *ᵥ t
  (Real.sqrt (-mdot v v))⁻¹ • v

def bend (a : RawSp) (da : Sp3 RawSp) : Mat 3 3 :=
  Matrix.of fun i j => -mdot a.N ((da i).leg j + (a.A i).γ.act (a.leg j))

def selectorSlot (a : RawSp) (da : Sp3 RawSp) : Mat 3 3 × Mat 3 3 :=
  let b := bend a da - (mdot a.N a.I.n / a.I.Ω) • a.gram
  ((a.I.Ω⁻¹ ^ 2) • a.gram, (|a.I.Ω|⁻¹ / 2) • (b + bᵀ))

/-- Read physical Cauchy data from spatial fields (even off shell). -/
def selector (u : V 3 → RawSp) : Data := fun x => selectorSlot (u x) (parts3 u x)

lemma selector_congr {u v : V 3 → RawSp} {x : V 3} (hu : u =ᶠ[𝓝 x] v) :
    selector u x = selector v x := by simp only [selector, hu.eq_of_nhds, parts3_congr hu]

def columns3 (n : V 4) (e : Fin 3 → V 4) : Mat 4 4 :=
  Matrix.of fun i j => (join n e j) i

/-- Lorentz factor aligning spatial legs and normal at specified scale. -/
def legLor (f : ℝ) (n : V 4) (e : Fin 3 → V 4) (h : Mat 3 3) : Mat 4 4 :=
  columns3 (tx (f / |f|) 0) (fun i => f⁻¹ • admLeg (f^2 • h) i) *
    (columns3 n e)⁻¹

def physicalGauge (a : RawSp) : Mat 6 6 :=
  parabolic a.I.Ω⁻¹ (legLor a.I.Ω⁻¹ a.N a.leg a.gram) ((-a.I.Ω⁻¹) • a.I.n)

def back (κ : ℝ) (u : V 3 → RawSp) : V 3 → RawSp :=
  gaugeSp (adm κ (selector u)) (fun x => (physicalGauge (u x))⁻¹)

/-! ## Normalizations -/

structure CanonicalSp (a : RawSp) : Prop where
  spacelike : a.Spacelike
  leg : a.leg = admLeg a.gram
  lam (i : Fin 3) : (a.A i).lam = 0

def RawSp.boost (a : RawSp) : Mat 3 3 :=
  Matrix.of fun i j => (a.A i).γ.act (a.leg j) 0

structure Normalized (a : RawSp) : Prop extends CanonicalSp a where
  boost : a.boost 0 0 = 0

def nilGauge (v : ℝ) : Mat 6 6 := parabolic 1 1 (tx v 0)

/-- For canonical input, gauge change to normalized (through zero scale too). -/
def fixGauge (a : RawSp) : Mat 6 6 := nilGauge (a.boost 0 0 / a.gram 0 0)

def normGaugeSlot (w : ℝ) (dw : V 3) (h k : Mat 3 3) : Mat 6 6 :=
  parabolic w (legLor w (tx 1 0) (admLeg h) h)
    (tx (k 0 0 / h 0 0) (w⁻¹ • ((cholesky h)⁻¹ᵀ *ᵥ dw)))

def normGauge (Ω : V 3 → ℝ) (d : Data) (x : V 3) : Mat 6 6 :=
  normGaugeSlot (Ω x) (parts3 Ω x) (d.h x) (d.k x)

/-- Canonical gauge Ω=1 with prescribed `I.n` time component. -/
def nilADM (κ : ℝ) (t : V 3 → ℝ) (d : Data) : V 3 → RawSp :=
  gaugeSp (adm κ d) (fun x => nilGauge (t x))

def normADM (κ : ℝ) (Ω : V 3 → ℝ) (d : Data) : V 3 → RawSp :=
  gaugeSp (adm κ d) (normGauge Ω d)

lemma normGauge_congr {Ω Ω' : V 3 → ℝ} {d d' : Data} {x : V 3}
    (ho : Ω =ᶠ[𝓝 x] Ω') (hd : d x = d' x) :
    normGauge Ω d x = normGauge Ω' d' x := by
  simp only [normGauge, Data.h, Data.k, hd, ho.eq_of_nhds, parts3_congr ho]

lemma normADM_congr {Ω Ω' : V 3 → ℝ} {d d' : Data} {x : V 3}
    (ho : Ω =ᶠ[𝓝 x] Ω') (hd : d =ᶠ[𝓝 x] d') (κ : ℝ) :
    normADM κ Ω d x = normADM κ Ω' d' x := by
  refine gaugeSp_congr (adm_congr hd κ) ?_
  filter_upwards [ho.eventuallyEq_nhds, hd] with y hy he
  exact normGauge_congr hy he

lemma nilADM_congr {t t' : V 3 → ℝ} {d d' : Data} {x : V 3}
    (ht : t =ᶠ[𝓝 x] t') (hd : d =ᶠ[𝓝 x] d') (κ : ℝ) :
    nilADM κ t d x = nilADM κ t' d' x :=
  gaugeSp_congr (adm_congr hd κ) (ht.fun_comp nilGauge)

/-! ## Lorentz twist and split insertion (κ=0) -/

structure LorentzBoost (Q : Mat 4 4) : Prop where
  iso : pull (eta 4) Q = eta 4
  det : Q.det = 1
  future : 0 < Q 0 0

lemma lorentzBoost_one : LorentzBoost 1 :=
  ⟨by simp [pull], by simp, by simp⟩

def boostGauge (L : Mat 4 4) : Mat 6 6 := parabolic 1 L 0

def boostLeg (h : Mat 3 3) (Q : Mat 4 4) (i : Fin 3) : V 4 :=
  Q *ᵥ admLeg h i

def boostGamma (h : Mat 3 3) (Q : Mat 4 4)
    (k : Mat 3 3) (dh : Sp3 (Mat 3 3)) (dQ : Sp3 (Mat 4 4)) (i : Fin 3) : LorAlg :=
  LorAlg.ofMat ((Q * (admGamma h k dh i).mat - dQ i) * Q⁻¹)

/-- Replace legs in the low slots; put difference of spins in high slot. -/
def insertLegGamma (a : RawSp) (m : Sp3 (V 4)) (γ : Sp3 LorAlg) : SplitSp :=
  (a.I, fun i => ((a.A i).lam, m i, (a.A i).p, (a.A i).γ),
    a.r, fun i => γ i - (a.A i).γ)

/-- Replace old (physical-gauge) slice fields using new data and a
prescribed Lorentz-frame change. Returns split variables. -/
def insertBoost (a : RawSp) (d : Data) (L : V 3 → Mat 4 4) (x : V 3) : SplitSp :=
  insertLegGamma a (boostLeg (d.h x) (L x))
    (boostGamma (d.h x) (L x) (d.k x) (parts3 d.h x) (parts3 L x))

lemma insertBoost_congr {a a' : RawSp} {d d' : Data} {L L' : V 3 → Mat 4 4} {x : V 3}
    (ha : a = a') (hd : d =ᶠ[𝓝 x] d') (hl : L =ᶠ[𝓝 x] L') :
    insertBoost a d L x = insertBoost a' d' L' x := by
  have hh : d.h =ᶠ[𝓝 x] d'.h := hd.fun_comp Prod.fst
  simp only [insertBoost, ha, hh.eq_of_nhds, Data.k, hd.eq_of_nhds, hl.eq_of_nhds,
    parts3_congr hh, parts3_congr hl]

lemma boostLeg_one (h : Mat 3 3) : boostLeg h 1 = admLeg h := by ext; simp [boostLeg]

lemma boostGamma_one (h k : Mat 3 3) (dh : Sp3 (Mat 3 3)) :
    boostGamma h 1 k dh 0 = admGamma h k dh := by
  funext i
  simp [boostGamma, LorAlg.ofMat_mat]

lemma insertBoost_one (d : Data) (x : V 3) :
    insertBoost (adm 0 d x) d (fun _ => 1) x = (adm 0 d x).toSplit := by
  have he : parts3 (fun _ => (1 : Mat 4 4)) x = 0 := by
    funext i
    simp [parts3, pd]
  rw [insertBoost, he, boostGamma_one, boostLeg_one, insertLegGamma]
  have en : (fun i => admGamma (d.h x) (d.k x) (parts3 d.h x) i -
      ((adm 0 d x).A i).γ) = 0 := by
    funext i
    exact sub_self _
  rw [en]
  rfl

/-! ## Reflection through spatial origin -/

def parityQ : Mat 4 4 := -eta 4
def parityH : Mat 6 6 := parabolic 1 parityQ 0
def parityRaw (a : Raw) := gaugeRawAt parityH 0 (pullRawAt parityQ a)
def parityRes (e : Res) := gaugeRes parityH (pullRes parityQ e)
def parityY (Y : Current) := gaugeCurrent parityH (pull₃ parityQ Y)
def paritySp (a : RawSp) := (parityRaw a.incl).spatial

/-! ## Approximate selector property -/

abbrev SpJet (E : Type) := E × Sp3 E

def spJet {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : V 3 → E) (x : V 3) :
    SpJet E := (f x, parts3 f x)

def selectorErrors (κ : ℝ) (u : V 3 → RawSp) (x : V 3) : RawSp × ℝ × V 3 :=
  (u x - back κ u x, (selector u).ham x + 6*κ, (selector u).mom x)

abbrev SpEF := ℝ × Sp3 Tcr × Sp3 TAlg

def selectorEF (κ : ℝ) (u : V 3 → RawSp) (x : V 3) : SpEF :=
  let e := unsplitSpAt u x 0
  ((u x).I.dot (u x).I - κ, e.1, e.2.1)

def selectorResidual (κ : ℝ) (u : V 3 → RawSp) (x : V 3) : SpJet SpEF × HP :=
  (spJet (selectorEF κ u) x, (unsplitSpAt u x 0).2.2.2)

/-- The selector's errors depend smoothly on two-jets and residuals,
vanishing when residual arguments zero. -/
def SelectorEstimate (κ : ℝ) : Prop :=
  ∃ f : SpJet (SpJet RawSp) × (SpJet SpEF × HP) → RawSp × ℝ × V 3,
    (∀ j, j.1.1.Inside → (∀ r, ContDiffAt ℝ ∞ f (j,r)) ∧ f (j,0) = 0) ∧
    ∀ ⦃u : V 3 → RawSp⦄ ⦃x⦄, ContDiffAt ℝ 5 u x → (u x).Inside →
      selectorErrors κ u x = f (spJet (spJet u) x, selectorResidual κ u x)

/-! ## Contract -/

structure DataAt (k : ℕ∞ω) (d : Data) (x : V 3) : Prop where
  cd : ContDiffAt ℝ k d x
  valid : ∀ᶠ z in 𝓝 x, d.ValidAt z

lemma DataAt.of_le {k : ℕ∞ω} {d : Data} {x : V 3} (h : DataAt k d x)
    {l : ℕ∞ω} (hle : l ≤ k) : DataAt l d x :=
  ⟨h.cd.of_le hle, h.valid⟩

/-- On a slice neighborhood in the physical region. -/
structure SolSp (u : V 3 → RawSp) (κ : ℝ) (x : V 3) : Prop where
  cd : ContDiffAt ℝ 2 u x
  inside : (u x).Inside
  exact : ∀ᶠ z in 𝓝 x, ∃ y, ExactSp u κ z y

set_option genSizeOf false

class InitialAPI : Prop where

  cd_gaugeSpAt {k : ℕ∞ω}
      (h : Mat 6 6) (hg : IsGauge h) (dh : Sp3 (Mat 6 6)) (a : RawSp) :
    ContDiffAt ℝ k (fun z => gaugeSpAt z.1 z.2.1 z.2.2) (h,dh,a)

  cd_gaugeSp {u : V 3 → RawSp} {H : V 3 → Mat 6 6} {x : V 3} {k : ℕ∞ω}
      (hu : ContDiffAt ℝ k u x) (hh : ContDiffAt ℝ (k+1) H x) (hg : IsGauge (H x)) :
    ContDiffAt ℝ k (gaugeSp u H) x

  gaugeSp_leg {H : V 3 → Mat 6 6} {x : V 3}
      (hh : DifferentiableAt ℝ H x) (hg : ∀ᶠ z in 𝓝 x, IsGauge (H z))
      (u : V 3 → RawSp) (i : Fin 3) :
    (gaugeSp u H x).leg i = gaugeM (H x) *ᵥ (u x).leg i

  gaugeSp_one
      (u : V 3 → RawSp) : gaugeSp u (fun _ => 1) = u

  gaugeSp_comp {H : V 3 → Mat 6 6} {G : V 3 → Mat 6 6} {x : V 3}
      (hh : DifferentiableAt ℝ H x) (hhg : ∀ᶠ z in 𝓝 x, IsGauge (H z))
      (hg : DifferentiableAt ℝ G x) (hgg : ∀ᶠ z in 𝓝 x, IsGauge (G z))
      (u : V 3 → RawSp) :
    gaugeSp (gaugeSp u H) G x = gaugeSp u (fun z => G z * H z) x

  unsplit_gaugeSp {u : V 3 → RawSp} {H : V 3 → Mat 6 6} {x : V 3}
      (hu : DifferentiableAt ℝ u x) (hh : ContDiffAt ℝ 2 H x)
      (hg : ∀ᶠ z in 𝓝 x, IsGauge (H z)) (y : V 4) :
    unsplitSpAt (gaugeSp u H) x (gaugeY (H x) y) =
      gaugeResSp (H x) (unsplitSpAt u x y)

  exact_gaugeSp {u : V 3 → RawSp} {H : V 3 → Mat 6 6} {x : V 3} {κ : ℝ} {y : V 4}
      (hu : DifferentiableAt ℝ u x) (hh : ContDiffAt ℝ 2 H x)
      (hg : ∀ᶠ z in 𝓝 x, IsGauge (H z))
      (h : ExactSp u κ x y) :
    ExactSp (gaugeSp u H) κ x (gaugeY (H x) y)

  cd_gram
      : ContDiff ℝ ω RawSp.gram

  open_spacelike
      : IsOpen {a : RawSp | a.Spacelike}

  open_inside
      : IsOpen {a : RawSp | a.Inside}

  cd_selectorSlot {a : RawSp} {k : ℕ∞ω}
      (ha : a.Inside) (da : Sp3 RawSp) :
    ContDiffAt ℝ k (fun z => selectorSlot z.1 z.2) (a,da)

  cd_selector {u : V 3 → RawSp} {x : V 3} {k : ℕ∞ω}
      (hu : ContDiffAt ℝ (k+1) u x) (hi : (u x).Inside) :
    DataAt k (selector u) x

  cd_physicalGauge {a : RawSp} {k : ℕ∞ω}
      (ha : a.Inside) : ContDiffAt ℝ k physicalGauge a

  physicalGauge_future {a : RawSp}
      (ha : a.Inside) : FutureGauge (physicalGauge a)

  physicalGauge_factor
      (a : RawSp) : factor (physicalGauge a) = a.I.Ω⁻¹

  selector_gauge {u : V 3 → RawSp} {H : V 3 → Mat 6 6} {x : V 3}
      (hu : DifferentiableAt ℝ u x) (hi : (u x).Inside)
      (hh : ContDiffAt ℝ 2 H x) (hg : ∀ᶠ z in 𝓝 x, FutureGauge (H z)) :
    (gaugeSp u H x).Inside ∧ selector (gaugeSp u H) x = selector u x

  /-- Physical Cauchy data readback from CEFE slice fields. -/
  selector_cut {v : V 4 → Raw} {t : ℝ} {x : V 3} {κ : ℝ} {Y : Current}
      (hu : DifferentiableAt ℝ v (tx t x))
      (he : Exact v κ (tx t x) Y)
      (ht : TimeFrame (v (tx t x)).cof) (ho : (v (tx t x)).I.Ω ≠ 0) :
    selector (cutSp v t) x = Coord.sliceData (cap v).physical t x

  /-- Charges from spacetime. -/
  charge_sliceData {t : ℝ} {x : V 3}
      {g : V 4 → Mat 4 4} (hg : Coord.IsMetricAt 2 g (tx t x))
      (hs : Sliced (g (tx t x))) (κ : ℝ) :
    charge κ (Coord.sliceData g t) x =
      current (sliceCoframe (g (tx t x)))
        (Coord.einstein g (tx t x) - (3*κ) • g (tx t x)) 0

  current_zero_iff
      {m : Mat 4 4} (ht : TimeFrame m) (s : Mat 4 4) :
    current m s 0 = 0 ↔ s *ᵥ sliceNormal (pull (eta 4) m) = 0

  cd_admLeg {k : ℕ∞ω}
      {h : Mat 3 3} (hp : h.PosDef) : ContDiffAt ℝ k admLeg h

  cd_admGamma {k : ℕ∞ω}
      {h : Mat 3 3} (hp : h.PosDef) (s : Mat 3 3) (dh : Sp3 (Mat 3 3)) :
    ContDiffAt ℝ k (fun z => admGamma z.1 z.2.1 z.2.2) (h,s,dh)

  cd_admASlot {k : ℕ∞ω}
      {h : Mat 3 3} (hp : h.PosDef) (s : Mat 3 3) (dh : Sp3 (Mat 3 3)) (κ : ℝ) :
    ContDiffAt ℝ k (fun z => admASlot κ z.1 z.2.1 z.2.2) (h,s,dh)

  cd_admFromA {k : ℕ∞ω}
      (κ : ℝ) : ContDiff ℝ k (fun z : Sp3 TAlg × Sp3 (Sp3 TAlg) =>
        admFromA κ z.1 z.2)

  cd_charge {d : Data} {x : V 3} {k : ℕ∞ω}
      (hd : ContDiffAt ℝ (k+2) d x) (hp : (d.h x).PosDef) (κ : ℝ) :
    ContDiffAt ℝ k (charge κ d) x

  cd_adm {d : Data} {x : V 3} {k : ℕ∞ω}
      (hd : ContDiffAt ℝ (k+2) d x) (hp : (d.h x).PosDef) (κ : ℝ) :
    ContDiffAt ℝ k (adm κ d) x

  adm_gram {d : Data} {x : V 3}
      (hp : (d.h x).PosDef) (κ : ℝ) :
    (adm κ d x).gram = d.h x ∧ CanonicalSp (adm κ d x)

  selector_adm {d : Data} {x : V 3}
      (hd : DataAt 3 d x) (κ : ℝ) : selector (adm κ d) x = d x

  exact_adm {d : Data} {x : V 3}
      (hd : DataAt 4 d x) (κ : ℝ) :
    ExactSp (adm κ d) κ x (charge κ d x)

  eq_back {u : V 3 → RawSp} {x : V 3} {κ : ℝ}
      (h : SolSp u κ x) : u x = back κ u x

  selector_charge {u : V 3 → RawSp} {x : V 3} {κ : ℝ} {y : V 4}
      (h : SolSp u κ x) (hu : ContDiffAt ℝ 5 u x)
      (he : ExactSp u κ x y) :
    charge κ (selector u) x = gaugeY (physicalGauge (u x)) y ∧
      ((selector u).VacAtΛ (-3*κ) x ↔ y = 0)

  eq_adm {u : V 3 → RawSp} {x : V 3} {κ : ℝ}
      (h : SolSp u κ x)
      (hs : ∀ᶠ z in 𝓝 x, CanonicalSp (u z))
      (ho : ∀ᶠ z in 𝓝 x, (u z).I.Ω = 1 ∧ (u z).I.n = 0) :
    u x = adm κ (selector u) x

  selector_estimate
      (κ : ℝ) : SelectorEstimate κ

  /-- Canonical gauges and normalizations. -/
  canonical_of_cof
      {a : Raw} {g : Mat 4 4} (hg : Sliced g) (he : a.cof = sliceCoframe g)
      (hl : ∀ i : Fin 3, (a.A i.succ).lam = 0) :
    CanonicalSp a.spatial

  cof_of_canonical
      {a : Raw} (ht : TimeFrame a.cof) (hc : CanonicalSp a.spatial) :
    a.cof = sliceCoframe a.metric

  make_lam
      {c : Cap} {m : V 4 → Mat 4 4} {z : V 4}
      (hg : Framed c.g m 1 z) (s : V 4 → Mat 4 4) (i : Fin 4) :
    ((make c m s z).A i).lam = 0

  cd_nilGauge {k : ℕ∞ω}
      : ContDiff ℝ k nilGauge

  future_nilGauge
      (t : ℝ) : FutureGauge (nilGauge t)

  cd_fixGauge {a : RawSp} {k : ℕ∞ω}
      (ha : a.Spacelike) : ContDiffAt ℝ k fixGauge a

  normalized_fixGauge {u : V 3 → RawSp} {x : V 3}
      (hu : DifferentiableAt ℝ u x)
      (hc : CanonicalSp (u x)) :
    Normalized (gaugeSp u (fun z => fixGauge (u z)) x)

  cd_normGaugeSlot {k : ℕ∞ω}
      {w : ℝ} (hne : w ≠ 0) (dw : V 3)
      {h : Mat 3 3} (hp : h.PosDef) (s : Mat 3 3) :
    ContDiffAt ℝ k (fun z => normGaugeSlot z.1 z.2.1 z.2.2.1 z.2.2.2) (w,dw,h,s)

  future_normGauge {Ω : V 3 → ℝ} {d : Data} {x : V 3}
      (hp : (d.h x).PosDef) (hne : Ω x ≠ 0) :
    FutureGauge (normGauge Ω d x)

  cd_normGauge {Ω : V 3 → ℝ} {d : Data} {x : V 3} {k : ℕ∞ω}
      (ho : ContDiffAt ℝ (k+1) Ω x) (hne : Ω x ≠ 0)
      (hd : ContDiffAt ℝ k d x) (hp : (d.h x).PosDef) :
    ContDiffAt ℝ k (normGauge Ω d) x

  cd_normADM {Ω : V 3 → ℝ} {d : Data} {x : V 3} {k : ℕ∞ω}
      (ho : ContDiffAt ℝ (k+2) Ω x) (hne : Ω x ≠ 0)
      (hd : ContDiffAt ℝ (k+2) d x) (hp : (d.h x).PosDef)
      (κ : ℝ) :
    ContDiffAt ℝ k (normADM κ Ω d) x

  cd_nilADM {d : Data} {x : V 3} {k : ℕ∞ω}
      {v : V 3 → ℝ} (hv : ContDiffAt ℝ (k+1) v x)
      (hd : ContDiffAt ℝ (k+2) d x) (hp : (d.h x).PosDef) (κ : ℝ) :
    ContDiffAt ℝ k (nilADM κ v d) x

  normADM_spec {Ω : V 3 → ℝ} {d : Data} {x : V 3}
      (ho : ContDiffAt ℝ 4 Ω x) (hne : Ω x ≠ 0)
      (hd : DataAt 4 d x) (κ : ℝ) :
    let u := normADM κ Ω d
    ExactSp u κ x (gaugeY (normGauge Ω d x) (charge κ d x)) ∧
      selector u x = d x ∧ Normalized (u x) ∧ (u x).I.Ω = Ω x

  nilADM_spec {d : Data} {x : V 3}
      {v : V 3 → ℝ} (hv : ContDiffAt ℝ 2 v x)
      (hd : DataAt 4 d x) (κ : ℝ) :
    let u := nilADM κ v d
    ExactSp u κ x (charge κ d x) ∧
      selector u x = d x ∧ CanonicalSp (u x) ∧ (u x).I.Ω = 1 ∧
      (u x).I.n = tx (v x) 0

  eq_normADM {u : V 3 → RawSp} {x : V 3} {κ : ℝ}
      (h : SolSp u κ x)
      (hs : ∀ᶠ z in 𝓝 x, Normalized (u z)) :
    u x = normADM κ (fun z => (u z).I.Ω) (selector u) x

  eq_nilADM {u : V 3 → RawSp} {x : V 3} {κ : ℝ}
      (h : SolSp u κ x)
      (hs : ∀ᶠ z in 𝓝 x, CanonicalSp (u z))
      (ho : ∀ᶠ z in 𝓝 x, (u z).I.Ω = 1) :
    u x = nilADM κ (fun z => (u z).I.n 0) (selector u) x

  cd_boostGauge {k : ℕ∞ω}
      : ContDiff ℝ k boostGauge

  boostGauge_spec
      {Q : Mat 4 4} (h : LorentzBoost Q) :
    FutureGauge (boostGauge Q) ∧ (∀ y, gaugeY (boostGauge Q) y = Q *ᵥ y)

  cd_boostLeg {k : ℕ∞ω}
      {h : Mat 3 3} (hp : h.PosDef) (Q : Mat 4 4) :
    ContDiffAt ℝ k (fun z => boostLeg z.1 z.2) (h,Q)

  cd_boostGamma {k : ℕ∞ω}
      {h : Mat 3 3} (hp : h.PosDef) {Q : Mat 4 4} (hne : Q.det ≠ 0)
      (s : Mat 3 3) (dh : Sp3 (Mat 3 3)) (dQ : Sp3 (Mat 4 4)) :
    ContDiffAt ℝ k (fun z => boostGamma z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)
      (h,Q,s,dh,dQ)

  linear_boostGamma
      (h : Mat 3 3) (Q : Mat 4 4) :
    IsLinearMap ℝ (fun z : Mat 3 3 × Sp3 (Mat 3 3) × Sp3 (Mat 4 4) =>
      boostGamma h Q z.1 z.2.1 z.2.2)

  linear_insertLegGamma
      : IsLinearMap ℝ (fun z : RawSp × Sp3 (V 4) × Sp3 LorAlg =>
          insertLegGamma z.1 z.2.1 z.2.2)

  cd_insertBoost {d : Data} {L : V 3 → Mat 4 4} {u : V 3 → RawSp} {x : V 3} {k : ℕ∞ω}
      (hu : ContDiffAt ℝ k u x) (hd : ContDiffAt ℝ (k+1) d x)
      (hp : (d.h x).PosDef) (hl : ContDiffAt ℝ (k+1) L x)
      (hne : (L x).det ≠ 0) :
    ContDiffAt ℝ k (fun z => insertBoost (u z) d L z) x

  /-- Inserting into an old canonical lift at κ=0 gives exactly the new one boosted.
  No derivatives of the old curvature need go into the formula. -/
  raw_insertBoost {d : Data} {L : V 3 → Mat 4 4} {x : V 3}
      {d₀ : Data} (hold : DataAt 4 d₀ x)
      (hd : DataAt 4 d x) (hl : ContDiffAt ℝ 3 L x)
      (hb : ∀ᶠ z in 𝓝 x, LorentzBoost (L z)) :
    rawSpAt (fun z => insertBoost (adm 0 d₀ z) d L z) x =
      gaugeSp (adm 0 d) (fun z => boostGauge (L z)) x

  spatial_parity
      (a : Raw) : (parityRaw a).spatial = paritySp a.spatial

  parity_involutive
      (a : Raw) : parityRaw (parityRaw a) = a

  parity_cof
      (a : Raw) : (parityRaw a).cof = parityQ * a.cof * parityQ

  linear_parityRaw
      : IsLinearMap ℝ parityRaw

  linear_paritySp
      : IsLinearMap ℝ paritySp

  linear_parityRes
      : IsLinearMap ℝ parityRes

  unsplit_parity {v : V 4 → Raw}
      {z : V 4} (hu : DifferentiableAt ℝ v (parityQ *ᵥ z)) (Y : Current) :
    unsplitAt (fun p => parityRaw (v (parityQ *ᵥ p))) z (parityY Y) =
      parityRes (unsplitAt v (parityQ *ᵥ z) Y)

  adm_parity {d : Data} {x : V 3}
      (hd : DataAt 4 d (-x)) (κ : ℝ) :
    adm κ (fun z => d (-z)) x = paritySp (adm κ d (-x))

  selector_parity {u : V 3 → RawSp} {x : V 3}
      (hu : DifferentiableAt ℝ u (-x)) (hi : (u (-x)).Inside) :
    selector (fun z => paritySp (u (-z))) x = selector u (-x)

  /-- Auxiliary bridge: off-shell physical computation when connection given.
  From parallelism and ordinary torsion we can read r from curvature,
  and it then solves the full unsplit system with current. -/
  exact_of_torsion {v : V 4 → Raw} {κ : ℝ}
      {z : V 4} (hu : ContDiffAt ℝ 3 v z)
      (hd : (v z).cof.det ≠ 0) (ho : (v z).I.Ω ≠ 0)
      (hn : (v z).I.dot (v z).I = κ)
      (he : ∀ᶠ p in 𝓝 z, (unsplitAt v p 0).E = 0)
      (ht : ∀ᶠ p in 𝓝 z, ∀ i j, ((unsplitAt v p 0).F.get i j).e = 0)
      (hr : ∀ᶠ p in 𝓝 z, ∀ i j, ((unsplitAt v p 0).F.get i j).γ = 0)
      {s : Mat 4 4}
      (hs : Coord.ricci (cap v).physical z + (3*κ) • (cap v).physical z =
        (v z).I.Ω^2 • s) :
    let g := (cap v).g
    let w := (v z).I.Ω
    let m := reverseTr (g z) s
    Exact v κ z (current (v z).cof m) ∧
      w • (v z).d = Coord.riemann g z -
        kulkarni (g z) (adjustP (g z) (Coord.schouten g z) w m)

export InitialAPI (cd_gaugeSpAt cd_gaugeSp gaugeSp_leg gaugeSp_one gaugeSp_comp unsplit_gaugeSp
  exact_gaugeSp cd_gram open_spacelike open_inside cd_selectorSlot cd_selector cd_physicalGauge
  physicalGauge_future physicalGauge_factor selector_gauge selector_cut charge_sliceData
  current_zero_iff cd_admLeg cd_admGamma cd_admASlot cd_admFromA cd_charge cd_adm adm_gram
  selector_adm exact_adm eq_back selector_charge eq_adm selector_estimate canonical_of_cof
  cof_of_canonical make_lam cd_nilGauge future_nilGauge cd_fixGauge normalized_fixGauge
  cd_normGaugeSlot future_normGauge cd_normGauge cd_normADM cd_nilADM normADM_spec nilADM_spec
  eq_normADM eq_nilADM cd_boostGauge boostGauge_spec cd_boostLeg cd_boostGamma
  linear_boostGamma linear_insertLegGamma cd_insertBoost raw_insertBoost spatial_parity
  parity_involutive parity_cof linear_parityRaw linear_paritySp linear_parityRes unsplit_parity
  adm_parity selector_parity exact_of_torsion)

lemma gaugeY_zero (h : Mat 6 6) : gaugeY h 0 = 0 := by simp [gaugeY]

lemma factor_nilGauge (v : ℝ) : factor (nilGauge v) = 1 := parabolic_factor ..
lemma factor_fixGauge (a : RawSp) : factor (fixGauge a) = 1 := parabolic_factor ..
lemma factor_normGauge (Ω : V 3 → ℝ) (d : Data) (x : V 3) :
    factor (normGauge Ω d x) = Ω x := parabolic_factor ..
lemma factor_boostGauge (Q : Mat 4 4) : factor (boostGauge Q) = 1 := parabolic_factor ..

lemma nilGauge_zero : nilGauge 0 = 1 := by
  unfold nilGauge
  rw [show tx (0:ℝ) (0:V 3) = 0 by simp]
  ext i j
  simp [parabolic, parabolicAct, bil]
  fin_cases i <;> fin_cases j <;> rfl

lemma boostGauge_one : boostGauge 1 = 1 := by simpa [boostGauge, nilGauge] using nilGauge_zero

section
variable [InitialAPI]

lemma nilADM_zero (κ : ℝ) (d : Data) :
    nilADM κ (fun _ => 0) d = adm κ d := by
  simp only [nilADM, nilGauge_zero, gaugeSp_one]

lemma future_fixGauge (a : RawSp) : FutureGauge (fixGauge a) := future_nilGauge _

lemma cd_admGauge {k : ℕ∞ω} {d : Data} {x : V 3} {H : V 3 → Mat 6 6}
    (hd : ContDiffAt ℝ (k+2) d x) (hp : (d.h x).PosDef)
    (hh : ContDiffAt ℝ (k+1) H x) (hg : IsGauge (H x))
    (κ : ℝ) :
    ContDiffAt ℝ k (gaugeSp (adm κ d) H) x :=
  cd_gaugeSp (cd_adm hd hp κ) hh hg

lemma exact_admGauge {d : Data} {x : V 3} {H : V 3 → Mat 6 6}
    (hd : DataAt 4 d x) (hh : ContDiffAt ℝ 2 H x)
    (hg : ∀ᶠ z in 𝓝 x, IsGauge (H z)) (κ : ℝ) :
    ExactSp (gaugeSp (adm κ d) H) κ x (gaugeY (H x) (charge κ d x)) := by
  refine exact_gaugeSp ?_ hh hg (exact_adm hd κ)
  exact (cd_adm (k := 2) hd.cd hd.valid.self_of_nhds.pos κ).differentiableAt (by decide)

lemma selector_admGauge {d : Data} {x : V 3} {H : V 3 → Mat 6 6}
    (hd : DataAt 3 d x) (hh : ContDiffAt ℝ 2 H x)
    (hg : ∀ᶠ z in 𝓝 x, FutureGauge (H z)) (κ : ℝ) :
    (gaugeSp (adm κ d) H x).Inside ∧ selector (gaugeSp (adm κ d) H) x = d x := by
  have hp := hd.valid.self_of_nhds.pos
  have cu := (cd_adm (k := 1) hd.cd hp κ).differentiableAt (by decide)
  have hi : (adm κ d x).Inside := ⟨(adm_gram hp κ).2.spacelike, one_ne_zero⟩
  simpa only [selector_adm hd κ] using selector_gauge cu hi hh hg

end

/-! ## Readback corollaries -/

/-- Only requires the spacetime equations on the slice. -/
structure PhysicalCut (u : V 4 → Raw) (κ t : ℝ) (x : V 3) : Prop where
  cd : ContDiffAt ℝ 2 u (tx t x)
  time : TimeFrame (u (tx t x)).cof
  nonzero : (u (tx t x)).I.Ω ≠ 0
  exact : ∀ᶠ z in 𝓝 x, ∃ Y, Exact u κ (tx t z) Y

namespace PhysicalCut
variable {u : V 4 → Raw} {κ t : ℝ} {x : V 3}

lemma eventually (h : PhysicalCut u κ t x) : ∀ᶠ z in 𝓝 x, PhysicalCut u κ t z := by
  have hc : ContinuousAt (tx t) x := continuousAt_const.tx continuousAt_id
  filter_upwards [hc.eventually (h.cd.eventually (by decide)),
    hc.eventually ((cd_rawcof h.cd).continuousAt.eventually h.time.eventually),
    hc.eventually ((cd_rawIΩ h.cd).continuousAt.eventually_ne h.nonzero),
    h.exact.eventually_nhds] with _ h₁ h₂ h₃ h₄
  exact ⟨h₁,h₂,h₃,h₄⟩

lemma sol (h : PhysicalCut u κ t x) : SolSp (cutSp u t) κ x := by
  refine ⟨cd_cutSp h.cd, ⟨h.time.spacelike,h.nonzero⟩, ?_⟩
  filter_upwards [h.eventually] with _ hz
  obtain ⟨_,hy⟩ := hz.exact.self_of_nhds
  exact ⟨_, hy.cut (hz.cd.differentiableAt (by decide))⟩

variable [InitialAPI]

lemma data (h : PhysicalCut u κ t x) :
    selector (cutSp u t) =ᶠ[𝓝 x] Coord.sliceData (cap u).physical t := by
  filter_upwards [h.eventually] with _ hz
  obtain ⟨_,hy⟩ := hz.exact.self_of_nhds
  exact selector_cut (hz.cd.differentiableAt (by decide)) hy hz.time hz.nonzero

lemma eq_adm_of (h : PhysicalCut u κ t x)
    (hs : ∀ᶠ z in 𝓝 x, CanonicalSp (u (tx t z)).spatial)
    (ho : ∀ᶠ z in 𝓝 x, (u (tx t z)).I.Ω = 1 ∧ (u (tx t z)).I.n = 0) :
    (u (tx t x)).spatial = adm κ (Coord.sliceData (cap u).physical t) x :=
  (eq_adm h.sol hs ho).trans (adm_congr h.data κ)

lemma eq_norm_of (h : PhysicalCut u κ t x)
    (hs : ∀ᶠ z in 𝓝 x, Normalized (u (tx t z)).spatial) :
    (u (tx t x)).spatial = normADM κ (fun z => (u (tx t z)).I.Ω)
      (Coord.sliceData (cap u).physical t) x :=
  (eq_normADM h.sol hs).trans (normADM_congr .rfl h.data κ)

lemma eq_nil_of (h : PhysicalCut u κ t x)
    (hs : ∀ᶠ z in 𝓝 x, CanonicalSp (u (tx t z)).spatial)
    (ho : ∀ᶠ z in 𝓝 x, (u (tx t z)).I.Ω = 1) :
    (u (tx t x)).spatial = nilADM κ (fun z => (u (tx t z)).I.n 0)
      (Coord.sliceData (cap u).physical t) x :=
  (eq_nilADM h.sol hs ho).trans (nilADM_congr .rfl h.data κ)

end PhysicalCut

lemma parityQ_tx (t : ℝ) (x : V 3) : parityQ *ᵥ tx t x = tx t (-x) := by
  funext i
  cases i using Fin.cases <;> simp [parityQ, neg_mulVec, eta_mulVec_apply]

lemma parityY_zero : parityY 0 = 0 := by
  simp only [parityY, pull₃_zero_current, gaugeCurrent_zero]

lemma parityQ_iso : pull (eta 4) parityQ = eta 4 := by
  simp [pull, parityQ, (isSymm_eta _).eq, eta_mul_eta]

lemma parityGauge : IsGauge parityH := isGauge_parabolic _ one_ne_zero parityQ_iso

lemma parityRaw_I (a : Raw) : (parityRaw a).I = gaugeI parityH a.I := rfl

section
variable [InitialAPI]

lemma paritySp_involutive (a : RawSp) : paritySp (paritySp a) = a := by
  have h : a.incl.spatial = a := by
    exact Prod.ext rfl (Prod.ext (by funext i; simp [Raw.spatial, RawSp.incl, Raw.A,
      tail, RawSp.A]) rfl)
  rw [← h, ← spatial_parity, ← spatial_parity, parity_involutive]

lemma parityRaw_metric (a : Raw) :
    (parityRaw a).metric = pull a.metric parityQ := by
  rw [Raw.metric, Raw.metric, parity_cof, pull_mul, pull_mul, parityQ_iso]

lemma Exact.parity {u : V 4 → Raw} {z : V 4} {κ : ℝ} {Y : Current}
    (h : Exact u κ (parityQ *ᵥ z) Y)
    (hu : DifferentiableAt ℝ u (parityQ *ᵥ z)) :
    Exact (fun p => parityRaw (u (parityQ *ᵥ p))) κ z (parityY Y) := by
  constructor
  · rw [parity_cof, det_mul, det_mul]
    have hd : parityQ.det ≠ 0 := by
      have e : parityQ * parityQ = 1 := by simp [parityQ, eta_mul_eta]
      intro h
      simpa [Matrix.det_mul,h] using congrArg Matrix.det e
    exact mul_ne_zero (mul_ne_zero hd h.det) hd
  · rw [parityRaw_I, gaugeI_dot _ parityGauge]
    exact h.normEq
  · rw [unsplit_parity hu, h.eqn]
    exact linear_parityRes.map_zero

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE
