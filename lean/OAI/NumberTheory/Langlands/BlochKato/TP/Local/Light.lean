module

import Mathlib.RingTheory.WittVector.Complete

public import OAI.NumberTheory.Langlands.TiltOfCp
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Face

/-!
# Finite rectangular sector partitions

Convenient finite simultaneous refinements. The index set for tiles consists
of nonempty cells of a level on the entire ray space. Cells are time-place
rectangles. For finite identities on arbitrary sectors one can restrict by
the idempotent.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local

open ArithmeticGeometry.Langlands
open Raster

/-- Nonempty grid tile. -/
def Slab (p : ℕ) [Fact p.Prime] (K : GField) (s : Finset ℝ) :=
  Quotient (grid (X := Ray p) (⟨K,s⟩ : Level (Ray p)))

namespace Slab

variable {p : ℕ} [Fact p.Prime] {K : GField} {s : Finset ℝ}

instance : Finite (Slab p K s) := by unfold Slab; infer_instance

instance : Fintype (Slab p K s) := Fintype.ofFinite _

def sample (i : Slab p K s) : Ray p := Quotient.out i

def atRay (K : GField) (s : Finset ℝ) (x : Ray p) : Slab p K s := Quotient.mk _ x

lemma atRay_sample (i : Slab p K s) : atRay K s i.sample = i :=
  Quotient.out_eq _

def tile (i : Slab p K s) : Sector p :=
  Chip.atom ⟨K,s⟩ i.sample

lemma mem_tile {i : Slab p K s} {x : Ray p} :
    x ∈ i.tile ↔ x.Close K s i.sample := by
  let g := grid (X := Ray p) (K,s)
  exact ⟨g.iseqv.symm, g.iseqv.symm⟩

lemma mem_tile_iff {i : Slab p K s} {x : Ray p} :
    x ∈ i.tile ↔ atRay K s x = i := by
  conv_rhs => rhs; rw [← atRay_sample i]
  rw [mem_tile]
  unfold atRay
  exact ⟨fun h => Quotient.sound h, Quotient.exact⟩

lemma sample_mem (i : Slab p K s) : i.sample ∈ i.tile :=
  mem_tile_iff.mpr (atRay_sample i)

lemma existsUnique_mem_tile (K : GField) (s : Finset ℝ) (x : Ray p) :
    ∃! i : Slab p K s, x ∈ i.tile := by simp [mem_tile_iff]

lemma sum_idemp (p : ℕ) [Fact p.Prime] (K : GField) (s : Finset ℝ) (Y : Type*) [Ring Y] :
    ∑ i : Slab p K s, i.tile.idemp Y = 1 := by
  rw [Chip.idemp_sum (a := ⊤) _ _ (fun _ => le_top) (fun x _ => existsUnique_mem_tile _ _ x),
    Chip.idemp_top]

variable (i : Slab p K s)

def place : FinPlace K := i.sample.face.loc K

def lo : ℝ := (insert 0 (s.filter (· ≤ i.sample.t))).max' (by simp)

def hi : ℝ := (insert (Real.log p) (s.filter (i.sample.t < ·))).min' (by simp)

lemma lo_nonneg : 0 ≤ i.lo := Finset.le_max' _ _ (Finset.mem_insert_self ..)

lemma hi_le : i.hi ≤ Real.log p := Finset.min'_le _ _ (Finset.mem_insert_self ..)

lemma mem_tile_iff' {x : Ray p} :
    x ∈ i.tile ↔ x.face.loc K = i.place ∧ i.lo ≤ x.t ∧ x.t < i.hi := by
  rw [mem_tile, Ray.Close, place]
  apply and_congr_right'
  simp [lo, hi, Finset.max'_le_iff, Finset.lt_min'_iff, x.nonneg, x.lt]
  simp only [← forall_and]
  exact forall_congr' fun a => forall_congr' fun _ =>
    ⟨fun h => ⟨fun h' => not_lt.mp fun h'' => h'.not_gt (h.mp h''), h.mpr⟩,
      fun ⟨h,h'⟩ => ⟨fun hx => not_le.mp fun hs => hx.not_ge (h hs), h'⟩⟩

lemma tile_eq :
    i.tile = (Spot.cell K i.place).sector ⊓ Sector.band i.lo i.hi := by
  ext x
  simp [mem_tile_iff']

lemma lo_lt_hi : i.lo < i.hi := by
  obtain ⟨-,h,h'⟩ := (mem_tile_iff' i).mp (sample_mem i)
  exact h.trans_lt h'

lemma hi_le_of_mem (a : ℝ) (ha : a ∈ s) (ht : i.lo < a) : i.hi ≤ a := by
  apply Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨ha,?_⟩))
  by_contra! h
  apply ht.not_ge
  exact Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨ha,h⟩))

/-- Prepending a finite set of thresholds can make every slab short. -/
lemma exists_mesh (p : ℕ) [Fact p.Prime] {ε : ℝ} (hε : 0 < ε) (s : Finset ℝ := ∅) :
    ∃ s' : Finset ℝ, s ⊆ s' ∧ ∀ s'' : Finset ℝ, s' ⊆ s'' →
      ∀ K : GField, ∀ i : Slab p K s'', i.hi - i.lo ≤ ε := by
  let N := ⌊Real.log p / ε⌋₊
  let f (m : ℕ) : ℝ := (m+1) * ε
  refine ⟨s ∪ ((Finset.range (N+1)).image f), Finset.subset_union_left, ?_⟩
  intro s'' h K i
  let m := ⌊i.lo / ε⌋₊
  have hm : m ≤ N := Nat.floor_mono <|
    div_le_div_of_nonneg_right (i.lo_lt_hi.le.trans i.hi_le) hε.le
  have hu : i.lo < f m := (div_lt_iff₀ hε).mp (Nat.lt_floor_add_one _)
  have hl : (m : ℝ) * ε ≤ i.lo :=
    (le_div_iff₀ hε).mp (Nat.floor_le (div_nonneg i.lo_nonneg hε.le))
  have hf := i.hi_le_of_mem (f m)
    (h (Finset.mem_union_right _ (Finset.mem_image_of_mem _
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))))) hu
  unfold f at hf
  linarith

lemma speed_gap :
    Real.exp (-i.lo) - Real.exp (-i.hi) ≤ i.hi - i.lo := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (i.lo - i.hi)) (Real.exp_pos (-i.lo)).le
  rw [← Real.exp_add, show -i.lo + (i.lo - i.hi) = -i.hi by ring] at h
  have hl : Real.exp (-i.lo) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr i.lo_nonneg)
  nlinarith [i.lo_lt_hi]

lemma speed_mem {x : Ray p} (hx : x ∈ i.tile) :
    Real.exp (-i.hi) < x.h ∧ x.h ≤ Real.exp (-i.lo) := by
  obtain ⟨-,h,h'⟩ := (mem_tile_iff' i).mp hx
  exact ⟨Real.exp_lt_exp.mpr <| neg_lt_neg h', Real.exp_le_exp.mpr <| neg_le_neg h⟩

lemma tile_le {K₀ : GField} {s₀ : Finset ℝ} (hk : K₀ ≤ K) (hs : s₀ ⊆ s) :
    i.tile ≤ (atRay K₀ s₀ i.sample).tile := by
  intro x hx
  rw [mem_tile_iff]
  exact Quotient.sound ((mem_tile.mp hx).mono hk hs)

end Slab

/-! ### Light: coefficient ring -/

/-- Ring of step functions on rays with values in Ainf. -/
abbrev Light (p : ℕ) [Fact p.Prime] := Steps (Ray p) (AinfC p)

variable {p : ℕ} [Fact p.Prime]

/-- Constant-coefficient inclusion (as ring map). -/
def Light.const : AinfC p →+* Light p := Steps.constant

@[simp] lemma Light.const_apply (a : AinfC p) (x : Ray p) : Light.const a x = a := rfl

namespace Sector

def ind (a : Sector p) : Light p := a.idemp _

@[simp] lemma ind_apply (a : Sector p) (x : Ray p) [Decidable (x ∈ a)] :
    a.ind x = if x ∈ a then 1 else 0 :=
  a.idemp_apply _ x

@[simp] lemma ind_bot : ind (⊥ : Sector p) = 0 := Chip.idemp_bot _
@[simp] lemma ind_top : ind (⊤ : Sector p) = 1 := Chip.idemp_top _
lemma ind_inf (a b : Sector p) : ind (a ⊓ b) = a.ind * b.ind := a.idemp_inf _ b
@[simp] lemma ind_mul_self (a : Sector p) : a.ind * a.ind = a.ind := a.idemp_mul_self _
lemma ind_compl (a : Sector p) : ind (aᶜ) = 1 - a.ind := a.idemp_compl _
lemma ind_sup {a b : Sector p} (h : Disjoint a b) :
    ind (a ⊔ b) = a.ind + b.ind := Chip.idemp_sup _ h

end Sector

lemma Slab.sum_ind (p : ℕ) [Fact p.Prime] (K : GField) (s : Finset ℝ) :
    ∑ i : Slab p K s, i.tile.ind = 1 := Slab.sum_idemp p K s _

lemma Light.stop (f : Light p) :
    ∃ K₀ s₀, ∀ K ≥ K₀, ∀ s : Finset ℝ, s₀ ⊆ s → ∀ i : Slab p K s,
      i.tile.ind * f = i.tile.ind * Light.const (f i.sample) := by
  obtain ⟨K₀,s₀,h⟩ := (Ray.step_iff _).mp f.step
  exact ⟨K₀,s₀,fun _ hk _ hs i => (i.tile.idemp_mul_eq_iff _ _).mpr
    (fun _ hx => h ((Slab.mem_tile.mp hx).mono hk hs))⟩

/-- Tilt valuation ring. -/
abbrev TiltO (p : ℕ) [Fact p.Prime] := ↥(unitBall (Tilt p (Cp p)))

/-- Additive valuation in p units; only apply to nonzero arguments. -/
def tv (b : TiltO p) : ℝ := -Real.log ‖b‖ / Real.log p

def Light.teich : TiltO p →* Light p :=
  (Light.const (p := p)).toMonoidHom.comp (WittVector.teichmuller p)

lemma tv_nonneg (b : TiltO p) : 0 ≤ tv b := by
  unfold tv
  exact div_nonneg (neg_nonneg.mpr (Real.log_nonpos (norm_nonneg _) b.property))
    (Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le))

lemma depth_tv {b : TiltO p} (hb : b ≠ 0) : Depth p b (tv b) := by
  rw [Depth, tv, neg_div, pRad_log _ (norm_pos_iff.mpr hb)]

lemma tv_eq {b : TiltO p} {d : ℝ} (h : Depth p b d) : tv b = d :=
  (depth_tv h.ne_zero).unique h

@[simp] lemma tv_one : tv (1 : TiltO p) = 0 := tv_eq depth_one
@[simp] lemma tv_pFlat : tv (Tilt.pFlat p) = 1 :=
  tv_eq (show Depth p (Tilt.scale p 1) 1 by simpa only [Rat.cast_one] using Tilt.depth_scale p 1)

variable {b c : TiltO p}

lemma tv_mul (hb : b ≠ 0) (hc : c ≠ 0) : tv (b * c) = tv b + tv c :=
  tv_eq ((depth_tv hb).mul (depth_tv hc))

lemma tv_pow (hb : b ≠ 0) (n : ℕ) : tv (b ^ n) = n * tv b :=
  tv_eq ((depth_tv hb).pow n)

lemma dvd_of_tv_le (hb : b ≠ 0) (h : tv b ≤ tv c) : b ∣ c := by
  by_cases hc : c = 0
  · exact hc ▸ dvd_zero _
  have hb' : Depth p b.val (tv b) := depth_tv hb
  have hc' : Depth p c.val (tv c) := depth_tv hc
  refine ⟨⟨c.val / b.val, deep_zero_iff.mp
    ((hc'.div hb').deep.mono (sub_nonneg.mpr h))⟩, Subtype.ext ?_⟩
  exact (mul_div_cancel₀ _ hb'.ne_zero).symm

lemma exists_tv_between (p : ℕ) [Fact p.Prime] {a b : ℝ}
    (ha : 0 ≤ a) (h : a < b) : ∃ c : TiltO p, c ≠ 0 ∧ a < tv c ∧ tv c < b := by
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn h
  have hd := Tilt.depth_scale p q
  let c : TiltO p := ⟨Tilt.scale p q, deep_zero_iff.mp (hd.deep.mono (ha.trans hq.le))⟩
  have hc : Depth p c q := hd
  exact ⟨c,hc.ne_zero, tv_eq hc ▸ hq, tv_eq hc ▸ hq'⟩

/-! ### Piecewise coefficients for prescribed slides -/

abbrev Tone (p : ℕ) [Fact p.Prime] := Steps (Ray p) (TiltO p)

def Light.lift : Tone p →* Light p where
  toFun f := f.map (WittVector.teichmuller p)
  map_one' := Steps.ext (fun _ => by simp)
  map_mul' f g := Steps.ext (fun _ => by simp)

@[simp] lemma Light.lift_apply (f : Tone p) (x : Ray p) :
    Light.lift f x = WittVector.teichmuller p (f x) := rfl

lemma Light.lift_piece {f : Tone p} {U : Sector p} (h : ∀ x ∈ U, f x = b) :
    U.ind * Light.lift f = U.ind * Light.teich b :=
  (U.idemp_mul_eq_iff _ _).mpr (fun _ hx => congrArg (WittVector.teichmuller p) (h _ hx))

@[simp] lemma Light.lift_constant (b : TiltO p) :
    Light.lift (Steps.constant b) = Light.teich b := rfl

namespace Tone

lemma slide (p : ℕ) [Fact p.Prime] {L H : ℝ} (hL : 0 ≤ L) (h : L < H) :
    ∃ f : Tone p, ∀ x : Ray p, f x ≠ 0 ∧ L < x.h * tv (f x) ∧ x.h * tv (f x) < H := by
  have hH : 0 < H := hL.trans_lt h
  have hp : 0 < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  let K : GField := Classical.ofNonempty
  let ε := (H-L)* (p : ℝ)⁻¹ / H
  obtain ⟨s,-,hs⟩ := Slab.exists_mesh p (show 0 < ε from
    div_pos (mul_pos (sub_pos.mpr h) (inv_pos.mpr hp)) hH)
  have slide (i : Slab p K s) :
      ∃ c : TiltO p, c ≠ 0 ∧ L < Real.exp (-i.hi) * tv c ∧
        Real.exp (-i.lo) * tv c < H := by
    have hinv := i.sample.inv_lt_h.trans_le (i.speed_mem i.sample_mem).2
    have hl := mul_lt_mul_of_pos_left hinv (sub_pos.mpr h)
    have hg := (le_div_iff₀ hH).mp
      (i.speed_gap.trans (hs s (Finset.Subset.refl _) K i))
    obtain ⟨c,hc,hc₁,hc₂⟩ := exists_tv_between p (div_nonneg hL (Real.exp_pos (-i.hi)).le)
      (show _ < H / Real.exp (-i.lo) from
        (div_lt_div_iff₀ (Real.exp_pos _) (Real.exp_pos _)).mpr (by linarith))
    exact ⟨c,hc,(div_lt_iff₀' (Real.exp_pos _)).mp hc₁,(lt_div_iff₀' (Real.exp_pos _)).mp hc₂⟩
  choose c hc using slide
  refine ⟨⟨fun x => c (Slab.atRay K s x), (Ray.step_iff _).mpr
    ⟨K,s,fun _ _ h => congrArg c (Quotient.sound h)⟩⟩, ?_⟩
  intro x
  let i := Slab.atRay K s x
  obtain ⟨h₁,h₂⟩ := i.speed_mem (Slab.mem_tile_iff.mpr (show Slab.atRay K s x = i from rfl))
  obtain ⟨h₃,h₄,h₅⟩ := hc i
  exact ⟨h₃,h₄.trans_le (mul_le_mul_of_nonneg_right h₁.le (tv_nonneg _)),
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right h₂ (tv_nonneg _)) h₅⟩

end Tone

namespace Light

/-- Reduction modulo p. -/
def red : Light p →+* Tone p := Steps.mapRing WittVector.constantCoeff

@[simp] lemma red_apply (f : Light p) (x : Ray p) :
    red f x = (f x).coeff 0 := rfl

@[simp] lemma red_lift (f : Tone p) : red (lift f) = f := Steps.ext fun x => by simp

lemma red_surjective : Function.Surjective (red (p := p)) :=
  fun f => ⟨_, red_lift f⟩

lemma _root_.OAI.NumberTheory.Langlands.BlochKato.TP.Local.Steps.dvd_iff {X : Type} [Raster X] {Y : Type*} [Ring Y]
    {f g : Steps X Y} : f ∣ g ↔ ∀ x, f x ∣ g x := by
  constructor
  · rintro ⟨c,rfl⟩ x
    exact dvd_mul_right _ _
  · intro h
    choose! c hc using (show ∀ a b : Y, a ∣ b → ∃ c, b = a * c from fun _ _ => id)
    exact ⟨f.map₂ g c, Steps.ext (fun x => hc _ _ (h x))⟩

lemma red_eq_zero {f : Light p} : red f = 0 ↔ (p : Light p) ∣ f := by
  rw [Steps.dvd_iff, Steps.ext_iff]
  apply forall_congr' fun x => ?_
  change WittVector.constantCoeff (f x) = 0 ↔ _
  rw [← RingHom.mem_ker, WittVector.ker_constantCoeff, Ideal.mem_span_singleton]
  rw [← map_natCast (Steps.eval x) p]
  rfl

variable {C : Type*} [Ring C]

/-- A Light action with p-torsion target factors through reduction. -/
def viaRed (φ : Light p →+* C) (h : (p : C) = 0) : Tone p →+* C :=
  red.liftOfSurjective red_surjective ⟨φ, by
    intro x hx
    obtain ⟨y,rfl⟩ := red_eq_zero.mp hx
    rw [RingHom.mem_ker, map_mul, map_natCast, h, zero_mul]⟩

@[simp] lemma viaRed_red (φ : Light p →+* C) (h : (p : C) = 0) (x : Light p) :
    viaRed φ h (red x) = φ x := by
  unfold viaRed
  exact DFunLike.congr_fun (RingHom.liftOfSurjective_comp _ _ _) x

@[simp] lemma red_teich (b : TiltO p) : red (teich b) = Steps.constant b :=
  red_lift (p := p) (Steps.constant b)

@[simp] lemma teich_zero : teich (0 : TiltO p) = 0 :=
  Steps.ext fun _ => WittVector.teichmuller_zero _

end Light

/-! ### The coefficientwise Witt embedding for later lifting actions -/

namespace Steps

variable {X : Type} [Raster X] {R : Type*} [CommRing R]

instance [Nonempty X] [CharP R p] : CharP (Steps X R) p where
  cast_eq_zero_iff n := by
    rw [← CharP.cast_eq_zero_iff R p, ← map_natCast (constant (X := X) (Y := R)) n]
    exact ⟨fun h => DFunLike.congr_fun h Classical.ofNonempty,
      fun h => by rw [h,map_zero]⟩

instance [PerfectRing R p] : PerfectRing (Steps X R) p := by
  obtain ⟨h,j⟩ := PerfectRing.bijective_frobenius (R := R) (p := p)
  choose g hg using j
  exact ⟨(fun _ _ e => Steps.ext fun x => h (DFunLike.congr_fun e x)),
    fun f => ⟨f.map g, Steps.ext fun _ => hg _⟩⟩

lemma witt_ext {a b : WittVector p (Steps X R)}
    (h : ∀ x, WittVector.map (eval x) a = WittVector.map (eval x) b) : a = b := by
  ext n x
  simpa using congrArg (fun w => w.coeff n) (h x)

def splitWittFn (f : Steps X (WittVector p R)) : WittVector p (Steps X R) :=
  WittVector.mk p fun n => f.map (fun a => a.coeff n)

lemma map_splitWittFn (f : Steps X (WittVector p R)) (x : X) :
    WittVector.map (eval x) (splitWittFn f) = f x := by
  ext n
  rw [WittVector.map_coeff]
  rfl

def splitWitt : Steps X (WittVector p R) →+* WittVector p (Steps X R) where
  toFun := splitWittFn
  map_zero' := witt_ext <| by simp [map_splitWittFn]
  map_one' := witt_ext <| by simp [map_splitWittFn]
  map_add' _ _ := witt_ext <| by simp [map_splitWittFn]
  map_mul' _ _ := witt_ext <| by simp [map_splitWittFn]

@[simp] lemma map_splitWitt (f : Steps X (WittVector p R)) (x : X) :
    WittVector.map (eval x) (splitWitt f) = f x := map_splitWittFn ..

end Steps

namespace Light

def toWitt : Light p →+* WittVector p (Tone p) := Steps.splitWitt

lemma witt_lift (x : Tone p) :
    toWitt (lift x) = WittVector.teichmuller p x := by
  apply Steps.witt_ext
  intro y
  rw [WittVector.map_teichmuller]
  exact Steps.map_splitWitt _ _

lemma witt_coeff_zero (x : Light p) :
    (toWitt x).coeff 0 = red x := rfl

end Light
