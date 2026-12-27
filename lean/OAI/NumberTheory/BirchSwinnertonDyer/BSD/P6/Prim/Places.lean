module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Skew
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Frobenius
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Canonical
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.TensorInertia
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FPlace.Fiber
public import OAI.NumberTheory.BirchSwinnertonDyer.Frobenius
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex

/-!
# Localization in the Gaussian field
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim

open Common
open Nat (Primes)

open GalAbs
section
variable [Plate]

open GalAbs

attribute [local instance 2000] AlgebraicClosure.instAlgebra

instance : Algebra.IsAlgebraic gField Qa :=
  .tower_top (K := ℚ) gField

instance : IsAlgClosure gField Qa := ⟨inferInstance, inferInstance⟩

def gaussClosure : Qa ≃ₐ[gField] AlgebraicClosure gField := IsAlgClosure.equiv ..

def gaussEmb : Qa →ₐ[ℚ] AlgebraicClosure gField :=
  gaussClosure.toAlgHom.restrictScalars ℚ

@[simp] theorem embedding_gaussEmb (x : gField) : embedding gaussEmb x = x := by
  apply embedding_injective gaussEmb
  rw [embedding_commutes]
  exact (gaussClosure.commutes x).symm

def gaussGal : GalAbs gField →ₜ* GalAbs ℚ := restrict gaussEmb

theorem gaussGal_apply (g : GalAbs gField) (x : Qa) :
    gaussClosure (gaussGal g x) = g (gaussClosure x) := restrict_apply gaussEmb _ _

theorem gaussGal_range : gaussGal.range = gSub.toSubgroup := by
  ext σ
  rw [gaussGal, mem_range_restrict, ← gField_fixingSubgroup,
    IntermediateField.mem_fixingSubgroup_iff]
  simp only [embedding_gaussEmb]
  exact ⟨fun h x hx => h ⟨x, hx⟩, fun h x => h x x.property⟩

theorem gaussGal_mem (g : GalAbs gField) : gaussGal g ∈ gSub :=
  show _ ∈ gSub.toSubgroup from gaussGal_range ▸ ⟨_, rfl⟩

section Shadow

variable (q : Primes)

def sheet (σ : GalAbs ℚ) : FPlace gField :=
  (ratPlace q).over (σ.toAlgHom.comp (embedding gaussEmb))

@[simp] theorem below_sheet (σ : GalAbs ℚ) : (sheet q σ).below ℚ = ratPlace q :=
  FPlace.below_over ..

@[simp] theorem p_sheet (σ : GalAbs ℚ) : (sheet q σ).p = q :=
  by rw [← FPlace.p_below ℚ, below_sheet]; rfl

/-- A localization square, retaining only its group-theoretic consequences. -/
structure Shadow (w : FPlace gField) (σ : GalAbs ℚ) : Prop where
  sheet_eq : sheet q σ = w
  sheet_iff (τ : GalAbs ℚ) :
    sheet q τ = w ↔ ∃ a b, τ = (ratPlace q).loc a * σ * gaussGal b
  decomp (g : GalAbs gField) :
    σ * gaussGal g * σ⁻¹ ∈ (ratPlace q).decomp ↔ g ∈ w.decomp
  inertia (g : GalAbs gField) :
    σ * gaussGal g * σ⁻¹ ∈ (ratPlace q).inertia ↔ g ∈ w.inertia
  frob :
    σ * gaussGal w.arithFrob * σ⁻¹ * ((ratPlace q).arithFrob ^ w.inertiaDeg ℚ)⁻¹ ∈
      (ratPlace q).inertia

theorem exists_shadow (w : FPlace gField) (hw : w.p = q) : ∃ σ, Shadow q w σ := by
  have h : w.below ℚ = ratPlace q := by rw [w.below_rat, hw]
  let := w.completionAlg h
  obtain ⟨σ, s⟩ := (w.isCompletionTower h).exists_square_fin gaussEmb (lift _ _)
  exact ⟨σ, s.over_fin, s.over_iff_fin, s.mem_decomp_iff, s.mem_inertia_iff, s.restrict_arithFrob⟩

end Shadow

theorem conjugate_gaussGal (σ : GalAbs ℚ) (τ : GalAbs ℚ) :
    (∃ g : GalAbs gField, σ * gaussGal g * σ⁻¹ = τ) ↔ τ ∈ gSub := by
  simp_rw [mul_inv_eq_iff_eq_mul, ← eq_inv_mul_iff_mul_eq, ← mul_assoc]
  change σ⁻¹ * τ * σ ∈ gaussGal.range ↔ _
  rw [gaussGal_range]
  change _ ∈ gSub ↔ _
  rw [← gChar_eq_one, ← gChar_eq_one, map_mul, map_mul, map_inv,
    mul_right_comm, inv_mul_cancel, one_mul]

variable (q : Primes)

theorem sheet_eq_of_char {σ τ : GalAbs ℚ} (h : gChar σ = gChar τ) :
    sheet q σ = sheet q τ := by
  have hm : τ⁻¹ * σ ∈ gaussGal.range := by
    rw [gaussGal_range]
    exact (gChar_eq_one _).mp (by rw [map_mul, h, map_inv, inv_mul_cancel])
  apply congrArg (ratPlace q).over (AlgHom.ext fun x => ?_)
  apply τ.symm.injective
  rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.coe_toAlgHom,
    AlgEquiv.symm_apply_apply]
  exact (mem_range_restrict gaussEmb _).mp hm x

theorem sheet_cases (w : FPlace gField) (hw : w.p = q) :
    w = sheet q 1 ∨ w = sheet q qbarConj := by
  obtain ⟨σ, s⟩ := exists_shadow q w hw
  rw [← s.sheet_eq]
  rcases Int.units_eq_one_or (gChar σ) with h|h
  · left; exact sheet_eq_of_char q (by rw [map_one, h])
  right
  exact sheet_eq_of_char q (by rw [gChar_qbarConj, h])

end
section
variable [Palette] (q : Primes)

theorem decomp_split (hq : Sound q) (hs : ¬ IsInert q) :
    (ratPlace q).decomp ≤ gSub.toSubgroup := by
  rintro _ ⟨σ, rfl⟩
  apply (gChar_eq_one _).mp
  induction σ using local_induction with
  | inertia τ h => exact (gChar_eq_one _).mpr (inertia_mem hq ⟨τ, h, rfl⟩)
  | frob =>
    apply (gChar_eq_one (ratPlace q).arithFrob).mpr
    by_contra hn
    exact hs ⟨hq,hn⟩
  | mul _ _ h k => rw [map_mul, map_mul, h, k, one_mul]
  | closed =>
    exact isClosed_eq (gChar_continuous.comp (ratPlace q).loc.continuous) continuous_const

theorem Shadow.char_split {σ τ : GalAbs ℚ} (hq : Sound q) (hs : ¬ IsInert q)
    {w : FPlace gField} (s : Shadow q w σ) (he : sheet q τ = w) :
    gChar σ = gChar τ := by
  obtain ⟨a, b, rfl⟩ := (s.sheet_iff _).mp he
  have ha : gChar ((ratPlace q).loc a) = 1 :=
    (gChar_eq_one _).mpr (decomp_split q hq hs ⟨a, rfl⟩)
  have hb := (gChar_eq_one _).mpr (gaussGal_mem b)
  rw [map_mul, map_mul, ha, hb, one_mul, mul_one]

theorem sheet_ne (hq : Sound q) (hs : ¬ IsInert q) :
    sheet q 1 ≠ sheet q qbarConj := by
  intro he
  obtain ⟨σ, s⟩ := exists_shadow q (sheet q 1) (p_sheet ..)
  have h := (s.char_split q hq hs rfl).symm.trans (s.char_split q hq hs he.symm)
  rw [gChar_qbarConj, map_one] at h
  exact absurd h (by decide)

private theorem degree_cases (w : FPlace gField) (hw : w.p = q) :
    w.inertiaDeg ℚ = 1 ∨
    w.inertiaDeg ℚ = 2 ∧ ∀ v : FPlace gField, v.p = q → v = w := by
  let W := {w : FPlace gField // w.below ℚ = ratPlace q}
  let d (w : W) := w.val.ramificationIdx ℚ * w.val.inertiaDeg ℚ
  have s : ∑ w : W, d w = 2 :=
    ((ratPlace q).sum_ramification_inertia gField).trans gField_finrank
  have hl (w : W) : w.val.inertiaDeg ℚ ≤ d w :=
    Nat.le_mul_of_pos_left _ (w.val.ramificationIdx_pos ℚ)
  let a : W := ⟨w, by rw [w.below_rat, hw]⟩
  have h1 := w.inertiaDeg_pos ℚ
  have h2 : w.inertiaDeg ℚ ≤ d a := hl a
  have h3 : d a ≤ 2 := s ▸ Finset.single_le_sum (f := d) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ a)
  refine or_iff_not_imp_left.mpr fun h => ⟨by omega, fun v hv => ?_⟩
  let b : W := ⟨v, by rw [v.below_rat, hv]⟩
  have hp : 0 < d b := (v.inertiaDeg_pos ℚ).trans_le (hl b)
  suffices b = a from congrArg Subtype.val this
  by_contra hn
  have h4 := Finset.add_le_sum (f := d) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ _) (Finset.mem_univ _) hn
  omega

theorem degree_split (hq : Sound q) (hs : ¬ IsInert q)
    (w : FPlace gField) (hw : w.p = q) : w.inertiaDeg ℚ = 1 := by
  rcases degree_cases q w hw with h | ⟨_, h⟩
  · exact h
  exact (sheet_ne q hq hs
    ((h _ (p_sheet q 1)).trans (h _ (p_sheet q qbarConj)).symm)).elim

theorem degree_inert (hs : IsInert q)
    (w : FPlace gField) (hw : w.p = q) :
    w.inertiaDeg ℚ = 2 ∧ w = sheet q 1 := by
  rcases degree_cases q w hw with h | ⟨hd, h⟩
  · obtain ⟨σ, s⟩ := exists_shadow q w hw
    have hf := s.frob
    rw [h, pow_one] at hf
    replace hf := inertia_mem hs.sound hf
    have hg := (conjugate_gaussGal σ _).mp ⟨w.arithFrob, rfl⟩
    have hm := gSub.inv_mem (gSub.mul_mem (gSub.inv_mem hg) hf)
    rw [inv_mul_cancel_left, inv_inv] at hm
    exact (hs.frob hm).elim
  exact ⟨hd, (h _ (p_sheet ..)).symm⟩

theorem unramified (hq : Sound q) (w : FPlace gField) (hw : w.p = q) :
    w.ramificationIdx ℚ = 1 := by
  let W := {w : FPlace gField // w.below ℚ = ratPlace q}
  let d (w : W) := w.val.ramificationIdx ℚ * w.val.inertiaDeg ℚ
  have s : ∑ w : W, d w = 2 :=
    ((ratPlace q).sum_ramification_inertia gField).trans gField_finrank
  have hl (w : W) : w.val.ramificationIdx ℚ ≤ d w :=
    Nat.le_mul_of_pos_right _ (w.val.inertiaDeg_pos ℚ)
  let a : W := ⟨w, by rw [w.below_rat, hw]⟩
  have h1 : 0 < w.ramificationIdx ℚ := w.ramificationIdx_pos ℚ
  by_cases hs : IsInert q
  · have h3 : d a ≤ 2 := s ▸ Finset.single_le_sum (f := d) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ a)
    change w.ramificationIdx ℚ * w.inertiaDeg ℚ ≤ _ at h3
    rw [(degree_inert q hs w hw).1] at h3
    omega
  have : Nontrivial W := ⟨⟨⟨_,below_sheet q 1⟩, ⟨_,below_sheet q qbarConj⟩,
    fun h => sheet_ne q hq hs (congrArg Subtype.val h)⟩⟩
  obtain ⟨b,hn⟩ := exists_ne a
  have hb : 0 < d b := (b.val.ramificationIdx_pos ℚ).trans_le (hl b)
  have ha : w.ramificationIdx ℚ ≤ d a := hl a
  have h4 := Finset.add_le_sum (f := d) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ _) (Finset.mem_univ _) hn
  omega

end
open NumberField
variable [Plate]

instance : IsTotallyComplex gField := by
  constructor
  intro v
  rw [← InfinitePlace.not_isReal_iff_isComplex]
  intro hv
  let i : gField := ⟨gEmbed gDelta, gEmbed_mem _⟩
  have hi : -(i ^ 2) = gNorm gDelta := by
    apply Subtype.ext
    change -((gEmbed gDelta)^2) = (gNorm gDelta : Qa)
    rw [← map_natCast gEmbed, gNorm_in, star_gDelta, map_mul, map_neg, mul_neg, sq]
  have hn : 0 < gNorm gDelta := Nat.pos_of_ne_zero (by simp)
  let f := InfinitePlace.embedding_of_isReal hv
  have h := congrArg f hi
  rw [map_neg,map_pow,map_natCast] at h
  exact (neg_nonpos.mpr (sq_nonneg (f i))).not_gt (by rw [h]; exact_mod_cast hn)

instance : Subsingleton (InfinitePlace gField) := by
  have h := InfinitePlace.sum_mult_eq (K := gField)
  simp [IsTotallyComplex.mult_eq, gField_finrank] at h
  exact (Nat.card_eq_one_iff_unique.mp (by rw [Nat.card_eq_fintype_card]; omega)).1

scoped instance : Unique (InfinitePlace gField) :=
  ⟨⟨Classical.ofNonempty⟩, fun _ => Subsingleton.elim ..⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim
