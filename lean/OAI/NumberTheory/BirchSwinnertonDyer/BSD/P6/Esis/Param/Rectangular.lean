module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Param.Weave

/-!
# Rectangular markings
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Param

open Common Modular Modular.Auto
open Filter _root_.Matrix Matrix
open Nat (Primes)
open scoped Topology UpperHalfPlane Real ComplexConjugate OnePoint

open Polar

variable {B M D : ℕ}

namespace Split

variable (s : Split B M D)

structure Ink (s : Split B M D) (X Y : Mat (ZMod D)) : Prop where
  top (i j : Fin 2) : trim s.right (X i j) = trim s.right (Y i j)
  bottom (j : Fin 2) : X 1 j = Y 1 j

lemma mark (X) : s.Ink X X := ⟨fun _ _ => rfl, fun _ => rfl⟩

/-- Rows encode independent points, the first of level M, second of level D. -/
structure Valid (s : Split B M D) (X : Mat (ZMod D)) : Prop where
  det : IsUnit (trim s.right X.det)
  primitive : ∃ v, (X *ᵥ v) 1 = 1

variable {s} {X Y Z : Mat (ZMod D)}

lemma Ink.trans (h : s.Ink X Y) (h' : s.Ink Y Z) : s.Ink X Z :=
  ⟨fun _ _ => (h.top ..).trans (h'.top ..), fun _ => (h.bottom _).trans (h'.bottom _)⟩

lemma Ink.symm (h : s.Ink X Y) : s.Ink Y X :=
  ⟨fun _ _ => (h.top ..).symm, fun _ => (h.bottom _).symm⟩

lemma Ink.det (h : s.Ink X Y) :
    trim s.right X.det = trim s.right Y.det := by simp [det_fin_two, h.top]

lemma Ink.right (h : s.Ink X Y) (Z) : s.Ink (X * Z) (Y * Z) :=
  ⟨fun _ _ => by simp [Matrix.mul_apply, h.top],
   fun _ => by simp [Matrix.mul_apply, h.bottom]⟩

lemma Ink.left (h : s.Ink X Y) (Z) (z : trim s.left (Z 1 0) = 0) :
    s.Ink (Z * X) (Z * Y) := by
  have t i j : trim s.right ((Z * X) i j) = trim s.right ((Z * Y) i j) := by
    simp [Matrix.mul_apply, h.top]
  exact ⟨t, fun _ => s.eq (by
    simp [Matrix.mul_apply, Fin.sum_univ_two, h.bottom, z]) (t ..)⟩

lemma Ink.valid (h : s.Ink X Y) (hx : s.Valid X) : s.Valid Y := by
  obtain ⟨v, hv⟩ := hx.primitive
  exact ⟨h.det ▸ hx.det, v, by simpa [mulVec, dotProduct, h.bottom] using hv⟩

lemma Valid.cancel (h : s.Valid (X * Y)) : s.Valid X := by
  obtain ⟨u, v, h⟩ := h
  rw [det_mul, map_mul, IsUnit.mul_iff] at u
  exact ⟨u.1, Y *ᵥ v, by rw [mulVec_mulVec, h]⟩

variable (s)

lemma label (Y : Label D) : s.Valid Y := by
  refine ⟨(((isUnit_iff_isUnit_det _).mp Y.isUnit).map _),
    Y⁻¹.val *ᵥ ![0, 1], ?_⟩
  rw [mulVec_mulVec, Units.mul_inv, one_mulVec]; rfl

lemma valid_mul (X) (A : Label D) : s.Valid (X * A.val) ↔ s.Valid X :=
  ⟨Valid.cancel, fun h => Valid.cancel (Y := (A⁻¹).val) (by simpa [mul_assoc])⟩

lemma triangular (X : Mat (ZMod D)) (hx : X 1 0 = 0) :
    s.Valid X ↔ IsUnit (trim s.right (X 0 0)) ∧ IsUnit (X 1 1) := by
  constructor
  · rintro ⟨u, v, h⟩
    rw [det_fin_two, hx, mul_zero, sub_zero, map_mul, IsUnit.mul_iff] at u
    exact ⟨u.1, IsUnit.of_mul_eq_one _ (show _ * v 1 = 1 by
      simpa [mulVec, dotProduct, Fin.sum_univ_two, hx] using h)⟩
  · rintro ⟨u, a, h⟩
    refine ⟨?_, ![0, (a⁻¹).val], ?_⟩
    · rw [det_fin_two, hx, mul_zero, sub_zero, map_mul, ←h]
      exact u.mul (a.isUnit.map _)
    · simp [mulVec, dotProduct, Fin.sum_univ_two, ←h]

variable {s}

lemma Valid.lift (h : s.Valid X) : ∃ Y : Label D, s.Ink X Y := by
  obtain ⟨v, hv⟩ := h.primitive
  let Y : Mat (ZMod D) :=
    !![s.zip (trim s.left (v 1)) (trim s.right (X 0 0)),
       s.zip (-trim s.left (v 0)) (trim s.right (X 0 1)); X 1 0, X 1 1]
  have t : s.Ink X Y := by
    constructor
    · intro i j; fin_cases i <;> fin_cases j <;> simp [Y]
    · intro j; fin_cases j <;> rfl
  have e : trim s.left Y.det = 1 := by
    rw [←map_one (trim s.left), ← hv]
    simp [det_fin_two, Y, mulVec, dotProduct, Fin.sum_univ_two]
    ring
  have u : IsUnit Y := by
    rw [isUnit_iff_isUnit_det, s.unit, e, ←t.det]; exact ⟨isUnit_one, h.det⟩
  exact ⟨u.unit, t⟩

lemma Valid.left (h : s.Valid X) (g : Label D) (z : trim s.left (g.val 1 0) = 0) :
    s.Valid (g.val * X) := by
  obtain ⟨Y, hY⟩ := h.lift
  exact (hY.symm.left _ z).valid (s.label (g * Y))

variable (s)

private theorem corner (Y : Label D) (h : s.Ink 1 Y) :
    IsUnit (trim s.left (Y.val 0 0)) := by
  apply IsUnit.map
  have u := (isUnit_iff_isUnit_det _).mp Y.isUnit
  simpa [det_fin_two, ← h.bottom] using u

private def code (Y : {Y : Label D // s.Ink 1 Y}) : (ZMod B)ˣ × ZMod B :=
  ((s.corner Y.val Y.property).unit, trim s.left (Y.val.val 0 1))

private theorem counting : Function.Bijective s.code := by
  constructor
  · rintro ⟨Y, h⟩ ⟨Y', h'⟩ e
    refine Subtype.ext (Units.ext ?_)
    have eq := h.symm.trans h'
    ext i j
    fin_cases i
    · refine s.eq ?_ (eq.top ..)
      fin_cases j
      · exact congrArg Units.val (congrArg Prod.fst e)
      · exact congrArg Prod.snd e
    · exact eq.bottom j
  · rintro ⟨a, b⟩
    have u : IsUnit !![s.zip a 1, s.zip b 0; (0 : ZMod D), 1] := by
      rw [isUnit_iff_isUnit_det]
      rw [s.unit]
      simp [det_fin_two]
    refine ⟨⟨u.unit, ?_, ?_⟩, Prod.ext (Units.ext (s.zip_left ..)) (s.zip_left ..)⟩
    · intro i j; rw [IsUnit.unit_spec]
      fin_cases i <;> fin_cases j <;> simp
    · intro j; fin_cases j <;> rfl

/-- Sum over rectangular lifts. -/
theorem imprint [NeZero D] (X) (hx : s.Valid X) (w : Label D → ℂ) (u : ℂ)
    (yes : ∀ Y : Label D, s.Ink X Y → w Y = u)
    (no : ∀ Y : Label D, ¬ s.Ink X Y → w Y = 0) :
    ∑ Y, w Y = knots B * u := by
  obtain ⟨Z, hZ⟩ := hx.lift
  rw [← Equiv.sum_comp (Equiv.mulRight Z)]
  change ∑ Y, w (Y * Z) = _
  classical
  let P (Y : Label D) := s.Ink 1 Y
  have iff (Y : Label D) : s.Ink X (Y * Z : Label D) ↔ P Y := by
    constructor
    · intro h
      simpa [mul_assoc] using (hZ.symm.trans h).right (Z⁻¹).val
    · intro h
      exact hZ.trans (by simpa using Ink.right h Z.val)
  rw [← Fintype.sum_subtype_add_sum_subtype P,
    Finset.sum_eq_zero (fun Y : {Y // ¬ P Y} => fun _ =>
      no _ ((iff _).not.mpr Y.property)), add_zero,
    knots, ← Nat.card_congr (Equiv.ofBijective _ s.counting), Nat.card_eq_fintype_card]
  simp [yes _ ((iff _).mpr (Subtype.property _))]
  exact .inl rfl

end Split

variable {N : ℕ} {t : Style}

namespace Yard

variable (s : Yard N t B M D)

/-- An aligning lift of rectangular marking. -/
structure Agree (s : Yard N t B M D) (X : Mat (ZMod D)) (γ : Mob) : Prop where
  top : trim s.band.extra ((X * (tagger D γ⁻¹).val) 0 1) = 0
  bottom : trim s.base ((X * (tagger D γ⁻¹).val) 1 0) = 0

lemma lifted {X γ} (a : s.Agree X γ) {Y : Label D} (h : s.Ink X Y) :
    s.band.Align Y γ := by
  have e := h.right (tagger D γ⁻¹).val
  constructor
  · rw [Units.val_mul, ← trim_trim s.rightExtra s.right, ←e.top, trim_trim, a.top]
  · rw [Units.val_mul, ←e.bottom, a.bottom]

/-- Diagonal in second row; first row diagonal modulo M. -/
structure Peg (s : Yard N t B M D) (X : Mat (ZMod D)) : Prop where
  top : trim s.right (X 0 1) = 0
  bottom : X 1 0 = 0
  valid : s.Valid X

variable {s}

lemma Peg.agree {X} (h : s.Peg X) : s.Agree X 1 := by
  constructor
  · simp [←trim_trim s.rightExtra s.right, h.top]
  · simp [h.bottom]

variable (s)

lemma peg (X) (h : s.Valid X) : ∃ γ : Mob, s.Peg (X * (tagger D γ).val) := by
  obtain ⟨Y, hY⟩ := h.lift
  obtain ⟨u, γ, rfl⟩ := split_label Y
  have e := hY.right (tagger D γ⁻¹).val
  rw [← Units.val_mul, map_inv, mul_inv_cancel_right, ← map_inv] at e
  refine ⟨γ⁻¹, ?_, e.bottom _, (s.valid_mul ..).mpr h⟩
  rw [e.top]
  exact map_zero _

end Yard


end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Param
