module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Tensor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Extensions

/-!
# Flags

Pull an induced extension back along the diagonal in the quotient.
Basic lemmas not requiring the arch theorem.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Common TruncPath
open scoped Analytic _root_.Matrix

variable {A B C D : Coeff} {i : A ⟶ B} {p : B ⟶ C}

lemma mono_of_splitting (e : Matrix.Splitting i.matrix p.matrix) : Mono i := by
  constructor
  intro _ a b h
  apply hom_ext
  rw [← Matrix.one_mul a.matrix, ← Matrix.one_mul b.matrix, ← e.ri,
    Matrix.mul_assoc, Matrix.mul_assoc, ← comp_matrix, h, comp_matrix]

lemma factor_of_splitting (e : Matrix.Splitting i.matrix p.matrix)
    (b : D ⟶ B) (h : b ≫ p = 0) : ∃ a : D ⟶ A, a ≫ i = b := by
  let m := e.r * b.matrix
  have w : i.matrix * m = b.matrix := by
    dsimp only [m]
    rw [← Matrix.mul_assoc, ← sub_eq_of_eq_add e.id.symm, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_assoc, ← comp_matrix, h, zero_matrix, Matrix.mul_zero, sub_zero]
  refine ⟨⟨m, fun ℓ g => ?_⟩, hom_ext w⟩
  suffices k : i.matrix.castInt _ * (A.act ℓ g * m.castInt _) =
      i.matrix.castInt _ * (m.castInt _ * D.act ℓ g) by
    have q := congrArg (e.r.castInt _ * ·) k
    rwa [← Matrix.mul_assoc, ← Matrix.mul_assoc (e.r.castInt _), ← Matrix.castInt_mul, e.ri,
      Matrix.castInt_one, Matrix.one_mul, Matrix.one_mul] at q
  rw [← Matrix.mul_assoc, ← i.act, Matrix.mul_assoc,
    ← Matrix.mul_assoc (i.matrix.castInt _), ← Matrix.castInt_mul, w, b.act]

variable {B' C' : Coeff} {i' : A ⟶ B'} {p' : B' ⟶ C'}

lemma flag_split (e : Matrix.Splitting i.matrix p.matrix)
    (e' : Matrix.Splitting i'.matrix p'.matrix) {u : C' ⟶ C} {v : C ⟶ D}
    (s : Matrix.Splitting u.matrix v.matrix) {b : B' ⟶ B}
    (hi : i' ≫ b = i) (hp : b ≫ p = p' ≫ u) :
    Nonempty (Matrix.Splitting b.matrix (p ≫ v).matrix) := by
  have left (x) : b.matrix *ᵥ i'.matrix *ᵥ x = i.matrix *ᵥ x := by
    rw [Matrix.mulVec_mulVec, ← comp_matrix, hi]
  have right (y) : p.matrix *ᵥ b.matrix *ᵥ y = u.matrix *ᵥ p'.matrix *ᵥ y := by
    rw [Matrix.mulVec_mulVec, ← comp_matrix, hp, comp_matrix, Matrix.mulVec_mulVec]
  rw [comp_matrix]
  refine Matrix.Splitting.exists_of_exact ?_ (fun y => ?_) ?_
  · suffices t : ∀ x, b.matrix *ᵥ x = 0 → x = 0 from
      fun _ _ h => sub_eq_zero.mp (t _ (by rw [Matrix.mulVec_sub, h, sub_self]))
    intro x hx
    obtain ⟨z,rfl⟩ := (e'.exact_iff x).mp (s.injective
      (by rw [← right, hx, Matrix.mulVec_zero, Matrix.mulVec_zero]))
    rw [left] at hx
    rw [e.injective (hx.trans (Matrix.mulVec_zero _).symm), Matrix.mulVec_zero]
  · rw [← Matrix.mulVec_mulVec, s.exact_iff]
    constructor
    · rintro ⟨x,hx⟩
      obtain ⟨z,rfl⟩ := e'.surjective x
      obtain ⟨w,hw⟩ := (e.exact_iff (y - b.matrix *ᵥ z)).mp
        (by rw [Matrix.mulVec_sub, right, hx, sub_self])
      exact ⟨i'.matrix *ᵥ w + z, by rw [Matrix.mulVec_add, left, hw, sub_add_cancel]⟩
    · rintro ⟨x,rfl⟩; exact ⟨_, (right x).symm⟩
  · intro x
    obtain ⟨y,rfl⟩ := s.surjective x
    obtain ⟨z,rfl⟩ := e.surjective y
    exact ⟨_, (Matrix.mulVec_mulVec ..).symm⟩

namespace Induction

lemma diag_nat (f : A ⟶ B) : diag A ≫ map f = f ≫ diag B := by
  apply hom_ext
  simp only [map, comp_matrix, Hom.tensor_matrix, diag_matrix, id_matrix, Matrix.add_mul,
    Matrix.mul_add, put]
  rw [Column.inj_nat, Column.inj_nat]

variable (A)

/-- Difference between columns. -/
@[expose, simps] def diff : induced A ⟶ A.gauss :=
  ⟨get A 0 - get A 1, isEquivariant_iff.mpr ⟨fun ℓ g hg => by
    rw [Matrix.castInt_sub, Matrix.mul_sub, Matrix.sub_mul, gauss_act_mem _ _ hg,
      get_K A _ ℓ g hg, get_K A _ ℓ g hg], by
    rw [Matrix.sub_mul, get_conj, get_conj, gauss_conj, Matrix.neg_mul, Matrix.mul_sub, neg_sub]
    rfl⟩⟩

lemma put_get : put A 0 * get A 0 + put A 1 * get A 1 = 1 := by
  apply Matrix.mulVec_injective
  funext x
  have h := Column.decompose (m := A.ι) (k := Fin 2) x
  have e (j) : (get A j) *ᵥ x = fun a => x (a, j) :=
    funext (Column.project_mulVec j x)
  rw [Fin.sum_univ_two] at h
  rw [Matrix.one_mulVec, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, e, e]
  exact h

def diagSplit : Matrix.Splitting (diag A).matrix (diff A).matrix where
  r := get A 1
  s := put A 0
  zero := by simp [Matrix.sub_mul, Matrix.mul_add, get_put]
  ri := by simp [Matrix.mul_add, get_put]
  ps := by simp [Matrix.sub_mul, get_put]
  id := by rw [diag_matrix, diff_matrix, Matrix.add_mul, Matrix.mul_sub, ← put_get A]; abel

variable {A}

/-- Pull the induced extension back along the diagonal in the quotient.
The result is also the pushout along the diagonal in the kernel. -/
lemma diag_pull (h : Stamp (map i) (map p)) (hc : C.KTrivial) :
    ∃ (B' : Coeff) (i' : induced A ⟶ B') (p' : B' ⟶ C)
      (b : B' ⟶ induced B) (d : B ⟶ B'),
      Stamp i' p' ∧
      i' ≫ b = map i ∧ b ≫ map p = p' ≫ diag C ∧
      d ≫ b = diag B ∧ i ≫ d = diag A ≫ i' ∧ d ≫ p' = p := by
  obtain ⟨B',i',p',b,t,hi,hp⟩ := exists_pull_ses h.split (diag C)
  have h' := h.pull b t _ hi hp hc
  have hb := flag_split h.split.some t.some (diagSplit C) hi hp
  obtain ⟨d,e⟩ := factor_of_splitting hb.some (diag B)
    (by rw [← Category.assoc, diag_nat, Category.assoc,
         show diag C ≫ diff C = 0 from hom_ext (diagSplit C).zero, Limits.comp_zero])
  have := mono_of_splitting hb.some
  have := mono_of_splitting (diagSplit C)
  exact ⟨_, _, _, _, _, h', hi, hp, e,
    by rw [← cancel_mono b, Category.assoc, e, Category.assoc, hi, diag_nat],
    by rw [← cancel_mono (diag C), Category.assoc, ← hp, ← Category.assoc, e, diag_nat]⟩

end Induction

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff
