module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.AdeScalar
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Parts.PartsMatrix
import OAI.NumberTheory.BirchSwinnertonDyer.DetMatrix
import Mathlib.LinearAlgebra.Matrix.Transvection


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer (CategoryTheory.End.coeHom)
open _root_.CategoryTheory CategoryTheory Limits
open BSD.P3.Vol

namespace BSD.SharedCat

variable {C : Type*} [Category* C] [Abelian C] {X Y : C}
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {K : Type*} [Field K]
variable (b : Parts (fun _ : I => X) Y) (s : Scalars K X)

namespace Parts

def scalarMatrixRing : Matrix I I K →+* End Y :=
  b.matEquiv.symm.toRingHom.comp (s.ringHom.mapMatrix)

def scalarMatrix (M : Matrix I I K) : Y ⟶ Y :=
  (b.scalarMatrixRing s M).coeHom

@[reassoc] lemma ι_scalarMatrix_π (M : Matrix I I K) (j i : I) :
    b.ι j ≫ b.scalarMatrix s M ≫ b.π i = s (M i j) := by
  change b.ι j ≫ (b.mx b).symm (M.map s.toFun) ≫ b.π i = _
  rw [ι_mx_symm_π]; rfl

lemma isIso_scalarMatrix {M : Matrix I I K} (hne : M.det ≠ 0) :
    IsIso (b.scalarMatrix s M) :=
  (End.isUnit_iff _).mp
    (((Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hne)).map _)

lemma scalarMatrix_one : b.scalarMatrix s 1 = 𝟙 _ :=
  map_one (b.scalarMatrixRing s)

lemma scalarMatrix_add (M N : Matrix I I K) :
    b.scalarMatrix s (M + N) = b.scalarMatrix s M + b.scalarMatrix s N :=
  map_add (b.scalarMatrixRing s) M N

lemma scalarMatrix_mul (M N : Matrix I I K) :
    b.scalarMatrix s (M * N) = b.scalarMatrix s N ≫ b.scalarMatrix s M :=
  map_mul (b.scalarMatrixRing s) M N

lemma scalarMatrix_single (i j : I) (a : K) :
    b.scalarMatrix s (Matrix.single i j a) = b.π j ≫ s a ≫ b.ι i := by
  refine b.ι_ext fun k => b.π_ext fun l => ?_
  simp only [Category.assoc, ι_scalarMatrix_π, Matrix.single_apply]
  rcases eq_or_ne i l with rfl|h
  · rcases eq_or_ne j k with rfl|h
    · simp
    · simp [h, b.ι_π_ne_assoc h.symm]
  · simp [h, b.ι_π_ne h]

end Parts

namespace PreDet

omit [Fintype I] in
private lemma spike (i : I) (a : K) :
    1 + Matrix.single i i a = Matrix.diagonal (fun j => if j = i then 1+a else 1) := by
  ext j k
  simp only [Matrix.add_apply,Matrix.one_apply,Matrix.single_apply,Matrix.diagonal_apply]
  rcases eq_or_ne j k with rfl|h
  · rcases eq_or_ne i j with rfl|h
    · simp
    · simp [h,Ne.symm h]
  · rcases eq_or_ne i j with rfl|h'
    · simp [h]
    · simp [h,h']

private lemma det_single (i j : I) (a : K) :
    (1 + Matrix.single i j a).det = if i = j then 1+a else 1 := by
  split_ifs with h
  · subst j; rw [spike,Matrix.det_diagonal]; simp
  · exact Matrix.det_transvection_of_ne i j h a

private lemma induction (P : Matrix I I K → Prop)
    (one : P 1)
    (single : ∀ i j a, (1 + Matrix.single i j a).det ≠ 0 → P (1 + Matrix.single i j a))
    (mul : ∀ M N, M.det ≠ 0 → N.det ≠ 0 → P M → P N → P (M * N))
    (M : Matrix I I K) (hne : M.det ≠ 0) : P M := by
  refine Matrix.diagonal_transvection_induction_of_det_ne_zero P M hne ?_
    (fun t => single t.i t.j t.c (ne_of_eq_of_ne t.det one_ne_zero)) mul
  intro d
  suffices h : ∀ s : Finset I,
      let A := Matrix.diagonal (fun i => if i ∈ s then d i else 1)
      A.det ≠ 0 → P A by simpa using h Finset.univ
  intro s
  dsimp only
  induction s using Finset.induction_on with
  | empty => simpa
  | @insert i s hi ih =>
    rw [show Matrix.diagonal (fun j => if j ∈ insert i s then d j else 1) =
      (1 + Matrix.single i i (-1 + d i)) *
        Matrix.diagonal (fun j => if j ∈ s then d j else 1) from ?_,
      Matrix.det_mul,mul_ne_zero_iff]
    · exact fun ⟨h,k⟩ => mul _ _ h k (single _ _ _ h) (ih k)
    · rw [spike, Matrix.diagonal_mul_diagonal]
      congr 1; funext j
      rcases eq_or_ne j i with rfl|h
      · simp [hi]
      · simp [h]

variable {P : ObjectProperty C} [P.IsClosedUnderBinaryProducts]

lemma iso_scalarMatrix (D : PreDet P) (hX : P X) (hY : P Y)
    (M : Matrix I I K) (hne : M.det ≠ 0) :
    D.iso (b.scalarMatrix s M) = D.iso (s M.det) := by
  refine induction (fun M => D.iso (b.scalarMatrix s M) = D.iso (s M.det)) ?_ ?_ ?_ M hne
  · rw [b.scalarMatrix_one,Matrix.det_one,Scalars.one,D.iso_id hX,D.iso_id hY]
  · intro i j a h
    have g := b.isIso_scalarMatrix s h
    rw [b.scalarMatrix_add,b.scalarMatrix_one,b.scalarMatrix_single] at g ⊢
    rw [D.iso_sylvester hY hX _ _ g, Category.assoc, det_single]
    split_ifs with e
    · subst j; rw [b.ι_π,Category.comp_id,Scalars.add,Scalars.one]
    · rw [b.ι_π_ne e, comp_zero, add_zero,Scalars.one]
  · intro M N h k d e
    rw [Matrix.det_mul, Scalars.mul, b.scalarMatrix_mul,
      D.iso_comp ⟨hY,hY,b.isIso_scalarMatrix s k⟩ ⟨hY,hY,b.isIso_scalarMatrix s h⟩,
      D.iso_comp ⟨hX,hX,s.isIso (isUnit_iff_ne_zero.mpr k)⟩
        ⟨hX,hX,s.isIso (isUnit_iff_ne_zero.mpr h)⟩,
      d, e]

end PreDet

end BSD.SharedCat

namespace BSD.P3.Vol.QForm

open SharedCat

universe u

variable {P : Probe.{u}} [P.Saturated]
variable {I : Type*} [Fintype I] [DecidableEq I]
variable (v : Place ℚ) (X : QForm P) {Y : P.RAb}
variable (b : Parts (fun _ : I => X.realize v) Y)

/-- The scalar matrix formula at every place. Here `b` presents any
chosen sum of copies (e.g. `Parts.product .finite`). -/
theorem logDet_scalarMatrix (M : Matrix I I v.Completion) (hne : M.det ≠ 0) :
    logDet (b.scalarMatrix (X.scalars v) M) = rank X * Real.log ‖M.det‖ := by
  let c : Parts (fun _ : I => X) (∐ fun _ : I => X) := Parts.coproduct .finite
  have lc : LC Y := (lc_realize v _).iso
    ((c.map (realizeFunctor P v)).diagIso b (fun _ => Iso.refl _))
  rw [← X.logDet_scalar v M.det hne]
  exact (haarDet P).iso_scalarMatrix b (X.scalars v) (X.lc_realize v) lc M hne

theorem logDet_of_matrix (M : Matrix I I v.Completion) (hne : M.det ≠ 0)
    (f : Y ⟶ Y) (hf : ∀ i j, b.ι j ≫ f ≫ b.π i = X.scalars v (M i j)) :
    IsIso f ∧ logDet f = rank X * Real.log ‖M.det‖ := by
  have e : f = b.scalarMatrix (X.scalars v) M := by
    refine b.ι_ext fun j => b.π_ext fun i => ?_
    rw [Category.assoc,Category.assoc,hf,b.ι_scalarMatrix_π]
  rw [e]
  exact ⟨b.isIso_scalarMatrix _ hne, X.logDet_scalarMatrix _ _ _ hne⟩

end BSD.P3.Vol.QForm

end OAI.NumberTheory.BirchSwinnertonDyer
