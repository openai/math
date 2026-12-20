module

public import OAI.NumberTheory.BSD.RADCOM.C11.World.Plane
public import OAI.NumberTheory.BSD.RADCOM.C11.World.TestLaw
import OAI.NumberTheory.BSD.RADCOM.C05.EI.Subst

/-!
# Plane laws at PSD tests

Including:

* `Plane.Law.test`: Law
* `Plane.Law.test_rename`: renaming
* `Plane.Law.test_boxed`: Boxed law for split, with projected tests

For the last two, coördinate the sum-of-squares decomposition
on all words involved by taking it on the main word, then projecting.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM
open Energy Sheet

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
variable {β : Beta}

theorem Beta.select_push_sq (β : Beta) (f : J → I) (x : I → ℝ) :
    (β.select f).push (β.sq x) = β.sq (x ∘ f) := by
  calc
    _ = β.sq ((β.select f).act x) := (β.select f).push_sq () x
    _ = _ := congrArg β.sq (β.select_act f x)

theorem Beta.exists_sum_sq_ne {X : β.Form I} (hX : 0 ≤ X) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (x : ι → I → ℝ),
      X = ∑ i, β.sq (x i) := by
  obtain ⟨ι, f, ne, p, hp⟩ := Form.exists_sum_probe_ne hX
  exact ⟨ι, f, ne, fun i => (p i).vec, hp⟩

variable {C : Sheet}

theorem Chart.Blend.scalars {S : Shell C}
    {ι : Type*} [Fintype ι] [Nonempty ι] {w : ι → ℝ}
    {c : Chart S ℝ} {cs : ι → Chart S ℝ}
    {F : Type*} [Field F] [C.Linear F]
    (h : c.Blend w cs) (hs : ∀ i, (cs i).Scalars F) : c.Scalars F :=
  fun _ a x => h.integral fun i => hs i a x

namespace C11.Plane
variable [C.Tensor] {W : C.Ob} {w : Plane β W} [Nonempty I]

theorem phase_test (w : Plane β W) (q : I → UQuat) (X) :
    (w.phase q).test X = w.test q X := rfl

theorem phase_probe (w : Plane β W) (q : I → UQuat) (p) :
    (w.phase q).probe p = w.probe q p.vec := rfl

theorem test_sq (w : Plane β W) (q : I → UQuat) (x) :
    w.test q (β.sq x) = w.probe q x := (w.phase q).test_sq (β.probe x)

variable [C.Length] [C.Rectangle] [C.Linear KB]

namespace Law
variable (h : w.Law)
include h
variable (q : I → UQuat) {X : β.Form (I × Fin 2)}

theorem matrixLaw : (w.phase q).MatrixLaw :=
  fun p => h.law.law (PProbe.arr q p.vec)

theorem phase_zero_total (A) : (w.phase q).d A = 0 := by
  refine Form.ext_quad fun x => ?_
  rw [← β.sq_dot _ 0, map_zero]
  exact h.total (PProbe.arr q x) A

theorem test (hX : 0 ≤ X) : (w.test q X).Law :=
  (h.matrixLaw q).test hX

theorem test_zero_total (X) (A) : (w.test q X).d A = 0 := by
  rw [← phase_test, Chart.d_test, h.phase_zero_total, map_zero]

theorem test_columns (hX : 0 ≤ X) : (w.test q X).Columns :=
  (h.matrixLaw q).columns hX fun p => h.law.columns (PProbe.arr q p.vec)

section
variable {A B : (W.word I).Col} {f : C.Arr}

theorem test_integral (hX : 0 ≤ X) (hf : ∀ x, (w.probe q x).Integral A B f) :
    (w.test q X).Integral A B f :=
  (h.matrixLaw q).integral hX fun p => hf p.vec

theorem test_tight (hX : 0 ≤ X) (hf : ∀ x, (w.probe q x).Tight A B f) :
    (w.test q X).Tight A B f :=
  (h.matrixLaw q).tight hX fun p => hf p.vec

theorem test_isom (hX : 0 ≤ X) (hf : ∀ x, (w.probe q x).Isom A B f) :
    (w.test q X).Isom A B f :=
  (h.matrixLaw q).isom hX fun p => hf p.vec

end

section
variable {ι : Type*} [Fintype ι] {x : ι → I × Fin 2 → ℝ}

theorem test_blend (hX : X = ∑ i, β.sq (x i)) :
    (w.test q X).Blend 1 (fun i => w.probe q (x i)) :=
  (h.matrixLaw q).blend (p := fun i => β.probe (x i)) hX

omit [Nonempty I] in
theorem test_blend_select [Nonempty J] (hX : X = ∑ i, β.sq (x i)) (f : J → I) :
    (w.test (q ∘ f) ((β.select (Prod.map f id)).push X)).Blend 1
      (fun i => w.probe (q ∘ f) (x i ∘ Prod.map f id)) := by
  apply h.test_blend
  simp only [hX, map_sum, β.select_push_sq]

end

theorem test_scalars (hX : 0 ≤ X) : (w.test q X).Scalars KB := by
  obtain ⟨ι, f, ne, x, hx⟩ := Beta.exists_sum_sq_ne hX
  exact (h.test_blend q hx).scalars fun i => h.scalars (PProbe.arr q (x i))

variable [Nonempty J]

theorem test_rename (hX : 0 ≤ X) (e : J ≃ I) (A : (W.word J).Col) (hi) :
    ((w.test q X).D (A.repart (W.wordRename_on e) hi)).Same
      ((w.test (q ∘ e) ((β.select (Prod.map e id)).push X)).D A) := by
  obtain ⟨ι, f, ne, x, hx⟩ := Beta.exists_sum_sq_ne hX
  exact (h.test_blend q hx).same_D (h.test_blend_select q hx e)
    fun i => h.law.rename' e (PProbe.arr q (x i)) A hi

theorem test_boxed {K : Type} [Fintype K] [DecidableEq K] [Nonempty K]
    (hX : 0 ≤ X) (e : J ⊕ K ≃ I) (hi) :
    (w.test (q ∘ e ∘ Sum.inl) ((β.select (Prod.map (e ∘ Sum.inl) id)).push X)).Boxed
      (w.test (q ∘ e ∘ Sum.inr) ((β.select (Prod.map (e ∘ Sum.inr) id)).push X))
      (w.test q X)
      (columnBox (W.wordSplit_on e) hi) := by
  obtain ⟨ι, f, ne, x, hx⟩ := Beta.exists_sum_sq_ne hX
  exact (h.test_blend_select q hx _).boxed (h.test_blend_select q hx _)
    (h.test_blend q hx) fun i => h.law.boxed' e (PProbe.arr q (x i)) hi

end Law

namespace Valid
variable [C.Complete] (h : w.Valid) {q : I → UQuat} {A : (W.word I).Col} {x : C.Cut}
include h

theorem phase_nonpos (hx : (w.phase q).Reg A x) : (w.phase q).deg A x ≤ 0 := by
  refine Form.le_iff_quad.mpr fun y => ?_
  rw [← β.sq_dot _ 0, map_zero]
  exact h.nonpos (PProbe.arr q y) hx

theorem test_nonpos {X} (hX : 0 ≤ X) (hx : (w.test q X).Reg A x) :
    (w.test q X).deg A x ≤ 0 := by
  rw [← phase_test, Chart.deg_test]
  simpa only [map_zero] using Form.monotone_dot hX (h.phase_nonpos (q := q) hx)

end Valid
end C11.Plane
end OAI.NumberTheory.BSD.RADCOM
