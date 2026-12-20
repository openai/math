module

public import OAI.NumberTheory.BSD.C11.C.GrLim.Word
public import OAI.NumberTheory.BSD.C11.C.GrLim.OfMural
public import OAI.NumberTheory.BSD.C11.C.GrLim.Tensor
import OAI.NumberTheory.BSD.C11.C.GrLim.MuralTensor
import OAI.NumberTheory.BSD.C11.Script.BookTensor
import OAI.NumberTheory.BSD.Cat.Ultra.Exact
import OAI.NumberTheory.BSD.Cat.NaryBasic
import OAI.NumberTheory.BSD.Cat.NAdd

/-! # Word graded limits: goodness, color stability, and tensor compatibility -/

public section
namespace OAI.NumberTheory.BSD.C11

open ShaFiniteness Stage Obj Transport

variable {C : ℕ → Stage} [∀ n, (C n).Tensor] {B : Stage} [B.Tensor]
variable {tr : Transport C B} [tr.Exact]

theorem rel_pointCut [tr.Monoidal] {I J : Type} [Finite I] [Finite J]
    {X : I → ∀ n, (C n).Obj} {x : I → B.Obj}
    {l : ∀ i, tr.Link (X i) (x i)}
    {A : ∀ i n, ((C n).copies J (X i n)).Cut} {a : ∀ i, (B.copies J (x i)).Cut}
    (h : ∀ i, (Link.pi fun _ : J => l i).relCut (A i) (a i)) :
    (Link.pi fun _ : J => Link.tensor l).relCut
      (fun n => pointCut fun i => A i n) (pointCut a) := by
  let L i := Link.pi fun _ : J => l i
  exact without_expected_type
    (Link.rel_pi fun j : J => Link.rel_tensor fun i =>
      (Link.rel_eval (fun _ => l i) j).comp ((L i).rel_incl (h i))).range

namespace RawW.Print

variable [∀ n, (C n).Full] [B.Full] {R : RawW C} (p : R.Print tr)
variable {K : Type*} [Semiring K] {k₀ : ∀ n, (C n).Scalars K} {k : B.Scalars K}

theorem grLim_good (hu : tr.Limit wFilter) (hk : tr.Linear k₀ k) :
    p.grLim.Good wFilter k₀ k :=
  GrLim.good_ofMural _ _ hu hk

theorem grLim_stable (l : R.ℓ) : p.grLim.Stable (p.color l) := by
  apply GrLim.stable_ofMural _ _ (p.rel_color l)
  intro n i
  rw [RawW.color, Diag.cluster_mul]
  split
  · exact .inl rfl
  · exact .inr rfl

variable [tr.Monoidal] (J : Type) [Fintype J] [DecidableEq J] [Nonempty J]

theorem grLimWord_good (hu : tr.Limit wFilter) (hk : tr.Linear k₀ k) :
    (p.grLimWord J).Good wFilter k₀ k :=
  GrLim.good_ofMural _ _ hu hk

theorem rel_grLimWord {s : Type} [Finite s]
    (a : ∀ n, ((C n).copies s (tensor fun _ : J => (R.P n).X)).Cut) :
    (Link.pi fun _ : s => Link.tensor fun _ : J => p.link).relCut
      (fun n => (((p.gr.book n).mur (.of _ _ (Fin 2) J)).cp s).linear (a n))
      ((p.grLimWord J).cut a) := rfl

variable [∀ n, (C n).TensorFlat]

theorem grLimWord_stable (l : J → R.ℓ) :
    (p.grLimWord J).Stable (Hom.tensor fun j => p.color (l j)) := by
  apply GrLim.stable_ofMural _ _ (Link.rel_tensor fun j => p.rel_color (l j))
  intro n i
  rw [Book.mur_of, Mural.pin_tensor]
  let f j := R.color n (l j)
  let g j := (R.P n).mural.pin (i j)
  have hm : Hom.tensor f * Hom.tensor g = Hom.tensor (fun j => f j * g j) :=
    (Hom.tensor_comp f g).symm
  rw [hm]
  by_cases h : ∀ j, (R.P n).color (i j) = l j
  · have e : (fun j => f j * g j) = g := funext fun j =>
      (Diag.cluster_mul _ _ _ _).trans (ite_eq_left (h j))
    exact .inl (congrArg Hom.tensor e)
  · obtain ⟨j,hj⟩ := not_forall.mp h
    exact .inr (Hom.tensor_zero j ((Diag.cluster_mul _ _ _ _).trans (ite_eq_right hj)))

theorem tensor_grLim : p.grLim.Tensor J (p.grLimWord J) where
  pointCut_le a := by
    refine (rel_pointCut (fun j => GrLim.rel_ofMural _ _ (a j))).le (p.rel_grLimWord J _) ?_
    intro n
    rw [Book.mur_of]
    exact Mural.pointCut_linear_le _ _

end BSD.C11.RawW.Print
