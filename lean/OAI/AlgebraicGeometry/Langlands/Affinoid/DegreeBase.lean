module

public import OAI.AlgebraicGeometry.Langlands.Affinoid.DegreeCompare
public import OAI.AlgebraicGeometry.Langlands.Affinoid.Pushout
public import Mathlib.FieldTheory.IsAlgClosed.Basic

import OAI.AlgebraicGeometry.Langlands.Affinoid.FinitePush
import OAI.AlgebraicGeometry.Langlands.ClassicalAffinoidPoints
import OAI.AlgebraicGeometry.Langlands.AffinoidQuotients
import OAI.AlgebraicGeometry.Langlands.FiniteSurj

/-!
# Degree for affinoids: base change and comparison
-/

public section

namespace OAI.AlgebraicGeometry.Langlands.Affinoid

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A : Type} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A]
    [CompleteSpace A] [Affinoid K A]
  {B : Type} [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B]
    [CompleteSpace B] [Affinoid K B]
  {C : Type} [NormedCommRing C] [NormedAlgebra K C] [IsUltrametricDist C]
    [CompleteSpace C] [Affinoid K C]
  {D : Type} [NormedCommRing D] [NormedAlgebra K D] [IsUltrametricDist D]
    [CompleteSpace D] [Affinoid K D]

variable {f : A →ₐ[K] B} {n : ℕ}

open scoped TensorProduct

lemma Degree.base_change (h : Degree f n) {g : A →ₐ[K] C} {i : B →ₐ[K] D} {j : C →ₐ[K] D}
    (hp : IsPushout f g i j) : Degree j n := by
  let := f.toAlgebra
  let := g.toAlgebra
  have : IsScalarTower K A B := .of_algebraMap_eq (fun k => (f.commutes k).symm)
  have : IsScalarTower K A C := .of_algebraMap_eq (fun k => (g.commutes k).symm)
  have : Module.Finite A B := h.finite
  obtain ⟨e,ec,-⟩ := IsPushout.equiv_tensor (A := A) hp
  let := j.toAlgebra
  let e' : C ⊗[A] B ≃ₐ[C] D := { e with commutes' := ec }
  exact (DegreeAlg.baseChange C h).equiv e'.toLinearEquiv

lemma pushout_of_lifts {g : A →ₐ[K] C} {i : B →ₐ[K] D} {j : C →ₐ[K] D}
    (he : i.comp f = j.comp g)
    (hl : ∀ {T : Type} [NormedCommRing T] [NormedAlgebra K T] [IsUltrametricDist T]
      [CompleteSpace T] [Affinoid K T] (u : B →ₐ[K] T) (v : C →ₐ[K] T),
      u.comp f = v.comp g → ∃! w : D →ₐ[K] T, w.comp i = u ∧ w.comp j = v) :
    IsPushout f g i j := by
  obtain ⟨E,m,n,hp⟩ := exists_pushout f g
  obtain ⟨r,rm,rn⟩ := hp.exists_lift i j he
  obtain ⟨s,si,sj⟩ := (hl _ _ hp.eqn).exists
  have e : r.comp s = AlgHom.id K D :=
    (hl i j he).unique ⟨by rw [AlgHom.comp_assoc,si,rm], by rw [AlgHom.comp_assoc,sj,rn]⟩ ⟨rfl,rfl⟩
  have e' : s.comp r = AlgHom.id K E :=
    hp.ext (by simp [AlgHom.comp_assoc,rm,si]) (by simp [AlgHom.comp_assoc,rn,sj])
  rw [←rm,←rn]
  exact hp.of_equiv (.ofAlgHom r s e e')

lemma Degree.surjective (h : Degree f n) (hn : 0 < n) :
    Function.Surjective (Berk.map f) :=
  Berk.surjective_finite f h.finite (h.injective hn)

variable [IsAlgClosed K]


-- Stated in the intended affinoid setting.
set_option linter.unusedSectionVars false

lemma Degree.exists_pt (h : Degree f n) (hn : 0 < n) (x : A →ₐ[K] K) :
    ∃ y : B →ₐ[K] K, y.comp f = x :=
  extend_finite f h.finite x (by rw [(RingHom.injective_iff_ker_eq_bot f).mp (h.injective hn)]; exact bot_le)

lemma Degree.card_ptFiber (h : Degree f n) (x : A →ₐ[K] K) (hr : IsReduced (FiberAlg f x)) :
    Nat.card (PtFiber f x) = n := by
  have := isClosed K ((RingHom.ker x).map f)
  have := h.finite_ptFiber x
  obtain ⟨e⟩ := equiv_ptFiber f x
  refine (h.card_ptFiber_le x).antisymm ?_
  have : Finite (FiberAlg f x →ₐ[K] K) := Finite.of_equiv _ e.symm
  let l := LinearMap.pi fun z : FiberAlg f x →ₐ[K] K => z.toLinearMap
  have hi : Function.Injective l := fun _ _ he => eq_of_pts K (congrFun he)
  let := Fintype.ofFinite (FiberAlg f x →ₐ[K] K)
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card]
  simpa [Module.finrank_pi, (h.fiberAlg x).2] using
    LinearMap.finrank_le_finrank_of_injective hi


lemma Degree.le_sum_of_cover {ι : Type} [Fintype ι] {T : ι → Type}
    [∀ i, CommRing (T i)] [∀ i, Algebra K (T i)] [IsDomain A] [IsReduced B]
    {g : ∀ i, A →ₐ[K] T i} {m : ι → ℕ} (h : Degree f n) (k : ∀ i, Degree (g i) (m i))
    (t : ∀ i, B →ₐ[K] T i) (he : ∀ i, (t i).comp f = g i)
    (ht : ∀ x : B →ₐ[K] K, ∃ (i : ι) (y : T i →ₐ[K] K), y.comp (t i) = x) :
    n ≤ ∑ i, m i := by
  refine h.le_sum k t he fun b hb => eq_of_pts K fun x => ?_
  obtain ⟨i,y,rfl⟩ := ht x
  simp [hb]

end OAI.AlgebraicGeometry.Langlands.Affinoid
