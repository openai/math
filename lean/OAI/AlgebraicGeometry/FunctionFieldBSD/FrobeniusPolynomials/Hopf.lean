module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusPolynomials.Coeffs



noncomputable section

open CategoryTheory Limits _root_.AlgebraicGeometry Module Function
open scoped TensorProduct

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.FFPoly.Hopf

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.PeriodRelations OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass OAI.NumberTheory.Transcendence.PeriodRelations.GoodReduction

universe u

variable {k E : Type} [Field k] [Field E] {H : Coh.{u} k E}
variable {A B : AGp (Sp k)}

variable {L : Type} [Field L] {N : ℕ}

private lemma vanish (σ : E →+* L) {X : SchFT k} {i : ℤ} (h : Subsingleton (H.g X i)) :
    Subsingleton ((H.extend σ).g X i) :=
  letI := σ.toAlgebra
  inferInstanceAs (Subsingleton (L ⊗[E] H.g X i))

private lemma Bounded.extend (b : Bounded H A.alg N) (σ : E →+* L) :
    Bounded (H.extend σ) A.alg N where
  finite i :=
    have := b.finite i
    letI := σ.toAlgebra
    inferInstanceAs (Module.Finite L (L ⊗[E] H.g A.alg i))
  van i hi := vanish _ (b.van i hi)


private lemma Theory.extend (T : Theory H) (σ : E →+* L) : Theory (H.extend σ) where
  toLaw := T.toLaw.extend σ
  neg a _ hi := vanish _ (T.neg a hi)
  van_trivial hi := vanish _ (T.van_trivial hi)
  h0 {A} a := by
    refine (IsBC.map_bijective_iff (f := (IsBC.ringHom σ).linearMap)
      (a := LinearMap.toSpanSingleton E _ (H.one A.alg))
      (b := LinearMap.toSpanSingleton L _ ((H.extend σ).one A.alg))
      (IsBC.ringHom σ) (H.isBC_extMap σ _ _) ?_).mpr (T.h0 a)
    intro r
    rw [LinearMap.toSpanSingleton_apply, LinearMap.toSpanSingleton_apply, map_smulₛₗ,
      Coh.extMap_one]
    rfl
  kunneth {A} a := by
    let e := H.extIncl σ (fun _ => True)
    have he := e.isBC_total (X := A.alg) trivial
    have b : IsBC σ (TensorProduct.map (e.total (X := A.alg) trivial)
        (e.total (X := A.alg) trivial)) := by
      let v := Module.Free.chooseBasis E (H.Total A.alg)
      refine IsBC.of_basis (v.tensorProduct v)
        ((he.basis v).tensorProduct (he.basis v)) _ ?_
      rintro ⟨i,j⟩
      simp
    refine (b.map_bijective_iff (e.isBC_total trivial) ?_).mpr (T.kunneth a)
    intro z
    induction z with
    | add _ _ ih jh => simp only [map_add,ih,jh]
    | tmul =>
      rw [TensorProduct.map_tmul, Coh.cross_tmul, Coh.cross_tmul, e.total_mul,
        e.total_pull trivial trivial, e.total_pull trivial trivial]


namespace Op
open Coh.Extend

variable {X : SchFT k} (F : Op H X) (σ : E →+* L)

private def bc (i : ℤ) : Module.End L (V H X σ i) :=
  letI := σ.toAlgebra
  (F.act i).baseChange L

private lemma of_bc (i : ℤ) (x : H.g X i) : F.bc σ i (V.of σ x) = V.of σ (F.act i x) := rfl

private def extend : Op (H.extend σ) X where
  act := F.bc σ
  one := (F.of_bc σ _ (H.one X)).trans (congrArg (V.of σ) F.one)
  mul {i j n} h x y := by
    change V H X σ i at x
    change V H X σ j at y
    change F.bc σ n (V.cup h x y) = V.cup h (F.bc σ i x) (F.bc σ j y)
    induction x using V.recSpan with
    | smul _ _ ih => simp [ih]
    | add _ _ ih jh => simp [ih,jh]
    | of x =>
      induction y using V.recSpan with
      | smul _ _ ih => simp [ih]
      | add _ _ ih jh => simp [ih,jh]
      | of y => rw [← V.of_cup, of_bc, of_bc, of_bc, F.mul, V.of_cup]

end Op


private lemma Theory.top_aux [CharZero L] [IsAlgClosed L] (σ : E →+* L) (T : Theory H)
    (a : A.Good) (F : Op H A.alg) (b : Bounded H A.alg N)
    (rk : finrank E (H.g A.alg 1) = N) :
    LinearMap.trace E _ (F.act N) = (F.act 1).det := by
  let _ := σ.toAlgebra
  have := b.finite
  have := (b.extend σ).finite
  apply (algebraMap E L).injective
  rw [← LinearMap.trace_baseChange, ← LinearMap.det_baseChange]
  refine (T.extend σ).top a (F.extend σ) (b.extend σ) ?_
  exact (Module.finrank_baseChange (R := L) (S := E)).trans rk


public lemma Theory.top_trace [CharZero E] (T : Theory H)
    (a : A.Good) (F : Op H A.alg) (b : Bounded H A.alg N)
    (rk : finrank E (H.g A.alg 1) = N) :
    LinearMap.trace E _ (F.act N) = (F.act 1).det :=
  T.top_aux (algebraMap E (AlgebraicClosure E)) a F b rk


public lemma Theory.factor [CharZero L] [IsAlgClosed L] (T : Theory H)
    (a : A.Good) (F : Op H A.alg) (b : Bounded H A.alg N) (σ : E →+* L) :
    letI := b.finite
    ∃ t : Multiset L, ((F.act 1).charpoly.map σ).roots ≤ t ∧
      (∀ z ∈ t, ∃ i : ℕ, 0 < i ∧ ((F.act i).charpoly.map σ).IsRoot z) ∧
      ∀ n : ℕ, σ (∑ i ∈ Finset.range (N+1), (-1)^i * LinearMap.trace E _ (F.act i ^ n)) =
        (t.map fun z => 1 - z^n).prod := by
  let _ := σ.toAlgebra
  have := b.finite
  have := (b.extend σ).finite
  have cp (i) : (F.act i).charpoly.map σ = ((F.extend σ).act i).charpoly :=
    (LinearMap.charpoly_baseChange _ L).symm
  obtain ⟨t,roots,eig,tr⟩ := (T.extend σ).signed a (F.extend σ) (b.extend σ)
  refine ⟨t,cp 1 ▸ roots,fun z hz => ?_, fun n => ?_⟩
  · obtain ⟨i,hi,he⟩ := eig z hz
    exact ⟨i,hi,by rwa [cp, ← Module.End.hasEigenvalue_iff_isRoot_charpoly]⟩
  · rw [map_sum, ← tr]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow, map_neg, map_one]
    congr 1
    change algebraMap E L _ = _
    rw [← LinearMap.trace_baseChange, LinearMap.baseChange_pow]
    rfl

end OAI.AlgebraicGeometry.FunctionFieldBSD.FFPoly.Hopf
