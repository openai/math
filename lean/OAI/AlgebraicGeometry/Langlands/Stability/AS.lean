module

public import OAI.AlgebraicGeometry.Langlands.Stability.Invert
public import OAI.AlgebraicGeometry.Langlands.Stability.Clean
public import OAI.AlgebraicGeometry.Langlands.Stability.Leading
import OAI.AlgebraicGeometry.Langlands.Stability.Fits
import Mathlib.Topology.Algebra.Field

/-! The immediate Artin-Schreier move. -/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Stability

open IntermediateField Module

open Polynomial

variable {K F L : Type} [NormedField K] [NormedField F] [NormedField L]
    [NormedAlgebra K F] [NormedAlgebra K L] [NormedAlgebra F L] [IsScalarTower K F L]

lemma closed_all {x : F} (hd : Dense (K⟮x⟯ : Set F)) {y : L} (hy : F⟮y⟯ = ⊤)
    (A : IntermediateField K L) (c : IsClosed (A : Set L))
    (hx : algebraMap F L x ∈ A) (w : F)
    (hz : y - algebraMap F L w ∈ A) : A = ⊤ := by
  have sub : K⟮x⟯ ≤ A.comap (IsScalarTower.toAlgHom K F L) :=
    adjoin_simple_le_iff.mpr hx
  have b (v : F) : algebraMap F L v ∈ A := by
    have closed : IsClosed (algebraMap F L ⁻¹' (A : Set L)) :=
      c.preimage (algebraMap_isometry F L).continuous
    exact closed.closure_subset
      (closure_mono (show (K⟮x⟯ : Set F) ⊆ algebraMap F L ⁻¹' A from sub) (hd v))
  refine top_unique fun z Z => ?_
  clear Z
  induction show z ∈ F⟮y⟯ by rw [hy]; trivial using adjoin_induction with
  | mem z h =>
    have e : z = y := h
    rw [e, ← sub_add_cancel y (algebraMap F L w)]
    exact A.add_mem hz (b w)
  | algebraMap => exact b _
  | add => exact A.add_mem ‹_› ‹_›
  | mul => exact A.mul_mem ‹_› ‹_›
  | inv => exact A.inv_mem ‹_›


lemma dense_gen {z : L}
    (h : ∀ A : IntermediateField K L, IsClosed (A : Set L) → z ∈ A → A = ⊤) :
    Dense (K⟮z⟯ : Set L) := by
  let B := K⟮z⟯
  let A : IntermediateField K L :=
    { B.toSubfield.topologicalClosure with
      algebraMap_mem' := fun t => subset_closure (s := (B : Set L)) (B.algebraMap_mem t) }
  intro x
  change x ∈ A
  rw [h A B.toSubfield.isClosed_topologicalClosure
    (subset_closure (s := (B : Set L)) (mem_adjoin_simple_self _ _))]
  trivial

variable [IsAlgClosed K] [IsUltrametricDist K] [IsUltrametricDist F] [IsUltrametricDist L]
    [CompleteSpace F]
    {p : ℕ} [Fact p.Prime] [CharP K p] [CharP F p]
    {x : F} (hx : Descending K x) (hd : Dense (K⟮x⟯ : Set F))

include hx hd

omit [CompleteSpace F] in

lemma poly_dense : Dense (Set.range (fun f : K[X] => aeval x f)) := by
  change Dense ((aeval x).range : Set F)
  rw [← Algebra.adjoin_singleton_eq_range_aeval]
  refine dense_subalgebra hd Algebra.subset_adjoin (fun t _ ht => ?_)
  obtain ⟨c,h⟩ := immediate_of_dense hd hx t ht
  exact ⟨_,by rw [← map_inv₀]; exact Subalgebra.algebraMap_mem ..,h⟩
lemma as_step {y : L} (hy : F⟮y⟯ = ⊤)
    (hn : y ∉ (⊥ : IntermediateField F L))
    (ht : y^p-y ∈ (⊥ : IntermediateField F L)) :
    ∃ z : L, Dense (K⟮z⟯ : Set L) := by
  obtain ⟨t,ht⟩ := ht
  obtain ⟨_,⟨f,rfl⟩,e⟩ := Metric.mem_closure_iff.mp (poly_dense hx hd t) 1 zero_lt_one
  change dist t (aeval x f) < 1 at e
  rw [dist_eq_norm] at e
  obtain ⟨b,hb⟩ := as_approx ht.symm e
  obtain ⟨c,g,h,E,v⟩ := center_AS p hx f
  let u := x - algebraMap K F c
  have e' : aeval u (taylor c f) = aeval x f := by
    rw [taylor_apply,aeval_comp]
    simp [u]
  rw [E,map_add,map_sub,map_pow] at e'
  let w := b + aeval u h
  let z := y - algebraMap F L w
  have hz : z^p-z = algebraMap F L (aeval u g) := by
    simpa [z,w,← e',sub_sub] using as_shift hb (aeval u h)
  refine ⟨z, dense_gen (fun A cl za => closed_all hd hy A cl ?_ w za)⟩
  rcases v with v | v
  · have a : algebraMap F L u ∈ A :=
      v.lift (by rw [norm_algebraMap']) cl (by
        rw [aeval_algebraMap_apply,← hz]
        exact A.sub_mem (pow_mem za _) za)
    unfold u at a
    rw [map_sub,← IsScalarTower.algebraMap_apply] at a
    simpa using A.add_mem a (A.algebraMap_mem c)
  · rw [v,aeval_C,← IsScalarTower.algebraMap_apply] at hz
    have a : z ∈ algebraicClosure K L := by
      refine mem_algebraicClosure_iff.mpr ⟨X^p-X-C (g.coeff 0), ?_,by simp [hz]⟩
      intro e0
      have := congrArg derivative e0
      simp [derivative_X_pow, CharP.cast_eq_zero] at this
    rw [eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure K L)] at a
    obtain ⟨t,et⟩ := a
    apply (hn _).elim
    change algebraMap K L t = z at et
    refine ⟨algebraMap K F t+w,?_⟩
    change algebraMap F L _ = _
    rw [map_add,← IsScalarTower.algebraMap_apply,et]
    exact sub_add_cancel ..

end OAI.AlgebraicGeometry.Langlands.Stability
