module

public import OAI.AlgebraicGeometry.Langlands.Berk.Dimmed
import OAI.AlgebraicGeometry.Langlands.Affinoid.Inverse
import OAI.AlgebraicGeometry.Langlands.AffinoidFrobenius
import OAI.AlgebraicGeometry.Langlands.Berk.Connected
import OAI.AlgebraicGeometry.Langlands.CFF.Cyclic

/-! # Diagonal emergence -/

@[expose] public section

noncomputable section
open Set Filter Topology

namespace OAI.AlgebraicGeometry.Langlands.Berk

variable {K L : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [IsAlgClosed K] [NormedField L] [NormedAlgebra K L] [CompleteSpace L]
  {B : Type} [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B]
    [CompleteSpace B] [Affinoid K B]
  (p : ℕ) [Fact p.Prime] [CharP K p]

open Affinoid

private lemma pwFinite [Nontrivial B] : CFF.PWFinite K p B := by
  have := charP_of_injective_algebraMap (algebraMap K B).injective p
  intro S h
  refine RingHom.finite_algebraMap.mp (RingHom.Finite.of_comp_finite
    (f := (frobenius B p).codRestrict S h) ?_)
  exact Affinoid.frobenius_finite K B p

omit [CompleteSpace L] [IsUltrametricDist B] [CompleteSpace B] [Affinoid K B] in
private lemma spans (D : Dimmed K L) (f : B →ₐ[K] D.A) (t : B) (ht : D.Ready (f t)) :
    SpansAt p f D.x := by
  obtain ⟨z,hz,h⟩ := ht
  have := D.curve.1
  let S := Algebra.adjoin K (range f ∪ range (fun a : D.A => a ^ p))
  have a (x : D.A) : x ^ p ∈ S := Algebra.subset_adjoin (.inr ⟨x,rfl⟩)
  have b : f t ∈ S := Algebra.subset_adjoin (.inl ⟨t,rfl⟩)
  have hp := (Fact.out : p.Prime).pos
  obtain ⟨d,hd,h⟩ := (pwFinite (K := K) p).cyclic hp z S a
    (S.sub_mem b (S.algebraMap_mem _)) (by simp) h
  have ne : D.x d ≠ 0 := by
    rw [← D.norm, norm_ne_zero_iff]
    intro hf
    have : z d = 0 := hz hf
    rw [hd] at this
    exact one_ne_zero this
  intro x
  refine subset_closure ⟨d,ne,?_⟩
  have : d ^ p = d * d ^ (p-1) := by rw [← pow_succ', Nat.sub_add_cancel hp]
  rw [this,mul_assoc]
  apply h

include p in
theorem emergence : Emergence K := by
  intro L L1 L2 L3 D B b1 b2 b3 b4 b5 f curve t dense light
  have surj : Function.Surjective (mapH f (y := D.x) rfl) := by
    let i := D.x.lift D.val D.norm
    let j := i.comp (mapH f (y := D.x) rfl)
    have iso : Isometry j := (isometry_lift _ _ _).comp (isometry_mapH f rfl)
    have closed : IsClosed (j.fieldRange : Set L) := iso.isClosedEmbedding.isClosed_range
    have incl (a) : D.val (f a) ∈ j.fieldRange := by
      refine ⟨(map f D.x).val K a, ?_⟩
      exact (congrArg i (mapH_val f (y := D.x) rfl a)).trans (lift_val ..)
    intro x
    obtain ⟨z,hz⟩ := dense _ closed incl (i x)
    exact ⟨z,i.injective hz⟩
  obtain ⟨t,ht⟩ := t
  obtain ⟨U,hu,w⟩ := iso_near_curve curve D.curve.pure D.inner
    (spans p D f t ht) surj univ_mem
  obtain ⟨V,hv,r,c,s⟩ := exists_connected_region K hu
  obtain ⟨g,hg,W,hw,_,dom⟩ := w r.alg V r.res s hv r.isDom c
  obtain ⟨y,hy⟩ := dom.surj (mem_of_mem_nhds hw)
  have em : map r.res y = map f D.x := by rw [←hg,map_comp,hy]
  apply D.dark
  rw [←hy]
  apply (bright_dom dom (by rwa [hy])).mpr
  apply (bright_dom r.isDom (by rwa [em])).mp
  rwa [em]

end OAI.AlgebraicGeometry.Langlands.Berk
