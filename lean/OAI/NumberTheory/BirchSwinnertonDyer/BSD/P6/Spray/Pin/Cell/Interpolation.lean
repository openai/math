module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Pin.Cell.Patch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Pin.Stencil

/-!
# Proof of interpolation
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common AlgebraicGeometry CategoryTheory Limits

namespace BSD.P6.Spray.Pin

open BSD.Plate Filter Topology
open scoped Analytic

variable {k : Type} [Field k] {X Y Z B : QP k} {v : k →+* ℂ}


namespace Cell

open Sch QP PLine

variable {j : Y ⟶ ga k} {D : Kernel j} {n : ℕ}
variable {V : Type} [AddCommGroup V] [Module k V]
variable {H : ∀ x : Y.space.pt (.id k), Y.space.Tangent x → V}
variable (hy : Y.Dim 1) (fin : IsFinite j.hom.scheme.left)

include hy fin in
lemma Weights.flat (W : Weights D n) (hn : Decay v D n)
    {t} (ht : W.Represents t) : FlatTarget v t (polept (.id k)) := by
  have := aff fin
  refine ⟨Weights.p_dim k, ?_, p_connected v, ?_, ?_⟩
  · have := ps_proj k Bool
    exact (P k).space.compactSpace_pt_of_universallyClosed v
  · rw [map_polept, ← range_cell]
    exact ⟨(emb v true).isEmbedding.toHomeomorph.symm⟩
  · rw [map_polept]
    refine (((emb v false).continuous.tendsto 0).comp (W.tail_decay fin hn)).congr' ?_
    filter_upwards [W.eventually_app hy ht v fin] with x h
    exact h.symm

lemma dval_smul (x : Y.space.pt (.id k)) (u : Y.space.Tangent x) (a : k) :
    dval j x (a • u) = a * dval j x u := by
  simp only [← deval_fn, map_smul, smul_eq_mul]


include hy fin in
lemma Weights.relation (W : Weights D n) (hn : Decay v D n)
    (test : FlatTest v H)
    (u : ∀ x : Y.space.pt (.id k), Y.space.Tangent x)
    (hu : ∀ x, D.residue x ≠ 0 → dval j x (u x) = 1) :
    ∑ z ∈ W.F, W.w z • D.residue z • H z (u z) = 0 := by
  have := aff fin
  obtain ⟨t,ht⟩ := W.exists_rep hy
  let e : W.F ≃ {x // t.hom.app _ x = zpt (.id k)} :=
    Equiv.subtypeEquivRight (fun x => (W.zero_iff hy ht x).symm)
  let w x := (W.w x * D.residue x) • u x
  let := Fintype.ofEquiv W.F e
  rcases W.F.eq_empty_or_nonempty with h|⟨c,hc⟩
  · simp [h]
  have h := test.trace _ t _ (W.flat hy fin hn ht) _
    (by intro he; simpa using (std_eq_flip true _ _).mp he)
    (W.clear hy ht v)
    (t.hom.tangentTo (W.zero hy ht hc) (w c)) (fun x => w x.val) ?_
  · rw [finsum_eq_sum_of_fintype, ← Equiv.sum_comp e] at h
    rw [← Finset.sum_attach, ← h]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← test.homogeneous, ← test.homogeneous, smul_smul]; rfl
  intro x
  have hx := (W.zero_iff hy ht x).mp x.property
  apply Split.ext
  rw [NatHom.tangentTo_val,NatHom.tangentTo_val,W.app_slope hy ht hx, W.app_slope hy ht hc]

  have one z (hz : z ∈ W.F) : W.slope z (w z) = 1 := by
    have ne := W.res _ hz
    unfold w slope
    rw [dval_smul, hu z ne, mul_one, div_self (mul_ne_zero (W.ne _ hz) ne)]
  rw [one _ hx, one _ hc]


lemma sample {ι : Type} [Fintype ι] (f : ι → Y.space.Func)
    (s : Set (Y.space.pt (.id k))) :
    ∃ (I : Type) (_ : Fintype I) (z : I → Y.space.pt (.id k)) (g : I → Y.space.Func),
      (∀ i, z i ∈ s) ∧
      ∀ x ∈ s, ∀ t, ∑ i, Y.space.eval x (g i) * Y.space.eval (z i) (f t) =
        Y.space.eval x (f t) := by
  let F (x : Y.space.pt (.id k)) t := Y.space.eval x (f t)
  obtain ⟨B,sub,eq,ind⟩ := exists_linearIndependent k (F '' s)
  have := ind.finite
  let := Fintype.ofFinite B
  choose z hz val using fun i : B => sub i.property
  let b := Module.Basis.span ind
  choose L hL using fun i => (b.coord i).exists_extend
  choose g hg using fun i => exists_dual_func f (L i)
  refine ⟨B,inferInstance,z,g,hz,fun x hx t => ?_⟩
  let U := Submodule.span k (Set.range (Subtype.val (p := (· ∈ B))))
  let u : U := ⟨F x, by
    unfold U; rw [Subtype.range_val, eq]; exact Submodule.subset_span ⟨x,hx,rfl⟩⟩
  have coeff i : b.repr u i = Y.space.eval x (g i) := by
    rw [← b.coord_apply, ← hL, hg]; rfl
  have vector i : (b i).val = F (z i) := by rw [val]; unfold b; rw [Module.Basis.span_apply]
  have h := congrArg U.subtype (b.sum_repr u)
  simpa only [map_sum,map_smul,Submodule.subtype_apply,vector,coeff,Finset.sum_apply] using!
    congrFun h t


lemma features [Y.space.Aff] (D : Kernel j) (n : ℕ) :
    ∃ (ι : Type) (_ : Fintype ι) (f : ι → Y.space.Func),
      ∀ μ : Y.space.pt (.id k) →₀ k,
      (∀ i, Finsupp.linearCombination k (fun z => Y.space.eval z (f i)) μ = 0) →
      ∀ m < n, ∑ z ∈ μ.support, slot z D.H * algebraMap k _ (μ z * val j z ^ m) = 0 := by
  obtain ⟨I,_,l,h,dec⟩ := slot_decompose D.H
  refine ⟨I × Fin n, inferInstance, fun i => fn j ^ i.2.val * h i.1, ?_⟩
  intro μ zero m hm
  simp only [dec, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ => ?_
  simp only [mul_assoc, ← map_mul]
  rw [← Finset.mul_sum, ← map_sum]
  have : ∑ z ∈ μ.support, Y.space.eval z (h i) * (μ z * val j z ^ m) = 0 := by
    rw [← zero (i,⟨m,hm⟩), Finsupp.linearCombination_apply]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [smul_eq_mul,map_mul,map_pow,eval_fn]
    ring
  rw [this,map_zero,mul_zero]


lemma unit_tangent [Y.space.Aff] (hy : Y.Dim 1) (D : Kernel j) (x : Y.space.pt (.id k)) :
    ∃ u, D.residue x ≠ 0 → dval j x u = 1 := by
  have := Module.nontrivial_of_finrank_pos (show 0 < Module.finrank k (Y.space.Tangent x) by
    rw [Y.space.finrank_tangent 1]; decide)
  obtain ⟨u,hu⟩ := exists_ne (0 : Y.space.Tangent x)
  refine ⟨(dval j x u)⁻¹ • u, fun h => ?_⟩
  have ne : dval j x u ≠ 0 := fun e => hu (D.injective x h (by rw [e, ← deval_fn, map_zero]))
  rw [dval_smul, inv_mul_cancel₀ ne]


def mor (g : Y.space.Func) : Y ⟶ ga k :=
  ⟨⟨fun b x => Y.space.eval (f := b) x g, fun _ _ _ => Sch.eval_map_apply ..⟩⟩

lemma val_mor (g : Y.space.Func) (x : Y.space.pt (.id k)) :
    val (mor g) x = Y.space.eval x g := rfl


theorem exists_stencil (v : k →+* ℂ) (j : Y ⟶ QP.ga k) (hy : Y.Dim 1)
    (fin : IsFinite j.hom.scheme.left)
    (c : Y.space.pt (.id k)) (good : Function.Bijective (j.hom.tangent c)) :
    Nonempty (Stencil v j c) := by
  have := aff fin
  obtain ⟨D,hD⟩ := exists_good_kernel c good
  choose u hu using unit_tangent hy D
  obtain ⟨n,hn⟩ := decay v fin D
  obtain ⟨ι,_,f,hf⟩ := features D n
  obtain ⟨I,_,z,g,hz,hg⟩ := sample f {x | D.residue x ≠ 0}
  change ∀ i, D.residue (z i) ≠ 0 at hz
  refine ⟨{
    r := mor (diag D.H * diag D.H)
    ne := by rw [val_mor,map_mul]; exact mul_ne_zero hD hD
    I := I
    g := fun i => mor (diag D.H * (g i * algebraMap k _ (D.residue (z i))))
    z := z
    good := fun i => D.bijective (z i) (hz i) hy
    t := fun i => u (z i)
    unit := fun i => hu (z i) (hz i)
    interpolate := ?_
  }⟩
  intro V _ _ H test x w
  simp only [val_mor,map_mul,eval_algebraMap,RingHom.id_apply,mul_smul]
  rw [← Kernel.residue]
  by_cases hx : D.residue x = 0
  · simp [hx]

  let μ := Finsupp.single x (1:k) - ∑ i, Finsupp.single (z i) (Y.space.eval x (g i))
  have relation :
      Finsupp.linearCombination k (fun y => D.residue y • H y (u y)) μ = 0 := by
    rw [Finsupp.linearCombination_apply]
    refine Weights.relation hy fin
      ⟨μ.support, μ, fun _ => Finsupp.mem_support_iff.mp, ?_, hf μ ?_⟩ hn test u hu
    · intro y hy ey
      have xy : x ≠ y := by rintro rfl; contradiction
      have zy i : z i ≠ y := by rintro rfl; exact hz _ ey
      simp [μ,xy,zy] at hy
    · intro i; simp [μ, hg x hx]
  simp [μ,sub_eq_zero] at relation
  have norm : H x w = dval j x w • H x (u x) := by
    rw [← test.homogeneous]
    congr 1
    exact D.injective x hx (by rw [dval_smul, hu x hx,mul_one])
  rw [← Finset.smul_sum, ← relation, norm, smul_comm (D.residue x) (dval j x w), smul_comm]

end Cell
end BSD.P6.Spray.Pin

end OAI.NumberTheory.BirchSwinnertonDyer
