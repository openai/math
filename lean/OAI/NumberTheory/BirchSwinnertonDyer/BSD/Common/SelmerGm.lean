module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Rational
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.StandardTori
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CohomKummer
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LocalCompletion
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Local Kummer spans Gm cohomology
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open Function Topology
open scoped TensorProduct

namespace CRep

variable {p : Nat.Primes} {Γ : Type} [Group Γ] [TopologicalSpace Γ]
    (M : CRep ℤ_[p] Γ) [Module.Finite ℤ_[p] M] [Module.IsTorsionFree ℤ_[p] M]
    [IsModuleTopology ℤ_[p] M]

abbrev vpQ := M.baseChange ℚ_[p]

open scoped BSD.ModuleTop

lemma closedEmbedding_intoQp : IsClosedEmbedding M.intoQp := by
  have : ContinuousSMul ℤ_[p] M.vpQ := by
    constructor
    show Continuous (fun x : ℤ_[p] × M.vpQ => x.1 • x.2)
    exact ((((continuous_algebraMap ℤ_[p] ℚ_[p]).comp
      (continuous_fst (X := ℤ_[p]) (Y := M.vpQ))).smul continuous_snd)).congr
      fun x => IsScalarTower.algebraMap_smul ℚ_[p] x.1 x.2
  have := Module.Finite.compactSpace ℤ_[p] M
  have := IsModuleTopology.t2Space_of_free ℚ_[p] M.vpQ
  exact (IsModuleTopology.continuous_of_linearMap M.intoQp).isClosedEmbedding M.intoQp_injective

def vpZ1 (w : M.Z1) : M.vpQ.Z1 :=
  Z1.mk (fun σ => M.intoQp (w σ))
    (M.closedEmbedding_intoQp.continuous.comp w.continuous) (fun σ τ => by
      rw [w.mul,map_add,intoQp_ρ])


private lemma cover_subgroups [CompactSpace Γ] [IsTopologicalGroup Γ] [T2Space Γ]
    (U : ℕ → Subgroup Γ) (hm : Monotone U)
    (hc : ∀ n, IsClosed (U n : Set Γ)) (h : ∀ g, ∃ n, g ∈ U n) :
    ∃ n, ∀ g, g ∈ U n := by
  obtain ⟨n,x,hx⟩ := nonempty_interior_of_iUnion_of_closed hc
    (Set.eq_univ_of_forall (fun g => Set.mem_iUnion.mpr (h g)))
  obtain ⟨m,hmem⟩ := isCompact_univ.elim_directed_cover
    (fun m => (U (n+m) : Set Γ))
    (fun m => Subgroup.isOpen_of_mem_nhds _ (g := x)
      (Filter.mem_of_superset (mem_interior_iff_mem_nhds.mp hx) (hm (Nat.le_add_right n m))))
    (fun g _ => by
      obtain ⟨m,hg⟩ := h g
      exact Set.mem_iUnion.mpr ⟨m, hm (Nat.le_add_left m n) hg⟩)
    (Monotone.directed_le (fun _ _ h => hm (Nat.add_le_add_left h n)))
  exact ⟨n+m, fun g => hmem (Set.mem_univ _)⟩

lemma exists_vpZ1 [CompactSpace Γ] [IsTopologicalGroup Γ] [T2Space Γ] (z : M.vpQ.Z1) :
    ∃ (w : M.Z1) (n : ℕ), p.val ^ n • z = M.vpZ1 w := by
  let U (n : ℕ) : Subgroup Γ := {
    carrier := {σ | p.val ^ n • z σ ∈ M.intoQp.range}
    one_mem' := by
      show p.val ^ n • z 1 ∈ M.intoQp.range
      rw [z.one, smul_zero]
      exact zero_mem _
    mul_mem' := by
      rintro σ τ ⟨x,hx⟩ ⟨y,hy⟩
      refine ⟨x + M.ρ σ y, ?_⟩
      rw [z.mul,map_add,hx,intoQp_ρ,hy,map_nsmul,smul_add]
    inv_mem' := by
      rintro σ ⟨x,hx⟩
      refine ⟨-(M.ρ σ⁻¹ x), ?_⟩
      rw [z.inv,map_neg,intoQp_ρ,hx,map_nsmul,smul_neg] }
  have hm : Monotone U := by
    intro m n h σ hx
    obtain ⟨x,hx⟩ := hx
    refine ⟨p.val ^ (n-m) • x, ?_⟩
    rw [map_nsmul,hx, ← mul_smul, ← pow_add, Nat.sub_add_cancel h]
  obtain ⟨n,hn⟩ := cover_subgroups U hm (fun n =>
    M.closedEmbedding_intoQp.isClosed_range.preimage (z.continuous.const_smul _))
    (fun σ => M.intoQp_surj (z σ))
  let v : M.vpQ.Z1 := p.val ^ n • z
  have hh (σ) : ∃ x, M.intoQp x = v σ := hn σ
  choose f hf using hh
  have hc : Continuous f := by
    apply M.closedEmbedding_intoQp.isEmbedding.continuous_iff.mpr
    exact v.continuous.congr fun σ => (hf σ).symm
  refine ⟨Z1.mk f hc ?_, n, Z1.ext fun σ => (hf σ).symm⟩
  intro σ τ
  apply M.intoQp_injective
  rw [hf,map_add,hf,intoQp_ρ,hf,v.mul]

lemma vpZ1_apply (w : M.Z1) (σ : Γ) : M.vpZ1 w σ = M.intoQp (w σ) := rfl

lemma vpZ1_add (w u : M.Z1) : M.vpZ1 (w + u) = M.vpZ1 w + M.vpZ1 u :=
  Z1.ext fun σ => map_add M.intoQp (w σ) (u σ)

lemma vpZ1_smul (a : ℤ_[p]) (w : M.Z1) :
    M.vpZ1 (a • w) = (algebraMap ℤ_[p] ℚ_[p] a) • M.vpZ1 w := by
  ext σ
  rw [vpZ1_apply,Z1.smul_apply,map_smul,Z1.smul_apply,IsScalarTower.algebraMap_smul,vpZ1_apply]

end CRep

namespace GS

open CRep

lemma Gm.kummerCompletion_surjective (K : Type) [Field K] [CharZero K] (p : Nat.Primes) :
    Surjective ((Gm K).kummerCompletion p) := by
  have : Subsingleton (Gm K).galPts.H1 :=
    inferInstanceAs (Subsingleton (unitsRep K).H1)
  exact fun y => ((Gm K).kummerCompletion_exact p y).mp (Tate.ext fun _ => Subsingleton.elim ..)

variable {F : Type} [NontriviallyNormedField F] [LocalFld F] (G : GS F)
    [G.IsSemiAV] (p : Nat.Primes)

/-- All cocycles with class in the completed Kummer image lie in the
span of actual Kummer cocycles. -/
lemma mem_of_kummerCompletion (W : Submodule ℤ_[p] (G.TpRep p).Z1)
    (hk : ∀ x (z : (G.TpRep p).Z1), G.IsKummer p x z → z ∈ W)
    (z : (G.TpRep p).Z1) (hz : H1.mk z ∈ (G.kummerCompletion p).range) :
    z ∈ W := by
  let S := (W.map H1.mk).comap (G.kummerCompletion p)
  have hc : IsClosed (S : Set (PadicCompletion p (G.pts F))) := by
    have := G.fg_completion_pts p
    have := Module.Finite.compactSpace ℤ_[p] S
    exact (isCompact_iff_compactSpace.mpr this).isClosed
  obtain ⟨x,hx⟩ := hz
  have hs : x ∈ S := by
    refine PadicCompletion.denseRange_of.induction_on x hc fun y => ?_
    show G.kummerCompletion p (PadicCompletion.of p y) ∈ W.map H1.mk
    rw [G.kummerCompletion_of]
    obtain ⟨w,hw⟩ := H1.mk_surjective (G.kummer p y)
    exact ⟨w,hk y w ((G.kummer_eq_mk_iff ..).mp hw.symm), hw⟩
  obtain ⟨w,hw,he⟩ : G.kummerCompletion p x ∈ W.map H1.mk := hs
  have : z - w ∈ W := hk 0 _ ((G.kummer_eq_mk_iff ..).mp (by
    rw [map_sub,he,hx,sub_self,map_zero]))
  simpa only [sub_add_cancel] using W.add_mem this hw

/-- Induction for a Gm-valued Tate cocycle. The base case need
only include rational images of Kummer cocycles for actual points
(including the point 1, accounting for coboundaries). -/
theorem Gm.induction_vp
    (P : ((Gm F).VpRep p).Z1 → Prop)
    (kummer : ∀ x (z : ((Gm F).TpRep p).Z1),
      (Gm F).IsKummer p x z → P (((Gm F).TpRep p).vpZ1 z))
    (add : ∀ z w, P z → P w → P (z + w))
    (smul : ∀ (a : ℚ_[p]) z, P z → P (a • z))
    (z : ((Gm F).VpRep p).Z1) : P z := by
  let M := (Gm F).TpRep p
  let W : Submodule ℤ_[p] M.Z1 := {
    carrier := {z | P (M.vpZ1 z)}
    zero_mem' := kummer 0 0 (((Gm F).kummer_eq_mk_iff ..).mp (by rw [map_zero,map_zero]))
    add_mem' := fun {x y} hx hy => by
      show P (M.vpZ1 _)
      rw [vpZ1_add]
      exact add _ _ hx hy
    smul_mem' := fun a x hx => by
      show P (M.vpZ1 _)
      rw [vpZ1_smul]
      exact smul _ _ hx }
  obtain ⟨w,n,hw⟩ := M.exists_vpZ1 z
  have hw' : P (M.vpZ1 w) :=
    (Gm F).mem_of_kummerCompletion p W kummer w
      (Gm.kummerCompletion_surjective F p _)
  rw [← hw, ← Nat.cast_smul_eq_nsmul ℚ_[p]] at hw'
  have h : (↑(p.val ^ n) : ℚ_[p]) ≠ 0 := by exact_mod_cast pow_ne_zero n p.prop.ne_zero
  exact (inv_smul_smul₀ h z) ▸ smul _ _ hw'

end GS
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
