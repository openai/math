module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Chart
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.StandardTori
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.KummerDimension
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.KummerRes
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Open
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Cartier
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Hodge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SmoothExact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.ST
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateProduct
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.DResults
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.TangentExact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.PolarizationIsogeny
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.NatHom.IsIsogeny.Isogeny
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.DimFormula
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Bounded

/-!
# Semi-abelian comparison

Extend the abelian de Rham result by Cartier duality. First apply
`GS.chart_of_dim` to the dual abelian variety, giving crystalline
primitives for the Kummer cocycles in Cartier duality. Hence the
Galois representation dual (to cyclotomic line) of semi-abelian
homology is potentially semistable; dualizing again gives the
assertion for homology itself. Filtration follows from strict
exactness (in the split case; generally we descend from a finite
extension with split torus). Now apply `GS.chart_of_dim` to the semi-abelian variety.

In the split case the same method gives crystallinity if abelian part crystalline.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Function Module
open scoped BSD.ModuleTop TensorProduct

variable {p : Nat.Primes} {K : Hodge.Base p}

namespace Hodge

variable {V L : CRep ℚ_[p] (GalAbs K)}
  [Module.Finite ℚ_[p] V] [IsModuleTopology ℚ_[p] V]
  [Module.Finite ℚ_[p] L] [IsModuleTopology ℚ_[p] L]

lemma bidual_iso (hd : finrank ℚ_[p] L = 1) :
    Nonempty ((((V.linHom L).dual).tensor L) ≅ V) := by
  let e : ((V.linHom L).dual.tensor L) ≅ (V.linHom L).linHom L :=
    CRep.isoOfRepEquiv (.dualTensorHom ..)
  let f : V →ₗ[ℚ_[p]] (V →ₗ[ℚ_[p]] L) →ₗ[ℚ_[p]] L := LinearMap.applyₗ
  have hi : Injective f := by
    have := nontrivial_of_finrank_pos (hd.symm ▸ Nat.zero_lt_one)
    obtain ⟨x,hx⟩ := exists_ne (0 : L)
    refine (injective_iff_map_eq_zero f).mpr fun v hv => ?_
    by_contra h
    obtain ⟨l,hl⟩ := Projective.exists_dual_eq_one ℚ_[p] h
    have : l v • x = 0 := LinearMap.congr_fun hv (LinearMap.smulRight l x)
    rw [hl,one_smul] at this
    exact hx this
  have hs : Surjective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
      rw [finrank_linearMap,finrank_linearMap,hd,mul_one,mul_one])).mp hi
  refine ⟨e ≪≫ (CRep.isoOfRepEquiv (.ofLinearEquiv (.ofBijective f ⟨hi,hs⟩) ?_)).symm⟩
  intro g v
  apply LinearMap.ext; intro l
  change l (V.ρ g v) = L.ρ g (L.ρ g⁻¹ (l (V.ρ g⁻¹⁻¹ v)))
  rw [inv_inv, ← End.mul_apply, ← map_mul, mul_inv_cancel, map_one]
  rfl

lemma of_linHom (hd : finrank ℚ_[p] L = 1)
    (hc : IsCris K L) {P : Prop}
    (h : IsPotST K (V.linHom L) ∧ (P → IsCris K (V.linHom L))) :
    IsPotST K V ∧ (P → IsCris K V) := by
  obtain ⟨e⟩ := bidual_iso (V := V) hd
  exact ⟨(h.1.dual.tensor hc.isPotST).iso e, fun hp => ((h.2 hp).dual.tensor hc).iso e⟩

end Hodge
open Hodge

namespace AV
variable (A : AV K)

lemma dim_ok : finrank K (Tangent K (A.VpRep p)) ≤ finrank K A.Lie :=
  ((A.finrank_tangent K).trans A.toGS.finrank_lie.symm).le

lemma kummer_primitive (y c) (h : A.IsKummer p y c) :
    HasPrimitive .cris K (A.VpRep p) (fun g => (1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] c g) := by
  obtain ⟨_,hc⟩ := (A.chart_of_dim K (A.isDR K) A.dim_ok).2
  exact (hc ⟨y,by rw [GS.bounded_eq_top_of_isAV]; trivial⟩ c h).hasPrimitive

lemma isCris_dual (h : IsCris K (A.VpRep p)) : IsCris K (A.dual.VpRep p) := by
  obtain ⟨f,hf⟩ := A.isogenous_dual
  exact h.iso (CRep.isoOfRepEquiv (hf.equivVp p))

end AV

namespace GS

variable {ι : Type} [Fintype ι] {Y : GS K} [Y.IsSplitSemiAV]
    {A : AV K} {i : splitTorus K ι ⟶ Y} {j : Y ⟶ A.toGS}

lemma cartier_periods (h : SmoothExact i j) : IsPotST K (Y.VpRep p) ∧
    (IsCris K (A.VpRep p) → IsCris K (Y.VpRep p)) := by
  classical
  let L := (Gm K).VpRep p
  have hc : IsCris K L := (tate_isCris_weights fun g =>
    LinearMap.ext (Gm.ρV_cyc g)).1
  apply of_linHom Gm.finrank_Vp hc
  let X := (Y.VpRep p).linHom L
  obtain ⟨f,π,he,hπ⟩ := A.cartier_vp p h (.refl L)
  let b := Pi.basisFun ℚ_[p] ι
  have hp : ∀ x ∈ Set.range b, ∃ z c, π z = x ∧
      (∀ g, X.ρ g z - z = f (c g)) ∧ HasPrimitive .cris K (A.dual.VpRep p) c := by
    rintro _ ⟨k,rfl⟩
    obtain ⟨y,c,z,hc,e,hz⟩ := hπ k
    exact ⟨z,_, e.trans (Pi.basisFun_apply ..).symm, hz, A.dual.kummer_primitive y c hc⟩
  refine ⟨(A.dual.isPotST K).extension f π.hom he.exact.linearMap_ker_eq.le b.span_eq ?_,
    fun hA => (A.isCris_dual hA).extension f π.hom he.exact.linearMap_ker_eq.le b.span_eq hp⟩
  intro x hx
  obtain ⟨z,c,e,hz,hc⟩ := hp x hx
  exact ⟨z,c,e,hz,hc.st⟩

lemma torus_bounds :
    let T := splitTorus K ι
    Weights K (T.VpRep p) 0 1 ∧ finrank K (Tangent K (T.VpRep p)) ≤ T.dim := by
  intro T
  obtain ⟨hc,hw⟩ := tate_isCris_weights (V := T.VpRep p) fun g => LinearMap.ext fun x => by
    refine (splitTorus_rho K ι g x).trans ?_
    rw [chiQp_apply,K.iota_cyc]; rfl
  refine ⟨⟨hw.1,bot_unique ((DR.fil_anti K _ ?_).trans hw.2.le)⟩,?_⟩
  · decide
  refine (LinearMap.finrank_le_finrank_of_surjective (Tangent.mk_surjective K _)).trans ?_
  apply hc.isPotST.isDR.finrank_eq.le.trans
  exact ((piVp p (fun _ : ι => Gm K)).finrank_eq.trans (by
    rw [finrank_pi_fintype]
    simp only [Gm.finrank_Vp]; simp [T])).le

local instance {V : CRep ℚ_[p] (GalAbs K)} [Module.Finite ℚ_[p] V] :
    Module.Finite K (Tangent K V) := .of_surjective _ (Tangent.mk_surjective K V)

lemma tangent_bounds (h : SmoothExact i j) (hdr : IsDR K (Y.VpRep p)) :
    Weights K (Y.VpRep p) 0 1 ∧ finrank K (Tangent K (Y.VpRep p)) ≤ finrank K Y.Lie := by
  have e := h.strictSES_onVpRep p
  refine ⟨Weights.extension hdr e.injective e.exact e.surjective
    torus_bounds.1 (A.weights K), ?_⟩
  rw [Y.finrank_lie,h.dim,
    ← (Tangent.map K (j.onVpRep p)).finrank_range_add_finrank_ker,
    LinearMap.range_eq_top.mpr (Tangent.map_surjective hdr e.surjective),finrank_top,
    (Tangent.map_exact hdr e.injective e.exact e.surjective).linearMap_ker_eq,
    LinearMap.finrank_range_of_inj (Tangent.map_injective e.injective), add_comm]
  exact add_le_add torus_bounds.2 (A.finrank_tangent K).le

public theorem cartier_isCris (h : SmoothExact i j) :
    IsCris K (A.VpRep p) → IsCris K (Y.VpRep p) :=
  (cartier_periods h).2

lemma bounds_split (K : Base p) (Y : GS K) [Y.IsSplitSemiAV] :
    ComparisonBounds K Y := by
  obtain ⟨_,_,_,_,h⟩ := Y.exists_standard_extension
  have hp := (cartier_periods h).1
  obtain ⟨hw,hb⟩ := tangent_bounds h hp.isDR
  exact ⟨hp,hw,hb⟩

end GS

namespace GS

variable (K : Base p) (Y : GS K) [Y.IsSemiAV]

lemma bounds : ComparisonBounds K Y := by
  apply Y.with_split
  intro L _ _ _
  exact Y.bounds_descent K L (bounds_split L _)

lemma chart : NoCrisFixed K (Y.VpRep p) ∧ ∃ F, Y.IsLieChart K F :=
  have h := Y.bounds K
  Y.chart_of_dim K h.isPotST.isDR h.dim

public theorem comparisonImpl : LieComparison K Y := by
  have h := Y.bounds K
  refine ⟨h.isPotST, h.isPotST.isDR, h.weights, (Y.chart K).1, (Y.chart K).2, ?_⟩
  apply Y.with_split
  intro L _ _ _
  obtain ⟨_,F,hF⟩ := (Y.bc (algebraMap K L)).chart L
  exact Y.st_descent K L hF.hasPrimitive_st

end GS
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
