module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Chart
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.BaseExtension
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Res
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Filtered
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.DPotential
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Travel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.KummerLoc
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PadicLog
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LieBC
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Descent

/-!
# Comparison under finite extension
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Module
namespace BSD.Common

open scoped TensorProduct BSD.ModuleTop

variable {p : Nat.Primes}

namespace Hodge

variable {K : Base p} {V : CRep ℚ_[p] (GalAbs K)}

attribute [local instance] D.drFinite

lemma tangent_finrank [Module.Finite ℚ_[p] V] :
    finrank K (Tangent K V) = finrank K (DR K V) - finrank K (DR.fil K V 0) := by
  have : (Tangent.mk K V).ker = DR.fil K V 0 :=
    Submodule.ext (fun x => Tangent.mk_eq_zero K x)
  rw [← (Tangent.mk K V).finrank_range_add_finrank_ker,
    LinearMap.range_eq_top.mpr (Tangent.mk_surjective K V), finrank_top,
    this, Nat.add_sub_cancel]

lemma IsDR.tangent_res (h : IsDR K V) (L : Base p) (hL : K ≤ L) :
    finrank K (Tangent K V) = finrank L (Tangent L (V.res (K.res L hL))) := by
  have := h.finite
  obtain ⟨b,w,hb⟩ := DR.adapted_exists (K := K) (V := V) (Fintype.card_fin _).symm
  rw [tangent_finrank,tangent_finrank,finrank_eq_card_basis b,
    finrank_eq_card_basis (h.resBasis b L hL), ← neg_zero, hb.finrank_fil,
    (hb.res h L hL).finrank_fil]

public lemma ReadsLog.mk_regular {b : Periods p V} {d : DR K V}
    (h : ReadsLog K V b (Tangent.mk K V d)) :
    b + d.val ∈ Periods.fil p V 0 := by
  obtain ⟨x,hx,hb⟩ := h
  rw [← sub_eq_zero, ← map_sub,Tangent.mk_eq_zero,DR.mem_fil,D.val_sub] at hx
  simpa only [add_sub_assoc,sub_sub_cancel] using Submodule.sub_mem _ hb hx

end Hodge

open Hodge

namespace GS
variable (K L : Base p) [NormedAlgebra K L] [IsScalarTower K L (PadicAlgCl p)]
    (Y : GS K) [Y.IsSemiAV]

local notation "V" => Y.VpRep p
local notation "Z" => Y.bc (algebraMap K L)

/-- Tate-module transport along a change of local base. -/
@[expose] public def moveVp : (V).res (K.res L (K.le L)) ≅ (Z).VpRep p :=
  let e := Y.resVpRep p (K.prolong L)
  { hom := ⟨e.hom.hom, by
      rw [← K.restrict_prolong L]
      exact e.hom.comm, e.hom.cont⟩
    inv := ⟨e.inv.hom, by
      rw [← K.restrict_prolong L]
      exact e.inv.comm, e.inv.cont⟩
    hom_inv_id := CRep.hom_ext fun x =>
      LinearMap.congr_fun (congrArg CRep.Hom.hom e.hom_inv_id) x
    inv_hom_id := CRep.hom_ext fun x =>
      LinearMap.congr_fun (congrArg CRep.Hom.hom e.inv_hom_id) x }

/-- First half of comparison: the representation, and the
dimension bound needed for chart construction. -/
public structure ComparisonBounds : Prop where
  isPotST : IsPotST K V
  weights : Weights K V 0 1
  dim : finrank K (Tangent K V) ≤ finrank K Y.Lie

public lemma bounds_descent (h : ComparisonBounds L Z) :
    ComparisonBounds K Y := by
  let e := Y.moveVp K L
  have hp := (h.isPotST.iso e.symm).of_res
  refine ⟨hp, (h.weights.of_iso e.symm).of_res, ?_⟩
  rw [hp.dr.tangent_res L (K.le L), (Tangent.mapIso L e).finrank_eq,
    ← Y.finrank_lie_bc (algebraMap K L)]
  exact h.dim

local notation "W" => VpRep Z p
public lemma transport_dim (h : IsDR K V) (hd : finrank K (Tangent K V) ≤ finrank K Y.Lie) :
    IsDR L W ∧ finrank L (Tangent L W) ≤ finrank L (Z).Lie := by
  refine ⟨(h.res L _).iso (Y.moveVp K L),?_⟩
  rw [h.tangent_res L (K.le L), (Tangent.mapIso L (Y.moveVp K L)).finrank_eq,
    ← Y.finrank_lie_bc (algebraMap K L)] at hd
  exact hd

local notation "res" => K.res L (K.le L)
local notation "𝜇" => Iso.hom (Y.moveVp K L)
local notation "↑₁" t:max => (1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] t

lemma move_c {x c} (hc : Y.IsKummer p x c) :
    ∃ z, (Z).IsKummer p (Y.extend K L x) z ∧
      ∀ g : GalAbs L, 𝜇 (↑₁ (c (res g))) = ↑₁ (z g) := by
  refine ⟨_, (Y.isKummerLoc_iff ..).mp (hc.loc (K.prolong L)), fun g => ?_⟩
  rw [K.restrict_prolong]
  rfl

lemma mul_c {x c} (hc : Y.IsKummer p x c) (g j) :
    (↑₁ (c (g * j))) = (V).ρ g (↑₁ (c j)) + ↑₁ (c g) := by
  obtain ⟨z,hz,_⟩ := (Y.isKummer_iff p _ _).mp hc
  rw [← hz, ← hz, ← hz, z.mul, TensorProduct.tmul_add, add_comm]
  rfl

public lemma st_descent (h : ∀ x c, (Z).IsKummer p x c →
    HasPrimitive .st L ((Z).VpRep p) (fun g => (1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] c g)) :
    ∀ x c, Y.IsKummer p x c →
      HasPrimitive .st K V (fun g => (1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] c g) := by
  intro x c hc
  apply descent_st (K.le L) _ (Y.mul_c K hc)
  obtain ⟨z,hz,he⟩ := Y.move_c K L hc
  convert (h _ _ hz).map (Y.moveVp K L).inv using 1
  funext g
  rw [← he, ← LinearMap.comp_apply, ← CRep.hom_comp,Iso.hom_inv_id]
  rfl

public lemma log_descent (hd : IsDR K V)
    (h : IsDR L W → ∀ (x : (Z).bounded) c, (Z).IsKummer p x.val c →
      ∃ t, HasLog L W (fun g => ↑₁ (c g)) t)
    (x : Y.bounded) c (hc : Y.IsKummer p x.val c) :
    ∃ t, HasLog K V (fun g => ↑₁ (c g)) t := by
  apply descent_log hd (K.le L) _ (Y.mul_c K hc)
  obtain ⟨z,hz,he⟩ := Y.move_c K L hc
  obtain ⟨t,ht⟩ := h ((hd.res L _).iso (Y.moveVp K L))
    (Y.boundedBaseChange _ (continuous_algebraMap K L) x) _ hz
  refine ⟨Tangent.map L (Y.moveVp K L).inv t, ?_⟩
  convert ht.map (Y.moveVp K L).inv using 1
  funext g
  rw [← he, ← LinearMap.comp_apply, ← CRep.hom_comp,Iso.hom_inv_id]
  rfl

/-- Transport of de Rham vectors. -/
@[expose] public def moveDR : DR K V →ₛₗ[algebraMap K L] DR L W where
  toFun d := DR.map L 𝜇 (D.res .dr K V L (K.le L) d)
  map_add' _ _ := by rw [map_add,map_add]
  map_smul' c d := by
    rw [← map_smul]
    congr 1
    refine D.ext (Periods.ext fun l => ?_)
    change c • d.val l = algebraMap K L c • d.val l
    rw [IsScalarTower.algebraMap_smul]

local notation "r" => Y.moveDR K L

lemma mk_move_inj {d d'}
    (h : Tangent.mk L W (r d) = Tangent.mk L W (r d')) :
    Tangent.mk K V d = Tangent.mk K V d' := by
  rw [← sub_eq_zero, ← map_sub,Tangent.mk_eq_zero]
  rw [← sub_eq_zero, ← map_sub, ← map_sub] at h
  change Tangent.mk L W (DR.map L 𝜇 (D.res .dr K V L (K.le L) (d-d'))) = 0 at h
  rw [← Tangent.map_mk, show Tangent.map L 𝜇 = (Tangent.mapIso L (Y.moveVp K L)).toLinearMap from rfl,
    LinearEquiv.coe_coe, EmbeddingLike.map_eq_zero_iff, Tangent.mk_eq_zero] at h
  exact h

lemma move_log {c : GalAbs K → V} {d} (h : HasLog K V c (Tangent.mk K V d)) :
    HasLog L W (fun g => 𝜇 (c (res g))) (Tangent.mk L W (r d)) := by
  change HasLog L W _ (Tangent.mk L W (DR.map L 𝜇 (D.res .dr K V L (K.le L) d)))
  rw [← Tangent.map_mk]
  refine HasLog.map (K := L) («V» := (V).res (K.res L (K.le L))) (c := fun g => c (res g)) ?_ 𝜇
  obtain ⟨b,hb,hf,hr⟩ := h
  exact ⟨_, ⟨hb.coeff, fun g => by rw [Periods.gal_res]; exact hb.coboundary _⟩,hf,
    _,rfl,hr.mk_regular⟩

/-- Forward chart equation. -/
@[expose] public def Fits (J : Y.Lie → Tangent K V) : Prop :=
  ∀ (y : Y.bounded) c, Y.IsKummer p y.val c →
    HasLog K V (fun g => ↑₁ (c g)) (J (Y.padicLog y))

variable (hn : NoCrisFixed L ((Y.bc (algebraMap K L)).VpRep p))
    (J : Y.Lie →+ Tangent K (Y.VpRep p)) (hJ : Y.Fits K J)
include hn hJ

/-- Base-change compatibility. -/
public lemma move_fit (J' : (Z).Lie →+ Tangent L W) (hJ' : (Z).Fits L J')
    {v d} (h : Tangent.mk K V d = J v) :
    Tangent.mk L W (r d) = J' (Y.lieBaseChange (algebraMap K L) v) := by
  have hp : ‖(p : K)‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] K),norm_algebraMap']; exact Padic.norm_p_lt_one
  obtain ⟨n,y,hy⟩ := (Y.eventually_exists_padicLog p hp v).exists
  obtain ⟨c,hc⟩ := Y.exists_isKummer p y.val
  obtain ⟨z,hz,he⟩ := Y.move_c K L hc
  have h1 := hJ y c hc
  have h2 := hJ' (Y.boundedBaseChange _ (continuous_algebraMap K L) y) z hz
  rw [hy,map_nsmul, ← h, ← map_nsmul] at h1
  have h3 := Y.move_log K L h1
  rw [funext he] at h3
  have h4 := h3.unique h2 hn
  rw [padicLog_boundedBaseChange,hy,map_nsmul,map_nsmul,map_nsmul,map_nsmul,
    ← Nat.cast_smul_eq_nsmul L, ← Nat.cast_smul_eq_nsmul L] at h4
  exact smul_right_injective _ (by simp [p.prop.ne_zero]) h4

public lemma scale_via (J' : (Z).Lie →ₗ[L] Tangent L W) (hJ' : (Z).Fits L J')
    (z : K) (v : Y.Lie) :
    J (z • v) = z • J v := by
  obtain ⟨d,hd⟩ := Tangent.mk_surjective K V (J v)
  obtain ⟨e,he⟩ := Tangent.mk_surjective K V (J (z • v))
  have h1 := Y.move_fit K L hn J hJ J'.toAddMonoidHom hJ' hd
  have h2 := Y.move_fit K L hn J hJ J'.toAddMonoidHom hJ' he
  rw [← hd, ← he, ← map_smul]
  apply Y.mk_move_inj K L
  rw [h2, LinearMap.map_smulₛₗ, (r).map_smulₛₗ,map_smul (Tangent.mk L W),h1]
  exact J'.map_smul _ _

end GS
end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
