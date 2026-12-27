module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.GeoMap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Ambient.Sound
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.DRegular
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.KummerGeo
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.GeoMap.DRExpansion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Finite

/-!
# De Rham on all conjugates
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Ambient

open _root_.CategoryTheory CategoryTheory P4 Pool Log Module

open Hodge
variable {p : Nat.Primes} (L : Base p)


def deRham : Sound L where
  space X _ := ModuleCat.of L (DR L (X.VpRep p))
  map f := f.onDR L
  id X _ x := by
    have h : NatHom.onVpRep p (𝟙 X) = 𝟙 _ :=
      CRep.hom_ext (LinearMap.congr_fun (onVp_id ..))
    unfold NatHom.onDR; rw [h]; rfl
  comp f g x := by
    have h : (f ≫ g).onVpRep p = f.onVpRep p ≫ g.onVpRep p :=
      CRep.hom_ext (LinearMap.congr_fun (onVp_comp ..))
    unfold NatHom.onDR; rw [h]; rfl
  kernel h := ⟨injective_onDR L _ (h _).1,
    exact_onDR L _ _ (h _).1 (h _).2⟩
  period X _ := (X.lieChart L).toLinearMap.comp (Tangent.mk L _)
  natural f x := lieChart_onDR ..

variable (V : GS ℚ) [V.IsSplitSemiAV]

def changeD : DR L ((V.cof.localRep p).V.res L.iota) ≃ₗ[L]
    (deRham L).space (V.bc (algebraMap ℚ L)) :=
  D.mapIso .dr L (V.vpCofIsoBase L)

def upD : V.primary.dR p →ₛₗ[algebraMap ℚ_[p] L] (deRham L).space (V.bc (algebraMap ℚ L)) where
  toFun x := changeD L V (D.resBase .dr L _ x)
  map_add' _ _ := by rw [map_add,map_add]
  map_smul' r x := by rw [map_smul (D.resBase ..),← map_smul (changeD ..) (algebraMap ℚ_[p] L r),algebraMap_smul]


lemma period_upD (x) :
    (deRham L).period _ (upD L V x) =
      V.lieExtendOver ℚ_[p] L (V.cofLieChart p (V.primary.tan p x)) := by
  rw [← V.cofLieChartOver_resBase]
  change (V.bc _).lieChart L
    (Tangent.mk L _ (DR.map L (V.vpCofIsoBase L).hom (D.resBase .dr L _ x))) =
    V.cofLieChartOver L (Tangent.resBase L _ (Tangent.mk (base p) _ x))
  rw [← Tangent.map_mk,Tangent.resBase_mk]
  rfl

lemma basis_upD {ι : Type*} (c : Basis ι ℚ_[p] (V.primary.dR p)) :
    ∃ b : Basis ι L ((deRham L).space (V.bc (algebraMap ℚ L))),
      ∀ i, b i = upD L V (c i) := by
  have h := V.cof_isDR p
  have := h.finite
  let W := (V.cof.localRep p).V.res L.iota
  have : Module.Finite ℚ_[p] W := h.finite
  let e : Basis ι (BDR p) (Periods p W) := h.comparison c
  have he (i) : e i = (D.resBase .dr L _ (c i)).val := h.comparison_apply c i
  let b := D.basisOfPeriods (k := .dr) (K := L) e
    (fun i => by rw [he]; exact (D.resBase .dr L _ (c i)).property)
  refine ⟨b.map (changeD L V),fun i => ?_⟩
  rw [Basis.map_apply]
  exact congrArg (changeD L V) (D.ext ((D.val_basisOfPeriods ..).trans (he i)))


variable {V} {W : GS ℚ} [W.IsSplitSemiAV]
    {K : Type} [Field K] [NumberField K]
    (j : K →ₐ[ℚ] AlgebraicClosure ℚ) (σ : K →ₐ[ℚ] L)

open Coeff.GeoMap

lemma extend_gal : ∃ g : GalAbs ℚ,
    L.ratProlong.comp (g.toAlgHom.comp j) =
      (IsScalarTower.toAlgHom ℚ L (AlgebraicClosure L)).comp σ := by
  have bij : Function.Bijective (fun f : K →ₐ[ℚ] AlgebraicClosure ℚ => L.ratProlong.comp f) :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ e => AlgHom.ext fun x => L.ratProlong.injective (DFunLike.congr_fun e x),
        by rw [AlgHom.card,AlgHom.card]⟩
  obtain ⟨f,hf⟩ := bij.surjective
    ((IsScalarTower.toAlgHom ℚ L (AlgebraicClosure L)).comp σ)
  obtain ⟨g,hg⟩ := lift_exists j f
  exact ⟨g,by rw [show g.toAlgHom.comp j = f from AlgHom.ext hg]; exact hf⟩

variable (f : V.HomOver W K)

lemma geo_defined : (f.mapOver j).geoCof.DefinedOver j := by
  intro g h e
  rw [NatHom.geoCof_conj,NatHom.geoCof_conj,NatHom.gal,NatHom.gal,
      NatHom.mapOver_mapOver,NatHom.mapOver_mapOver,
      show g.toAlgHom.comp j = h.toAlgHom.comp j from AlgHom.ext e]


lemma change_geo (u : V.HomOver W L) (x) :
    (deRham L).map u (changeD L V x) =
      changeD L W (DR.map L (u.geoBaseV L) x) := by
  change D.map .dr L (u.onVpRep p) (D.map _ _ (V.vpCofIsoBase L).hom x) =
    D.map .dr L (W.vpCofIsoBase L).hom (D.map _ _ (u.geoBaseV L) x)
  rw [← LinearMap.comp_apply,← LinearMap.comp_apply (D.map _ _ (W.vpCofIsoBase L).hom),
    ← D.map_comp,← D.map_comp,NatHom.geoBaseV,Category.assoc,Category.assoc,
    Iso.inv_hom_id,Category.comp_id]

lemma dr_formula {ι : Type*} [Fintype ι]
    {z : ι → K} {x : V.primary.dR p} {y : ι → W.primary.dR p}
    (h : (f.mapOver j).geoCof.DRFormula x (fun i => j (z i)) y) :
    (deRham L).map (f.mapOver σ) (upD L V x) =
      ∑ i, σ (z i) • upD L W (y i) := by
  change (deRham L).map _ (changeD L V (D.resBase _ _ _ x)) =
    ∑ i, σ (z i) • changeD L W (D.resBase _ _ _ (y i))
  rw [change_geo]
  simp only [← (changeD L W).map_smul, ← map_sum]
  refine congrArg (changeD L W) (D.ext ?_)
  obtain ⟨g,hg⟩ := extend_gal L j σ

  have hex : ((f.mapOver j).gal g).mapOver L.ratProlong =
      (f.mapOver σ).extendOver (AlgebraicClosure L) := by
    unfold NatHom.gal NatHom.extendOver
    rw [NatHom.mapOver_mapOver f,NatHom.mapOver_mapOver,NatHom.mapOver_mapOver,hg]
  rw [D.val_map,geoBaseV_eq L _ _ hex,D.val_sum]
  rw [DRFormula_iff_periods] at h
  refine (h g).trans (Finset.sum_congr rfl fun i _ => ?_)
  have a : L.ratProlong (g (j (z i))) = algebraMap L (AlgebraicClosure L) (σ (z i)) :=
    DFunLike.congr_fun hg (z i)
  have b : emb p (g (j (z i))) = algebraMap L (BDR p) (σ (z i)) := by
    change algebraMap (PadicAlgCl p) (BDR p) ((ratPlace p).prolong _) = _
    rw [← L.clos_ratProlong,a,L.clos.commutes,← IsScalarTower.algebraMap_apply]
  rw [D.val_smul,b,algebraMap_smul]
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Ambient
