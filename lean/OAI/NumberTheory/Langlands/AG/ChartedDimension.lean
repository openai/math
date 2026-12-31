module

public import OAI.NumberTheory.Langlands.AG.DimAPI
public import OAI.NumberTheory.Langlands.AG.DimensionAtlas
import OAI.NumberTheory.Langlands.AG.PerfectionScheme
import OAI.NumberTheory.Langlands.AG.Fibers
import OAI.NumberTheory.Langlands.AG.FiniteType
import OAI.NumberTheory.Langlands.AG.DimensionBasic
import OAI.NumberTheory.Langlands.AG.Finite
import OAI.NumberTheory.Langlands.AG.Immersion

/-!
# Charted dimension via atlas
-/

public section

namespace OAI.NumberTheory.Langlands.AG

open _root_.CategoryTheory Space TopologicalSpace

lemma perfection_proj_lfe {k : Type} [CommRing k] (p : ℕ)
    [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
    (X : Space k) [IsScheme X] :
    LocallyFiniteExpansion (perfection.proj p X) := by
  refine TargetLocal.of_chart LocallyFiniteExpansion (relZariski _)
    (fun A s hs => BaseStable.factor LocallyFiniteExpansion
      (OpenImm.cartesian p hs) ?_ (pb.isPullback _ _) (𝟙 _) (Category.id_comp _))
  have hc : UniversallyClosed (perfection.proj p (Spec A)) :=
    fun _ _ _ _ _ sq => ((PerfectEquiv.proj p _).base sq).isHomeomorph.isClosedMap
  exact (hc.integralMap (((IsAffine.spec _).perfection p).affine (IsAffine.spec _) _)
    ).locallyFiniteExpansion

variable {k : Type} [Field k] {X : Space k}

lemma PerfectQP.locallyFiniteExpansion (h : PerfectQP X) : LocallyFiniteExpansion (toPt X) := by
  obtain ⟨p, hp, hc, hk, Y, hY, ⟨e⟩⟩ := h
  exact Locally.comp (BaseStable.of_iso LocallyFiniteExpansion e.hom)
    ((perfection_proj_lfe p Y).comp (LocallyFiniteType.locallyFiniteExpansion
      (QP.finiteType Y).locallyFiniteType))

variable [ChartedAPI k]

private lemma noeth (h : PerfectQP X) : NoetherianSpace X.Pt := by
  refine (noetherianSpace_iff_opens _).mpr (fun s => ?_)
  have := (h.openImm (openImm_onSet s.isOpen)).qcSepScheme
  rw [← range_ptMap_onSet (s : Set X.Pt)]
  exact isCompact_range (continuous_ptMap _)

lemma Charted.hasDimAtlas (h : Charted X) : HasDimAtlas X := by
  obtain ⟨U, a, ha, hs⟩ := h.atlas
  exact ⟨U, a, .of_relation ha.domain.locallyFiniteExpansion ha.etale hs
    (noeth (ha.domain.pb ha.domain h a a))⟩

private lemma dimLE (h : Charted X) : ∃ n, DimLE X n := by
  have h := h.hasDimAtlas.dim_lt_top
  unfold DimLE
  generalize dim X = d at *
  cases d with
  | bot => exact ⟨0, bot_le⟩
  | coe d =>
    have hd : d < ⊤ := WithBot.coe_lt_coe.mp h
    exact ⟨(d.toNat : ℕ), WithBot.coe_le_coe.mpr (ENat.natCast_toNat hd.ne).ge⟩

lemma chartDimAPI : ChartDimAPI k where
  Charted_noetherian hx := hx.hasDimAtlas.noetherian
  Charted_t0 hx := hx.hasDimAtlas.t0
  Charted_quasiSober hx := hx.hasDimAtlas.quasiSober
  Charted_exists_dimLE hx := dimLE hx
  Charted_finite_hasDim hx := hx.hasDimAtlas.finite_hasDim
  Charted_dimCl_map_le hx hy := hx.hasDimAtlas.dimCl_map_le hy.hasDimAtlas
  Charted_dimCl_etale hx hy := hx.hasDimAtlas.dimCl_etale hy.hasDimAtlas
  Charted_dimCl_immersion hx hy _ hf x :=
    le_antisymm (hx.hasDimAtlas.dimCl_map_le hy.hasDimAtlas _ x)
      (dimCl_le_of_inducing hf.pt.isInducing x)
  Charted_min_etale hx hy := hx.hasDimAtlas.isMin_etale hy.hasDimAtlas
  Charted_dimLE_etale hx hy _ hf _ hd :=
    dim_le_iff.mpr (fun x => by
      rw [← hx.hasDimAtlas.dimCl_etale hy.hasDimAtlas hf]
      exact dim_le_iff.mp hd _)
  Charted_dimLE_immersion _ _ _ hf _ hd :=
    dim_le_iff.mpr (fun x => (WithBot.coe_le_coe.mpr (dimCl_le_of_inducing hf.pt.isInducing x)).trans
      (dim_le_iff.mp hd _))
  Charted_dimLE_dense hx hy _ hf _ hd := by
    refine dim_le_iff.mpr (fun y => ?_)
    obtain ⟨x, he⟩ := hx.hasDimAtlas.dense_lift hf y
    have h := (dimCl_le he).trans (hx.hasDimAtlas.dimCl_map_le hy.hasDimAtlas _ _)
    exact (WithBot.coe_le_coe.mpr h).trans (dim_le_iff.mp hd _)
  Charted_lift_hasDim hx hy f _ hd x he :=
    le_antisymm (dim_le_iff.mp hd _)
      (he.ge.trans (WithBot.coe_le_coe.mpr (hx.hasDimAtlas.dimCl_map_le hy.hasDimAtlas f x)))
  Charted_hits_dense hx hy _ hf _ hd y he := by
    obtain ⟨x, hx⟩ := hx.hasDimAtlas.dense_lift hf y
    exact ⟨x, hy.hasDimAtlas.top_unique hd hx he⟩
  closed_immersion h := h.immersion
  injective_pt h := h.pt.injective
  mono h := h.mono

end OAI.NumberTheory.Langlands.AG
