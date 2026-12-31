module

public import OAI.NumberTheory.Langlands.AG.Mass.MassLine
import OAI.NumberTheory.Langlands.AG.Space.Gamma
import OAI.NumberTheory.Langlands.AG.PerfectionPoint
import OAI.NumberTheory.Langlands.PerfectionPullback
import OAI.NumberTheory.Langlands.AG.PerfectionScheme
import OAI.NumberTheory.Langlands.AG.Noetherian
import OAI.NumberTheory.Langlands.AG.Spectral
import OAI.NumberTheory.Langlands.AG.QC.Sec.FunctionLocus

/-!
# Isolated images via principal cuts
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.AG.Mass

open _root_.CategoryTheory Space

open TopologicalSpace

variable {k : Type} [Field k]
variable {X Y Z : Space k}
variable [ChowBM k] [Biv (Space k)] [ChowModelAPI k] [CycleAPI k]
variable [Orientation k] [FlatAPI k] [ChernAPI k] [EulerAPI k] [LineCutAPI k]
variable [Good (pt k)]

open QC

set_option backward.isDefEq.respectTransparency.types false in
private lemma tracks_spec (A : CommAlgCat.{0} k) [Good (Spec A)] [NoetherianSpace (Spec A).Pt]
    (z : pt k ⟶ Spec A) : TracksAt z := by
  have := pt_quasiSober (Spec A)
  refine of_sep z (fun a h => ?_)
  generalize hb : bpt z = b at *
  obtain ⟨q,rfl⟩ := (ptSpec A).symm.surjective a
  obtain ⟨p,rfl⟩ := (ptSpec A).symm.surjective b
  have hn : ¬ p.asIdeal ≤ q.asIdeal := fun e =>
    h (((PrimeSpectrum.le_iff_specializes _ _).mp (show p ≤ q from e)).map (ptSpec A).symm.continuous)
  obtain ⟨r,rp,rq⟩ := Set.not_subset.mp hn
  refine ⟨readFunctions (𝟙 _) r, ?_⟩
  simp only [Sec.zeroSet_eq, ptSpec_symm_apply, Set.mem_compl_iff,
    Sec.point_mem_nonvanishing_function, not_not]
  exact ⟨rq,rp⟩

private lemma tracks_scheme [Good Y] [IsScheme Y] [NoetherianSpace Y.Pt]
    (z : pt k ⟶ Y) : TracksAt z := by
  obtain ⟨c,hc⟩ := Chart.cover (bpt z)
  have i := c.openImm
  have := i.bsmooth.rep.source
  have := i.pt.isInducing.noetherianSpace
  obtain ⟨b,rfl⟩ := i.exists_lift z (by rintro _ ⟨x,rfl⟩; rw [eq_basePt x,c.range_ptMap]; exact hc)
  exact transfer _ _ i.isOpenMap
    (fun _ => (i.base (pb.isPullback ..).flip).injective) (tracks_spec _ _)

variable (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]

include p

private lemma tracks_good [Good Y] (z : pt k ⟶ Y) : TracksAt z := by
  obtain ⟨T,q,m,e⟩ := good_model p Y
  have : NoetherianScheme (pt k) := (OpenImm.of_isIso (ptIso k).hom).noetherian
  have := (QP.finiteType T).noetherian
  have := (PerfectEquiv.proj p T).isHomeomorph.isInducing.noetherianSpace
  have : Good T := ChowModelAPI.qp_good _
  have : Good (T.perfection p) := ChowModelAPI.good_perfection T
  have : PerfectRing (baseAlg k) p := inferInstanceAs (PerfectRing k p)
  obtain ⟨b,hb⟩ := (e (baseAlg k)).2 (((ptIso k).inv ≫ z).app (𝟙 _))
  have w : ((ptIso k).hom ≫ ofPoint b) ≫ m = z := by
    rw [Category.assoc, ofPoint_comp, hb, ofPoint_app_id, Iso.hom_inv_id_assoc]
  rw [← w]
  exact transfer _ _ e.isHomeomorph.isOpenMap
    (fun _ => (e.base (pb.isPullback ..).flip).isHomeomorph.injective) (tracks_scheme _)

theorem localDegreeAPI : LocalDegreeAPI k := by
  apply proof
  intro _ _ _ _ _ α x
  exact tracks_good p _ _ α x rfl

end OAI.NumberTheory.Langlands.AG.Mass
