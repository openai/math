module

public import OAI.NumberTheory.Langlands.BlochKato.ArtGeometry.Price
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Numerical
public import OAI.NumberTheory.Langlands.AG.AmpleAPI
import OAI.NumberTheory.Langlands.PerfModuleSmooth
import OAI.NumberTheory.Langlands.AG.QC.FreeRank
import OAI.NumberTheory.Langlands.AG.QC.FiniteSES
import OAI.NumberTheory.Langlands.AG.QC.BShortScheme
import OAI.NumberTheory.Langlands.AG.QCFlat
import OAI.NumberTheory.Langlands.AG.BundleDesc
import OAI.NumberTheory.Langlands.AG.Smooth
import OAI.NumberTheory.Langlands.AG.ChartFin
import OAI.NumberTheory.Langlands.AG.ExactAPI
import OAI.NumberTheory.Langlands.AG.BundTensor
import OAI.NumberTheory.Langlands.AG.QC.Twist
import OAI.NumberTheory.Langlands.AG.QC.TensorExact

/-!
# Constructing bundle resolutions

Use the resolution property of ample lines (twist-generated), and
bounded syzygy length on smooth affines. Constant rank is available
as we start on modules supported in positive codimension.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.ArtGeometry

open _root_.CategoryTheory AG Space AlgebraicGeometry.Langlands.EtaleTheory HTheory

set_option autoImplicit false

open QC Limits
variable {k : Type} [CommRing k] {X : Space k}

-- Variant of SerreProof.epi_twist not assuming finite type over k.
lemma covered [AmpleAPI] {L : Line X} (hl : Ample L) : Covered X := by
  have := hl.isScheme
  have := hl.compact
  intro M fin
  obtain ⟨n,g⟩ := (hl.eventually_generated fin).exists
  obtain ⟨d,s,hs⟩ := g.finite (fin.tensor (L.pow n).isLine.isBundle.isFinite)
  have : Epi (freeLift s) :=
    (epi_iff _).mpr ((surjective_freeLift _).mpr hs)
  let e := M.twistAddIso' L n (-n) 0 (add_neg_cancel _) ≪≫ M.twistZeroIso L
  exact ⟨⟨_,_,(free_fin_hasRank X d).tensor (L.pow (-n)).isLine⟩,
    (tensorRight (L.pow (-n)).sheaf).map (freeLift s) ≫ e.hom, by infer_instance⟩

variable [IsScheme X]

lemma sePair_short {K M N : QC X} {i : K ⟶ M} {p : M ⟶ N}
    (h : SEPair i p) (c : Chart X) :
    ShortSeq (i.appL c.x) (p.appL c.x) := by
  obtain ⟨u,v,w⟩ := (shortExact_iff_chart _).mp h.shortExact _ c.isChart
  exact ⟨u,v,w⟩

open ZeroObject in
lemma resolve_rank {M : QC X} {r} (h : M.HasRank r) :
    ∃ l, Resolved M l :=
  ⟨[⟨_,_,h⟩], .cons (snip (isZero_zero _) (𝟙 _)) (.nil (isZero_zero _))⟩

lemma resolve {m : ℕ} (c : Fin m → Chart X) (joint : ZarJoint (fun i => (c i).ι))
    (noeth : NoethCharts X) (cov : Covered X)
    {Y : Space k} [IsScheme Y] {f : Y ⟶ X} (hf : Flat f)
    (den : DenseRange (ptMap f))
    {M : QC X} (fin : M.IsFinite) {r} (rk : ((QC.pull f).obj M).HasRank r)
    {n} (per : ∀ i, PerfLength (c i).A n (M.obj (c i).x)) :
    ∃ l, Resolved M l := by
  induction n generalizing M r with
  | zero =>
    have b : M.IsBundle := by
      apply joint.fpqc.isBundle
      intro i B φ
      exact (PerfLength.zero_iff.mp (per i)).baseChange (M.isBC φ rfl)
    have h : M.fiberRank = fun _ => r :=
      den.equalizer b.locally_constant.continuous continuous_const
        (funext fun z => (fiberRank_pull _ _ _).symm.trans (rk.fiberRank z))
    exact resolve_rank ((b.hasRank_iff _).mpr (congrFun h))
  | succ n ih =>
    obtain ⟨E,p,_⟩ := cov M fin
    have e := SEPair.kernel p
    have := hf.leftExact
    have b := BShort.of_sePair_left (e.map (QC.pull f))
      (E.rank.isBundle.pull f) rk.isBundle
    have r' : ((QC.pull f).obj (kernel p)).HasRank (E.r - r) :=
      (b.left.hasRank_iff _).mpr fun z => by
        rw [← (E.rank.pull f).fiberRank z,b.fiberRank,rk.fiberRank,Nat.add_sub_cancel]
    obtain ⟨_,s⟩ := ih (E.rank.isBundle.isFinite.subobject noeth (kernel.ι p)) r'
      (fun i => PerfLength.syzygy (sePair_short e (c i)) (E.rank.isBundle _) (per i))
    exact ⟨_,.cons e s⟩

lemma law [CompactSpace X.Pt] (noeth : NoethCharts X) (cov : Covered X)
    (per : ∀ M : QC X, M.IsFinite → ∀ c : Chart X, PerfModule c.A (M.obj c.x)) :
    ResolutionLaw X where
  independent _ t _ _ _ l r := cov.independent t l r
  exists' I den := by
    obtain ⟨m,c,r⟩ := Chart.fin_cover X
    have fin := closedModule_finite I
    choose n hn using fun i => per _ fin (c i)
    let f := (X.onSet I.good).ι
    have hf : OpenImm f := openImm_onSet I.isOpen_good
    have := hf.scheme
    refine resolve c ?_ noeth cov (show Flat f from hf.locally _) ?_ fin
      (rank_empty ?_) (fun i => (hn i).mono (Finset.le_sup (Finset.mem_univ _)))
    · exact ZarJoint.of_open (fun i => (c i).isChart) (by simpa [Chart.range_ptMap])
    · rwa [DenseRange, range_ptMap_onSet]
    · refine isZero_of_subsingleton (fun _ x => closedModule_zero I (f.app x) fun p => ?_)
      rw [← ptMap_point]
      exact (range_ptMap_onSet I.good).le ⟨_,rfl⟩

variable {F : Type} [Field F]

lemma regular_chart (R : Type) [CommRing R] (f : F →+* R) (hf : f.Smooth) :
    IsNoetherianRing R ∧ RegCoh R := by
  let := f.toAlgebra
  have : Algebra.Smooth F R := RingHom.smooth_algebraMap.mp hf
  exact ⟨Algebra.FiniteType.isNoetherianRing F R, RegCoh.of_smooth F⟩

public theorem resolutionLaw [AmpleAPI] (Y : Over (spec F)) (d) (s : SPD Y d) :
    ResolutionLaw Y.left := by
  obtain ⟨L,hl⟩ := s.projective.exists_relAmple
  have a := hl.ample (.spec _)
  have := a.compact
  have := a.isScheme
  have good {A : CommAlgCat.{0} ℤ} (x : Y.left A) (hx : IsChart x) :
      IsNoetherianRing A ∧ RegCoh A :=
    regular_chart A (F := F) (Y.hom.app x).hom.toRingHom (s.smooth.onCharts x hx)
  refine law (fun _ x h => (good x h).1) (covered a) ?_
  intro M fin c
  obtain ⟨_,r⟩ := good c.x c.isChart
  have := fin c.x
  have := Module.finitePresentation_of_finite c.A (M.obj c.x)
  exact r _

end OAI.NumberTheory.Langlands.BlochKato.ArtGeometry
