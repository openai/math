module

public import OAI.NumberTheory.Langlands.AG.API
public import OAI.NumberTheory.Langlands.AG.AmpleAbsolute
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import OAI.NumberTheory.Langlands.AG.MorphismsClosed
import OAI.NumberTheory.Langlands.AG.Finite
public import OAI.NumberTheory.Langlands.AG.Extra
public import OAI.NumberTheory.Langlands.AG.Branch.Defs
import OAI.NumberTheory.Langlands.AG.Branch.Split.Separate
import OAI.NumberTheory.Langlands.AG.ChartedClosedPts
import OAI.NumberTheory.Langlands.AG.ProperMono
import OAI.NumberTheory.Langlands.AG.PerfectionScheme
import OAI.NumberTheory.Langlands.AG.AffineDescent
import OAI.NumberTheory.Langlands.AG.ClosedReduced
import OAI.NumberTheory.Langlands.AG.Immersion
import OAI.NumberTheory.Langlands.AG.Pic.Relative

/-!
# Branch criterion in perfect geometry

A UC map of perfect-QP spaces with open diagonal range is a branch
(over our algebraically closed base). First the diagonal splitting gives
finite fibers at geometric base points, which implies affineness by ample
avoidance and UC; hence integral. To get finite, apply étale separation
for integral maps. After étale cover the parts of a clopen partition map
by UC monomorphisms, hence closed immersions by perfectness.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.AG.Branch.Criterion

open Langlands

open _root_.CategoryTheory Space

variable {k : Type} [Field k] [IsAlgClosed k] [ChartedAPI k]
variable (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p]
variable {X Y : Space k} {f : X ⟶ Y}


omit [IsAlgClosed k] [ChartedAPI k] in
lemma range_rat (x : X (baseAlg k)) :
    Set.range (ptMap (ofPoint x)) = {ratPt x} := by
  rw [range_ptMap_ofPoint]
  apply Set.Subset.antisymm
  · rintro _ ⟨t, rfl⟩
    exact Set.mem_singleton_iff.mpr (congrArg (point x)
      (Subsingleton.elim (α := PrimeSpectrum k) _ _))
  · exact Set.singleton_subset_iff.mpr ⟨_, rfl⟩

lemma few {g : X ⟶ Spec (baseAlg k)} (hx : PerfectQP X)
    (hd : OpenImm (Space.diagonal g)) :
    (Set.univ : Set X.Pt).Finite := by
  have ho (x : X (baseAlg k)) : IsOpen {ratPt x} := by
    rw [← range_rat]
    exact (Diag.cancel OpenImm (f := ofPoint x) (g := g) (by
      rw [show ofPoint x ≫ g = 𝟙 _ by
        exact ext_spec ((fromBase_unique _).symm.trans (fromBase_unique _))]
      exact .of_isIso _) hd).isOpen
  have : DiscreteTopology X.Pt := discreteTopology_iff_isOpen_singleton.mpr fun p => by
    obtain ⟨x, h⟩ := hx.exists_ratPt isClosed_closure.isLocallyClosed
      (Set.singleton_nonempty p).closure
    obtain ⟨q, hq, hq'⟩ := mem_closure_iff.mp h _ (ho x) (Set.mem_singleton _)
    rw [← (show ratPt x = p from (Set.mem_singleton_iff.mp hq).symm.trans hq')]
    exact ho x
  have := hx.qcSepScheme
  have : Finite X.Pt := finite_of_compact_of_discrete
  exact Set.finite_univ


include p in
lemma integral [ProjFacts k] (hx : PerfectQP X) (hy : PerfectQP Y)
    (hc : UniversallyClosed f) (d : OpenImm (Space.diagonal f)) : IntegralMap f := by
  have := hy.qcSepScheme
  obtain ⟨L, h⟩ := hx.exists_ample
  have a : Pic.IsRelAmple f L.cls := .of_ample (Pic.isAmple_cls.mpr h) (separated _)
  refine hc.integralMap (a.affine_of_finite hc ?_)
  intro t
  obtain ⟨y, hy'⟩ := hy.exists_ratPt isClosed_closure.isLocallyClosed
    (Set.singleton_nonempty t).closure
  refine ⟨ratPt y, specializes_iff_mem_closure.mpr hy', ?_⟩
  rw [← range_rat, ← (pb.isPullback f _).range_ptMap, ← Set.image_univ]
  apply Set.Finite.image
  exact few (hx.pb (.of_iso (ptIso k).symm (.pt p)) hy.charted _ _)
    (Diag.base _ d (pb.isPullback _ _))

omit [IsAlgClosed k] in
lemma diag_open (hx : PerfectQP X) (hy : PerfectQP Y)
    (h : IsOpen (Set.range (ptMap (Space.diagonal f)))) : OpenImm (Space.diagonal f) := by
  have := hx.qcSepScheme
  have := hy.qcSepScheme
  let g := Space.diagonal f
  let s := Set.range (ptMap g)
  let j := ((pb f f).onSet s).ι
  have cg : ClosedImm g := (separated f).diagonal
  have oj : OpenImm j := openImm_onSet h
  obtain ⟨u, hu⟩ := oj.exists_lift g (range_ptMap_onSet _).symm.subset
  have rd := ((hx.pb hx hy.charted f f).openImm oj).charted.reduced
  have cu : ClosedImm u := .of_comp (hu.symm ▸ cg) oj.separated
  have : IsIso u := cu.isIso_of_reduced rd (by
    intro x
    obtain ⟨p, hp⟩ := show ptMap j x ∈ s from (range_ptMap_onSet _).subset ⟨_, rfl⟩
    exact ⟨p, oj.pt.injective (by rw [← ptMap_comp, hu, hp])⟩)
  change OpenImm g
  exact hu ▸ (OpenImm.of_isIso u).comp oj

section
omit [IsAlgClosed k]
include p

lemma monoPiece (hx : PerfectQP X) (hy : PerfectQP Y)
    (hi : IntegralMap f) (m : Mono f) : ClosedImm f := by
  have := hx.qcSepScheme
  have := hy.qcSepScheme
  have := hx.charted.isPerfect p
  have := hy.charted.isPerfect p
  exact PerfectLocal.closedImm_of_injective p hi.representable hi.universallyClosed
    (by intros K _ _ _ _; exact (Space.mono_iff_injective _).mp m _)

lemma partition (hx : PerfectQP X) (hy : PerfectQP Y)
    (hi : IntegralMap f) {ι : Type} (s : ι → Set X.Pt)
    (cov : ∀ x, ∃! i, x ∈ s i) (cl : ∀ i, IsClopen (s i))
    (m : ∀ i, Mono ((X.onSet (s i)).ι ≫ f)) :
    FiniteMap f := by
  refine hi.finiteMap_of (.of_local hi.representable ?_)
  intro x
  obtain ⟨i, hm⟩ := (cov x).exists
  have o := openImm_onSet (cl i).isOpen
  refine ⟨_, _, o, (range_ptMap_onSet _).symm.subset hm, ?_⟩
  have c := o.immersion.closedImm (by rw [range_ptMap_onSet]; exact (cl i).isClosed)
  exact (monoPiece p (hx.openImm o) hy (c.finiteMap.integralMap.comp hi) (m i)).finiteMap.finiteType.locallyFiniteType


variable [ChartedExtra k]

lemma finite_spec {A : CommAlgCat.{0} k} {f : X ⟶ Spec A} (hx : PerfectQP X)
    (hy : PerfectQP (Spec A)) (hi : IntegralMap f) (hd : OpenImm (Space.diagonal f)) :
    FiniteMap f := by
  obtain ⟨B, u, et, sj, ι, _, s, cov, cl, m⟩ := Split.separate hi hd
  have hb := hy.etale_affine et (.spec _)
  have joint : FpqcJoint (fun _ : Unit => u) :=
    .of_flat_lfp (fun _ => et.smooth.flat)
      (fun _ => et.smooth.locallyFinitePresentation) (fun y => ⟨(), sj y⟩)
  exact FpqcLocal.of_joint FiniteMap hi.representable.relFpqc joint (fun _ =>
    partition p (hx.pb hb hy.charted f u) hb (hi.pb_snd _) s cov cl m)

end

variable [ChartedExtra k]
include p

public theorem byRange [ProjFacts k] (hx : PerfectQP X) (hy : PerfectQP Y)
    (hc : UniversallyClosed f)
    (h : IsOpen (Set.range (ptMap (Space.diagonal f)))) : Branch f := by
  have d := diag_open hx hy h
  have i := integral p hx hy hc d
  have := hy.qcSepScheme
  refine ⟨TargetLocal.of_chart FiniteMap i.representable.relZariski ?_, d⟩
  intro A y y'
  have ha := hy.openImm y'
  exact finite_spec p (hx.pb ha hy.charted _ _) ha (i.pb_snd _) (Diag.base _ d (pb.isPullback _ _))

end OAI.NumberTheory.Langlands.AG.Branch.Criterion
