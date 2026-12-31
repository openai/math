module

public import OAI.NumberTheory.Langlands.AG.Higher.Plot
public import OAI.NumberTheory.Langlands.AG.CycleAPI
public import OAI.NumberTheory.Langlands.AG.ChowFlat
public import OAI.NumberTheory.Langlands.AG.ChowModel
public import OAI.NumberTheory.Langlands.AG.ConstructibleAPI
import OAI.NumberTheory.Langlands.Coat
import OAI.NumberTheory.Langlands.AG.ChartedDimension
import OAI.NumberTheory.Langlands.AG.PerfectionScheme
import OAI.NumberTheory.Langlands.AG.MorphismsClosedPts
import OAI.NumberTheory.Langlands.AG.Noetherian
import OAI.NumberTheory.Langlands.AG.FiniteType

/-!
# Geometry interface via QP models and transport of fiber laws

The k-point and weight interface of Higher holds on the Good spaces of
Chow theory. Perfect equivalences identify points homeomorphically; maps
lift to perfected QP models, which are locally of finite expansion.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.AG.Higher

open Langlands
open _root_.CategoryTheory Space

open _root_.Topology TopologicalSpace

variable {k : Type} [Field k] {X Y Z : Space k}

section
variable [ChowBM k] [Biv (Space k)] [Orientation k]
  [FlatBasic k] [CycleAPI k]

private lemma asLoc [Good X] {S : Set X.Pt} (h : IsLocallyClosed S) :
    Good (locus S) ∧ IsEmbedding (ptMap (locus.incl S)) := by
  obtain ⟨U,V,o,c,rfl⟩ := h
  let j := locus.sub (show U ∩ V ⊆ V from Set.inter_subset_right)
  have hj : OpenImm j := by
    have : Mono (j ≫ locus.incl V) := by change Mono (locus.incl (U ∩ V)); infer_instance
    have : Mono j := mono_of_mono j (locus.incl V)
    apply OpenImm.of_open _ (o.preimage (continuous_ptMap (locus.incl V)))
    intro A y
    constructor
    · rintro ⟨x,rfl⟩ p; exact (x.prop p).1
    · intro h; exact ⟨⟨y.val,fun p => ⟨h p, y.prop p⟩⟩,rfl⟩
  have hp := CycleAPI.bproper_locus c
  have := hp.rep.source
  refine ⟨hj.bsmooth.rep.source, ?_⟩
  change IsEmbedding (ptMap (j ≫ locus.incl V))
  rw [ptMap_comp']
  exact (IsClosedEmbedding.of_continuous_injective_isClosedMap
    (continuous_ptMap _) (injective_ptMap _) (CycleAPI.closedMap hp)).isEmbedding.comp hj.pt.isEmbedding

end

-- Sober argument as in DimensionAtlas
private lemma scheme_sober (U : Space k) [IsScheme U] : QuasiSober U.Pt := by
  have h : IsOpenCover (fun c : Chart U => (⟨_, c.openImm.isOpen⟩ : Opens U.Pt)) :=
    top_unique fun x _ => Opens.mem_iSup.mpr (by
      obtain ⟨c, hc⟩ := Chart.cover x
      rw [← c.range_ptMap] at hc
      exact ⟨c, hc⟩)
  exact h.quasiSober_iff_forall.mpr fun c =>
    (c.openImm.pt.isEmbedding.toHomeomorph.symm.trans (ptSpec _)).isOpenEmbedding.quasiSober

variable (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p]

section
variable [BM (Space k)] [ChowModelAPI k]

include p

private lemma coordinate (X : Space k) [Good X] :
    ∃ (Y : Space k) (_ : QP Y) (e : X.Pt ≃ₜ Y.Pt) (r : X.BasePts ≃ Y.BasePts),
      ∀ x, e (ratPt x) = ratPt (r x) := by
  obtain ⟨Y,h,m,hm⟩ := good_model p X
  have q := PerfectEquiv.proj p Y
  let A := CommAlgCat.of k k
  let i := hm.isHomeomorph.homeomorph _
  let j := q.isHomeomorph.homeomorph _
  let a := Equiv.ofBijective _ (hm A)
  let b := Equiv.ofBijective _ (q A)
  refine ⟨Y,h,i.symm.trans j, a.symm.trans b, ?_⟩
  intro x
  obtain ⟨x,rfl⟩ := a.surjective x
  change j (i.symm (i (ratPt x))) = ratPt (b (a.symm (a x)))
  rw [i.symm_apply_apply,a.symm_apply_apply]; rfl

private lemma gnoeth (X : Space k) [Good X] : NoetherianSpace X.Pt := by
  obtain ⟨Y,_,e,-⟩ := coordinate p X
  have : NoetherianScheme (pt k) := (OpenImm.of_isIso (ptIso k).hom).noetherian
  have := (QP.finiteType Y).noetherian
  exact e.isEmbedding.noetherianSpace


end

private structure Law (f : X ⟶ Y) (s : Set X.Pt) : Prop where
  image : IsConstructible (ptMap f '' s)
  lower (n : WithBot ℕ∞) (h : ∀ y ∈ ptMap f '' s, IsClosed {y} →
    n ≤ dimSet (s ∩ ptMap f ⁻¹' {y})) :
    dimSet (ptMap f '' s) + n ≤ dimSet s
  upper (n : WithBot ℕ∞) (h : ∀ y ∈ ptMap f '' s, IsClosed {y} →
    dimSet (s ∩ ptMap f ⁻¹' {y}) ≤ n) :
    dimSet s ≤ dimSet (ptMap f '' s) + n
  levels (P : WithBot ℕ∞ → Prop) :
    ∃ T, IsConstructible T ∧ ∀ y : Y.Pt, IsClosed {y} →
      (y ∈ T ↔ P (dimSet (s ∩ ptMap f ⁻¹' {y})))

private lemma rehome (e : X.Pt ≃ₜ Y.Pt) (s) :
    dimSet (e ⁻¹' s) = dimSet s := by
  apply le_antisymm
  · exact dimSet_le_iff.mpr fun x hx => by
      rw [← dimCl_of_homeo e]
      exact dimCl_le_dimSet (show e x ∈ s from hx)
  · refine dimSet_le_iff.mpr fun y hy => ?_
    obtain ⟨x,rfl⟩ := e.surjective y
    rw [dimCl_of_homeo]
    exact dimCl_le_dimSet (show x ∈ e ⁻¹' s from hy)

private lemma pt_closed (e : X.Pt ≃ₜ Y.Pt) {x : X.Pt} (h : IsClosed {x}) :
    IsClosed {e x} := by simpa using e.isClosedMap _ h

private lemma convey {U V : Space k} (f : X ⟶ Y) (g : U ⟶ V)
    (e : U.Pt ≃ₜ X.Pt) (r : V.Pt ≃ₜ Y.Pt)
    [NoetherianSpace Y.Pt]
    (he : ∀ x, ptMap f (e x) = r (ptMap g x))
    (s : Set X.Pt) (h : FiberDimLaw g (e ⁻¹' s)) :
    Law f s := by
  have m : ptMap g '' (e ⁻¹' s) = r ⁻¹' (ptMap f '' s) :=
    Set.ext fun y => by
      constructor
      · rintro ⟨x,hx,rfl⟩; exact ⟨_,hx,he _⟩
      · rintro ⟨x,hx,hxy⟩; obtain ⟨x,rfl⟩ := e.surjective x
        exact ⟨x,hx,r.injective ((he x).symm.trans hxy)⟩
  have q (y) :
      dimSet (e ⁻¹' s ∩ ptMap g ⁻¹' {y}) = dimSet (s ∩ ptMap f ⁻¹' {r y}) := by
    refine Eq.trans ?_ (rehome e _)
    congr 1
    ext x; change (_ ∧ ptMap g x = y) ↔ (_ ∧ ptMap f (e x) = r y)
    rw [he,r.injective.eq_iff]; rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := h.image.pre_noeth r.symm.continuous
    rwa [m, show ∀ t, r.symm ⁻¹' (r ⁻¹' t) = t by
      intro t; ext y; simp] at this
  · intro n b; rw [← rehome r, ← m, ← rehome e s]
    apply h.lower
    rw [m]
    intro y hy c; rw [q]; exact b _ hy (pt_closed r c)
  · intro n b; rw [← rehome r, ← m, ← rehome e s]
    apply h.upper
    rw [m]
    intro y hy c; rw [q]; exact b _ hy (pt_closed r c)
  · intro P
    refine ⟨_,(h.constructible {i | P i}).pre_noeth r.symm.continuous, fun y hy => ?_⟩
    change P (fiberDim _ _ _) ↔ _
    rw [h.closed (pt_closed r.symm hy), q,r.apply_symm_apply]

include p
section

variable [BM (Space k)] [ChowModelAPI k] [Good X] [Good Y] [FiberDimAPI]

private lemma law (f : X ⟶ Y) {s} (h : IsConstructible s) : Law f s := by
  obtain ⟨U,u,a,ha⟩ := good_model p X
  obtain ⟨V,v,b,hb⟩ := good_model p Y
  have := ChowModelAPI.zariski Y
  obtain ⟨g,he⟩ := (hb.hom _).surjective (a ≫ f)
  have := gnoeth p Y
  refine convey f g (ha.isHomeomorph.homeomorph _) (hb.isHomeomorph.homeomorph _) ?_ s ?_
  · intro x
    change ptMap f (ptMap a x) = ptMap b (ptMap g x)
    rw [← ptMap_comp,← ptMap_comp,← he]
  · have := gnoeth p (U.perfection p)
    have := gnoeth p (V.perfection p)
    exact FiberDimAPI.law
      (u.perfection p).locallyFiniteExpansion (v.perfection p).locallyFiniteExpansion
      g (h.pre_noeth (continuous_ptMap a))

private lemma enough [IsAlgClosed k] {s : Set X.Pt}
    (h : IsConstructible s) (hne : s.Nonempty) : (tr s).Nonempty := by
  obtain ⟨U,u,e,r,c⟩ := coordinate p X
  have := gnoeth p U
  obtain ⟨x,hx,hc⟩ := FiberDimAPI.exists_closed
    (LocallyFiniteType.locallyFiniteExpansion (QP.finiteType U).locallyFiniteType)
    (h.pre_noeth e.symm.continuous)
    (hne.preimage e.symm.surjective)
  obtain ⟨y,(hy : ratPt _ = _)⟩ := (QP.finiteType U).locallyFiniteType.exists_ratPt
    hc.isLocallyClosed (Set.singleton_nonempty x)
  obtain ⟨y,rfl⟩ := r.surjective y
  subst x; rw [← c] at hx
  exact ⟨y, show ratPt y ∈ s from by simpa using hx⟩

end

theorem PlotAPI.proved [IsAlgClosed k] [ChowBM k] [Biv (Space k)] [Orientation k]
    [CycleAPI k] [ChowModelAPI k] [FlatBasic k] [FiberDimAPI] : PlotAPI k where
  t0 := CycleAPI.t0
  finite := CycleAPI.dim_finite
  noeth := gnoeth p
  generic {X} _ _ := by
    obtain ⟨Y,_,e,-⟩ := coordinate p X
    have := scheme_sober Y
    have := e.isOpenEmbedding.quasiSober
    intro c h
    exact QuasiSober.sober h c
  prod X Y := BRep.of_good _ (prod.isPullback X Y)
  pb f g := BRep.of_good _ (pb.isPullback f g)
  locus_good h := (asLoc h).1
  locus_emb h := (asLoc h).2
  locus_uc h :=
    have := (asLoc h.isLocallyClosed).1
    (CycleAPI.bproper_locus h).uc
  diagonal X _ := by
    have := BRep.of_good _ (prod.isPullback X X)
    apply BProper.uc
    exact BProper.of_comp (g := prod.fst) (.id X) (.of_good _)
  inj X _ := by
    obtain ⟨Y,_,e,r,c⟩ := coordinate p X
    intro x y h
    exact r.injective (ratPt_injective _ (by rw [← c,← c,h]))
  rat_closed {X} _ x := by
    obtain ⟨Y,_,e,r,c⟩ := coordinate p X
    have := pt_closed e.symm (isClosed_ratPt (r x))
    rwa [← c,e.symm_apply_apply] at this
  enough := Higher.enough p
  image f _ h := (law p f h).image
  upper f _ h := (law p f h).upper
  lower f _ h := (law p f h).lower
  levels f _ h := (law p f h).levels
