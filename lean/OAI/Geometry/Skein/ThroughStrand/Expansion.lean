import OAI.CategoryTheory.BigradedDG.Morita.CohomologyIsomorphisms
import OAI.Geometry.ExoticSphere.Holonomy.Stacking
import OAI.Geometry.ExoticSphere.Sweep.ProductSlices
import OAI.Geometry.Manifold.Collars.SupportedReparametrization
import OAI.Geometry.Skein.CollaredCut.Straightening
import OAI.Geometry.Skein.Cylinder.DisjointUnion
import OAI.Geometry.Skein.EnhancedSewing.Comparison

/-!
An isotopy expands a through strand to a prescribed interval in a collar. Disjoint windows admit
simultaneous expansions.
-/

namespace OAI.Geometry.Skein.ThroughStrand

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting
open Set Function Filter _root_.Topology
open ExoticSphere.AnnularWords PhasedTangle FramedFamily EnhancedSewing CollaredCut
  ExoticSphere.Sweep Skein

abbrev unmarked := nil .lifted

variable {M : Models} {L : Manifold.Collars.CollaredPiece 2}

abbrev WireObject (L : Manifold.Collars.CollaredPiece 2) := EnhancedSewing.PhasedTangle (unmarked L)

abbrev Tube (M : Models) (L : Manifold.Collars.CollaredPiece 2) := TorusCollar M (unmarked L)
local instance tor_sep (M : Models) : T2Space M.torus.X :=
  inferInstanceAs (T2Space (Circle × Circle))
local instance tor_compact (M : Models) : CompactSpace M.torus.X :=
  inferInstanceAs (CompactSpace (Circle × Circle))

abbrev ModelCylinder (M : Models) := Inner M.torus.cylinder

abbrev marks {s : PhasedSite .lifted} (x : EnhancedSewing.PhasedTangle s) : Field (Inner s.piece) :=
  (decoratedTangle x).field

abbrev constantMark (p : MarkedTorus M) : Field (ModelCylinder M) :=
  gaugePull (ModelCylinder M) Prod.fst 1 (boundaryOfBeads p).field

def ThroughAt (a : Field (ModelCylinder M)) (p : MarkedTorus M) (r : Band) : Prop :=
  ∀ y, a (y, r) = constantMark p (y, r)

abbrev restrictMarks (d : Tube M L) (x : WireObject L) : Field (ModelCylinder M) :=
  gaugePull (ModelCylinder M) d.f 1 (marks x)

abbrev Through (d : Tube M L) (x : WireObject L) (p : MarkedTorus M) (r : Band) :=
  ThroughAt (restrictMarks d x) p r

lemma tinted (d : Tube M L) (x : WireObject L) (p : MarkedTorus M) :
    (∀ r, Through d x p r) ↔ Slice.ProductSlice d x p := by
  constructor
  · intro h
    refine ⟨funext fun _ => congrArg Fiber.frame (h _ _), funext fun z => ?_⟩
    exact div_left_inj.mp (congrArg Fiber.phase (h z.2 z.1))
  · rintro ⟨f, g⟩ r y
    exact congrArg₂ Fiber.mk (congrFun f (y, r)) (div_left_inj.mpr (congrFun g (y, r)))

variable {a a' : Field (ModelCylinder M)} {p : MarkedTorus M} {r : Band}

abbrev reparamHeight (f : Band → Band) : (ModelCylinder M).X → (ModelCylinder M).X :=
  Prod.map (@id (M.torus.X)) f

lemma high (f : Band → Band) (hf : LocalDiffeoAt openBand openBand f r) (y : M.torus.X) :
    LocalDiffeoAt (ModelCylinder M) (ModelCylinder M) (reparamHeight f) (y, r) :=
  localDiffeoAt_id.prod hf

lemma marks_iff (f : Band → Band) (hf : LocalDiffeoAt openBand openBand f r)
    (e : ∀ y, gaugePull (ModelCylinder M) (reparamHeight f) 1 a' (y, r) = a (y, r)) :
    ThroughAt a p r ↔ ThroughAt a' p (f r) :=
  forall_congr' fun y => by
    rw [← e]
    have k :
        gaugePull (ModelCylinder M) (reparamHeight f) 1 (constantMark p) (y, r) =
          constantMark p (y, r) :=
      CutCollar.pullField_comp (high f hf y).smoothAt smoothAt_fst _
    rw [← k]
    exact gaugePull_cancel (high f hf y).bij.2

lemma subwindow {c d : Tube M L} {x : WireObject L} (f : Band → Band)
    (e : d.f ∘ reparamHeight f = c.f) (hf : LocalDiffeoAt openBand openBand f r) :
    Through c x p r ↔ Through d x p (f r) := by
  apply marks_iff f hf
  intro y
  unfold restrictMarks
  rw [CutCollar.pullField_comp (high f hf y).smoothAt (place_here d _).smoothAt, e]

variable {s t : PhasedSite .lifted}

lemma uno (d : UnaryOp s t) (x : EnhancedSewing.PhasedTangle s) :
    gaugePull (Inner s.piece) d.embedding.f 1 (marks (d.obj x)) = marks x :=
  (phasedUnary d).pull_insert (fun _ => decoratedTangle x) ()

lemma through_map (u : UnaryOp (unmarked L) (unmarked L)) (x : WireObject L) (d : Tube M L)
    (f : Band → Band) (e : u.embedding.f ∘ d.f = d.f ∘ reparamHeight f)
      (hf : LocalDiffeoAt openBand openBand f r) :
    Through d x p r ↔ Through d (u.obj x) p (f r) := by
  apply marks_iff f hf
  intro y
  unfold restrictMarks
  rw [CutCollar.pullField_comp (high f hf y).smoothAt (place_here d _).smoothAt, ← e,
    ← CutCollar.pullField_comp (place_here d _).smoothAt (place_here u.embedding _).smoothAt, uno]

def IsIsotopicToId (e : Manifold.Collars.OrientedEmbedding L.inside L.inside) : Prop :=
  ∃ f : ℝ → Manifold.Collars.OrientedEmbedding L.inside L.inside, f 0 = .refl _ ∧ f 1 = e ∧
    (R.prod (Inner L)).atlas.SmoothMap (Inner L).atlas (fun z => (f z.1).f z.2)

lemma IsIsotopicToId.thenP {e e' : Manifold.Collars.OrientedEmbedding L.inside L.inside}
    (a : IsIsotopicToId e) (b : IsIsotopicToId e') :
    IsIsotopicToId (e.comp e') := by
  obtain ⟨f, h, rfl, p⟩ := a
  obtain ⟨g, k, rfl, q⟩ := b
  exact ⟨fun t => (f t).comp (g t), by dsimp only; rw [h,k]; rfl, rfl,
    q.comp (contMDiff_fst.prodMk p)⟩

lemma single (d : Tube M L) (p : Manifold.Collars.SupportedReparametrization) :
    ∃ e, IsIsotopicToId e ∧ e.f ∘ d.f = d.f ∘ reparamHeight p.onBand ∧
      EqOn e.f id (range d.f)ᶜ := by
  have a :
      Manifold.Collars.SupportedReparametrization.ProperBand M.torus.toOpenManifold (Inner L) d.f :=
    Manifold.Collars.SupportedReparametrization.properBand d.preservesOrientation.regular d.inj
  let f (w : Manifold.Collars.SupportedReparametrization) :
      Manifold.Collars.OrientedEmbedding L.inside L.inside :=
    ⟨_, w.positive a _, (w.bij_act d.f d.inj).injective⟩
  refine ⟨f p, ?_, funext fun _ => p.in_act d.f d.inj _ _, fun _ => p.off_act d.f⟩
  have ht : ∀ t : R.X, Real.smoothTransition t ∈ Icc (0 : ℝ) 1 :=
    fun _ => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  let z (t : ℝ) := Manifold.Collars.SupportedReparametrization.refl.blend p _ (ht t)
  have k (t x : ℝ) : z t x = (1 - Real.smoothTransition t)*x + Real.smoothTransition t*p x := rfl
  have h : z 0 = Manifold.Collars.SupportedReparametrization.refl := Manifold.Collars.SupportedReparametrization.extReal (fun x => by rw [k]; simp; rfl)
  have g : z 1 = p := Manifold.Collars.SupportedReparametrization.extReal (fun x => by rw [k]; simp)
  refine ⟨fun t => f (z t), ?_, congrArg f g,
    Manifold.Collars.SupportedReparametrization.smooth_blend _ _ a _ ht Real.smoothTransition.contDiff.contMDiff⟩
  dsimp only
  rw [h]
  exact Manifold.Collars.OrientedEmbedding.ext_fun
    (Manifold.Collars.SupportedReparametrization.act_refl d.f d.inj)

private theorem many {I : Type} (d : I → Tube M L)
    (apart : Pairwise (fun i j => Disjoint (range (d i).f) (range (d j).f)))
    (p : I → Manifold.Collars.SupportedReparametrization) {s : Set I} (fin : s.Finite) :
    ∃ e, IsIsotopicToId e ∧
      (∀ i ∈ s, e.f ∘ (d i).f = (d i).f ∘ reparamHeight (p i).onBand) ∧
      (∀ i ∉ s, e.f ∘ (d i).f = (d i).f) := by
  induction s, fin using Set.Finite.induction_on with
  | empty =>
    exact ⟨.refl _, ⟨fun _ => .refl _, rfl, rfl, contMDiff_snd⟩,
      fun _ h => h.elim, fun _ _ => rfl⟩
  | @insert i s h _ ih =>
    obtain ⟨g, a, l, r⟩ := ih
    obtain ⟨f, b, o, k⟩ := single (d i) (p i)
    have out (j : I) (n : j ≠ i) : f.f ∘ (d j).f = (d j).f :=
      funext fun _ => k (disjoint_left.mp (apart n) ⟨_, rfl⟩)
    refine ⟨g.comp f, a.thenP b, ?_, ?_⟩
    · intro j hj
      change f.f ∘ (g.f ∘ _) = _
      rcases hj with rfl|hj
      · rw [r j h, o]
      rw [l j hj, ← Function.comp_assoc, out j (ne_of_mem_of_not_mem hj h)]
    · intro j n
      change f.f ∘ (g.f ∘ _) = _
      rw [r j (fun v => n (.inr v)), out j (fun e => n (.inl e))]

variable {I : Type}

theorem lift_many [Finite I] (d : I → Tube M L)
    (apart : Pairwise (fun i j => Disjoint (range (d i).f) (range (d j).f)))
    (p : I → Manifold.Collars.SupportedReparametrization) :
    ∃ e, IsIsotopicToId e ∧ ∀ i, e.f ∘ (d i).f = (d i).f ∘ reparamHeight (p i).onBand := by
  obtain ⟨e, a, l, _⟩ := many d apart p (Set.finite_univ)
  exact ⟨e, a, fun i => l i trivial⟩

lemma exists_reparam_of_ordered_pairs {a b c d : Band} (h : a < b) (k : c < d) :
    ∃ w : Manifold.Collars.SupportedReparametrization, w.onBand a = c ∧ w.onBand b = d := by
  obtain ⟨p, l, r⟩ := Manifold.Collars.IncreasingDiffeo.through (a := a.val) (b := b.val)
    (c := c.val) (d := d.val) h k
  obtain ⟨w, e⟩ := Manifold.Collars.SupportedReparametrization.exists_agree p a.prop.1 b.prop.2 h.le
    (l.symm ▸ c.prop.1) (r.symm ▸ d.prop.2)
  exact ⟨w, Subtype.ext ((e _ ⟨le_rfl, h.le⟩).trans l),
    Subtype.ext ((e _ ⟨h.le, le_rfl⟩).trans r)⟩

def CanExpand (d : Tube M L) (x : WireObject L) (p : MarkedTorus M) (K : Set Band) : Prop :=
  ∃ w : Manifold.Collars.SupportedReparametrization, ∀ r ∈ K, Through d x p (w.onBand r)

lemma canExpand_Ioo {d : Tube M L} {x : WireObject L} {p : MarkedTorus M} {r : Band}
    (g : ∀ᶠ t in 𝓝 r, Through d x p t) {K : Set Band}
    {a b : Band} (h : a < b) (e : K ⊆ Ioo a b) :
    CanExpand d x p K := by
  obtain ⟨⟨c, u⟩, ⟨l, k⟩, v⟩ := (nhds_basis_Ioo r).mem_iff.mp g
  obtain ⟨w, wl, wu⟩ := exists_reparam_of_ordered_pairs h (l.trans k)
  refine ⟨w, fun t ht => v ?_⟩
  rcases e ht with ⟨m, n⟩
  rw [← wl, ← wu]
  exact ⟨w.strict m, w.strict n⟩

lemma canExpand_Ioi {d : Tube M L} {x : WireObject L} {p : MarkedTorus M} {r : Band}
    (g : ∀ t, r < t → Through d x p t) {K : Set Band} {a : Band}
    (e : K ⊆ Ioi a) : CanExpand d x p K := by
  obtain ⟨b, h⟩ := exists_gt a
  obtain ⟨s, k⟩ := exists_gt r
  obtain ⟨w, l, _⟩ := exists_reparam_of_ordered_pairs h k
  exact ⟨w, fun t ht => g _ (by rw [← l]; exact w.strict (e ht))⟩

abbrev send {L N : Manifold.Collars.CollaredPiece 2}
    (e : Manifold.Collars.OrientedEmbedding L.inside N.inside) :=
  emptyInsertions.one .lifted L N e

theorem isIsotopicToId [Finite I] (d : I → Tube M L)
    (apart : Pairwise (fun i j => Disjoint (range (d i).f) (range (d j).f)))
    (x : WireObject L) (p : I → MarkedTorus M) (K : I → Set Band)
    (m : ∀ i, CanExpand (d i) x (p i) (K i)) :
    ∃ e, IsIsotopicToId e ∧
      (∀ i, ∃ w : Manifold.Collars.SupportedReparametrization, e.f ∘ (d i).f = (d i).f ∘
          reparamHeight w.onBand) ∧
      ∀ i r, r ∈ K i → Through (d i) ((send e).obj x) (p i) r := by
  choose w hw using m
  obtain ⟨e, h, b⟩ := lift_many d apart (Manifold.Collars.SupportedReparametrization.symm ∘ w)
  refine ⟨e, h, fun i => ⟨_, b i⟩, fun i r hr => ?_⟩
  have t := (through_map (send e) x (d i) (w i).symm.onBand (b i)
    (localDiffeoAt_diffeo _ _)).mp (hw i r hr)
  rwa [show (w i).symm.onBand ((w i).onBand r) = r from Subtype.ext ((w i).left _)] at t

end

end OAI.Geometry.Skein.ThroughStrand

namespace OAI.Geometry.Skein.ThroughStrand

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting
open Set Function Filter _root_.Topology
open ExoticSphere.AnnularWords PhasedTangle FramedFamily EnhancedSewing CollaredCut
  ExoticSphere.Sweep Skein

attribute [local instance] tor_sep tor_compact

variable {M : Models} {L : Manifold.Collars.CollaredPiece 2}

def LocallyThrough (d : Tube M L) (x : WireObject L) (p : MarkedTorus M) :=
  ∃ r, ∀ᶠ t in 𝓝 r, Through d x p t

section
variable (b : CylinderOps) (p q : MarkedTorus M)

open Cylinder in
lemma marks_ends (x : b.cylinderTangle p q) :
    (∀ᶠ t in atBot, ThroughAt (marks x) p t) ∧ (∀ᶠ t in atTop, ThroughAt (marks x) q t) := by
  have c :
      (site (b.atQ p q)).boundary.field = (disjointUnion (boundaryOfBeads p)
          (boundaryOfBeads q)).field := by
    refine Field.ext (b.rule p q).1 ?_
    exact (b.rule p q).2.trans (disjointUnion_u (boundaryOfBeads p) (boundaryOfBeads q)).symm
  have h := (decoratedTangle x).collar
  rw [c] at h
  exact (boundary_cylinder _ _ (fromBoundary_inl _ _ _) (fromBoundary_inr _ _ _)).mp h

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG TangleCategory in
lemma slot_locallyThrough (r : MarkedTorus M) (x : b.cylinderTangle p q)
    (y : b.cylinderTangle q r) :
    ∃ u, ∀ᶠ t in 𝓝 u, ThroughAt (marks ((b.stack p q r).obj x y)) q t := by
  obtain ⟨u, h⟩ := eventually_atTop.mp (marks_ends b p q x).2
  obtain ⟨v, hv⟩ := exists_gt u
  have f (t : Band) : LocalDiffeoAt openBand openBand leftHalf t :=
    ExoticSphere.Holonomy.leftCompression_positive.regular _
  refine ⟨leftHalf v, ?_⟩
  rw [← (f v).map, eventually_map]
  filter_upwards [lt_mem_nhds hv] with t ht
  refine (marks_iff leftHalf (f t) ?_).mp (h t ht.le)
  intro z
  have g :
      gaugePull (ModelCylinder M) (b.stack p q r).leftEmbedding.f 1
        (marks ((b.stack p q r).obj x y))
      = marks x :=
    (phasedBinary (b.stack p q r)).pull_insert (both (decoratedTangle x) (decoratedTangle y)) false
  rw [(b.stack_maps p q r).1] at g
  exact congrFun g _

end

section
variable {b : CylinderOps} {d c : Tube M L} {x : WireObject L}

lemma restrictMarks_own (z : Slice b d x) (a : b.cylinderTangle z.p z.p) :
    restrictMarks d (z.placement.obj a) = marks a := by
  have g := uno z.placement a
  rw [z.site] at g
  exact g

lemma restrictMarks_next (z : Slice b d x) (e : Disjoint (range d.f) (range c.f))
    (a : b.cylinderTangle z.p z.p) :
    restrictMarks c (z.placement.obj a) = restrictMarks c x := by
  have g :
      restrictMarks c (z.placement.obj a) = restrictMarks c (z.placement.obj (b.unit z.p)) := by
    funext w; apply gaugePull_mono
    exact (phasedUnary z.placement).insert_eq_off (fun _ => decoratedTangle a)
      (fun _ => decoratedTangle (b.unit z.p))
      (fun h => by
        obtain ⟨_, j⟩ := mem_iUnion.mp h
        change c.f w ∈ range z.placement.embedding.f at j
        rw [z.site] at j
        exact disjoint_left.mp e j ⟨_, rfl⟩)
  rwa [z.image_unit] at g

end

structure Expansion (c d : Tube M L) where
  profile : Band → Band
  embedding_comp_profile : d.f ∘ reparamHeight profile = c.f
  loc (r) : LocalDiffeoAt openBand openBand profile r
  expansion_of_locallyThrough x p : LocallyThrough c x p →
    ∃ q, width q ≤ width p ∧ CanExpand d x q (range profile)

variable {c d : Tube M L}

def interiorExpansion (f : Band → Band) (loc : ∀ r, LocalDiffeoAt openBand openBand f r)
    (e : d.f ∘ reparamHeight f = c.f) (l u : Band) (h : l < u) (k : ∀ t, f t ∈ Ioo l u) :
    Expansion c d :=
  ⟨f, e, loc, fun x p ⟨r, t⟩ => ⟨p, le_rfl, canExpand_Ioo (r := f r) (by
    rw [← (loc r).map, eventually_map]
    exact t.mono fun y a => (subwindow f e (loc y)).mp a)
    h (by rintro _ ⟨t,rfl⟩; exact k t)⟩⟩

def EscapesCompact (d : Tube M L) : Prop :=
  ∀ K : Set L.inside.X, IsCompact K →
    ∃ r, ∀ t, r < t → ∀ y, d.f (y, t) ∉ K

open TangleCategory in
lemma constantMark_zero : constantMark (M := M) 0 = 0 := by
  have e : (boundaryOfBeads (0 : MarkedTorus M)).field = 0 := by
    refine Field.ext ?_ rfl
    change (FramedPoints.empty _).w = 0
    ext; simp [FramedPoints.w, FramedPoints.empty]
  unfold constantMark
  rw [e, gaugePull_zero]

lemma eventually_through_of_escapesCompact (d : Tube M L) (h : EscapesCompact d)
    (x : WireObject L) :
    ∃ r, ∀ t, r < t → Through d x 0 t := by
  obtain ⟨K, k, j⟩ := mem_cocompact.mp
    ((UniformEnds.act (decoratedTangle x) Unit).agree (UniformEnds.act (decoratedTangle EnhancedSewing.emptyTangle)))
  obtain ⟨r, u⟩ := h K k
  refine ⟨r, fun t ht y => ?_⟩
  rw [constantMark_zero]
  exact (gaugePull_mono (j (u t ht y) ())).trans (congrFun (gaugePull_zero d.f) _)

def escapingExpansion (f : Band → Band) (loc : ∀ r, LocalDiffeoAt openBand openBand f r)
    (e : d.f ∘ reparamHeight f = c.f) (l : Band) (k : ∀ t, l < f t) (h : EscapesCompact d) :
    Expansion c d :=
  ⟨f, e, loc, fun x _ _ => by
    obtain ⟨_, t⟩ := eventually_through_of_escapesCompact d h x
    exact ⟨0,Nat.zero_le _,canExpand_Ioi (a := l) t (by rintro _ ⟨s,rfl⟩; exact k s)⟩⟩

def toCutCollar (c : Tube M L) : CutCollar .lifted where
  z := unmarked L
  Y := M.torus.toOpenManifold
  band := c.f
  localDiffeoAt := place_here c
  inj := c.inj
  proper u v := by
    have h : (Prod.snd ⁻¹' Icc u v : Set (M.torus.X × Band)) = univ ×ˢ Icc u v :=
      Set.ext fun _ => (and_iff_right trivial).symm
    rw [h]
    exact (Manifold.Collars.SupportedReparametrization.properBand c.preservesOrientation.regular
        c.inj).proper _ (CutCollar.bandIcc u v)
  exists_zeroOnCollar := ⟨_, UniformEnds.act (decoratedTangle EnhancedSewing.emptyTangle), fun _ => rfl⟩

/-- H-level paths. -/
structure IsotopyInvariant (Q : PhasedCategories) : Prop where
  plot {L : Manifold.Collars.CollaredPiece 2} (x : ℝ → WireObject L) (v : DecoratedTangleFamilyOn R univ (fun r => decoratedTangle (x r))) :
    Nonempty (CategoryTheory.BigradedDG.Morita.CohomologyIso (Q.C (unmarked L)) (x 0) (x 1))
  isIsotopicToId {L : Manifold.Collars.CollaredPiece 2} {e : Manifold.Collars.OrientedEmbedding L.inside L.inside} (x : WireObject L) (v : IsIsotopicToId e) :
    Nonempty (CategoryTheory.BigradedDG.Morita.CohomologyIso (Q.C (unmarked L)) x ((send e).obj x))

lemma exists_path_to_regular_slice {h} (G : CutCollar h) (x : DecoratedTangle G.Signature)
    (r : Band) :
    ∃ f : ℝ → DecoratedTangle G.Signature, f 0 = x ∧ DecoratedTangleFamilyOn R univ f ∧
      (∃ p, G.Spans (f 1) r p) ∧ ∀ z ∉ range G.band, (f 1).field z = x.field z := by
  obtain ⟨q, hq, w, wf, -⟩ := ((G.transverseToSlice_often x r).and_eventually
    (Reparametrization.single r univ univ_mem)).exists
  obtain ⟨p, e⟩ := G.exists_pointLabel x q hq
  have tr : ∀ r ∈ ({q} : Set Band), G.TransverseToSlice x.field r := by simpa
  refine ⟨fun t => w.act G t x tr, DecoratedTangle.ext (w.field_zero G _), ?_, ⟨p, ?_⟩, ?_⟩
  · exact w.family G (.const x) (fun _ _ => tr) id (fun _ _ => smoothAt_id.smoothGermWithin)
      (fun _ _ => rfl)
  · exact wf.through (x := fun _ => x) _ (fun _ => e)
  intro z hz
  have same : w.lift G 1 =ᶠ[𝓝 z] id := (w.near_out G hz).mono fun _ t => t 1
  exact (gaugePull_germ _ same rfl).trans (congrFun (gaugePull_id _) z)

variable {Q : PhasedCategories}

abbrev Isomorphic (Q : PhasedCategories) (x y : WireObject L) :=
  Nonempty (CategoryTheory.BigradedDG.Morita.CohomologyIso (Q.C (unmarked L)) x y)

lemma iso_trans {x y z : WireObject L} (h : Isomorphic Q x y) (k : Isomorphic Q y z) :
    Isomorphic Q x z :=
  ⟨h.some.trans k.some⟩

lemma exists_locallyThrough (a : IsotopyInvariant Q) (d : Tube M L) (x : WireObject L) :
    ∃ y, Isomorphic Q x y ∧ (∃ p, LocallyThrough d y p) ∧
      ∀ c : Tube M L, Disjoint (range d.f) (range c.f) → restrictMarks c y = restrictMarks c x := by
  obtain ⟨f, g, w, ⟨p, t⟩, k⟩ := exists_path_to_regular_slice (toCutCollar d) (decoratedTangle x) 0
  have h := a.plot (fun t => basedTangle (unmarked L) (f t)) w
  rw [g] at h
  refine ⟨_, h, ⟨p, 0, t.mono fun _ u y => u () y⟩, fun c o => funext fun z => ?_⟩
  exact gaugePull_mono (k (c.f z) (disjoint_left.mp o.symm ⟨z, rfl⟩))

variable {I : Type}

/-- Geometry criterion. -/
structure DisjointExpansions (c : I → Tube M L) where
  enlarged : I → Tube M L
  disjoint_ranges : Pairwise (fun i j => Disjoint (range (enlarged i).f) (range (enlarged j).f))
  expansion (i) : Expansion (c i) (enlarged i)

namespace DisjointExpansions
variable {c : I → Tube M L} (D : DisjointExpansions c)

lemma subset (i) : range (c i).f ⊆ range (D.enlarged i).f := by
  rw [← (D.expansion i).embedding_comp_profile]
  exact range_comp_subset_range _ _

include D

lemma scatter {i j} (h : i ≠ j) : Disjoint (range (c i).f) (range (c j).f) :=
  (D.disjoint_ranges h).mono (D.subset i) (D.subset j)

lemma locally_through (a : IsotopyInvariant Q) (x : WireObject L) {s : Set I} (fin : s.Finite) :
    ∃ y, Isomorphic Q x y ∧ ∀ i ∈ s, ∃ p, LocallyThrough (c i) y p := by
  induction s, fin using Set.Finite.induction_on with
  | empty => exact ⟨x, ⟨.refl ..⟩, fun _ e => e.elim⟩
  | @insert i s n _ ih =>
    obtain ⟨z, h, k⟩ := ih
    obtain ⟨y, g, o, e⟩ := exists_locallyThrough a (c i) z
    refine ⟨y, iso_trans h g, ?_⟩
    rintro j (rfl|t)
    · exact o
    obtain ⟨p, r, u⟩ := k j t
    exact ⟨p, r, u.mono fun _ h => by
      unfold Through; rw [e _ (D.scatter (ne_of_mem_of_not_mem t n).symm)]; exact h⟩

variable [Fintype I] (b : CylinderOps) (a : IsotopyInvariant Q)
include a

lemma share (x : WireObject L) (p : I → MarkedTorus M) (t : ∀ i, LocallyThrough (c i) x (p i)) :
    ∃ g : SlicedWire b c, Isomorphic Q x g.x ∧ ∀ i, width (g.slice i).p ≤ width (p i) := by
  choose q k w using fun i => (D.expansion i).expansion_of_locallyThrough x (p i) (t i)
  obtain ⟨e, h, _, f⟩ := isIsotopicToId D.enlarged D.disjoint_ranges x q _ w
  let y := (send e).obj x
  have read (i) : Slice.ProductSlice (c i) y (q i) :=
    (tinted ..).mp fun r =>
      (subwindow _ (D.expansion i).embedding_comp_profile ((D.expansion i).loc r)).mpr (f i _ ⟨_, rfl⟩)
  exact ⟨⟨y, fun i => (read i).slice b⟩, a.isIsotopicToId x h, k⟩

lemma channels : WidthReduction Q b c where
  exists_sliced x := by
    obtain ⟨y, h, t⟩ := D.locally_through a x (Set.finite_univ)
    choose p u using fun i => t i trivial
    obtain ⟨g, k, _⟩ := D.share b a y p u
    exact ⟨g, iso_trans h k⟩
  decrease g i x := by
    rintro ⟨q, hq, l, r, rfl⟩
    classical
    let z := g.slice i
    let plug := (b.stack z.p q z.p).obj l r
    let x := z.placement.obj plug
    let p := update (fun j => (g.slice j).p) i q
    have t (j) : LocallyThrough (c j) x (p j) := by
      by_cases n : j = i
      · subst j
        unfold LocallyThrough Through x
        rw [restrictMarks_own, show p i = q from update_self ..]
        exact slot_locallyThrough ..
      refine ⟨0, .of_forall fun u => ?_⟩
      unfold Through x p
      rw [restrictMarks_next z (D.scatter (Ne.symm n)), update_of_ne n]
      exact (tinted ..).mpr (g.slice j).reads u
    obtain ⟨y, h, k⟩ := D.share b a x p t
    have dec := lt_of_le_of_lt (k i) (show width (p i) < width (g.slice i).p by simpa [p])
    refine ⟨y, Finset.sum_lt_sum ?_ ⟨i, Finset.mem_univ _, dec⟩, h⟩
    intro j _
    by_cases e : j = i
    · subst j; exact dec.le
    simpa [p, e] using k j

end DisjointExpansions

end

end OAI.Geometry.Skein.ThroughStrand

namespace OAI.Geometry.Skein.ThroughStrand

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set
open PhasedTangle FramedFamily EnhancedSewing CylinderMovie

private lemma map_refl (L : Manifold.Collars.CollaredPiece 2) :
    phasedUnary (send (.refl L.inside)) = selfOp (site (unmarked L)) :=
  Insertion.insertionSample_ext rfl (fun _ => decoratedTangle emptyTangle)
    (congrArg decoratedTangle (emptyInsertions.unary_empty ..))

theorem isotopyInvariant {Q : PhasedCategories} {A : CylinderAlgebra .lifted}
    (m : PhasedComparison Q A) :
    IsotopyInvariant Q where
  plot x v := ⟨m.transportIso ⟨fun t => decoratedTangle (x t), rfl, rfl,
    v.reparam (show SmoothChangeOn R R unitIntervalSet univ id from
      ⟨mapsTo_univ .., fun _ _ => smoothAt_id.smoothGermWithin⟩)⟩⟩
  isIsotopicToId {L} {e} x v := by
    obtain ⟨f, f₀, f₁, h⟩ := v
    have w : PlacesFamilyOn R unitIntervalSet f :=
      fun z _ => (smoothAt_of_global h z).smoothGermWithin
    let r : OperationPath (selfOp (site (unmarked L))) (phasedUnary (send e)) :=
      ⟨fun t => phasedUnary (send (f t)),
        by rw [f₀,map_refl], by rw [f₁], emptyUnary_family .lifted w⟩
    exact ⟨m.transportIso (r.onAct (decoratedTangle x))⟩

end

end OAI.Geometry.Skein.ThroughStrand
