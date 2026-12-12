import OAI.Geometry.ExoticSphere.PageResolution.PageEvaluations
import OAI.Geometry.Manifold.PlanarMulticurve.CheckerboardColoring

/-!
A checkerboard diagram admits an evaluation precisely when all holes are white. The evaluation is
invariant under isotopy.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace PageResolution
open Set Function Filter _root_.Topology
open Skein.EnhancedSewing Pages.PlanarCurves Manifold.PlanarMulticurve Manifold.PlanarIsotopy
  Skein.FramedCurve
open Diagram Annulus.MixedDiagrams

variable {H : CategoryTheory.BigradedDG.Morita.PerfectHulls} {R : PhasedCategories} {n : ℕ}
  {γ η : Set ℂ}

section
open Manifold.Gluing Skein.FramedFamily
private local instance : T2Space ComplexPlane.X := inferInstanceAs (T2Space ℂ)
private local instance : T2Space (ComplexPlane.prod Skein.FramedFamily.R).X :=
  inferInstanceAs (T2Space (ℂ × ℝ))

lemma line_flux (p : Multicurve n γ) (q : Multicurve n η)
    (d : IsotopicWithin ComplexPlane (puncturedPlane n) γ η) :
    MotionIn (region n) (line p) (line q) := by
  obtain ⟨r, hr, e⟩ := d
  obtain ⟨b, h, k⟩ := (Ribbon.smoothFamily_const (P := R) compact_seg (line p)).map
    (N := ComplexPlane.prod R) (f := fun x => Prod.map (r.f x.1) id x.2)
    (fun _ _ _ _ => ((r.smoothAt _).comp (smoothAt_fst.pair smoothAt_snd.fst)).pair smoothAt_snd.snd)
    (fun t _ _ _ => ((r.localDiffeoAt t _).prod localDiffeoAt_id).immersionAt)
    (fun t _ => ((r.f t).injective.prodMap injective_id).injOn)
  have endpoint {δ : Set ℂ} (l : Multicurve n δ) (t : ℝ) (ht : t ∈ seg)
      (m : r.f t '' γ = δ) : b t = line l := by
    rw [k t ht]
    have im : Prod.map (r.f t) id '' (line p).s = (line l).s := by
      rw [line_s, line_s, ←m]
      apply Subset.antisymm
      · rintro _ ⟨x, hx, rfl⟩; exact ⟨⟨x.1, hx.1, rfl⟩, hx.2⟩
      rintro ⟨x, z⟩ ⟨⟨y, hy, hy'⟩, hz⟩
      exact ⟨(y, z), ⟨hy, hz⟩, Prod.ext hy' rfl⟩
    refine Ribbon.ext im ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [Ribbon.map_v hx, line_v p _ hx, line_v l _ (im ▸ mem_image_of_mem _ hx)]
    change derivAt (ComplexPlane.prod R) (ComplexPlane.prod R) (Prod.map (r.f t) id) x
      (0, (1 : ℝ)) = _
    rw [d_prod_apply (r.localDiffeoAt t _).smoothAt smoothAt_id, map_zero, d_id]
    rfl
  refine ⟨b, endpoint p _ seg_zero (by rw [r.start, image_id]), endpoint q _ seg_one e, h, ?_⟩
  intro t ht
  rw [k t ht]
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨hr.maps t (p.sub hx.1), trivial⟩

end

structure PositiveVertical (n : ℕ) (γ : Set ℂ) (f : Skein.TangleCategory.Frame (smoothSlab n)) :
    Prop where
  mem (x : PageCylinder n) : x ∈ Skein.TangleCategory.support f ↔ x.1.val ∈ γ ∧ x.2 = 0
  pos (x : PageCylinder n) : x ∈ Skein.TangleCategory.support f → 0 < f x (0, (1 : ℝ)) 0

lemma pattern_positiveVertical (s : DefiningFunction n γ) : PositiveVertical n γ s.frame where
  mem x := (s.frame_mem x).trans (s.definingPair_zero x)
  pos := by
    rintro ⟨x, z⟩ hx
    obtain ⟨h, k⟩ := ((s.frame_mem _).trans (s.definingPair_zero _)).mp hx
    cases (show z = 0 from k)
    rw [s.frame_apply x h]
    exact show 0 < 1 * (Real.pi / 2) from by positivity

lemma phasedWire_positiveVertical (p : Multicurve n γ) h :
    PositiveVertical n γ (phasedWire p h).tangle.w :=
  pattern_positiveVertical (signedFunctionOfCurve p).toDefiningFunction

lemma generatorWire_positiveVertical (i : MulticurveLabel n) :
    PositiveVertical n i.supportCurves (generatorWire i).tangle.w :=
  phasedWire_positiveVertical _ _

lemma PositiveVertical.inj {f} (l : PositiveVertical n γ f) :
    InjOn Prod.fst (Skein.TangleCategory.support f) :=
  fun x hx y hy e => Prod.ext e ((((l.mem x).mp hx).2).trans ((l.mem y).mp hy).2.symm)

lemma PositiveVertical.fits {f} (l : PositiveVertical n γ f) (p : Multicurve n γ) :
    (mark p).CompatibleFrame f := by
  have s : Skein.TangleCategory.support f = (mark p).s :=
    Set.ext fun x => (l.mem x).trans (mark_mem p x).symm
  refine ⟨s, fun x hx => ?_⟩
  obtain ⟨r, hr, e⟩ := mark_v p hx
  have a : (mark p).v x = r • (0, (1 : ℝ)) := by
    rw [e]; exact (Prod.ext (smul_zero r) (mul_one r)).symm
  rw [a, map_smul]
  exact mul_pos hr (l.pos x (s.symm ▸ hx))

variable (F : Skein.TangleOperad.PerfectAction H R) (g : MixedEvaluation F.action)

lemma graph_wr {w : PhasedTangle (phasedPage n)}
    (j : InjOn Prod.fst (Skein.TangleCategory.support w.tangle.w))
    (v : ∀ x ∈ Skein.TangleCategory.support w.tangle.w, w.tangle.w x (0, (1 : ℝ)) 0 ≠ 0) :
    diagramWrithe F g w.tangle = 0 := by
  apply g.writhe_graph
  · rw [ColoredLink.charge_blueLink]
    exact g.wt_nil (Skein.PhasedTangle.decoratedTangle w)
  · rwa [ColoredLink.blueLink_s]
  · rw [ColoredLink.blueLink_s]
    simpa only [ColoredLink.blueLink, add_zero]

lemma PositiveVertical.wr {w : PhasedTangle (phasedPage n)} (l : PositiveVertical n γ w.tangle.w) :
    diagramWrithe F g w.tangle = 0 :=
  graph_wr F g l.inj (fun _ h => (l.pos _ h).ne')

lemma evaluation_wr_zero (w : PhasedTangle (phasedPage n)) {i}
    (fits : Ribbon.CompatibleFrame i w.tangle.w) (z : diagramWrithe F g w.tangle = 0) :
    liftWire H R w ∈ g.normalizedValues (phasedPageColor n) 0 i 0 := by
  have a :=
    g.normalizedValues_actual (phasedPageColor n) (Skein.PhasedTangle.decoratedTangle w) rfl fits
  rw [g.wt_nil _] at a
  change _ ∈ g.normalizedValues (phasedPageColor n) 0 i (-diagramWrithe F g w.tangle) at a
  rw [z, neg_zero] at a
  exact a

lemma PositiveVertical.evaluation {w : PhasedTangle (phasedPage n)}
    (l : PositiveVertical n γ w.tangle.w) (p : Multicurve n γ) :
    liftWire H R w ∈ evaluateDiagram F g n (line p) 0 := by
  rw [evaluateDiagram_eq F g (line_in p)]
  exact evaluation_wr_zero F g w (l.fits p) (l.wr F g)

lemma pattern_charge (s : DefiningFunction n γ) :
    cohomologyClass (slab n).inside.toOpenManifold s.frame = s.cohomologyClass :=
  of_pic s.realizes_coloring

lemma mark_accept (c : FramedDiagrams) (p : Multicurve n γ) :
    (mark p).AdmitsFraming 0 ↔ EvenAtPunctures n (label n γ) := by
  let s := signedFunctionOfCurve p
  let t := s.toDefiningFunction
  have f := (pattern_positiveVertical t).fits p
  have d := c.regular_pic t.tangle
  rw [←nonnegative_iff p s]
  constructor
  · intro h
    obtain ⟨v, e⟩ := c.parity (slab n).inside h d f.supp
    apply t.positiveAtPunctures_of_double (x := -v)
    change 0 = cohomologyClass (slab n).inside.toOpenManifold t.frame + (v + v) at e
    rw [pattern_charge] at e
    exact (eq_neg_of_add_eq_zero_left e.symm).trans (neg_add _ _)
  · intro h
    have a := f.accept d
    rwa [pattern_charge, t.positiveAtPunctures_iff.mp h] at a

lemma evaluation_admitsPhase (p : Multicurve n γ) {k} {x : pageCategory H R n}
    (h : x ∈ evaluateDiagram F g n (line p) k) : EvenAtPunctures n (label n γ) := by
  rw [evaluateDiagram_eq F g (line_in p)] at h
  exact (mark_accept g.toFramedDiagrams p).mp (g.val_accept (g.normalizedValues_val h))

lemma twice_page (n : ℕ) : NoTwoTorsion (PageCylinder n) := by
  intro u e
  apply (picardIso n).injective
  have a := congrArg (picardIso n) e
  rw [map_add, map_zero] at a
  rw [map_zero]
  funext i
  have k := congrFun a i
  rw [Pi.add_apply, Pi.zero_apply] at k
  rw [Pi.zero_apply]; omega

lemma pageCategory_ff (h : F.action.ForgetFullyFaithful) (n : ℕ) :
    (F.action.forgetPhase (phasedPageColor n)).underlying.FullyFaithful :=
  h _ (vanish_zero n) (vanish_one n)

lemma evaluation_diff (h : F.action.ForgetFullyFaithful) {i} {x y : pageCategory H R n} {k k'}
    (p : x ∈ g.normalizedValues (phasedPageColor n) 0 i k) (q : y ∈ g.normalizedValues
        (phasedPageColor n) 0 i k') :
    ∃ d, k + 2*d = k' ∧ Nonempty ((pageCategory H R n).ShiftedIso x y
        (AnnularWords.writheShift d)) := by
  obtain ⟨d, a, ⟨c⟩⟩ :=
    g.normalizedValues_bare (twice_page n) (g.normalizedValues_erase p) (g.normalizedValues_erase q)
  exact ⟨d, a rfl, ⟨CategoryTheory.BigradedDG.Morita.BundledCategory.ShiftedIso.lift
        (pageCategory_ff F h n) c⟩⟩

lemma evaluation_isomorphic (h : F.action.ForgetFullyFaithful) {i} {x y : pageCategory H R n} {k}
    (p : x ∈ g.normalizedValues (phasedPageColor n) 0 i k) (q : y ∈ g.normalizedValues
        (phasedPageColor n) 0 i k) :
    (pageCategory H R n).Isomorphic x y :=
  CategoryTheory.BigradedDG.Morita.BundledCategory.Isomorphic.lift (pageCategory_ff F h n)
    (g.normalizedValues_bare_like (twice_page n) (g.normalizedValues_erase p)
        (g.normalizedValues_erase q))

lemma evaluation_generator [BoundaryClassification] (b : OneToThree n) (p : EssentialMulticurve n γ)
    (i : MulticurveLabel n)
    (e : label n γ = i.multiplicities) :
    generator H R i ∈ evaluateDiagram F g n (line p.toMulticurve) 0 := by
  have k := MulticurveLabel.face_eq (i := i) (i.genuine.essentialMulticurve b)
  rw [evaluateDiagram_flux F g (line_flux p.toMulticurve i.face_clean.toMulticurve
    ((p.equiv b i.face_clean).mp (e.trans k.symm)))]
  exact (generatorWire_positiveVertical i).evaluation F g _

lemma evaluation_evaluateDiagram_diff (h : F.action.ForgetFullyFaithful) {a : SlabDiagram}
    {x y : pageCategory H R n} {k k'}
    (p : x ∈ evaluateDiagram F g n a k) (q : y ∈ evaluateDiagram F g n a k') :
    ∃ d, k + 2*d = k' ∧ Nonempty ((pageCategory H R n).ShiftedIso x y
        (AnnularWords.writheShift d)) := by
  unfold evaluateDiagram at p q
  split at p
  next ha =>
    rw [dite_eq_left ha] at q
    exact evaluation_diff F g h p q
  exact p.elim

lemma evaluation_evaluateDiagram_isomorphic (h : F.action.ForgetFullyFaithful) {a : SlabDiagram}
    {x y : pageCategory H R n} {k}
    (p : x ∈ evaluateDiagram F g n a k) (q : y ∈ evaluateDiagram F g n a k) :
    (pageCategory H R n).Isomorphic x y := by
  unfold evaluateDiagram at p q
  split at p
  next ha =>
    rw [dite_eq_left ha] at q
    exact evaluation_isomorphic F g h p q
  exact p.elim

include g in
lemma PositiveVertical.isomorphic [BoundaryClassification] (h : F.action.ForgetFullyFaithful)
    (b : OneToThree n)
    {w : PhasedTangle (phasedPage n)} (l : PositiveVertical n γ w.tangle.w)
      (p : EssentialMulticurve n γ) (i : MulticurveLabel n)
    (e : label n γ = i.multiplicities) :
    (pageCategory H R n).Isomorphic (liftWire H R w) (generator H R i) :=
  evaluation_evaluateDiagram_isomorphic F g h (l.evaluation F g p.toMulticurve)
    (evaluation_generator F g b p i e)

end PageResolution

end

end OAI.Geometry.ExoticSphere
