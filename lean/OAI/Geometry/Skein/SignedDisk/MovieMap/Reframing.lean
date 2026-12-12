import OAI.Geometry.Skein.SignedDisk.MovieMap.Interchange

/-!
Changes of conormal frame with positive determinant preserve the movie comparisons and their gluing
laws.
-/

/-! Positive-determinant reframings, preserved by sheet operations. -/

namespace OAI.Geometry.Skein.SignedDisk.MovieMap

noncomputable section

set_option maxRecDepth 2000
set_option maxHeartbeats 60000

open SignedDisk OAI.Algebra.BigradedComplex
open OAI.CategoryTheory.BigradedDG
open ResolutionCube
open OAI.CategoryTheory.BigradedDG.Morita.CohomologyIso (Square)
variable {S T : Morita.BundledCategory}
open Projection
open Lee.Diagram (OrientedBoundary Word)
open Function Set Filter
open scoped Classical _root_.Topology ContDiff
variable {A B C D L R : OrientedBoundary} {x y z : Word A B} {u v w : Tangle A B}
variable {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J]

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def EquivalentConormals (p q : E →L[ℝ] TransversePlane) : Prop :=
  ∃ L : TransversePlane →ₗ[ℝ] TransversePlane, 0 < L.det ∧ ∀ v, q v = L (p v)

def EquivalentFields (s t : ConormalField E) : Prop := ∀ x, EquivalentConormals (s x) (t x)

namespace EquivalentConormals

variable {p q r : E →L[ℝ] TransversePlane}

lemma refl (p : E →L[ℝ] TransversePlane) : EquivalentConormals p p :=
  ⟨LinearMap.id, by simp, fun _ => rfl⟩

lemma symm (h : EquivalentConormals p q) : EquivalentConormals q p := by
  obtain ⟨l, c, d⟩ := h
  let e := l.equivOfDetNeZero c.ne'
  refine ⟨e.symm, ?_, fun x => by rw [d]; exact (e.symm_apply_apply _).symm⟩
  apply pos_of_mul_pos_left _ c.le
  rw [← LinearMap.det_comp,
    show e.symm.toLinearMap.comp l = LinearMap.id from LinearMap.ext (fun _ => e.symm_apply_apply _)]
  simp

lemma zero (h : EquivalentConormals p q) (z : p = 0) : q = 0 := by
  obtain ⟨_, _, e⟩ := h
  ext1; simp [e, z]

lemma eq_zero (h : EquivalentConormals p q) : p = 0 ↔ q = 0 :=
  ⟨h.zero, h.symm.zero⟩

lemma pre (h : EquivalentConormals p q) (s : F →L[ℝ] E) :
    EquivalentConormals (p.comp s) (q.comp s) :=
  let ⟨l, c, d⟩ := h
  ⟨l, c, fun _ => d _⟩

end EquivalentConormals

namespace EquivalentFields

variable {s t r : ConormalField E}

lemma refl (s : ConormalField E) : EquivalentFields s s := fun _ => .refl _

lemma symm (h : EquivalentFields s t) : EquivalentFields t s := fun x => (h x).symm

lemma support_eq (h : EquivalentFields s t) : support s = support t :=
  Set.ext (fun x => not_congr (h x).eq_zero)

lemma intro (e : support s = support t) (h : ∀ x ∈ support s, EquivalentConormals (s x) (t x)) :
    EquivalentFields s t := by
  intro x
  by_cases m : x ∈ support s
  · exact h x m
  rw [off_support.mp m, off_support.mp (e ▸ m : x ∉ support t)]
  exact .refl _

lemma add {p q : ConormalField E} (h : EquivalentFields s t) (k : EquivalentFields p q)
    (d : Apart s p) : EquivalentFields (s + p) (t + q) := by
  intro x
  rw [Pi.add_apply, Pi.add_apply]
  by_cases m : x ∈ support s
  · have z := off_support.mp (d m)
    rw [z, (k x).zero z, add_zero, add_zero]
    exact h x
  have z := off_support.mp m
  rw [z, (h x).zero z, zero_add, zero_add]
  exact k x

lemma pullback (h : EquivalentFields s t) (f : F → E) :
    EquivalentFields (MovieMap.pullback f s) (MovieMap.pullback f t) :=
  fun _ => (h _).pre _

lemma productRegion (h : EquivalentFields s t) :
    EquivalentFields (MovieMap.productRegion s) (MovieMap.productRegion t) :=
  fun _ => (h _).pre _

lemma strand {s t : ConormalField Space} (h : EquivalentFields s t) (a : PlanarRescaling) :
    EquivalentFields (a.strand s) (a.strand t) :=
  fun _ => (h _).pre _

variable {s t p q : ConormalField (ℝ × E)}

lemma send (h : EquivalentFields s t) (a : Scale) : EquivalentFields (a.send s) (a.send t) :=
  fun _ => (h _).pre _

lemma restrict (h : EquivalentFields s t) (x) :
    EquivalentFields (MovieMap.restrict s x) (MovieMap.restrict t x) :=
  fun _ => (h _).pre _

lemma join (h : EquivalentFields s t) (k : EquivalentFields p q) (m : Mate s p) (n : Mate t q)
    (a : AdjacentIntervals) :
    EquivalentFields (a.join s p) (a.join t q) := by
  rintro ⟨x, y⟩
  rcases le_total x a.right.lo with l|l
  · rw [m.left l, n.left l]; exact h.send _ _
  · rw [m.right (a.gap.trans l), n.right (a.gap.trans l)]; exact k.send _ _

end EquivalentFields

lemma TransverseSlices.equivalentFields {s t : ConormalField (ℝ × E)} (h : TransverseSlices s)
    (k : TransverseSlices t)
    (a : RegularField s) (b : RegularField t)
    (e : ∀ x, EquivalentFields (restrict s x) (restrict t x)) : EquivalentFields s t := by
  have m : support s = support t := by
    ext ⟨x, y⟩; rw [h.mem, k.mem, (e x).support_eq]
  apply EquivalentFields.intro m
  rintro ⟨x, y⟩ z
  have g := b.normal (m ▸ z : (x, y) ∈ support t)
  rw [←m] at g
  have surj : Surjective (s (x, y)) :=
    fun q => let ⟨v, d⟩ := h x y z q; ⟨(0, v), d⟩
  obtain ⟨l, c, d⟩ := e x y
  refine ⟨l, c, fun v => ?_⟩
  obtain ⟨w, r⟩ := h x y z (s (x, y) v)
  change s (x, y) (0, w) = _ at r
  have u := (a.normal z).kernel g z surj (w := v - (0, w)) (by rw [map_sub, r, sub_self])
  rw [map_sub, sub_eq_zero] at u
  rw [u, ←r]
  exact d w

abbrev ReframedTangle (u v : Tangle A B) := EquivalentFields u.field v.field

abbrev ReframedMovie {u' v' : Tangle A B} (m : Movie u v) (n : Movie u' v') :=
  EquivalentFields m.field n.field

namespace ReframedTangle

lemma refl (u : Tangle A B) : ReframedTangle u u := EquivalentFields.refl _

lemma symm (h : ReframedTangle u v) : ReframedTangle v u := EquivalentFields.symm h

lemma fit (h : ReframedTangle u v) (a) : ReframedTangle (u.fit a) (v.fit a) :=
  h.send _

lemma place (h : ReframedTangle u v) (a) : ReframedTangle (u.place a) (v.place a) :=
  h.strand _

lemma stack {p q : Tangle B C} (h : ReframedTangle u v) (k : ReframedTangle p q) (e d a) :
    ReframedTangle (u.stack p e a) (v.stack q d a) :=
  h.join k (tangle_mate u p e) (tangle_mate v q d) a

lemma still (h : ReframedTangle u v) : ReframedMovie u.still v.still := h.productRegion

end ReframedTangle

namespace ReframedMovie

variable {u' v' w' : Tangle A B} {m : Movie u v} {n : Movie u' v'}

lemma bot (h : ReframedMovie m n) : ReframedTangle u u' := by
  unfold ReframedTangle; rw [←m.bottom, ←n.bottom]; exact h.restrict _

lemma top (h : ReframedMovie m n) : ReframedTangle v v' := by
  unfold ReframedTangle; rw [←m.top_eq, ←n.top_eq]; exact h.restrict _

lemma cat {a : Movie v w} {b : Movie v' w'} (h : ReframedMovie m n) (k : ReframedMovie a b) (t) :
    ReframedMovie (m.cat a t) (n.cat b t) :=
  h.join k (m.mate a) (n.mate b) t

lemma isotopy_iff (x : MovieMap.Isotopy u v) (y : MovieMap.Isotopy u' v') :
    ReframedMovie x.toMovie y.toMovie ↔ ∀ t, ReframedTangle (x.step t) (y.step t) :=
  ⟨fun h t => h.restrict t, x.transverseSlices.equivalentFields y.transverseSlices x.regularFamily
      y.regularFamily⟩

end ReframedMovie

end

end OAI.Geometry.Skein.SignedDisk.MovieMap

namespace OAI.Geometry.Skein.SignedDisk.MovieMap

noncomputable section

set_option maxRecDepth 2000
set_option maxHeartbeats 60000

open SignedDisk OAI.Algebra.BigradedComplex
open OAI.CategoryTheory.BigradedDG
open ResolutionCube
open OAI.CategoryTheory.BigradedDG.Morita.CohomologyIso (Square)
variable {S T : Morita.BundledCategory}
open Projection
open Lee.Diagram (OrientedBoundary Word)
open Function Set Filter
open scoped Classical _root_.Topology ContDiff
variable {A B C D E F L R : OrientedBoundary} {x y z : Word A B} {u v w : Tangle A B}
variable {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J]

variable (τ : WebSector.Base)
open OAI.CategoryTheory.BigradedDG.Morita.CohomologyIso

variable {u' v' : Tangle A B}

lemma RepresentsMap.reframedTangle {F : Sectors} {D : WordModel F} {f : CubeHom D x y}
    {m : Movie u v} {n : Movie u' v'}
    (h : RepresentsMap D m f) (e : ReframedMovie m n) : RepresentsMap D n f := by
  have b : area n.wall full = area m.wall full := by
    rw [area_box, area_box]
    exact congrArg (· ∩ _) e.support_eq.symm
  exact h.representsLocalMap.unframed (n.regular _) ⟨b.subset, fun p _ => EquivalentFields.symm e p⟩
    b

lemma ReframedTangle.readsWord (h : ReframedTangle u v) (p : ReadsWord u x) : ReadsWord v x :=
  ((RepresentsMap.still (D := resolutionCubes) p).reframedTangle h.still).bot

lemma ReframedTangle.sharp (h : ReframedTangle u v) (p : u.Sharp) : v.Sharp :=
  (h.readsWord p.readsWord.choose_spec).sharp

lemma ReframedTangle.ambientIsotopy (h : ReframedTangle u v) (g : AmbientIsotopy) (t) :
    ReframedTangle (g.tangle u t) (g.tangle v t) :=
  h.pullback _

lemma ReframedTangle.reframedMovieOfIsotopy (h : ReframedTangle u v) (g : AmbientIsotopy) :
    ReframedMovie (g.isotopy u).toMovie (g.isotopy v).toMovie :=
  (ReframedMovie.isotopy_iff ..).mpr fun t => by
    rw [AmbientIsotopy.step, AmbientIsotopy.step]; exact h.ambientIsotopy g t

lemma Tangle.Sharp.criticalLevels_eq (p : u.Sharp) :
    u.criticalLevels = singularLevels ((Prod.fst ⁻¹' Icc (-1) 1) ∩ support u.field) :=
  (singularLevels_eq (X := fun _ => u.leaf) (p := ((0 : ℝ), full.a))
    (S := (Prod.fst ⁻¹' Icc (-1) 1) ∩ support u.field)
    (pins := p.pins) p.readsWord.choose_spec.reads (fun _ _ => Iff.rfl)).symm

lemma ReframedTangle.criticalLevels (h : ReframedTangle u v) (p : u.Sharp) :
    u.criticalLevels = v.criticalLevels := by
  rw [p.criticalLevels_eq, (h.sharp p).criticalLevels_eq, h.support_eq]

lemma ReframedMovie.rev {m : MovieMap.Isotopy u v} {n : MovieMap.Isotopy u' v'}
    (h : ReframedMovie m.toMovie n.toMovie) :
    ReframedMovie m.rev.toMovie n.rev.toMovie :=
  (ReframedMovie.isotopy_iff ..).mpr fun _ => by
    rw [Isotopy.step_rev, Isotopy.step_rev]; exact (ReframedMovie.isotopy_iff ..).mp h _

namespace LayoutReframing

structure FrameChange (A B : OrientedBoundary) where
  source : Tangle A B
  target : Tangle A B
  reframedTangle : ReframedTangle source target

structure SharpFrameChange (A B : OrientedBoundary) extends FrameChange A B where
  word : Word A B
  readsWord : ReadsWord source word

abbrev front (i : FrameChange A B) := i.source.formalComplex

abbrev after (i : FrameChange A B) := i.target.formalComplex

def layoutExtension : LayoutExtension (FrameChange A B) (SharpFrameChange A B) front after where
  forgetData := SharpFrameChange.toFrameChange
  map i := i.readsWord.diagramIso.symm.trans (i.reframedTangle.readsWord i.readsWord).diagramIso
  Compatible {i j} f g := ∃ (m : Movie i.source j.source) (n : Movie i.target j.target),
    ReframedMovie m n ∧ f = m.formalMap ∧ g = n.formalMap
  naturality := by
    rintro i j _ _ ⟨m, n, d, rfl, rfl⟩
    obtain ⟨_, p⟩ := RepresentsMap.some resolutionCubes i.readsWord j.readsWord m
    exact ((i.readsWord.square ..).mp p).symm.trans
      (((i.reframedTangle.readsWord i.readsWord).square ..).mp (p.reframedTangle d))
  composition := by
    rintro _ _ _ _ _ _ _ ⟨m, n, d, rfl, rfl⟩ ⟨a, b, e, rfl, rfl⟩
    exact ⟨_, _, d.cat e .mid, (Movie.formalMap_cat ..).symm, (Movie.formalMap_cat ..).symm⟩
  fill i := by
    obtain ⟨g, _, p⟩ := i.source.ambientIsotopy isOpen_univ (subset_univ _)
    obtain ⟨_, x⟩ := p.readsWord
    refine ⟨⟨⟨_, _, i.reframedTangle.ambientIsotopy g _⟩, _, x⟩,
      (g.isotopy i.source).formalIso, (g.isotopy i.target).formalIso,
      ⟨_, _, i.reframedTangle.reframedMovieOfIsotopy g, rfl, rfl⟩,
      ⟨_, _, (i.reframedTangle.reframedMovieOfIsotopy g).rev, ?_, ?_⟩⟩
    · exact congrArg val ((g.isotopy i.source).homologyIso_rev.symm)
    · exact congrArg val ((g.isotopy i.target).homologyIso_rev.symm)

end LayoutReframing

def ReframedTangle.formalIso (h : ReframedTangle u v) :
    HomologyIso u.formalComplex v.formalComplex :=
  LayoutReframing.layoutExtension.extend ⟨_, _, h⟩

lemma ReframedTangle.diagramIso (h : ReframedTangle u v) (p : ReadsWord u x) :
    p.diagramIso.trans h.formalIso = (h.readsWord p).diagramIso := by
  have e : h.formalIso = p.diagramIso.symm.trans (h.readsWord p).diagramIso :=
    LayoutReframing.layoutExtension.site_map ⟨⟨_, _, h⟩, _, p⟩
  rw [e, trans_symm_trans]

lemma ReframedMovie.square {m : Movie u v} {n : Movie u' v'} (h : ReframedMovie m n) :
    Square h.bot.formalIso h.top.formalIso m.formalMap n.formalMap :=
  LayoutReframing.layoutExtension.natural (i := ⟨_, _, h.bot⟩) (j := ⟨_, _, h.top⟩)
    ⟨_, _, h, rfl, rfl⟩

lemma ReframedMovie.homologyIso {m : MovieMap.Isotopy u v} {n : MovieMap.Isotopy u' v'}
    (h : ReframedMovie m.toMovie n.toMovie) :
    Commutes h.bot.formalIso h.top.formalIso m.formalIso n.formalIso :=
  Commutes.via h.square

def ReframedTangle.isoAtBase (h : ReframedTangle u v) : HomologyIso (u.value τ) (v.value τ) :=
  BaseChange.iso τ h.formalIso

lemma ReframedMovie.transportAtBase {m : MovieMap.Isotopy u v} {n : MovieMap.Isotopy u' v'}
    (h : ReframedMovie m.toMovie n.toMovie) :
    Commutes (h.bot.isoAtBase τ) (h.top.isoAtBase τ) (m.transportAtBase τ)
      (n.transportAtBase τ) := by
  cases τ
  · exact h.homologyIso
  · exact h.homologyIso.reduce

lemma ReframedTangle.familyTransport {p q : J → Tangle A B} (a : Tangle.IsFamily p)
    (b : Tangle.IsFamily q)
    (h : ∀ t, ReframedTangle (p t) (q t)) (r s : J) :
    Commutes ((h r).isoAtBase τ) ((h s).isoAtBase τ) (a.familyTransport τ r s)
      (b.familyTransport τ r s) := by
  have d := (ReframedMovie.isotopy_iff (a.segmentIsotopy r s) (b.segmentIsotopy r s)).mpr
    (by intro; rw [Tangle.IsFamily.step_segmentIsotopy, Tangle.IsFamily.step_segmentIsotopy]; exact h _)
  exact d.transportAtBase τ

namespace Sharpening

def Reframed (i : Sharpening u) (j : Sharpening v) := ∀ t, ReframedTangle (i.step t) (j.step t)

namespace Reframed

variable {i : Sharpening u} {j : Sharpening v}

lemma reframedMovie (d : i.Reframed j) : ReframedMovie i.isotopy.toMovie j.isotopy.toMovie :=
  (ReframedMovie.isotopy_iff ..).mpr d

lemma bot (d : i.Reframed j) : ReframedTangle u v := d.reframedMovie.bot

lemma tip (d : i.Reframed j) : ReframedTangle i.sharpTangle j.sharpTangle := d.reframedMovie.top

lemma lifts_termLabeling (d : i.Reframed j) (f) :
    LiftsToMarkedLayout (i.termLabeling f) (j.termLabeling f) d.bot.formalIso := by
  have e := (d.tip.readsWord i.readsWord).unique j.readsWord
  rcases i with ⟨_, _, _, _, n⟩
  rcases j with ⟨_, _, _, _, k⟩
  cases e
  rename_i t m p x s a b
  have h : ReframedTangle t s := d.tip
  have g : ReframedTangle u v := d.bot
  have l : Commutes g.formalIso h.formalIso m.formalIso a.formalIso := d.reframedMovie.homologyIso
  refine ⟨identityIso _, ?_, ?_⟩ <;> dsimp only [termLabeling]
  · unfold Tangle.labels
    rw [h.criticalLevels n.sharp]; exact .refl _
  · have E : h.formalIso.trans k.diagramIso.symm = n.diagramIso.symm := by
      rw [show k.diagramIso = _ from (h.diagramIso n).symm, symm_trans_pair, trans_symm_trans]
    rw [trans_refl, ← assoc, show g.formalIso.trans a.formalIso = _ from l.flip, assoc, E]

lemma reframeIso (d : i.Reframed j) (f) :
    LiftsToMarkedLayout (i.label τ f) (j.label τ f) (d.bot.isoAtBase τ) := by
  cases τ
  · exact d.lifts_termLabeling f
  · exact (d.lifts_termLabeling f).reduce

end Reframed
end Sharpening

end

end OAI.Geometry.Skein.SignedDisk.MovieMap

namespace OAI.Geometry.Skein.SignedDisk.MovieMap

noncomputable section

set_option maxRecDepth 2000
set_option maxHeartbeats 60000

open SignedDisk OAI.Algebra.BigradedComplex
open OAI.CategoryTheory.BigradedDG
open ResolutionCube
open OAI.CategoryTheory.BigradedDG.Morita.CohomologyIso (Square)
variable {S T : Morita.BundledCategory}
open Projection
open Lee.Diagram (OrientedBoundary Word)
open Function Set Filter
open scoped Classical _root_.Topology ContDiff
variable {A B C D E F L R : OrientedBoundary} {x y z : Word A B} {u v w : Tangle A B}
variable {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J]

variable (τ : WebSector.Base)
open OAI.CategoryTheory.BigradedDG.Morita.CohomologyIso

namespace Sharpening

private lemma ambientIsotopy_fit (u : Tangle A B) (g : AmbientIsotopy) (h : (g.tangle u 1).Sharp)
    (a : Subinterval) :
    ∃ i : Sharpening u, i.sharpTangle = (g.tangle u 1).fit a ∧
      ∀ t, i.step t =
        (g.tangle u (mix (-1) 1 t)).fit (Subinterval.one.blend a (mix (-1) 1 t)) := by
  let n := g.isotopy u
  let b t := (n.step t).fit (Subinterval.one.blend a t)
  have f : Tangle.IsFamily b := n.steps.fit (Subinterval.one.blend_plot a)
  have e : b (-1) = u := by unfold b; rw [Subinterval.blend_left, n.start, Tangle.fit_one]
  have l : b 1 = (g.tangle u 1).fit a := by unfold b; rw [Subinterval.blend_right,n.finish]
  let m := (f.segmentIsotopy (-1) 1).retype e l
  have r (t) : m.step t = (n.step (mix (-1) 1 t)).fit (Subinterval.one.blend a (mix (-1) 1 t)) :=
    f.step_segmentIsotopy (-1) 1 t
  have p : FixesBoundary m := by
    intro t
    rw [r, Tangle.fit_w, Tangle.fit_e]
    exact g.fixesBoundary u _
  obtain ⟨_, k⟩ := (h.fit a).readsWord
  exact ⟨⟨_, m, p, _, k⟩, rfl, fun t =>
    (r t).trans (congrArg (Tangle.fit · _) (g.step ..))⟩

lemma near_twins (u : Tangle A B) {U : Set TransversePlane}
    (o : IsOpen U) (s : u.range ⊆ U) (a : Subinterval) :
    ∃ i : Sharpening u, i.Near U a ∧ ∀ v, ReframedTangle u v → ∃ j : Sharpening v,
      i.Reframed j := by
  have m := image_subset_iff.mp s
  obtain ⟨g, r, h⟩ := u.ambientIsotopy (o.preimage continuous_snd) m
  obtain ⟨i, e, d⟩ := ambientIsotopy_fit u g h a
  refine ⟨i, ⟨?_, ?_⟩, ?_⟩
  · intro t
    rw [d]
    refine (Tangle.range_fit ..).trans (image_subset_iff.mpr ?_)
    rw [g.field_pullback]
    exact fun v z => by_contra fun n => n ((r _ v n) ▸ m ((g.support_iff u).mp z))
  · rw [e]; exact fun _ z => Tangle.width_fit z
  · intro v p
    obtain ⟨j, _, b⟩ := ambientIsotopy_fit v g ((p.ambientIsotopy g 1).sharp h) a
    exact ⟨j, fun t => by rw [d, b]; exact (p.ambientIsotopy g _).fit _⟩

lemma twins (u : Tangle A B) :
    ∃ i : Sharpening u, ∀ v, ReframedTangle u v → ∃ j : Sharpening v, i.Reframed j :=
  let ⟨i, _, f⟩ := near_twins u isOpen_univ (subset_univ _) .one
  ⟨i, f⟩

end Sharpening

lemma ReframedTangle.twins (h : ReframedTangle u v) :
    ∃ (i : Sharpening u) (j : Sharpening v), i.Reframed j :=
  let ⟨i, f⟩ := Sharpening.twins u
  ⟨i, f v h⟩

lemma ReframedTangle.range (h : ReframedTangle u v) : u.range = v.range := by
  unfold Tangle.range; rw [h.support_eq]

lemma Juxtaposed.reframedTangle {p q : Tangle C D} {l r : Tangle L R}
    (h : Juxtaposed u p l) (k : Juxtaposed v q r)
    (a : ReframedTangle u v) (b : ReframedTangle p q) : ReframedTangle l r := by
  unfold ReframedTangle; rw [h.conormalField, k.conormalField]
  exact a.add b h.gap.apart

namespace Sharpening.Reframed

variable {i : Sharpening u} {j : Sharpening v}

lemma refl (i : Sharpening u) : i.Reframed i := fun _ => .refl _

lemma place (m : i.Reframed j) (a) : (i.place a).Reframed (j.place a) := by
  intro t; rw [step_place, step_place]; exact (m t).place a

lemma stack {p q : Tangle B C} {k : Sharpening p} {l : Sharpening q}
    (m : i.Reframed j) (n : k.Reframed l) (e d a) :
    (i.stack k e a).Reframed (j.stack l d a) := by
  intro t; rw [step_stack, step_stack]; exact (m t).stack (n t) _ _ _

lemma gap {p q : Tangle C D} {k : Sharpening p} {l : Sharpening q}
    (m : i.Reframed j) (n : k.Reframed l) (g : i.Gap k) : j.Gap l := by
  constructor
  · intro t
    apply Under.lower
    rw [← (m t).range, ← (n t).range]
    exact (g.step t).under
  rw [← m.tip.criticalLevels i.readsWord.sharp, ← n.tip.criticalLevels k.readsWord.sharp]
  exact g.separate

end Sharpening.Reframed

namespace ReframedTangle

lemma isoAtBase_refl (u : Tangle A B) : (ReframedTangle.refl u).isoAtBase τ = identityIso _ := by
  obtain ⟨i⟩ := Sharpening.some u
  exact ((Sharpening.Reframed.refl i).reframeIso τ _).unique (.identityIso _) (i.label_distinctLabels τ)

lemma isoAtBase_place (h : ReframedTangle u v) (a) :
    (BaseChange.place τ u a).trans ((h.place a).isoAtBase τ) =
    (h.isoAtBase τ).trans (BaseChange.place τ v a) := by
  obtain ⟨i, j, m⟩ := h.twins
  exact ((i.baseChange_place τ a _).trans ((m.place a).reframeIso τ _)).unique
    ((m.reframeIso τ _).trans (j.baseChange_place τ a _)) ((j.place a).label_distinctLabels τ)

lemma isoAtBase_stack {p q : Tangle B C} (h : ReframedTangle u v) (g : ReframedTangle p q) (e d a) :
    (BaseChange.stack τ u p e a).trans ((h.stack g e d a).isoAtBase τ) =
    (stackIsos (h.isoAtBase τ) (g.isoAtBase τ)).trans (BaseChange.stack τ v q d a) := by
  obtain ⟨i, j, m⟩ := h.twins
  obtain ⟨k, l, n⟩ := g.twins
  exact ((i.baseChange_stack τ k e a _).trans ((m.stack n e d a).reframeIso τ _)).unique
    (((m.reframeIso τ _).stack (n.reframeIso τ _)).trans (j.baseChange_stack τ l d a _)) ((j.stack l d a).label_distinctLabels τ)

end ReframedTangle

lemma Juxtaposed.reframeIso {p q : Tangle C D} {l r : Tangle L R}
    (h : Juxtaposed u p l) (k : Juxtaposed v q r)
    (a : ReframedTangle u v) (b : ReframedTangle p q) :
    (h.baseChange τ).trans ((h.reframedTangle k a b).isoAtBase τ) =
    (sideIsos h.left h.right (a.isoAtBase τ) (b.isoAtBase τ)).trans (k.baseChange τ) := by
  obtain ⟨_, _, x, y, s, t, d⟩ := h.gap.exists_separated_neighborhoods
  obtain ⟨i, o, f⟩ := Sharpening.near_twins u x s AdjacentIntervals.mid.left
  obtain ⟨j, g, w⟩ := Sharpening.near_twins p y t AdjacentIntervals.mid.right
  have e := o.gap g (fun _ a' _ b' => d _ a' _ b') AdjacentIntervals.mid.gap
  obtain ⟨_, m⟩ := f _ a
  obtain ⟨_, n⟩ := w _ b
  have z := m.gap n e
  have c : (h.sharpening e).Reframed (k.sharpening z) :=
    fun t => (h.step e t).reframedTangle (k.step z t) (m t) (n t)
  exact ((h.cert τ e _).trans (c.reframeIso τ _)).unique
    (((m.reframeIso τ _).side h.left h.right (n.reframeIso τ _)).trans (k.cert τ z _)) ((k.sharpening z).label_distinctLabels τ)

end

end OAI.Geometry.Skein.SignedDisk.MovieMap
