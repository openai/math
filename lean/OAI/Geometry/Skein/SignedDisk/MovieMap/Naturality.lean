import OAI.Geometry.Skein.SignedDisk.MovieMap.ArbitraryEnds

/-!
Isotopy transport commutes with stacking and disjoint juxtaposition.
-/

namespace OAI.Geometry.Skein.SignedDisk.MovieMap

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option maxRecDepth 2000
set_option maxHeartbeats 60000

open SignedDisk OAI.Algebra.BigradedComplex
open OAI.CategoryTheory.BigradedDG
open ResolutionCube
open OAI.CategoryTheory.BigradedDG.Morita.CohomologyIso
variable {S T : Morita.BundledCategory}
open Projection
open Lee.Diagram (OrientedBoundary Word)
open Function Set Filter
open scoped Classical _root_.Topology ContDiff
variable {A B C D E F L R : OrientedBoundary} {x y z : Word A B} {u v w : Tangle A B}
variable {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J]

def Commutes {x y X Y : S} (a : S.Iso x X) (b : S.Iso y Y)
    (c : S.Iso x y) (d : S.Iso X Y) :=
  c.trans b = a.trans d

namespace Commutes

variable {x y z X Y Z : S}

lemma refl (a : S.Iso x y) : Commutes (.refl _ _) (.refl _ _) a a :=
  (trans_refl _).trans (refl_trans _).symm

variable {a : S.Iso x X} {b : S.Iso y Y} {c : S.Iso x y} {d : S.Iso X Y}

lemma eqn (h : Commutes a b c d) : c.trans b = a.trans d := h

lemma flip (h : Commutes a b c d) : Commutes c d a b := Eq.symm h

lemma square (h : Commutes a b c d) : Square a b c.val d.val :=
  (square_val ..).mpr h

lemma via (h : Square a b c.val d.val) : Commutes a b c d :=
  (square_val ..).mp h

lemma reverse (h : Commutes a b c d) : Commutes a.symm b.symm d c :=
  Commutes.via h.square.symm

lemma «over» (h : Commutes a b c d) : Commutes b a c.symm d.symm :=
  h.flip.reverse.flip

lemma trans {a' : S.Iso X z} {b' : S.Iso Y Z} {f : S.Iso z Z}
    (h : Commutes a b c d) (k : Commutes a' b' d f) :
    Commutes (a.trans a') (b.trans b') c f :=
  Commutes.via (h.square.trans k.square)

lemma cat {c' : S.Iso y z} {d' : S.Iso Y Z} {e : S.Iso z Z}
    (h : Commutes a b c d) (k : Commutes b e c' d') :
    Commutes a e (c.trans c') (d.trans d') :=
  (h.flip.trans k.flip).flip

lemma unique {c' : S.Iso x y} (h : Commutes a b c d) (k : Commutes a b c' d) :
    c = c' := (b.cancel_right ..).mp (h.eqn.trans k.eqn.symm)

end Commutes

section
open _root_.OAI.Geometry.Skein.SignedDisk.WebSector (BoundaryDegree Base)
variable {a b c d i j : WebSector.BoundaryDegree} {t : Base}

lemma Commutes.byX
    {x y X Y : WebComplexes t a b} {x' y' X' Y' : WebComplexes t b c}
    {s : HomologyIso x X} {q : HomologyIso y Y} {f : HomologyIso x y} {g : HomologyIso X Y}
    {s' : HomologyIso x' X'} {q' : HomologyIso y' Y'} {f' : HomologyIso x' y'}
      {g' : HomologyIso X' Y'}
    (h : Commutes s q f g) (k : Commutes s' q' f' g') :
    Commutes (stackIsos s s') (stackIsos q q') (stackIsos f f') (stackIsos g g') :=
  Commutes.via (stackMaps_square h.square k.square)

lemma Commutes.byY (l : i = a+c) (r : j = b+d)
    {x y X Y : WebComplexes t a b} {x' y' X' Y' : WebComplexes t c d}
    {s : HomologyIso x X} {q : HomologyIso y Y} {f : HomologyIso x y} {g : HomologyIso X Y}
    {s' : HomologyIso x' X'} {q' : HomologyIso y' Y'} {f' : HomologyIso x' y'}
      {g' : HomologyIso X' Y'}
    (h : Commutes s q f g) (k : Commutes s' q' f' g') :
    Commutes (sideIsos l r s s') (sideIsos l r q q') (sideIsos l r f f') (sideIsos l r g g') :=
  Commutes.via (sideMaps_square l r h.square k.square)

end

structure LayoutExtension (Config Code : Type) (X Y : Config → S) where
  forgetData : Code → Config
  map : ∀ i, S.Iso (X (forgetData i)) (Y (forgetData i))
  Compatible : ∀ {i j}, S.cohomology (X i) (X j) → S.cohomology (Y i) (Y j) → Prop
  naturality {i j : Code} {f g} :
    Compatible (i := forgetData i) (j := forgetData j) f g → Square (map i) (map j) f g
  composition {i j k : Config} {f g h l} :
    Compatible (i := i) (j := j) f g → Compatible (i := j) (j := k) h l → Compatible (h ⋄ f) (l ⋄ g)

  fill (i) : ∃ (j : Code) (p : S.Iso (X i) (X (forgetData j))) (q : S.Iso (Y i) (Y (forgetData j))),
    Compatible p.val q.val ∧ Compatible p.inv q.inv

namespace LayoutExtension

variable {Config Code : Type} {X Y : Config → S}
    (H : LayoutExtension Config Code X Y)

def extend (i : Config) : S.Iso (X i) (Y i) :=
  let j := (H.fill i).choose
  let p := (H.fill i).choose_spec.choose
  let q := (H.fill i).choose_spec.choose_spec.choose
  (p.trans (H.map j)).trans q.symm

lemma filled (i) :
    ∃ (j : Code) (p : S.Iso (X i) (X (H.forgetData j))) (q : S.Iso (Y i) (Y (H.forgetData j))),
    H.Compatible p.val q.val ∧ H.Compatible p.inv q.inv ∧
    Commutes (H.extend i) (H.map j) p q := by
  refine ⟨_, _, _, (H.fill i).choose_spec.choose_spec.choose_spec.1,
    (H.fill i).choose_spec.choose_spec.choose_spec.2, ?_⟩
  unfold Commutes extend
  dsimp only
  rw [assoc (Morita.CohomologyIso.trans _ _), symm_trans, trans_refl]

lemma site_map (j) : H.extend (H.forgetData j) = H.map j := by
  obtain ⟨k, p, q, h, _, f⟩ := H.filled (H.forgetData j)
  exact f.flip.unique (Commutes.via (H.naturality h)).flip

lemma natural {i j} {f g} (h : H.Compatible (i := i) (j := j) f g) :
    Square (H.extend i) (H.extend j) f g := by
  obtain ⟨k, p, q, _, a, b⟩ := H.filled i
  obtain ⟨l, r, s, c, _, d⟩ := H.filled j
  have w := d.over.square.mul ((H.naturality (H.composition (H.composition a h) c)).mul b.square)
  rw [symm_val, symm_val] at w
  simpa only [Morita.cohomComp_assoc, inv_val, Morita.cohomComp_id, inv_val_mul] using w

end LayoutExtension

lemma Isotopy.flow_commutes_formalIso (p : MovieMap.Isotopy u v) :
    Commutes
      (isoOfEq (congrArg Tangle.formalComplex p.start))
      (isoOfEq (congrArg Tangle.formalComplex p.finish))
      (p.steps.flow (-1) 1) p.formalIso := by
  suffices aux : ∀ {x y : Tangle A B} (a : x = u) (b : y = v)
      (q : MovieMap.Isotopy x y), Deform ((q.toMovie.retype a b)) p.toMovie →
      Commutes
        (isoOfEq (congrArg Tangle.formalComplex a))
        (isoOfEq (congrArg Tangle.formalComplex b)) q.formalIso p.formalIso by
    exact aux p.start p.finish _ (Deform.full p).symm
  rintro _ _ rfl rfl q h
  exact Commutes.via ((square_refl ..).mpr h.formalMap)

namespace Tangle.IsFamily

variable {K : Type} [NormedAddCommGroup K] [NormedSpace ℝ K] {p : J → Tangle A B}

lemma flow_const (u : Tangle A B) (x y : J) :
    u.plot_const.flow x y = identityIso u.formalComplex := by
  have e : u.plot_const.segmentIsotopy x y = Isotopy.const u :=
    Isotopy.unique fun _ => (step_segmentIsotopy ..).trans (Isotopy.step_const ..).symm
  rw [flow, e, Isotopy.homologyIso_const]

lemma flow_comp (h : Tangle.IsFamily p) {f : K → J} (d : ContDiff ℝ ∞ f) (x y : K) :
    (h.comp d).flow x y = h.flow (f x) (f y) := by
  have q : Commutes
      ((p (f x)).plot_const.flow x y)
      ((h.comp d).flow x y)
      (h.flow (f x) (f x)) (h.flow (f x) (f y)) :=
    .via (Movie.IsFamily.square (h.plot_segmentIsotopy contDiff_const d) x y)
  rw [flow_const, flow_here] at q
  simpa only [identityIso, refl_trans] using q.eqn

lemma flow_diag {q : J × J → Tangle A B} (h : Tangle.IsFamily q) (x y : J) :
    (h.comp (contDiff_id.prodMk contDiff_id)).flow x y =
      ((h.comp (contDiff_id.prodMk (contDiff_const (c := x)))).flow x y).trans
      ((h.comp ((contDiff_const (c := y)).prodMk contDiff_id)).flow x y) := by
  exact (flow_comp h (contDiff_id.prodMk contDiff_id) x y).trans
    ((flow_trans h (x, x) (y, x) (y, y)).symm.trans
      (congrArg₂ trans
        (flow_comp h (contDiff_id.prodMk (contDiff_const (c := x))) x y).symm
        (flow_comp h ((contDiff_const (c := y)).prodMk contDiff_id) x y).symm))

end Tangle.IsFamily

end

end OAI.Geometry.Skein.SignedDisk.MovieMap

namespace OAI.Geometry.Skein.SignedDisk.MovieMap

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option maxRecDepth 2000
set_option maxHeartbeats 60000

open SignedDisk OAI.Algebra.BigradedComplex
open OAI.CategoryTheory.BigradedDG
open ResolutionCube
open OAI.CategoryTheory.BigradedDG.Morita.CohomologyIso
variable {S T : Morita.BundledCategory}
open Projection
open Lee.Diagram (OrientedBoundary Word)
open Function Set Filter
open scoped Classical _root_.Topology ContDiff
variable {A B C D E F L R : OrientedBoundary} {x y z : Word A B} {u v w : Tangle A B}
variable {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J]

namespace StackLayout

structure Config (A B C : OrientedBoundary) where
  left : Tangle A B
  right : Tangle B C
  meet : left.rightEnd = right.leftEnd

abbrev src (i : Config A B C) := stack i.left.formalComplex i.right.formalComplex

abbrev tgt (a : AdjacentIntervals) (i : Config A B C) :=
  (i.left.stack i.right i.meet a).formalComplex

structure DiagramPair (A B C : OrientedBoundary) extends Config A B C where
  leftWord : Word A B
  rightWord : Word B C
  reads_left : ReadsWord left leftWord
  reads_right : ReadsWord right rightWord

variable (a : AdjacentIntervals)

abbrev DiagramPair.output (i : DiagramPair A B C) :=
  i.reads_left.stack resolutionCubes i.reads_right i.meet a

def viaSharp (i : DiagramPair A B C) : HomologyIso (src i.toConfig) (tgt a i.toConfig) :=
  (stackIsos i.reads_left.diagramIso i.reads_right.diagramIso).symm.trans
    ((structureData.stackIso i.leftWord i.rightWord).iso.trans (i.output a).diagramIso)

lemma sharp_square (i j : DiagramPair A B C) (m : Movie i.left j.left) (n : Movie i.right j.right)
    (e : m.rightEdge = n.leftEdge) :
    Square (viaSharp a i) (viaSharp a j)
      (stackMaps m.formalMap n.formalMap) (m.stack n e a).formalMap := by
  obtain ⟨f, h⟩ := RepresentsMap.some resolutionCubes i.reads_left j.reads_left m
  obtain ⟨g, k⟩ := RepresentsMap.some resolutionCubes i.reads_right j.reads_right n
  have p :=
    stackMaps_square ((i.reads_left.square j.reads_left _ _).mp h)
      ((i.reads_right.square j.reads_right _ _).mp k)
  have q :
      Square (structureData.stackIso i.leftWord i.rightWord).iso
        (structureData.stackIso j.leftWord j.rightWord).iso (stackMaps f g)
      (stackLayoutIso resolutionCubes f g) := OAI.CategoryTheory.BigradedDG.Morita.CohomologyIso.transportHom_square ..

  exact p.symm.trans (q.trans
    (((i.output a).square (j.output a) _ _).mp (h.stack k e a)))

def Fits {i j : Config A B C} (f : HomologyMap (src i) (src j))
    (g : HomologyMap (tgt a i) (tgt a j)) :=
  ∃ (m : Movie i.left j.left) (n : Movie i.right j.right) (e : m.rightEdge = n.leftEdge),
   f = stackMaps m.formalMap n.formalMap ∧ g = (m.stack n e a).formalMap

lemma cat {i j k : Config A B C} {f g h l}
    (p : StackLayout.Fits a (i := i) (j := j) f g)
    (q : StackLayout.Fits a (i := j) (j := k) h l) :
    StackLayout.Fits a (i := i) (j := k) (h ⋄ f) (l ⋄ g) := by
  obtain ⟨m, n, e, rfl, rfl⟩ := p
  obtain ⟨u, v, d, rfl, rfl⟩ := q
  refine ⟨m.cat u .mid, n.cat v .mid, m.match_cat u n v e d .mid, ?_, ?_⟩
  · rw [Movie.formalMap_cat, Movie.formalMap_cat]
    exact (stackMaps_mul _ _ _ _ (.inl v.homogeneousInDegreeZero)).symm
  · exact ((Movie.formalMap_cat (m.stack n e a) (u.stack v d a) .mid).symm.trans
      (congrArg Movie.formalMap (m.stack_cat u n v e d a .mid).symm))

end StackLayout

lemma Isotopy.step_stack {p q : Tangle B C} (m : MovieMap.Isotopy u v) (n : MovieMap.Isotopy p q)
    (e : m.rightEdge = n.leftEdge) (a : AdjacentIntervals) (t : ℝ) :
    (m.stack n e a).step t =
      (m.step t).stack (n.step t) (congrArg (restrict · t) e) a :=
  Tangle.ext rfl

lemma Tangle.identityMap_stack {p q : Tangle B C} {e d}
    (h : u = v) (k : p = q) (a : AdjacentIntervals) :
    u.stack p e a = v.stack q d a := by
  subst v q; rfl

namespace Isotopy

lemma match_rev {p q : Tangle B C} (m : MovieMap.Isotopy u v) (n : MovieMap.Isotopy p q)
    (e : m.rightEdge = n.leftEdge) : m.rev.rightEdge = n.rev.leftEdge :=
  Isotopy.match_side (fun t => by
    rw [step_rev, step_rev]
    exact congrArg (restrict · (mix 1 (-1) t)) e)

lemma rev_stack {p q : Tangle B C} (m : MovieMap.Isotopy u v) (n : MovieMap.Isotopy p q)
    (e : m.rightEdge = n.leftEdge) (a : AdjacentIntervals) :
    (m.stack n e a).rev = m.rev.stack n.rev (m.match_rev n e) a :=
  Isotopy.unique fun t =>
    (step_rev _ _).trans ((step_stack ..).trans ((Tangle.identityMap_stack
      (step_rev _ t).symm (step_rev _ t).symm a).trans (step_stack ..).symm))

end Isotopy

lemma FixesBoundary.compatible {p q : Tangle B C} {m : MovieMap.Isotopy u v}
    {n : MovieMap.Isotopy p q}
    (hm : FixesBoundary m) (hn : FixesBoundary n) (e : u.rightEnd = p.leftEnd) : m.rightEdge =
      n.leftEdge :=
  Isotopy.match_side (fun t => (hm t).2.trans (e.trans (hn t).1.symm))

namespace StackLayout

def layoutExtension (a : AdjacentIntervals) :
    LayoutExtension (Config A B C) (DiagramPair A B C) src (tgt a) where
  forgetData := DiagramPair.toConfig
  map := viaSharp a
  Compatible := StackLayout.Fits a
  naturality := by
    rintro i j _ _ ⟨m, n, e, rfl, rfl⟩; exact sharp_square a i j m n e
  composition := cat a

  fill i := by
    let m := i.left.sharpPresentation.isotopy
    let n := i.right.sharpPresentation.isotopy
    have e : m.rightEdge = n.leftEdge :=
      i.left.sharpPresentation.fixesBoundary.compatible i.right.sharpPresentation.fixesBoundary i.meet
    refine ⟨⟨⟨_, _, m.match_top n.toMovie e⟩, _, _, i.left.sharpPresentation.readsWord,
          i.right.sharpPresentation.readsWord⟩,
      stackIsos m.formalIso n.formalIso, (m.stack n e a).formalIso,
      ⟨m.toMovie, n.toMovie, e, rfl, rfl⟩, m.rev.toMovie, n.rev.toMovie,
      m.match_rev n e, rfl, ?_⟩
    exact congrArg (fun p => p.toMovie.formalMap) (m.rev_stack n e a)

end StackLayout

def stackLayout (u : Tangle A B) (v : Tangle B C) (e : u.rightEnd = v.leftEnd)
    (a : AdjacentIntervals) :
    HomologyIso (stack u.formalComplex v.formalComplex) (u.stack v e a).formalComplex :=
  (StackLayout.layoutExtension a).extend ⟨u, v, e⟩

variable {p q : Tangle B C}

lemma Movie.formalMap_stack (m : Movie u v) (n : Movie p q) (e : m.rightEdge = n.leftEdge)
    (a : AdjacentIntervals) :
    Square (stackLayout u p (m.match_bot n e) a) (stackLayout v q (m.match_top n e) a)
      (stackMaps m.formalMap n.formalMap) (m.stack n e a).formalMap :=
  (StackLayout.layoutExtension a).natural (i := ⟨u, p, m.match_bot n e⟩)
    (j := ⟨v, q, m.match_top n e⟩) ⟨m, n, e, rfl, rfl⟩

lemma Isotopy.homologyIso_stack (m : MovieMap.Isotopy u v) (n : MovieMap.Isotopy p q)
    (e : m.rightEdge = n.leftEdge) (a : AdjacentIntervals) :
    Commutes (stackLayout u p (m.match_bot n.toMovie e) a) (stackLayout v q
        (m.match_top n.toMovie e) a)
      (stackIsos m.formalIso n.formalIso) (m.stack n e a).formalIso :=
  Commutes.via (m.formalMap_stack n.toMovie e a)

lemma ReadsWord.diagramIso_stack {y : Word B C} (h : ReadsWord u x) (k : ReadsWord p y)
    (e : u.rightEnd = p.leftEnd) (a : AdjacentIntervals) :
    Commutes (stackIsos h.diagramIso k.diagramIso) (h.stack resolutionCubes k e a).diagramIso
      (structureData.stackIso x y).iso (stackLayout u p e a) :=
  let i : StackLayout.DiagramPair A B C := ⟨⟨u, p, e⟩, x, y, h, k⟩
  ((congrArg (stackIsos h.diagramIso k.diagramIso).trans
        ((StackLayout.layoutExtension a).site_map i)).trans
    (trans_symm_trans ..)).symm

namespace Tangle.IsFamily

variable {a : J → AdjacentIntervals}

private lemma flow_adjacentIntervals_tag (i : StackLayout.DiagramPair A B C)
    (d : AdjacentIntervals.plot a) (r s : J) :
    (stackLayout i.left i.right i.meet (a r)).trans
      ((i.left.plot_const.stack i.right.plot_const (fun _ => i.meet) d).flow r s)
      = stackLayout i.left i.right i.meet (a s) := by
  apply ((stackIsos i.reads_left.diagramIso i.reads_right.diagramIso).cancel_left ..).mp
  rw [← assoc, ← (i.reads_left.diagramIso_stack i.reads_right i.meet (a r)).eqn,
    ← (i.reads_left.diagramIso_stack i.reads_right i.meet (a s)).eqn, assoc]

  congr 1
  exact (i.output _).keep (i.output _) _ (fun t => by
    rw [step_segmentIsotopy]; exact (i.output _).sharp)

lemma flow_adjacentIntervals (e : u.rightEnd = p.leftEnd) (d : AdjacentIntervals.plot a) (r s : J) :
    (stackLayout u p e (a r)).trans
      ((u.plot_const.stack p.plot_const (fun _ => e) d).flow r s)
      = stackLayout u p e (a s) := by
  let m := u.sharpPresentation.isotopy
  let n := p.sharpPresentation.isotopy
  have f : m.rightEdge = n.leftEdge :=
    u.sharpPresentation.fixesBoundary.compatible p.sharpPresentation.fixesBoundary e
  let i : StackLayout.DiagramPair A B C :=
    ⟨⟨_, _, m.match_top n.toMovie f⟩, _, _, u.sharpPresentation.readsWord, p.sharpPresentation.readsWord⟩
  have W : Commutes
      ((u.plot_const.stack p.plot_const (fun _ => e) d).flow r s)
      ((i.left.plot_const.stack i.right.plot_const (fun _ => i.meet) d).flow r s)
      (m.stack n f (a r)).formalIso (m.stack n f (a s)).formalIso :=
    .via ((m.plot_const.stack n.plot_const (fun _ => f) d).square r s)
  apply ((m.stack n f (a s)).formalIso.cancel_right ..).mp
  rw [assoc, ← W.eqn, ← assoc, ← (m.homologyIso_stack n f (a r)).eqn,
    ← (m.homologyIso_stack n f (a s)).eqn, assoc]
  exact congrArg _ (flow_adjacentIntervals_tag i d r s)

lemma flow_stack {u : J → Tangle A B} {p : J → Tangle B C}
    (h : Tangle.IsFamily u) (k : Tangle.IsFamily p) (e : ∀ i, (u i).rightEnd = (p i).leftEnd)
    (d : AdjacentIntervals.plot a) (r s : J) :
    Commutes
      (stackLayout _ _ (e r) (a r)) (stackLayout _ _ (e s) (a s))
      (stackIsos (h.flow r s) (k.flow r s)) ((h.stack k e d).flow r s) := by
  have M : (h.segmentIsotopy r s).rightEdge = (k.segmentIsotopy r s).leftEdge :=
    Isotopy.match_side (fun _ => by rw [step_segmentIsotopy, step_segmentIsotopy]; exact e _)
  have N : (h.stack k e (AdjacentIntervals.plot_const (a r))).segmentIsotopy r s =
      (h.segmentIsotopy r s).stack (k.segmentIsotopy r s) M (a r) :=
    Isotopy.unique fun t => by
      rw [step_segmentIsotopy, Isotopy.step_stack]
      exact Tangle.identityMap_stack (h.step_segmentIsotopy r s t).symm (k.step_segmentIsotopy r s t).symm (a r)
  have W := (h.segmentIsotopy r s).homologyIso_stack _ M (a r)
  rw [← N] at W
  have G : ((h.stack k e d).flow r s) =
      ((h.stack k e (AdjacentIntervals.plot_const (a r))).flow r s).trans
        (((u s).plot_const.stack (p s).plot_const (fun _ => e s) d).flow r s) :=
    flow_diag ((h.comp contDiff_fst).stack (k.comp contDiff_fst)
      (fun _ => e _) (d.comp contDiff_snd)) r s
  unfold Commutes
  rw [G, ← assoc]
  symm
  exact ((congrArg (fun z => Morita.CohomologyIso.trans z
    (((u s).plot_const.stack (p s).plot_const (fun _ => e s) d).flow r s)) W.eqn.symm).trans
      (assoc ..)).trans (congrArg _ (flow_adjacentIntervals (e s) d r s))

end Tangle.IsFamily

end

end OAI.Geometry.Skein.SignedDisk.MovieMap

/-! Pairing-compatible motion geometry. -/

namespace OAI.Geometry.Skein.SignedDisk.MovieMap

noncomputable section

set_option maxRecDepth 2000
set_option maxHeartbeats 60000

open SignedDisk OAI.Algebra.BigradedComplex
open OAI.CategoryTheory.BigradedDG
open ResolutionCube
open OAI.CategoryTheory.BigradedDG.Morita.CohomologyIso (Square square_val trans_refl refl_trans assoc trans_symm_trans)
variable {S T : Morita.BundledCategory}
open Projection
open Lee.Diagram (OrientedBoundary Word)
open Function Set Filter
open scoped Classical _root_.Topology ContDiff
variable {A B C D E F L R : OrientedBoundary} {x y z : Word A B} {u v w : Tangle A B}
variable {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J]

lemma SeparatedAtEachTime.cat {p q r : Tangle C D}
    {m : Movie u v} {n : Movie p q} {k : Movie v w} {l : Movie q r}
    (h : SeparatedAtEachTime m n) (g : SeparatedAtEachTime k l) (a : AdjacentIntervals) :
    SeparatedAtEachTime (m.cat k a) (n.cat l a) := by
  intro t x mx y my
  change a.join m.field k.field (t, x) ≠ 0 at mx
  change a.join n.field l.field (t, y) ≠ 0 at my
  rcases le_total t a.right.lo with e | e
  · rw [(m.mate k).left e] at mx
    rw [(n.mate l).left e] at my
    exact h (t := a.left.read t) ((a.left.support_send (p := (t, x))).mp mx)
      ((a.left.support_send (p := (t, y))).mp my)
  rw [(m.mate k).right (a.gap.trans e)] at mx
  rw [(n.mate l).right (a.gap.trans e)] at my
  exact g (t := a.right.read t) ((a.right.support_send (p := (t, x))).mp mx)
    ((a.right.support_send (p := (t, y))).mp my)

variable {p q : Tangle C D}

lemma Tangle.identityMap_pair {d d'} (h : u = v) (k : p = q) :
    u.pair p d = v.pair q d' := by subst v q; rfl

namespace Isotopy

variable {m : MovieMap.Isotopy u v} {n : MovieMap.Isotopy p q}

lemma aligned : SeparatedAtEachTime m.toMovie n.toMovie ↔ ∀ t, (m.step t).lower (n.step t) :=
  ⟨fun h _ _ x _ y => h (support_restrict x) (support_restrict y),
   fun h t _ x _ y => h t (m.transverseSlices.mem.mp x) (n.transverseSlices.mem.mp y)⟩

lemma align_rev (h : SeparatedAtEachTime m.toMovie n.toMovie) :
    SeparatedAtEachTime m.rev.toMovie n.rev.toMovie :=
  aligned.mpr fun t => by rw [step_rev,step_rev]; exact aligned.mp h _

variable (m n)

def withSide (d : SeparatedAtEachTime m.toMovie n.toMovie) :
    MovieMap.Isotopy (u.pair p d.bot) (v.pair q d.top) :=
  ⟨m.with n.toMovie d, m.transverseSlices.add n.transverseSlices d.apart⟩

lemma step_withSide (d : SeparatedAtEachTime m.toMovie n.toMovie) (t) :
    (m.withSide n d).step t =
      (m.step t).pair (n.step t) (aligned.mp d t) :=
  Tangle.ext rfl

lemma rev_withSide (d : SeparatedAtEachTime m.toMovie n.toMovie) :
    (m.withSide n d).rev = m.rev.withSide n.rev (align_rev d) :=
  Isotopy.unique fun t => by
    rw [step_rev, step_withSide, step_withSide]
    exact Tangle.identityMap_pair (m.step_rev t).symm (n.step_rev t).symm

end Isotopy

abbrev Tangle.range (u : Tangle A B) := Prod.snd '' support u.field

lemma Tangle.compact_range (u : Tangle A B) : IsCompact u.range := by
  obtain ⟨d, g, h, k⟩ := u.tangleFamily.productEnds
  have f := (u.slab (-1) 1).image continuous_snd
  refine Eq.mp (congrArg IsCompact ?_) f
  apply subset_antisymm (image_mono inter_subset_left)
  rintro _ ⟨⟨x, r⟩, m, rfl⟩
  rcases lt_or_ge x (-1) with l|l
  · exact ⟨(-1, r), ⟨support_restrict ((h 0 x (by linarith)).mem.mp m),
      show (-1:ℝ) ∈ Icc _ _ from left_mem_Icc.mpr (by norm_num)⟩, rfl⟩

  rcases le_or_gt x 1 with z|z
  · exact ⟨_, ⟨m, l, z⟩, rfl⟩
  exact ⟨(1, r), ⟨support_restrict ((k 0 x (by linarith)).mem.mp m),
    show (1:ℝ) ∈ Icc _ _ from right_mem_Icc.mpr (by norm_num)⟩, rfl⟩

lemma Tangle.range_fit (u : Tangle A B) (a : Subinterval) : (u.fit a).range ⊆ u.range := by
  rintro _ ⟨x, m, rfl⟩
  exact ⟨_, a.support_send.mp m, rfl⟩

lemma Tangle.lower.exists_separated_neighborhoods (d : u.lower p) :
    ∃ H K : Set TransversePlane, IsOpen H ∧ IsOpen K ∧ u.range ⊆ H ∧ p.range ⊆ K ∧
      ∀ x ∈ H, ∀ y ∈ K, x.1 < y.1 := by
  obtain ⟨_, _, o, g, h, k, e⟩ := generalized_tube_lemma u.compact_range p.compact_range
    (isOpen_lt continuous_fst.fst continuous_snd.fst) (by
      rintro ⟨_, _⟩ ⟨⟨x, m, rfl⟩, ⟨y, n, rfl⟩⟩; exact d m n)
  exact ⟨_, _, o, g, h, k, fun x a y b => e (a := (x, y)) ⟨a, b⟩⟩

lemma Tangle.reach (u : Tangle A B) {H : Set TransversePlane}
    (o : IsOpen H) (s : u.range ⊆ H) (a : Subinterval) :
    ∃ v : Tangle A B, v.Sharp ∧ v.criticalLevels ⊆ Ioo a.lo a.hi ∧
      ∃ m : MovieMap.Isotopy u v, FixesBoundary m ∧ ∀ t, (m.step t).range ⊆ H := by

  obtain ⟨v, h, n, p, f⟩ := u.sharpen_within (o.preimage continuous_snd)
    (image_subset_iff.mp s)
  let S := Subinterval.one.blend a
  let b t := (n.step t).fit (S t)
  have g : Tangle.IsFamily b := n.steps.fit (Subinterval.one.blend_plot a)
  have e : b (-1) = u := by unfold b S; rw [Subinterval.blend_left, n.start, fit_one]
  have l : b 1 = v.fit a := by unfold b S; rw [Subinterval.blend_right, n.finish]
  let m := (g.segmentIsotopy (-1) 1).retype e l
  have r (t) : m.step t = (n.step (mix (-1) 1 t)).fit (S (mix (-1) 1 t)) :=
    g.step_segmentIsotopy (-1) 1 t
  refine ⟨_, h.fit a, fun _ z => width_fit z, m, fun t => ?_, fun t => ?_⟩
  · rw [r, fit_w, fit_e]; exact p _
  rw [r]; exact (range_fit ..).trans (image_subset_iff.mpr (f _))

lemma Tangle.lower.reach (d : u.lower p) :
    ∃ (v : Tangle A B) (q : Tangle C D) (m : MovieMap.Isotopy u v) (n : MovieMap.Isotopy p q)
      (e : SeparatedAtEachTime m.toMovie n.toMovie), FixesBoundary m ∧ FixesBoundary n ∧ v.Sharp ∧
        q.Sharp ∧
      (v.pair q e.top).Sharp := by
  obtain ⟨_, _, o, k, s, t, f⟩ := d.exists_separated_neighborhoods
  obtain ⟨v, h, r, m, g, a⟩ := u.reach o s AdjacentIntervals.mid.left
  obtain ⟨q, l, w, n, j, b⟩ := p.reach k t AdjacentIntervals.mid.right
  have e : SeparatedAtEachTime m.toMovie n.toMovie := Isotopy.aligned.mpr fun i _ x _ y =>
    f _ (a i ⟨_, x, rfl⟩) _ (b i ⟨_, y, rfl⟩)
  exact ⟨v, q, m, n, e, g, j, h, l, h.pair l e.top
    (Set.disjoint_left.mpr fun _ x y =>
      lt_asymm (r x).2 (AdjacentIntervals.mid.gap.trans_lt (w y).1))⟩

end

end OAI.Geometry.Skein.SignedDisk.MovieMap

namespace OAI.Geometry.Skein.SignedDisk.MovieMap

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option maxRecDepth 2000
set_option maxHeartbeats 60000

open SignedDisk OAI.Algebra.BigradedComplex
open OAI.CategoryTheory.BigradedDG
open ResolutionCube
open OAI.CategoryTheory.BigradedDG.Morita.CohomologyIso (Square square_val trans_refl refl_trans assoc trans_symm_trans)
variable {S T : Morita.BundledCategory}
open Projection
open Lee.Diagram (OrientedBoundary Word)
open Function Set Filter
open scoped Classical _root_.Topology ContDiff
variable {A B C D E F L R : OrientedBoundary} {x y z : Word A B} {u v w : Tangle A B}
variable {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J]

abbrev boundaryDegree := rowModel.degree

lemma gd : boundaryDegree (both A B) = boundaryDegree A + boundaryDegree B :=
  rowModel.fit (row_both ..)

namespace SideLayout

structure Config (A B C D : OrientedBoundary) where
  left : Tangle A B
  right : Tangle C D
  gap : left.lower right

abbrev Config.union (i : Config A B C D) := i.left.pair i.right i.gap

abbrev src (i : Config A B C D) := juxtapose gd gd i.left.formalComplex i.right.formalComplex

abbrev tgt (i : Config A B C D) := i.union.formalComplex

structure DiagramTriple (A B C D : OrientedBoundary) extends Config A B C D where
  leftWord : Word A B
  rightWord : Word C D
  unionWord : Word (both A C) (both B D)
  reads_left : ReadsWord left leftWord
  reads_right : ReadsWord right rightWord
  reads_union : ReadsWord toConfig.union unionWord

abbrev DiagramTriple.swap (i : DiagramTriple A B C D) :=
  i.reads_left.shuffle i.reads_right i.reads_union

def viaSharp (i : DiagramTriple A B C D) : HomologyIso (src i.toConfig) (tgt i.toConfig) :=
  (sideIsos gd gd i.reads_left.diagramIso i.reads_right.diagramIso).symm.trans
    ((structureData.shuffleIso i.swap).iso.trans i.reads_union.diagramIso)

lemma sharp_square (i j : DiagramTriple A B C D) (m : Movie i.left j.left)
    (n : Movie i.right j.right)
    (e : SeparatedAtEachTime m n) :
    Square (viaSharp i) (viaSharp j)
      (sideMaps gd gd m.formalMap n.formalMap) (m.with n e).formalMap := by
  obtain ⟨f, h⟩ := RepresentsMap.some resolutionCubes i.reads_left j.reads_left m
  obtain ⟨g, k⟩ := RepresentsMap.some resolutionCubes i.reads_right j.reads_right n
  have p :=
    sideMaps_square gd gd ((i.reads_left.square j.reads_left ..).mp h)
      ((i.reads_right.square j.reads_right ..).mp k)

  have q :
      Square (structureData.shuffleIso i.swap).iso (structureData.shuffleIso j.swap).iso
        (sideMaps gd gd f g)
      (structureData.shuffleCoherence.sideLayoutIso i.swap j.swap f g) := by
    erw [structureData.sideLayoutIso_eq]
    exact OAI.CategoryTheory.BigradedDG.Morita.CohomologyIso.transportHom_square ..
  exact p.symm.trans (q.trans
    ((i.reads_union.square j.reads_union ..).mp (RepresentsMap.pair coherence h k e i.reads_union j.reads_union)))

def Fits {i j : Config A B C D} (f : HomologyMap (src i) (src j))
    (g : HomologyMap (tgt i) (tgt j)) :=
  ∃ (m : Movie i.left j.left) (n : Movie i.right j.right) (e : SeparatedAtEachTime m n),
   f = sideMaps gd gd m.formalMap n.formalMap ∧ g = (m.with n e).formalMap

lemma cat {i j k : Config A B C D} {f g h l}
    (p : SideLayout.Fits (i := i) (j := j) f g)
    (q : SideLayout.Fits (i := j) (j := k) h l) :
    SideLayout.Fits (i := i) (j := k) (h ⋄ f) (l ⋄ g) := by
  obtain ⟨m, n, e, rfl, rfl⟩ := p
  obtain ⟨u, v, d, rfl, rfl⟩ := q
  refine ⟨m.cat u .mid, n.cat v .mid, e.cat d .mid, ?_, ?_⟩
  · rw [Movie.formalMap_cat, Movie.formalMap_cat]
    exact (sideMaps_mul _ _ _ _ _ _ (.inl v.homogeneousInDegreeZero)).symm
  · exact ((Movie.formalMap_cat (m.with n e) (u.with v d) .mid).symm.trans
      (congrArg Movie.formalMap (Movie.ext (AdjacentIntervals.join_add ..))))

def layoutExtension : LayoutExtension (Config A B C D) (DiagramTriple A B C D) src tgt where
  forgetData := DiagramTriple.toConfig
  map := viaSharp
  Compatible := SideLayout.Fits

  naturality := by
    rintro i j _ _ ⟨m, n, e, rfl, rfl⟩; exact sharp_square i j m n e
  composition := cat
  fill i := by
    obtain ⟨u, v, m, n, e, _, _, x, y, z⟩ := i.gap.reach
    obtain ⟨_, h⟩ := x.readsWord; obtain ⟨_, k⟩ := y.readsWord
    obtain ⟨_, w⟩ := z.readsWord
    refine ⟨⟨⟨_, _, e.top⟩, _, _, _, h, k, w⟩, sideIsos gd gd m.formalIso n.formalIso,
        (m.withSide n e).formalIso,
      ⟨m.toMovie, n.toMovie, e, rfl, rfl⟩, m.rev.toMovie, n.rev.toMovie,
      Isotopy.align_rev e, rfl, ?_⟩
    exact congrArg (fun s => s.toMovie.formalMap) (m.rev_withSide n e)

end SideLayout

variable {p q : Tangle C D}

def sideLayout (u : Tangle A B) (p : Tangle C D) (d : u.lower p) :
    HomologyIso (juxtapose gd gd u.formalComplex p.formalComplex) (u.pair p d).formalComplex :=
  SideLayout.layoutExtension.extend ⟨u, p, d⟩

lemma Movie.formalMap_with (m : Movie u v) (n : Movie p q) (e : SeparatedAtEachTime m n) :
    Square (sideLayout u p e.bot) (sideLayout v q e.top)
      (sideMaps gd gd m.formalMap n.formalMap) (m.with n e).formalMap :=
  SideLayout.layoutExtension.natural (i := ⟨u, p, e.bot⟩) (j := ⟨v, q, e.top⟩)
    ⟨m, n, e, rfl, rfl⟩

lemma Movie.formalMap_pair (m : Movie u v) (n : Movie p q) (e : m.lower n) :
    Square (sideLayout u p e.bot) (sideLayout v q e.top)
      (sideMaps gd gd m.formalMap n.formalMap) (m.pair n e).formalMap :=
  m.formalMap_with n e.separatedAtEachTime

lemma Isotopy.homologyIso_with (m : MovieMap.Isotopy u v) (n : MovieMap.Isotopy p q)
    (e : SeparatedAtEachTime m.toMovie n.toMovie) :
    Commutes (sideLayout u p e.bot) (sideLayout v q e.top)
      (sideIsos gd gd m.formalIso n.formalIso) (m.withSide n e).formalIso :=
  Commutes.via (m.formalMap_with n.toMovie e)

lemma ReadsWord.diagramIso_pair {y : Word C D} (h : ReadsWord u x) (k : ReadsWord p y)
    {z d} (l : ReadsWord (u.pair p d) z) :
    Commutes (sideIsos gd gd h.diagramIso k.diagramIso) l.diagramIso
      (structureData.shuffleIso (h.shuffle k l)).iso (sideLayout u p d) :=
  let i : SideLayout.DiagramTriple A B C D := ⟨⟨u, p, d⟩, x, y, z, h, k, l⟩
  ((congrArg (sideIsos gd gd h.diagramIso k.diagramIso).trans
        (SideLayout.layoutExtension.site_map i)).trans
    (trans_symm_trans ..)).symm

lemma Tangle.IsFamily.flow_pair {u : J → Tangle A B} {p : J → Tangle C D}
    (h : Tangle.IsFamily u) (k : Tangle.IsFamily p) (d : ∀ j, (u j).lower (p j)) (r s : J) :
    Commutes (sideLayout _ _ (d r)) (sideLayout _ _ (d s))
      (sideIsos gd gd (h.flow r s) (k.flow r s)) ((h.pair k d).flow r s) := by
  let m := h.segmentIsotopy r s
  let n := k.segmentIsotopy r s
  have e : SeparatedAtEachTime m.toMovie n.toMovie := Isotopy.aligned.mpr fun _ => by
    unfold m n; rw [step_segmentIsotopy, step_segmentIsotopy]; exact d _

  have a : (h.pair k d).segmentIsotopy r s = m.withSide n e :=
    Isotopy.unique fun t => by
      rw [step_segmentIsotopy, Isotopy.step_withSide]
      exact Tangle.identityMap_pair (h.step_segmentIsotopy r s t).symm (k.step_segmentIsotopy r s t).symm
  unfold flow; rw [a]; exact m.homologyIso_with n e

end

end OAI.Geometry.Skein.SignedDisk.MovieMap
