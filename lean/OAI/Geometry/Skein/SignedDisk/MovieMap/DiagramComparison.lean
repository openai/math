import OAI.Geometry.Skein.SignedDisk.MovieMap.CriticalLabels

/-!
Distinct crossing labels determine comparisons between regular presentations and their
specializations.
-/

namespace OAI.Geometry.Skein.SignedDisk.MovieMap

noncomputable section

set_option maxRecDepth 2000
set_option maxHeartbeats 60000

open SignedDisk OAI.Algebra.BigradedComplex
open OAI.CategoryTheory.BigradedDG
open ResolutionCube
open OAI.CategoryTheory.BigradedDG.Morita.CohomologyIso

open _root_.OAI.Geometry.Skein.SignedDisk.WebSector hiding interchange tensorMatrix
variable {a b c d g h i j k : BoundaryDegree} {t : Base}
variable {u u' u'' : WebComplexes t a b}

structure MarkedComplex (u : WebComplexes t a b) where
  complex : WebComplexes t a b
  identification : HomologyIso u complex
  labeling : LabeledFrame complex

def MarkedComplex.DistinctLabels (A : MarkedComplex u) : Prop := A.labeling.names.Nodup

def LiftsToMarkedLayout (A : MarkedComplex u) (B : MarkedComplex u') (p : HomologyIso u u') :
    Prop :=
  ∃ q, MovieMap.RespectsFrame A.labeling B.labeling q ∧ A.identification.trans q =
    p.trans B.identification

variable {A : MarkedComplex u} {B : MarkedComplex u'} {C : MarkedComplex u''}

lemma LiftsToMarkedLayout.hasDistinctLabels {p} (h : LiftsToMarkedLayout A B p) :
    B.DistinctLabels → A.DistinctLabels :=
  let ⟨_, g, _⟩ := h
  g.names.nodup_iff.mpr

lemma LiftsToMarkedLayout.identityIso (A : MarkedComplex u) :
    LiftsToMarkedLayout A A (identityIso u) :=
  ⟨_, .refl _, by rw [trans_refl, refl_trans]⟩

lemma LiftsToMarkedLayout.trans {p q} (h : LiftsToMarkedLayout A B p)
    (k : LiftsToMarkedLayout B C q) :
    LiftsToMarkedLayout A C (p.trans q) :=
  let ⟨_, g, e⟩ := h
  let ⟨_, i, d⟩ := k
  ⟨_, g.trans i, by rw [← assoc, e, assoc, d, assoc]⟩

lemma LiftsToMarkedLayout.symm {p} (h : LiftsToMarkedLayout A B p) :
    LiftsToMarkedLayout B A p.symm :=
  let ⟨q, g, e⟩ := h
  ⟨_, g.symm, (p.cancel_left ..).mp (by
    rw [trans_symm_trans, ← assoc, ←e, assoc, trans_symm, trans_refl])⟩

lemma LiftsToMarkedLayout.unique {p q} (h : LiftsToMarkedLayout A B p)
    (k : LiftsToMarkedLayout A B q) (s : B.DistinctLabels) :
    p = q :=
  let ⟨_, g, e⟩ := h
  let ⟨_, i, d⟩ := k
  (B.identification.cancel_right ..).mp (by rw [←e, ←d, g.unique i (h.hasDistinctLabels s)])

def MarkedComplex.wire (t : Base) (a : BoundaryDegree) : MarkedComplex (unitComplex t a) :=
  ⟨_, identityIso _, LabeledFrame.through t a⟩

def MarkedComplex.stack {v : WebComplexes t b c} (A : MarkedComplex u) (B : MarkedComplex v) :
    MarkedComplex (ResolutionCube.stack u v) :=
  ⟨_, stackIsos A.identification B.identification, A.labeling.stack B.labeling⟩

def MarkedComplex.side (l : i = a+c) (r : j = b+d)
    {v : WebComplexes t c d} (A : MarkedComplex u) (B : MarkedComplex v) :
      MarkedComplex (juxtapose l r u v) :=
  ⟨_, sideIsos l r A.identification B.identification, A.labeling.side B.labeling l r⟩

def MarkedComplex.reduce {v : WebComplexes .formal a b} (A : MarkedComplex v) :
    MarkedComplex (ResolutionCube.reduce v) :=
  ⟨_, reduceIso A.identification, A.labeling.specialize⟩

lemma LiftsToMarkedLayout.stack {v v' : WebComplexes t b c}
    {S : MarkedComplex v} {T : MarkedComplex v'} {p q}
    (h : LiftsToMarkedLayout A B p) (k : LiftsToMarkedLayout S T q) :
    LiftsToMarkedLayout (A.stack S) (B.stack T) (stackIsos p q) :=
  let ⟨_, g, e⟩ := h
  let ⟨_, i, d⟩ := k
  ⟨_, g.stack i, by dsimp only [MarkedComplex.stack]; rw [← stackIsos_trans, e, d, stackIsos_trans]⟩

lemma LiftsToMarkedLayout.side (l : i = a+c) (r : j = b+d) {v v' : WebComplexes t c d}
    {S : MarkedComplex v} {T : MarkedComplex v'} {p q}
    (h : LiftsToMarkedLayout A B p) (k : LiftsToMarkedLayout S T q) :
    LiftsToMarkedLayout (A.side l r S) (B.side l r T) (sideIsos l r p q) :=
  let ⟨_, g, e⟩ := h
  let ⟨_, i, d⟩ := k
  ⟨_, g.side l r i, by dsimp only [MarkedComplex.side]; rw [← sideIsos_trans, e, d, sideIsos_trans]⟩

lemma LiftsToMarkedLayout.reduce {v v' : WebComplexes .formal a b}
    {S : MarkedComplex v} {T : MarkedComplex v'} {p}
    (h : LiftsToMarkedLayout S T p) : LiftsToMarkedLayout S.reduce T.reduce (reduceIso p) :=
  let ⟨_, g, e⟩ := h
  ⟨_, g.reduce, by dsimp only [MarkedComplex.reduce]; rw [← reduceIso_trans, e, reduceIso_trans]⟩

lemma LiftsToMarkedLayout.xLeft
    {u1 : WebComplexes t a b}
    (A1 : MarkedComplex u1) :
    LiftsToMarkedLayout (MarkedComplex.stack (MarkedComplex.wire t a) A1)
      A1
      (stackLeftUnitIso  u1) :=
  ⟨_, .xLeft  A1.labeling,
    xLeft_homologyIso  A1.identification⟩

lemma LiftsToMarkedLayout.xRight
    {u1 : WebComplexes t a b}
    (A1 : MarkedComplex u1) :
    LiftsToMarkedLayout (MarkedComplex.stack A1 (MarkedComplex.wire t b))
      A1
      (stackRightUnitIso  u1) :=
  ⟨_, .xRight  A1.labeling,
    xRight_homologyIso  A1.identification⟩

lemma LiftsToMarkedLayout.yLeft
    {u1 : WebComplexes t a b}
    (A1 : MarkedComplex u1) :
    LiftsToMarkedLayout (MarkedComplex.side (zeroAddSymm _) (zeroAddSymm _)
        (MarkedComplex.wire t 0) A1)
      A1
      (sideLeftUnitIso  u1) :=
  ⟨_, .yLeft  A1.labeling,
    yLeft_homologyIso  A1.identification⟩

lemma LiftsToMarkedLayout.yRight
    {u1 : WebComplexes t a b}
    (A1 : MarkedComplex u1) :
    LiftsToMarkedLayout (MarkedComplex.side (addZeroSymm _) (addZeroSymm _) A1
        (MarkedComplex.wire t 0))
      A1
      (sideRightUnitIso  u1) :=
  ⟨_, .yRight  A1.labeling,
    yRight_homologyIso  A1.identification⟩

lemma LiftsToMarkedLayout.xAssoc
    {u1 : WebComplexes t a b} {u2 : WebComplexes t b c} {u3 : WebComplexes t c d}
    (A1 : MarkedComplex u1) (A2 : MarkedComplex u2) (A3 : MarkedComplex u3) :
    LiftsToMarkedLayout (MarkedComplex.stack (MarkedComplex.stack A1 A2) A3)
      (MarkedComplex.stack A1 (MarkedComplex.stack A2 A3))
      (stackAssocIso  u1 u2 u3) :=
  ⟨_, .xAssoc  A1.labeling A2.labeling A3.labeling,
    xAssoc_homologyIso  A1.identification A2.identification A3.identification⟩

lemma LiftsToMarkedLayout.yAssoc (l : TripleSum a c g i) (r : TripleSum b d h j)
    {u1 : WebComplexes t a b} {u2 : WebComplexes t c d} {u3 : WebComplexes t g h}
    (A1 : MarkedComplex u1) (A2 : MarkedComplex u2) (A3 : MarkedComplex u3) :
    LiftsToMarkedLayout (MarkedComplex.side l.left r.left (MarkedComplex.side l.ab r.ab A1 A2) A3)
      (MarkedComplex.side l.right r.right A1 (MarkedComplex.side l.bc r.bc A2 A3))
      (sideAssocIso l r u1 u2 u3) :=
  ⟨_, .yAssoc l r A1.labeling A2.labeling A3.labeling,
    yAssoc_homologyIso l r A1.identification A2.identification A3.identification⟩

lemma LiftsToMarkedLayout.crossXY (l : i = a+d) (m : k = b+g) (r : j = c+h)
    {u1 : WebComplexes t a b} {u2 : WebComplexes t b c} {u3 : WebComplexes t d g}
      {u4 : WebComplexes t g h}
    (A1 : MarkedComplex u1) (A2 : MarkedComplex u2) (A3 : MarkedComplex u3)
      (A4 : MarkedComplex u4) :
    LiftsToMarkedLayout (MarkedComplex.side l r (MarkedComplex.stack A1 A2)
        (MarkedComplex.stack A3 A4))
      (MarkedComplex.stack (MarkedComplex.side l m A1 A3) (MarkedComplex.side m r A2 A4))
      (interchangeIso l m r u1 u2 u3 u4) :=
  ⟨_, .crossXY l m r A1.labeling A2.labeling A3.labeling A4.labeling,
    crossXY_homologyIso l m r A1.identification A2.identification A3.identification A4.identification⟩

lemma LiftsToMarkedLayout.reduceX
    {u1 : WebComplexes .formal a b} {u2 : WebComplexes .formal b c}
    (A1 : MarkedComplex u1) (A2 : MarkedComplex u2) :
    LiftsToMarkedLayout (MarkedComplex.stack (MarkedComplex.reduce A1) (MarkedComplex.reduce A2))
      (MarkedComplex.reduce (MarkedComplex.stack A1 A2))
      (reduceStackIso  u1 u2) :=
  ⟨_, .reduceX  A1.labeling A2.labeling,
    reduceX_homologyIso  A1.identification A2.identification⟩

lemma LiftsToMarkedLayout.reduceY (l : i = a+c) (r : j = b+d)
    {u1 : WebComplexes .formal a b} {u2 : WebComplexes .formal c d}
    (A1 : MarkedComplex u1) (A2 : MarkedComplex u2) :
    LiftsToMarkedLayout (MarkedComplex.side l r (MarkedComplex.reduce A1) (MarkedComplex.reduce A2))
      (MarkedComplex.reduce (MarkedComplex.side l r A1 A2))
      (reduceSideIso l r u1 u2) :=
  ⟨_, .reduceY l r A1.labeling A2.labeling,
    reduceY_homologyIso l r A1.identification A2.identification⟩

lemma LiftsToMarkedLayout.yProductRegion (l : c = a+b) (t : Base)
     :
    LiftsToMarkedLayout (MarkedComplex.side l l (MarkedComplex.wire t a) (MarkedComplex.wire t b))
      (MarkedComplex.wire t c)
      (sideUnitIso l t ) :=
  ⟨_, .yProductRegion l t ,
    by dsimp only [MarkedComplex.wire,MarkedComplex.side]; rw [sideIsos_identityIso,refl_trans,trans_refl]⟩

lemma LiftsToMarkedLayout.reduceI (a : BoundaryDegree)
     :
    LiftsToMarkedLayout (MarkedComplex.wire .special a)
      (MarkedComplex.reduce (MarkedComplex.wire .formal a))
      (reduceUnitIso a ) :=
  ⟨_, .reduceI a ,
    by dsimp only [MarkedComplex.wire,MarkedComplex.reduce]; rw [reduceIso_identityIso,refl_trans,trans_refl]⟩

end

end OAI.Geometry.Skein.SignedDisk.MovieMap

/-! A route to sharp coordinates. -/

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

structure Sharpening (u : Tangle A B) where
  sharpTangle : Tangle A B
  isotopy : MovieMap.Isotopy u sharpTangle
  posts : FixesBoundary isotopy
  word : Word A B
  readsWord : ReadsWord sharpTangle word

namespace Sharpening

variable (i : Sharpening u)
open OAI.CategoryTheory.BigradedDG.Morita.CohomologyIso

lemma some (u : Tangle A B) : Nonempty (Sharpening u) :=
  let ⟨_, s, m, p⟩ := u.sharpen
  let ⟨_, n⟩ := s.readsWord
  ⟨⟨_, m, p, _, n⟩⟩

abbrev step (t : ℝ) := i.isotopy.step t

lemma start : i.step (-1) = u := i.isotopy.start

lemma finish : i.step 1 = i.sharpTangle := i.isotopy.finish

lemma unique (j : Sharpening u) (e : ∀ t, i.step t = j.step t) : i = j := by
  have b := i.finish.symm.trans ((e 1).trans j.finish)
  rcases i with ⟨_, m, _, x, n⟩
  rcases j with ⟨_, m', _, y, n'⟩
  dsimp only at b
  cases b
  cases n.unique n'
  cases show m = m' from Isotopy.unique e
  rfl

def termLabeling (f : EventLabels) : MarkedComplex u.formalComplex :=
  ⟨_, i.isotopy.formalIso.trans i.readsWord.diagramIso.symm, structureData.labeling i.word
      (i.sharpTangle.labels f)⟩

abbrev eventLabels := i.sharpTangle.eventLabels

lemma hasDistinctLabels : (i.termLabeling i.eventLabels).DistinctLabels := by
  unfold MarkedComplex.DistinctLabels
  dsimp only [termLabeling]
  rw [structureData.names _ _ (i.readsWord.length _)]
  exact i.readsWord.sharp.nodup

private lemma sharpening_eq
    {a b c a' b' c' : S}
    {m : S.Iso a b} {m' : S.Iso a' b'}
    {n : S.Iso c b} {n' : S.Iso c' b'}
    {x : S.Iso a a'} {y : S.Iso b b'} {z : S.Iso c c'}
    (i : Commutes x y m m') (j : Commutes n n' z y) :
    (m.trans n.symm).trans z = x.trans (m'.trans n'.symm) := by
  apply (n'.cancel_right ..).mp
  rw [assoc, j, assoc, symm_trans_trans]
  rw [assoc x, assoc m', symm_trans, trans_refl]
  exact i

def fit (a : Subinterval) : Sharpening (u.fit a) where
  sharpTangle := i.sharpTangle.fit a
  isotopy := i.isotopy.fit a
  posts t := by
    rw [Isotopy.step_fit, Tangle.fit_w, Tangle.fit_w, Tangle.fit_e, Tangle.fit_e]
    exact i.posts t
  word := i.word
  readsWord := i.readsWord.fit resolutionCubes a

lemma step_fit (a t) : (i.fit a).step t = (i.step t).fit a :=
  i.isotopy.step_fit a t

lemma fit_cert (a : Subinterval) (f) :
    LiftsToMarkedLayout (i.termLabeling (a.pull f)) ((i.fit a).termLabeling f)
      (rescaleIso u a) := by
  refine ⟨identityIso _, ?_, sharpening_eq (i.isotopy.homologyIso_fit a) ?_⟩
  · dsimp only [termLabeling, Sharpening.fit]
    rw [i.readsWord.sharp.labels_fit]
    exact .refl _
  · exact (refl_trans _).trans (i.readsWord.diagramIso_fit a).symm

def place (a : PlanarRescaling) : Sharpening (u.place a) where
  sharpTangle := i.sharpTangle.place a
  isotopy := i.isotopy.place a
  posts t := by
    rw [Isotopy.step_place]
    exact ⟨congrArg a.dot (i.posts t).1, congrArg a.dot (i.posts t).2⟩
  word := i.word
  readsWord := i.readsWord.place resolutionCubes a

lemma step_place (a t) : (i.place a).step t = (i.step t).place a :=
  i.isotopy.step_place a t

lemma place_cert (a f) :
    LiftsToMarkedLayout (i.termLabeling f) ((i.place a).termLabeling f) (placementIso u a) := by
  refine ⟨identityIso _, ?_, sharpening_eq (i.isotopy.homologyIso_place a) ?_⟩
  · dsimp only [termLabeling, place]
    rw [Tangle.labels_place]
    exact .refl _
  · exact (refl_trans _).trans (i.readsWord.diagramIso_place a).symm

section
variable {p : Tangle B C} (j : Sharpening p) (e : u.rightEnd = p.leftEnd)

lemma meets (t) (d : u.rightEnd = p.leftEnd) :
    (i.step t).rightEnd = (j.step t).leftEnd :=
  (i.posts t).2.trans (d.trans (j.posts t).1.symm)

lemma tip_meet (d : u.rightEnd = p.leftEnd) : i.sharpTangle.rightEnd = j.sharpTangle.leftEnd := by
  rw [← i.finish, ← j.finish]
  exact i.meets j 1 d

def stack (e : u.rightEnd = p.leftEnd) (a : AdjacentIntervals) : Sharpening (u.stack p e a) where
  sharpTangle := i.sharpTangle.stack j.sharpTangle (i.tip_meet j e) a
  isotopy := i.isotopy.stack j.isotopy (i.posts.compatible j.posts e) a
  posts t := by
    erw [Isotopy.step_stack, Tangle.stack_w, Tangle.stack_w, Tangle.stack_e, Tangle.stack_e]
    exact ⟨(i.posts t).1, (j.posts t).2⟩
  word := i.word.cat j.word
  readsWord := i.readsWord.stack resolutionCubes j.readsWord _ a

lemma step_stack (a t) :
    (i.stack j e a).step t = (i.step t).stack (j.step t) (i.meets j t e) a :=
  i.isotopy.step_stack j.isotopy (i.posts.compatible j.posts e) a t

lemma stack_cert (a : AdjacentIntervals) (f) :
    LiftsToMarkedLayout ((i.termLabeling (a.left.pull f)).stack (j.termLabeling (a.right.pull f)))
      ((i.stack j e a).termLabeling f) (stackLayout u p e a) := by
  refine ⟨(structureData.stackIso i.word j.word).iso, ?_, ?_⟩ <;> dsimp only [termLabeling, Sharpening.stack, MarkedComplex.stack]
  · rw [i.readsWord.sharp.labels_stack j.readsWord.sharp]
    exact respectsFrame (structureData.respectsFrame_cat _ _ (i.readsWord.length _)
        (j.readsWord.length _))
  · rw [stackIsos_trans, stackIsos_symm]
    exact sharpening_eq (i.isotopy.homologyIso_stack j.isotopy (i.posts.compatible j.posts e) a)
      (i.readsWord.diagramIso_stack j.readsWord _ a)

end

def wire (u : Tangle A A) (h : PreservesOrder u.field A) : Sharpening u where
  sharpTangle := u
  isotopy := Isotopy.const u
  posts t := by rw [Isotopy.step_const]; exact ⟨rfl,rfl⟩
  word := .nil A
  readsWord := via_readsWord u h

lemma step_wire (u : Tangle A A) (h t) : (wire u h).step t = u :=
  Isotopy.step_const _ _

lemma wire_cert (u : Tangle A A) (h f) :
    LiftsToMarkedLayout (MarkedComplex.wire .formal (boundaryDegree A)) ((wire u h).termLabeling f)
      (unitIso u h) := by
  refine ⟨(structureData.unitIso A).iso, ?_, ?_⟩ <;> dsimp only [termLabeling, wire, MarkedComplex.wire]
  · rw [List.length_eq_zero_iff.mp ((via_readsWord u h).length f)]
    exact respectsFrame (structureData.respectsFrame_nil A)
  · rw [Isotopy.homologyIso_const, refl_trans, refl_trans, unitIso, assoc, trans_symm, trans_refl]

variable {p : Tangle C D} (j : Sharpening p)

structure Gap : Prop where
  step : ∀ t, (i.step t).lower (j.step t)
  separate : Disjoint i.sharpTangle.criticalLevels j.sharpTangle.criticalLevels

variable {i j}

lemma Gap.separatedAtEachTime (d : Gap i j) :
    SeparatedAtEachTime i.isotopy.toMovie j.isotopy.toMovie :=
  (Isotopy.aligned ..).mpr d.step

lemma Gap.bot (d : Gap i j) : u.lower p := d.separatedAtEachTime.bot

lemma Gap.tip (d : Gap i j) : i.sharpTangle.lower j.sharpTangle := d.separatedAtEachTime.top

lemma Gap.sharp (d : Gap i j) :
    (i.sharpTangle.pair j.sharpTangle d.tip).Sharp :=
  i.readsWord.sharp.pair j.readsWord.sharp _ d.separate

variable (i j)

def pair (d : Gap i j) : Sharpening (u.pair p d.bot) where
  sharpTangle := i.sharpTangle.pair j.sharpTangle d.tip
  isotopy := i.isotopy.withSide j.isotopy d.separatedAtEachTime
  posts t := by
    rw [Isotopy.step_withSide]
    exact ⟨congrArg₂ (· + ·) (i.posts t).1 (j.posts t).1,
      congrArg₂ (· + ·) (i.posts t).2 (j.posts t).2⟩
  word := d.sharp.readsWord.choose
  readsWord := d.sharp.readsWord.choose_spec

lemma step_pair (d : Gap i j) (t) :
    (i.pair j d).step t = (i.step t).pair (j.step t) (d.step t) :=
  i.isotopy.step_withSide j.isotopy d.separatedAtEachTime t

lemma pair_cert (d : Gap i j) (f) :
    LiftsToMarkedLayout ((i.termLabeling f).side gd gd (j.termLabeling f))
      ((i.pair j d).termLabeling f) (sideLayout u p d.bot) := by
  refine ⟨(structureData.shuffleIso (i.readsWord.shuffle j.readsWord d.sharp.readsWord.choose_spec)).iso, ?_, ?_⟩ <;>
    dsimp only [termLabeling, pair, MarkedComplex.side]
  · exact respectsFrame (structureData.respectsFrame_shuffleLayout _
      (i.readsWord.sharp.labels_pair j.readsWord.sharp _ d.separate f))
  · rw [sideIsos_trans, sideIsos_symm]
    exact sharpening_eq (i.isotopy.homologyIso_with j.isotopy d.separatedAtEachTime)
      (i.readsWord.diagramIso_pair j.readsWord d.sharp.readsWord.choose_spec)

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

namespace BaseChange

variable {a b : WebSector.BoundaryDegree} {p q r : WebComplexes .formal a b}

def obj (p : WebComplexes .formal a b) : WebComplexes τ a b :=
  match τ with
  | .formal => p
  | .special => reduce p

def arrow (f : HomologyMap p q) : HomologyMap (obj τ p) (obj τ q) :=
  match τ with
  | .formal => f
  | .special => reduceMap f

def iso (f : HomologyIso p q) : HomologyIso (obj τ p) (obj τ q) :=
  match τ with
  | .formal => f
  | .special => reduceIso f

lemma val (f : HomologyIso p q) : (iso τ f).val = arrow τ f.val := by cases τ <;> rfl

lemma identityIso_eq (p : WebComplexes .formal a b) : iso τ (identityIso p) = identityIso _ := by
  cases τ
  · rfl
  · exact reduceIso_identityIso _

lemma trans_eq (f : HomologyIso p q) (g : HomologyIso q r) :
    iso τ (f.trans g) = (iso τ f).trans (iso τ g) := by
  cases τ
  · rfl
  · exact reduceIso_trans ..

end BaseChange

def Tangle.value (u : Tangle A B) : WebComplexes τ (boundaryDegree A) (boundaryDegree B) :=
  BaseChange.obj τ u.formalComplex

def Movie.mapAtBase (m : Movie u v) : HomologyMap (u.value τ) (v.value τ) :=
  BaseChange.arrow τ m.formalMap

def Isotopy.transportAtBase (m : MovieMap.Isotopy u v) : HomologyIso (u.value τ) (v.value τ) :=
  BaseChange.iso τ m.formalIso

def Tangle.IsFamily.familyTransport {u : J → Tangle A B} (h : Tangle.IsFamily u) (r s : J) :
    HomologyIso ((u r).value τ) ((u s).value τ) :=
  BaseChange.iso τ (h.flow r s)

lemma Isotopy.transportAtBase_val (m : MovieMap.Isotopy u v) :
    (m.transportAtBase τ).val = m.mapAtBase τ :=
  BaseChange.val τ _

def align (e : u = v) : HomologyIso (u.value τ) (v.value τ) := e ▸ identityIso _

lemma align_self (u : Tangle A B) : align τ (rfl : u = u) = identityIso _ := rfl

lemma align_trans (e : u = v) (d : v = w) :
    (align τ e).trans (align τ d) = align τ (e.trans d) := by
  subst e d
  exact refl_trans _

namespace BaseChange

def fit (u : Tangle A B) (a : Subinterval) : HomologyIso (u.value τ) ((u.fit a).value τ) :=
  iso τ (rescaleIso u a)

def place (u : Tangle A B) (a : PlanarRescaling) : HomologyIso (u.value τ) ((u.place a).value τ) :=
  iso τ (placementIso u a)

def stack (u : Tangle A B) (p : Tangle B C) (e : u.rightEnd = p.leftEnd) (a : AdjacentIntervals) :
    HomologyIso (ResolutionCube.stack (u.value τ) (p.value τ)) ((u.stack p e a).value τ) :=
  match τ with
  | .formal => stackLayout u p e a
  | .special => (reduceStackIso u.formalComplex p.formalComplex).trans (reduceIso (stackLayout u p e a))

def pair (u : Tangle A B) (p : Tangle C D) (d : u.lower p) :
    HomologyIso (juxtapose gd gd (u.value τ) (p.value τ)) ((u.pair p d).value τ) :=
  match τ with
  | .formal => sideLayout u p d
  | .special => (reduceSideIso gd gd u.formalComplex p.formalComplex).trans (reduceIso (sideLayout u p d))

def wire (u : Tangle A A) (h : PreservesOrder u.field A) :
    HomologyIso (unitComplex τ (boundaryDegree A)) (u.value τ) :=
  match τ with
  | .formal => unitIso u h
  | .special => (reduceUnitIso _).trans (reduceIso (unitIso u h))

def strand (p : Ends A) : HomologyIso (unitComplex τ (boundaryDegree A)) (p.strand.value τ) :=
  wire τ _ p.edge.via

end BaseChange

namespace Sharpening

variable (i : Sharpening u)

def label (f : EventLabels) : MarkedComplex (u.value τ) :=
  match τ with
  | .formal => i.termLabeling f
  | .special => (i.termLabeling f).reduce

lemma label_distinctLabels : (i.label τ i.eventLabels).DistinctLabels := by
  cases τ <;> exact i.hasDistinctLabels

lemma baseChange_fit (a : Subinterval) (f) :
    LiftsToMarkedLayout (i.label τ (a.pull f)) ((i.fit a).label τ f) (BaseChange.fit τ u a) := by
  cases τ
  · exact i.fit_cert ..
  · exact (i.fit_cert ..).reduce

lemma baseChange_place (a f) :
    LiftsToMarkedLayout (i.label τ f) ((i.place a).label τ f) (BaseChange.place τ u a) := by
  cases τ
  · exact i.place_cert ..
  · exact (i.place_cert ..).reduce

lemma baseChange_stack {p : Tangle B C} (j : Sharpening p) (e) (a : AdjacentIntervals) (f) :
    LiftsToMarkedLayout ((i.label τ (a.left.pull f)).stack (j.label τ (a.right.pull f)))
      ((i.stack j e a).label τ f) (BaseChange.stack τ u p e a) := by
  cases τ
  · exact i.stack_cert ..
  · exact (LiftsToMarkedLayout.reduceX _ _).trans (i.stack_cert j e a f).reduce

lemma baseChange_pair {p : Tangle C D} (j : Sharpening p) (d : Gap i j) (f) :
    LiftsToMarkedLayout ((i.label τ f).side gd gd (j.label τ f))
      ((i.pair j d).label τ f) (BaseChange.pair τ u p d.bot) := by
  cases τ
  · exact i.pair_cert ..
  · exact (LiftsToMarkedLayout.reduceY gd gd _ _).trans (i.pair_cert j d f).reduce

lemma baseChange_wire (u : Tangle A A) (h f) :
    LiftsToMarkedLayout (MarkedComplex.wire τ (boundaryDegree A)) ((wire u h).label τ f)
      (BaseChange.wire τ u h) := by
  cases τ
  · exact wire_cert ..
  · exact (LiftsToMarkedLayout.reduceI _).trans (wire_cert u h f).reduce

lemma baseChange_align (j : Sharpening v) (e : u = v) (f)
    (d : ∀ t, i.step t = j.step t) :
    LiftsToMarkedLayout (i.label τ f) (j.label τ f) (align τ e) := by
  subst e
  cases i.unique j d
  exact .identityIso _

-- Common endpoint reached by two certified comparisons.
lemma compare {τ : WebSector.Base} {p : WebComplexes τ (boundaryDegree A) (boundaryDegree B)}
    {top : MarkedComplex p}
    {x : HomologyIso p (u.value τ)} {y : HomologyIso p (v.value τ)} (i : Sharpening u)
      (j : Sharpening v)
    (e : u = v)
    (d : ∀ t, i.step t = j.step t)
    (h : LiftsToMarkedLayout top (i.label τ j.eventLabels) x)
    (k : LiftsToMarkedLayout top (j.label τ j.eventLabels) y) :
    x.trans (align τ e) = y :=
  (h.trans (i.baseChange_align τ j e _ d)).unique k (j.label_distinctLabels τ)

end Sharpening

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

lemma Commutes.reduce
    {a b : WebSector.BoundaryDegree} {x y X Y : WebComplexes .formal a b}
    {p : HomologyIso x X} {q : HomologyIso y Y} {f : HomologyIso x y} {g : HomologyIso X Y}
    (h : Commutes p q f g) :
    Commutes (reduceIso p) (reduceIso q) (reduceIso f) (reduceIso g) := by
  unfold Commutes; rw [← reduceIso_trans, h, reduceIso_trans]

lemma Tangle.IsFamily.familyTransport_fit {u : J → Tangle A B} (h : Tangle.IsFamily u)
    {p : J → Subinterval} (d : Subinterval.plot p) (r s : J) :
    Commutes (BaseChange.fit τ (u r) (p r)) (BaseChange.fit τ (u s) (p s))
      (h.familyTransport τ r s) ((h.fit d).familyTransport τ r s) := by
  cases τ
  · exact h.flow_fit d r s
  · exact (h.flow_fit d r s).reduce

lemma Movie.mapAtBase_place (m : Movie u v) (a) :
    Square (BaseChange.place τ u a) (BaseChange.place τ v a) (m.mapAtBase τ)
      ((m.place a).mapAtBase τ) := by
  cases τ
  · exact m.formalMap_place a
  · exact reduceMap_square (m.formalMap_place a)

lemma Tangle.IsFamily.familyTransport_place {u : J → Tangle A B} (h : Tangle.IsFamily u)
    {p : J → PlanarRescaling} (d : PlanarRescaling.plot p) (r s : J) :
    Commutes (BaseChange.place τ (u r) (p r)) (BaseChange.place τ (u s) (p s))
      (h.familyTransport τ r s) ((h.place d).familyTransport τ r s) := by
  cases τ
  · exact h.flow_place d r s
  · exact (h.flow_place d r s).reduce

section
variable {p q : Tangle B C}

lemma Movie.mapAtBase_stack (m : Movie u v) (n : Movie p q) (e : m.rightEdge = n.leftEdge) (a) :
    Square (BaseChange.stack τ u p (m.match_bot n e) a) (BaseChange.stack τ v q (m.match_top n e) a)
      (stackMaps (m.mapAtBase τ) (n.mapAtBase τ)) ((m.stack n e a).mapAtBase τ) := by
  cases τ
  · exact m.formalMap_stack n e a
  · exact (reduceX_square ..).trans (reduceMap_square (m.formalMap_stack n e a))

lemma Tangle.IsFamily.familyTransport_stack {u : J → Tangle A B} {p : J → Tangle B C}
    (h : Tangle.IsFamily u) (k : Tangle.IsFamily p)
    (e : ∀ i, (u i).rightEnd = (p i).leftEnd)
    {a : J → AdjacentIntervals} (d : AdjacentIntervals.plot a) (r s : J) :
    Commutes (BaseChange.stack τ (u r) (p r) (e r) (a r))
      (BaseChange.stack τ (u s) (p s) (e s) (a s))
      (stackIsos (h.familyTransport τ r s) (k.familyTransport τ r s))
        ((h.stack k e d).familyTransport τ r s) := by
  cases τ
  · exact h.flow_stack k e d r s
  · exact Commutes.trans (reduceX_homologyIso _ _) (h.flow_stack k e d r s).reduce

end

section
variable {p q : Tangle C D}

lemma Movie.mapAtBase_with (m : Movie u v) (n : Movie p q) (e : SeparatedAtEachTime m n) :
    Square (BaseChange.pair τ u p e.bot) (BaseChange.pair τ v q e.top)
      (sideMaps gd gd (m.mapAtBase τ) (n.mapAtBase τ)) ((m.with n e).mapAtBase τ) := by
  cases τ
  · exact m.formalMap_with n e
  · exact (reduceY_square ..).trans (reduceMap_square (m.formalMap_with n e))

lemma Tangle.IsFamily.familyTransport_pair {u : J → Tangle A B} {p : J → Tangle C D}
    (h : Tangle.IsFamily u) (k : Tangle.IsFamily p)
    (d : ∀ j, (u j).lower (p j)) (r s : J) :
    Commutes (BaseChange.pair τ (u r) (p r) (d r)) (BaseChange.pair τ (u s) (p s) (d s))
      (sideIsos gd gd (h.familyTransport τ r s) (k.familyTransport τ r s))
        ((h.pair k d).familyTransport τ r s) := by
  cases τ
  · exact h.flow_pair k d r s
  · exact Commutes.trans (reduceY_homologyIso gd gd _ _) (h.flow_pair k d r s).reduce

end

lemma Tangle.IsFamily.familyTransport_wire {u : J → Tangle A A} (h : Tangle.IsFamily u)
    (k : ∀ i, PreservesOrder (u i).field A) (r s : J) :
    (BaseChange.wire τ (u r) (k r)).trans (h.familyTransport τ r s) = BaseChange.wire τ (u s)
      (k s) := by
  cases τ
  · exact h.flow_wire k r s
  · exact (assoc ..).trans (congrArg ((reduceUnitIso _).trans ·)
      ((reduceIso_trans ..).symm.trans (congrArg reduceIso (h.flow_wire k r s))))

lemma Tangle.mapAtBase_still (u : Tangle A B) : u.still.mapAtBase τ = identityMap (u.value τ) := by
  unfold Movie.mapAtBase
  rw [Tangle.formalMap_still]
  cases τ
  · rfl
  · exact reduceMap_identityMap _

lemma Movie.mapAtBase_cat (m : Movie u v) (n : Movie v w) (a : AdjacentIntervals) :
    (m.cat n a).mapAtBase τ = n.mapAtBase τ ⋄ m.mapAtBase τ := by
  unfold mapAtBase
  rw [formalMap_cat]
  cases τ
  · rfl
  · exact reduceMap_mul ..

lemma Deform.mapAtBase {m n : Movie u v} (d : Deform m n) : m.mapAtBase τ = n.mapAtBase τ :=
  congrArg (BaseChange.arrow τ) d.formalMap

lemma Movie.mapAtBase_gr (m : Movie u v) : Morita.Homogeneous (0, m.degree) (m.mapAtBase τ) := by
  cases τ
  · exact m.gr
  · exact reduceMap_gr m.gr

lemma Isotopy.transportAtBase_const (u : Tangle A B) :
    (Isotopy.const u).transportAtBase τ = identityIso _ := by
  unfold transportAtBase Tangle.value; rw [homologyIso_const, BaseChange.identityIso_eq]

lemma align_separatedAtEachTime (e : u = v) :
    align τ e = BaseChange.iso τ (isoOfEq (congrArg Tangle.formalComplex e)) := by
  subst e
  exact (BaseChange.identityIso_eq _ _).symm

lemma Isotopy.transportAtBase_steps (m : MovieMap.Isotopy u v) :
    Commutes (align τ m.start) (align τ m.finish)
      (m.steps.familyTransport τ (-1) 1) (m.transportAtBase τ) := by
  rw [align_separatedAtEachTime, align_separatedAtEachTime]
  cases τ
  · exact m.flow_commutes_formalIso
  · exact m.flow_commutes_formalIso.reduce

namespace Tangle.IsFamily

variable {K : Type} [NormedAddCommGroup K] [NormedSpace ℝ K]
  {p : J → Tangle A B} (h : Tangle.IsFamily p)

lemma familyTransport_here (r : J) : h.familyTransport τ r r = identityIso _ := by
  unfold familyTransport Tangle.value; rw [flow_here, BaseChange.identityIso_eq]

lemma familyTransport_trans (r s t : J) :
    (h.familyTransport τ r s).trans (h.familyTransport τ s t) = h.familyTransport τ r t := by
  unfold familyTransport Tangle.value; rw [← BaseChange.trans_eq, flow_trans]

lemma familyTransport_const (u : Tangle A B) (r s : J) :
    u.plot_const.familyTransport τ r s = identityIso _ := by
  unfold familyTransport Tangle.value; rw [flow_const, BaseChange.identityIso_eq]

lemma familyTransport_congr {q : J → Tangle A B} (k : Tangle.IsFamily q)
    (e : ∀ i, p i = q i) (r s : J) :
    Commutes (align τ (e r)) (align τ (e s)) (h.familyTransport τ r s)
      (k.familyTransport τ r s) := by
  cases funext e
  exact .refl _

lemma familyTransport_comp {f : K → J} (d : ContDiff ℝ ∞ f) (r s : K) :
    (h.comp d).familyTransport τ r s = h.familyTransport τ (f r) (f s) := by
  unfold familyTransport; rw [h.flow_comp d]

end Tangle.IsFamily

lemma Movie.IsFamily.mapAtBase_square {X Y : J → Tangle A B} {m : ∀ i, Movie (X i) (Y i)}
    (p : Movie.IsFamily m) (r s : J) :
    Square (p.bot.familyTransport τ r s) (p.top.familyTransport τ r s) ((m r).mapAtBase τ)
      ((m s).mapAtBase τ) := by
  cases τ
  · exact p.square ..
  · exact reduceMap_square (p.square ..)

end

end OAI.Geometry.Skein.SignedDisk.MovieMap
