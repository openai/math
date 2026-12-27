module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Factor.Job.Portrait

/-!
# The three portraits

Inserted (twice) and vested background.
Extract arms from their readable factorization.
-/

@[expose] public noncomputable section
universe u v w h

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Factor.Job
open _root_.CategoryTheory CategoryTheory P2 Log Short Net
open scoped NNReal
variable {α β γ I : Type} {R : Realization} [R.World] {Φ : Drapery.{u,v,w,h} R} {M : ModelPlan} {n : ℕ∞}
    {b : Budget α} (C : Catalog R M n)
    (j : Job R M n b I Φ) [Fintype I] [LinearOrder I]
    (L : ℝ≥0)


open ShelfSpot

abbrev atPt (i : j.net.Pt) := (j.pull i.r).bump


variable (d : j.net.Weft I)

def portraitP : Portrait j (B:=j.bump.B) (fun i => (j.atPt i).p (wire (d i))) where
  paint i :=
    ⟨_,(j.atPt i).p.hop (rd ..),(j.atPt i).pm C (d i) ((j.atPt i).dur L)⟩
  hike e := (j.atPt e.tgt).p.hop (wi (d.le e))
  d h := (j.bump.actP j.bump.dP).app (wire (d (j.here h)))
  bg a _ h := (j.bump.actP (j.bump.bgP (fun i => a i.1))).app (wire (d (j.here h)))

def portraitO : Portrait j (B:=j.bump.A) (fun i => (j.atPt i).o (wire (j.start i))) where
  paint i :=
    ⟨_,(j.atPt i).o.hop (rd ..),(j.atPt i).oldRig C
      (mark j.x (j.start i) ((j.atPt i).dur L)) (mark_safe _ _ _)⟩
  hike e := (j.atPt e.tgt).o.hop (wi (j.start.le e))
  d _ := 𝟙 _
  bg a _ h := (j.bump.actO (fun i => a i.1)).app (wire (j.start (j.here h)))

variable {K : Type} {A : Walls α K}

def poster {X : Seen R b.bump A} (u : Rig (saw R _ _) X) (d : X ⟶ X) :
    Portrait j (B:=A) (fun i => i.still.obj X) where
  paint i := .pure (i.rigStill u)
  hike _ := 𝟙 _
  d _ := d
  bg _ _ _ := 𝟙 _

abbrev trunk : Fork j.bump.Y j.bump.A j.bump.B := j.bump.fork

variable {j} (v : Vest j.bump)

abbrev portraitV := poster j v.rig v.d

def portraitW :=
  (portraitV v).times j.trunk (j.portraitO C L)

variable (j)

abbrev low := j.portraitP C L j.start

abbrev high := j.portraitP C L j.last

omit [Fintype I] [LinearOrder I] in
lemma turn [Fintype I] [LinearOrder I] (i) : j.start i ≤ j.last i :=
  le_add_of_nonneg_right (j.atPt i).π.2

abbrev rise : Brushstroke
    (B:=j.bump.B) (fun i : j.net.Pt => (j.atPt i).p (wire (j.start i)))
    (fun i => (j.atPt i).p (wire (j.last i))) :=
  fun i => (blur _ i).map ((j.atPt i).p.hop (wi (j.turn i)))

variable {j}

def Passage := Through L (j.low C L) (portraitW C L v) (j.high C L) j.rise



/-! For hikes along the identity and across a pull separately. -/

inductive Trivial {V : Type*} [Category* V] : {X Y : V} → (X ⟶ Y) → Prop
  | refl (X : V) : Trivial (𝟙 X)

lemma trivial_of_id {V : Type*} [Category* V] {X : V} {f : X ⟶ X} (h : f = 𝟙 _) :
    Trivial f := h ▸ .refl _

lemma Trivial.map {V W : Type*} [Category* V] [Category* W] (F : V ⥤ W)
    {X Y : V} {f : X ⟶ Y} (h : Trivial f) :
    Trivial (F.map f) := by
  cases h; exact trivial_of_id (F.map_id _)

lemma Trivial.heq {V : Type*} [Category* V] {X Y A B : V}
    {f : X ⟶ A} {g : Y ⟶ B} {i : X ⟶ Y} {l : A ⟶ B}
    (hf : Trivial f) (hg : Trivial g)
    (h : f ≫ l = i ≫ g) : HEq i l := by
  cases hf
  cases hg
  simpa using h.symm

variable (j)

/-- Along identity reindexing. -/
abbrev along (r : β → α) {D E} (h : (j.pull r).Wide D) (k : (j.pull r).Wide E)
    (a : D ≤ E) := j.hike r id h k a

/-- Along reindexing without twist increase. -/
abbrev repeatAt (r : β → α) (s : γ → β) {D} (h : (j.pull r).Wide D) :=
  j.hike r s h (h.pull s) le_rfl


/-- Information after haze, omitting pull actions
(which will have to be strict). -/
structure Print where
  wire (i : j.net.Pt) : i.cloud Φ
  shade (i : j.net.Pt) : i.cloud Φ
  rig (i : j.net.Pt) : Rig (j.pull i.r).via (shade i)
  read (i) : wire i ⟶ shade i
  shift {β : Type} (r : β → α) {D E} (h : (j.pull r).Wide D)
    (k : (j.pull r).Wide E) (a : D ≤ E) : wire (j.point r h) ⟶ wire (j.point r k)
  d {D} (h : j.Wide D) : wire (j.here h) ⟶ wire (j.here h)
  bg (a : BrushAll ∅ j.O j.O) {D} (h : j.Wide D) : wire (j.here h) ⟶ wire (j.here h)

variable {j} {L} {x y z : Face j j.bump.B}

namespace Portrait

variable (p : Portrait j x)

def glossy : Print j where
  wire i := (blur _ i).obj (x i)
  shade i := (blur _ i).obj (p.paint i).shade
  rig i := (Φ.hazy (p.paint i).rig)
  read i := (blur _ i).map (p.paint i).read
  shift r _ _ h k a := (blur _ _).map (p.hike (j.along r h k a))
  d h := (blur _ _).map (p.d h)
  bg a _ h := (blur _ _).map (p.bg a h)

def Regular :=
  ∀ {β γ : Type} (r : β → α) (s : γ → β) {D} (h : (j.pull r).Wide D),
    Trivial (p.hike (j.repeatAt r s h))

end Portrait


abbrev Stroke (p q : Print j) := ∀ i, p.wire i ⟶ q.wire i

variable (L)
structure Conforms (p q : Print j) (f : Stroke p q) : Prop where
  read (i) (_ : j.ears L i) : (p.rig i).Reads (q.rig i) (p.read i) (f i ≫ q.read i)
  shift {β : Type} (r : β → α) {D E} (h : (j.pull r).Wide D)
    (k : (j.pull r).Wide E) (a : D ≤ E) :
    p.shift r h k a ≫ f _ = f _ ≫ q.shift r h k a
  pull {β γ : Type} (r : β → α) (s : γ → β) {D} (h : (j.pull r).Wide D) :
    HEq ((Φ.pull s).map (f (j.point r h))) (f (j.point (r ∘ s) (h.pull s)))
  d {D} (h : j.Wide D) :
    p.d h ≫ f _ = f _ ≫ q.d h
  bg (a : BrushAll ∅ j.O j.O) {D} (h : j.Wide D) :
    p.bg a h ≫ f _ = f _ ≫ q.bg a h

/-- A triangle of prints. -/
structure Trio (j : Job R M n b I Φ) where
  src : Print j
  mid : Print j
  tgt : Print j
  leap : Stroke src tgt

def Trio.Sound (t : Trio j) :=
  ∃ f g, Conforms L t.src t.mid f ∧ Conforms L t.mid t.tgt g ∧
    ∀ i, f i ≫ g i = t.leap i


section
variable {L} {p : Portrait j x} {q : Portrait j y} {r : Portrait j z}

omit [LinearOrder I] in
lemma Preserves.conforms [LinearOrder I] {L : ℝ≥0}
    {x y : Face j j.bump.B} {p : Portrait j x} {q : Portrait j y}
    {u} (h : Preserves L p q u)
    (hp : p.Regular) (hq : q.Regular) :
    Conforms L p.glossy q.glossy u where
  read := h.read
  shift r _ _ d e a :=
    (h.hike (j.along r d e a) ⟨rfl,rfl⟩).trans (congrArg (· ≫ _) (Φ.pull_id_map _))
  pull r s _ d :=
    ((hp r s d).map (blur _ _)).heq ((hq r s d).map (blur _ _))
      (h.hike (j.repeatAt r s d) ⟨rfl,rfl⟩)
  d := h.d
  bg := h.bg

lemma Through.sound {w} (h : Through L p q r w)
    (hp : p.Regular) (hq : q.Regular) (hr : r.Regular) :
    Trio.Sound L ⟨p.glossy,q.glossy,r.glossy,w⟩ :=
  let ⟨_,_,hu,hv,e⟩ := h
  ⟨_,_,hu.conforms hp hq,hv.conforms hq hr,e⟩

end

/-! Regularity on pull edges. -/

variable (j)

lemma regular_low :
    (j.low C L).Regular := by
  intro _ _ r s _ h
  exact trivial_of_id ((j.atPt (j.repeatAt r s h).tgt).p.hop_id)

lemma regular_high :
    (j.high C L).Regular := by
  intro _ _ r s _ h
  exact trivial_of_id ((j.atPt (j.repeatAt r s h).tgt).p.hop_id)

lemma regular_w :
    (portraitW C L v).Regular := by
  intro _ _ r s _ h
  exact trivial_of_id (v.pull (j.repeatAt r s h).tgt.r).w.hop_id

/-! Identifying the three prints. -/

structure View where
  twist (i : j.net.Pt) : OTb i.budget I
  le {β : Type} (r : β → α) {D E} (h : (j.pull r).Wide D) (k : (j.pull r).Wide E)
    (a : D ≤ E) : twist (j.point r h) ≤ twist (j.point r k)

def baseView : View j := ⟨j.stamp, fun _ _ _ _ _ e => e⟩

def lateView : View j :=
  ⟨fun i => (j.pull i.r).up (j.stamp i), fun r _ _ _ _ e => (j.pull r).up_mono e⟩

def pPrint (t : j.View) : Print j where
  wire i := (j.pull i.r).pQ (wire (t.twist i))
  shade i := (j.pull i.r).pQ (mark j.x (t.twist i) ((j.pull i.r).dur L))
  rig i := (j.pull i.r).pmQ C _ _
  read i := (j.pull i.r).pQ.hop (rd ..)
  shift r _ _ h k e := (j.pull r).pQ.hop (wi (t.le r h k e))
  d _ := (j.actQ j.dP).app _
  bg a _ _ := (j.actQ (j.bgP a)).app _

variable {j}

def wPrint : Print j where
  wire i := (v.sail.pull i.r).wQ (wire (j.stamp i))
  shade i := (v.sail.pull i.r).wQ (mark j.x (j.stamp i) ((j.pull i.r).dur L))
  rig i := (v.sail.pull i.r).wmQ C (v.sail.recoat v.rig i.r) _ _
  read i := (v.sail.pull i.r).wQ.hop (rd ..)
  shift r _ _ _ _ e := (v.sail.pull r).wQ.hop (wi e)
  d _ := v.dwQ.app _
  bg a _ _ := (v.bgQ a).app _

def album : Trio j where
  src := j.pPrint C L j.baseView
  tgt := j.pPrint C L j.lateView
  mid := wPrint C L v
  leap i := (j.pull i.r).pQ.hop (wi ((j.pull i.r).le_up _))





/-! Factor the W-print identification through pointwise cards.
This avoids costly definitional equalities through simultaneous
tensor and plot reindexing. -/

variable (j)


structure Stock (α K : Type) where
  atR {β : Type} (r : β → α) : Walls β K

abbrev paper : Stock α I := ⟨fun r => (j.pull r).bump.B⟩
abbrev board : Stock α I := ⟨fun r => (j.pull r).bump.A⟩
abbrev foil : Stock α Unit := ⟨fun r => (j.pull r).bump.Y⟩

structure Card (A : Stock α K) where
  wire (i : j.net.Pt) : Seen R (b.comp i.r).bump (A.atR i.r)
  shade (i : j.net.Pt) : Seen R (b.comp i.r).bump (A.atR i.r)
  read (i) : wire i ⟶ shade i
  rig (i : j.net.Pt) : Rig (saw R _ _) (shade i)
  shift {β : Type} (r : β → α) {D E} (h : (j.pull r).Wide D)
    (k : (j.pull r).Wide E) (a : D ≤ E) : wire (j.point r h) ⟶ wire (j.point r k)
  d {D} (h : j.Wide D) : wire (j.here h) ⟶ wire (j.here h)
  bg (a : BrushAll ∅ j.O j.O) {D} (h : j.Wide D) : wire (j.here h) ⟶ wire (j.here h)

variable {j}

def press (i : j.net.Pt) := Φ.haze (b.comp i.r) ((j.pull i.r).bump.B)


def coat (t : Card j j.paper) : Print j where
  wire i := (press i).obj (t.wire i)
  shade i := (press i).obj (t.shade i)
  rig i := Φ.hazy (t.rig i)
  read i := (press i).map (t.read i)
  shift r _ _ h k a := (press (j.point r k)).map (t.shift r h k a)
  d h := (press (j.here h)).map (t.d h)
  bg a _ h := (press (j.here h)).map (t.bg a h)

def fold (p : Card j j.foil) (q : Card j j.board) :
    Card j j.paper where
  wire i := (j.pull i.r).bump.box.obj (p.wire i) (q.wire i)
  shade i := (j.pull i.r).bump.box.obj (p.shade i) (q.shade i)
  read i := (j.pull i.r).bump.box.map (p.read i) (q.read i)
  rig i := (p.rig i).tensor (tensorSquare (j.pull i.r).bump.fork) (q.rig i)
  shift r _ _ h k a := (j.pull r).bump.box.map (p.shift r h k a) (q.shift r h k a)
  d h := j.bump.box.map (p.d h) (q.d h)
  bg a _ h := j.bump.box.map (p.bg a h) (q.bg a h)

def stock (A : Walls α K) : Stock α K := ⟨fun r => A ∘ repIx r⟩

def Portrait.card {u : Face j A} (p : Portrait j u) :
    Card j (stock A) where
  wire i := u i
  shade i := (p.paint i).shade
  read i := (p.paint i).read
  rig i := (p.paint i).rig
  shift r _ _ h k a := p.hike (j.along r h k a)
  d := p.d
  bg := p.bg


omit [Fintype I] [LinearOrder I] in
lemma glossy_coat [Fintype I] [LinearOrder I]
    {u : Face j j.bump.B} (p : Portrait j u) :
    p.glossy = coat p.card := by rfl

omit [Fintype I] [LinearOrder I] in
lemma card_fold [Fintype I] [LinearOrder I]
    {u : Face j j.bump.Y} {w : Face j j.bump.A}
    (p : Portrait j u) (q : Portrait j w) :
    (p.times j.trunk q).card = fold p.card q.card := by rfl

def foilCard : Card j j.foil where
  wire i := (v.sail.pull i.r).piece
  shade i := (v.sail.pull i.r).piece
  read _ := 𝟙 _
  rig i := v.sail.recoat v.rig i.r
  shift _ _ _ _ _ _ := 𝟙 _
  d _ := v.d
  bg _ _ _ := 𝟙 _

variable (j)

def boardCard : Card j j.board where
  wire i := (j.pull i.r).bump.o (lift (wire (j.stamp i)))
  shade i := (j.pull i.r).bump.o (lift (mark (j.pull i.r).x (j.stamp i) ((j.pull i.r).dur L)))
  read i := (j.pull i.r).bump.o.hop (lift.monotone (rd ..))
  rig i := (j.pull i.r).bump.oldRig C _ (Panel.safe_one _)
  shift r _ _ _ _ a := (j.pull r).bump.o.hop (lift.monotone (wi a))
  d _ := 𝟙 _
  bg a _ _ := (j.bump.actO (fun i => a i.1)).app _

variable {j}

omit [Fintype I] [LinearOrder I] in
lemma cardV [Fintype I] [LinearOrder I] (v : Vest j.bump) :
    (portraitV v).card = foilCard v := by rfl

variable (j)
def direct : Card j j.board where
  wire i := (j.atPt i).o (wire (j.start i))
  shade i := (j.atPt i).o (mark j.x (j.start i) ((j.atPt i).dur L))
  read i := (j.atPt i).o.hop (rd ..)
  rig i := (j.atPt i).oldRig C _ (mark_safe _ _ _)
  shift r _ _ h k a := (j.atPt (j.along r h k a).tgt).o.hop (wi (j.start.le (j.along r h k a)))
  d _ := 𝟙 _
  bg a _ h := (j.bump.actO (fun i => a i.1)).app (wire (j.start (j.here h)))

lemma card_direct : (j.portraitO C L).card = j.direct C L := by rfl
lemma direct_board : j.direct C L = j.boardCard C L := by rfl


lemma cardO : (j.portraitO C L).card = j.boardCard C L :=
  (j.card_direct C L).trans (j.direct_board C L)

variable {j}

abbrev backdropHalf (r : β → α) :=
  (j.pull r).bump.o.map ((j.pull r).bump.box.left (v.sail.pull r).piece)

def plate : Card j j.paper where
  wire i := backdropHalf v i.r (lift (wire (j.stamp i)))
  shade i := backdropHalf v i.r (lift (mark (j.pull i.r).x (j.stamp i) ((j.pull i.r).dur L)))
  read i := (backdropHalf v i.r).hop (lift.monotone (rd ..))
  rig i := (j.pull i.r).bump.wRig C _ (Panel.safe_one _) (v.sail.recoat v.rig i.r)
  shift r _ _ _ _ a := (backdropHalf v r).hop (lift.monotone (wi a))
  d _ := v.dw.app _
  bg a _ _ := (v.bg (fun i => a i.1)).app _

lemma fold_plate : fold (foilCard v) (j.boardCard C L) = plate C L v := by rfl

lemma coat_plate : coat (plate C L v) = wPrint C L v := by rfl

lemma glossy_w :
    (portraitW C L v).glossy = wPrint C L v :=
  (glossy_coat _).trans ((congrArg coat ((card_fold _ _).trans
    ((congrArg₂ fold (cardV _) (cardO ..)).trans (fold_plate ..)))).trans (coat_plate ..))

variable {C L v}

lemma Passage.sound (h : Passage C L v) :
    (album C L v).Sound L := by
  have g := Through.sound h (j.regular_low C L) (j.regular_w C L v) (j.regular_high C L)
  rw [glossy_w] at g
  exact g


structure Pilot (C : Catalog R M n) (L : ℝ≥0) (v : Vest j.bump) where
  f : Stroke (j.pPrint C L j.baseView) (wPrint C L v)
  g : Stroke (wPrint C L v) (j.pPrint C L j.lateView)
  forward : Conforms L _ _ f
  back : Conforms L _ _ g
  shift (i) : f i ≫ g i = (album C L v).leap i

namespace Pilot
variable (p : Pilot C L v)

def wing (r : β → α) : Wing (v.sail.pull r) where
  F h := p.f (j.point r h)
  G h := p.g (j.point r h)
  shift _ := p.shift _
  natF h k a := p.forward.shift r h k a
  natG h k a := p.back.shift r h k a

def flight : Flight v.sail where
  wing := p.wing
  compat r s :=
    ⟨fun h => eq_of_heq (p.forward.pull r s h), fun h => eq_of_heq (p.back.pull r s h)⟩

lemma feather : p.flight.Feather C v.rig L :=
  fun r _ h k => ⟨p.forward.read (j.point r h) ⟨k⟩,p.back.read (j.point r h) ⟨k⟩⟩

include p in
lemma arms : Arms C j L :=
  ⟨v,p.flight,p.feather,⟨p.forward.d,p.back.d⟩,fun a => ⟨p.forward.bg a,p.back.bg a⟩⟩

end Pilot

theorem Passage.arms (h : Passage C L v) : Arms C j L :=
  let ⟨_,_,f,g,e⟩ := h.sound
  Pilot.arms (v:=v) ⟨_,_,f,g,e⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Factor.Job
