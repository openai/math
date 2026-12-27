module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.RegImage.Calibration.Projectives
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom.Geometry

/-!
# Exporting the geometry of the Thom construction
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.RegImage.Calibration

open CategoryTheory Common Plate BSDSpec.RegImage Slat Slots
open P6.PathMark.Thom

variable (k r : ℕ) {G : Type} [Group G] (D : Bank G)

structure Tile (i : Slots.I D) where
  Z : QP ℚ
  fst : Z ⟶ B0 k
  sub : Z ⟶ Q0 k r
  factor : sub ≫ bQ0 k r = fst
  inj {X : QP ℚ} {u v : X ⟶ Z} :
    u ≫ fst = v ≫ fst →
      u ≫ sub ≫ q0 k r = v ≫ sub ≫ q0 k r → u = v
  image {X : QP ℚ} (f : X ⟶ B0 k) (q : X ⟶ S0 k r) :
    (∃ u, u ≫ fst = f ∧ u ≫ sub ≫ q0 k r = q) ↔
      ∀ y z x t, PS.Point.Coords (f.hom.allApp y).pt z →
        PS.Point.Coords (q.hom.allApp y).pt (Fin.append x t) →
          Incidence k r D i z x t

@[instance_reducible]
def tileB : Tile k r D (.inl ()) where
  Z := B0 k
  fst := 𝟙 _
  sub := sec0 k r
  factor := sec0_bQ0 k r
  inj h _ := h
  image := liftB k r

@[instance_reducible]
def tileH (i : D.Cell) : Tile k r D (.inr (.inl i)) where
  Z := H0 k r
  fst := bH0 k r
  sub := hyp0 k r
  factor := hyp0_bQ0 k r
  inj := extH k r
  image := liftH k r

@[instance_reducible]
def tileQ (i : D.Cell) : Tile k r D (.inr (.inr i)) where
  Z := Q0 k r
  fst := bQ0 k r
  sub := 𝟙 _
  factor := rfl
  inj := extQ k r
  image f q := (liftQ k r f q).trans ⟨fun h _ _ _ _ a b => ⟨h _ _ _ _ a b, trivial⟩,
    fun h _ _ _ _ a b => (h _ _ _ _ a b).1⟩

variable {k r D} {R : Type} [CommRing R] [Algebra ℚ R]

abbrev ground (R : Type) [CommRing R] [Algebra ℚ R] := algebraMap ℚ R

variable (h : (ground R).Smooth)

namespace Tile

variable {i : Slots.I D} (A : Tile k r D i)

abbrev room := A.Z.bc (ground R)
abbrev field := (A.room (R:=R)).restrict _ h
abbrev proj := A.Z.restrictCounit _ h
abbrev extension := (A.room (R:=R)).projRestrict _ h
abbrev left : A.field h ⟶ B0 k := A.proj h ≫ A.fst
abbrev right : A.field h ⟶ S0 k r := A.proj h ≫ A.sub ≫ q0 k r

variable {X : QP ℚ}

lemma injective (u v : X ⟶ A.field h)
    (hp : u ≫ A.extension h = v ≫ A.extension h)
    (hf : u ≫ A.left h = v ≫ A.left h)
    (hg : u ≫ A.right h = v ≫ A.right h) : u = v :=
  QP.restrictCounit_ext _ _ hp (A.inj hf hg)

lemma test_image (p : X ⟶ QP.spec _ h) (f : X ⟶ B0 k) (q : X ⟶ S0 k r) :
    (∃ u, u ≫ A.extension h = p ∧ u ≫ A.left h = f ∧ u ≫ A.right h = q) ↔
      ∀ a y z x t, PS.Point.Coords (f.hom.app a y) z →
        PS.Point.Coords (q.hom.app a y) (Fin.append x t) →
          Incidence k r D i z x t := by
  constructor
  · rintro ⟨u,_,hf,hg⟩ a y
    exact (A.image f q).mp ⟨u ≫ A.proj h,hf,hg⟩ ⟨a,y⟩
  · intro hc
    obtain ⟨t,rfl,rfl⟩ := (A.image f q).mpr fun y => hc y.r y.pt
    obtain ⟨u,hp,rfl⟩ := QP.restrictCounit_lift _ h p t
    exact ⟨u,hp,rfl,rfl⟩

abbrev toSpace {Y : QP ℚ} (f : X ⟶ Y) := spaceHom f.hom

lemma toSpace_inj {Y : QP ℚ} {f g : X ⟶ Y} (h : toSpace f = toSpace g) : f = g :=
  congrArg unspaceQPHom h

@[instance_reducible]
def coord : Coordinates projs (R:=R) k r D i (spaceQP (A.field h)) where
  point := toSpace (A.extension h)
  fst := toSpace (A.left h)
  snd := toSpace (A.right h)
  injective _ hy u v hp hf hg := congrArg toSpace (A.injective h (X:=wrap hy.1)
    (unspaceQPHom u) (unspaceQPHom v) (toSpace_inj hp) (toSpace_inj hf) (toSpace_inj hg))
  image _ hy p f q := by
    have e := A.test_image h (X:=wrap hy.1) (unspaceQPHom p) (unspaceQPHom f) (unspaceQPHom q)
    constructor
    · rintro ⟨u,hp,hf,hg⟩
      exact e.mp ⟨unspaceQPHom u,toSpace_inj hp,toSpace_inj hf,toSpace_inj hg⟩
    · intro hb
      obtain ⟨u,hp,hf,hg⟩ := e.mpr hb
      exact ⟨toSpace u, congrArg toSpace hp, congrArg toSpace hf, congrArg toSpace hg⟩

/-! To check action, require compatibility of the relative map
with the map on Q. -/

abbrev put := A.sub.bc (ground R)
abbrev drop : A.field h ⟶ Q' k _ h r := A.put.restrict _ h

abbrev down : Q' k _ h r ⟶ B0 k := (Q0 k r).restrictCounit _ h ≫ bQ0 k r

lemma via_Q_left : A.left h = A.drop h ≫ down h := by
  change _ = (_ ≫ (Q0 k r).restrictCounit _ h) ≫ bQ0 k r
  unfold drop put left proj
  rw [QP.restrictCounit_nat, Category.assoc, A.factor]

lemma via_Q_right : A.right h = A.drop h ≫ q' k _ h r := by
  change _ = (_ ≫ (Q0 k r).restrictCounit _ h) ≫ q0 k r
  unfold drop put right proj
  rw [QP.restrictCounit_nat]
  rfl

abbrev splitInclusion (g : SquareGL R r) :
    (⟨r⟩ : VI R) ⟶ (⟨r⟩ : VI R) :=
  (VI.gl R r).map (show SingleObj.star _ ⟶ SingleObj.star _ from g)

abbrev stepQ (g : SquareGL R r) :=
  (Q k _ h).map (splitInclusion g)

lemma step_one : stepQ (k:=k) (r:=r) h 1 = 𝟙 _ :=
  (VI.gl R r ⋙ Q k _ h).map_id (SingleObj.star _)

lemma step_down (g : SquareGL R r) :
    (stepQ (k:=k) h g).restrict _ h ≫ down h = down h := by
  unfold down
  rw [← QP.restrictCounit_nat]
  have w : stepQ h g ≫ (bQ0 k r).bc (ground R) = (bQ0 k r).bc (ground R) :=
    (bQ k _ h).naturality (splitInclusion g)
  have w' := congrArg (fun t => t.restrict _ h ≫ (B0 k).restrictCounit _ h) w
  exact w'

variable {l : Slots.I D} (N : Tile k r D l) (g : SquareGL R r)

lemma trans (f : A.room ⟶ N.room)
    (e : f ≫ N.put = A.put ≫ stepQ h g) :
    Transition (A.coord h) (N.coord h) g (toSpace (f.restrict _ h)) := by
  have e' : f.restrict _ h ≫ N.drop h = A.drop h ≫ (stepQ h g).restrict _ h :=
    congrArg (QP.Hom.restrict · _ h) e
  have w : f.restrict _ h ≫ N.left h = A.left h := by
    rw [via_Q_left,via_Q_left, ← Category.assoc, e', Category.assoc, step_down]
  intro a y
  refine ⟨rfl, congrArg (fun t => t.hom.app a y) w, ?_⟩
  intro x t
  change projs.Coords ((A.right h).hom.app a y) (Fin.append x t) →
    projs.Coords ((f.restrict _ h ≫ N.right h).hom.app a y)
      (Fin.append (transform r g ((A.extension h).hom.app a y).val x) t)
  rw [via_Q_right,via_Q_right, ← Category.assoc (f.restrict _ h), e']
  exact actionQ k _ h (splitInclusion g) ⟨a, (A.drop h).hom.app a y⟩ x t

end Tile

/-! ## The complete geometric cone -/

open Tile

variable (k) (r) (D)

/-- Objects of the relative diagram. -/
abbrev pieces : Slots.I D → QP R :=
  Sum.rec (fun _ => (B0 k).bc (ground R))
    (Sum.rec (fun _ => (H0 k r).bc (ground R)) (fun _ => (Q0 k r).bc (ground R)))

abbrev total (i : Slots.I D) : QP ℚ := (pieces k r D i).restrict _ h

def coordinates : (i : Slots.I D) → Coordinates projs (R:=R) k r D i (spaceQP (total k r D h i))
  | .inl _ => (tileB k r D).coord h
  | .inr (.inl i) => (tileH k r D i).coord h
  | .inr (.inr i) => (tileQ k r D i).coord h

variable {r} (Φ : G →* SquareGL R r)

abbrev stepH (g : SquareGL R r) := (H k _ h).map (splitInclusion g)

def arrow : (i : Slots.I D) → (e : Edges D i) → (pieces (R:=R) k r D i ⟶ pieces k r D (dst D i e))
  | .inl _, _ => (sec0 k r).bc (ground R)
  | .inr (.inl _), .inl t => stepH k h (Φ t.val.head)
  | .inr (.inl _), .inr _ => (hyp0 k r).bc (ground R)
  | .inr (.inr _), t => stepQ (k:=k) h (Φ t.val.head)

lemma acts (i) (e : Edges D i) :
    Transition (coordinates k r D h i) (coordinates k r D h (dst D i e)) (Φ (label D i e))
      (toSpace ((arrow k D h Φ i e).restrict _ h)) := by
  rcases i with _ | (i|i)
  · rw [label,map_one]
    exact trans h (tileB k r D) (tileQ k r D e) 1 ((sec0 k r).bc (ground R))
      (by rw [step_one]; rfl)
  · rcases e with t|_
    · exact trans h (tileH k r D i) (tileH k r D (shorter D i t)) (Φ t.val.head)
        (stepH k h (Φ t.val.head)) ((hyp k _ h).naturality (splitInclusion (Φ t.val.head)))
    · rw [label,map_one]
      exact trans h (tileH k r D i) (tileQ k r D i) 1 ((hyp0 k r).bc (ground R))
        (by rw [step_one]; rfl)
  · exact trans h (tileQ k r D i) (tileQ k r D (shorter D i e)) (Φ e.val.head)
      (stepQ (k:=k) h (Φ e.val.head)) rfl

@[instance_reducible]
def cone : Cone projs k r D Φ where
  X i := spaceQP (total k r D h i)
  nice _ := space_nice _
  coord := coordinates k r D h
  arrow i e := toSpace ((arrow k D h Φ i e).restrict _ h)
  acts := acts k D h Φ

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.RegImage.Calibration
