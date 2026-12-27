module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Msg.Receive
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlot.StripeSES

/-!
# Detector sections

Restriction, tail shift, reading sensor operators.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax
open _root_.CategoryTheory CategoryTheory P2 SharedCat

structure Page {R : Realization} [R.World] {I : Type} [Finite I] [LinearOrder I]
    {ℓ : Nat.Primes} (_ : Sense R ℓ I) where
  ps : List (Cut (STw ℓ I))

namespace Page

variable {R : Realization} [R.World] {I : Type} [Finite I] [LinearOrder I]
  {ℓ : Nat.Primes} {S : Sense R ℓ I}
  {t u v : STw ℓ I} {x y z : Wrd I}

abbrev slot (p : Page S) (x : Wrd I) := S.slot x p.ps

abbrev sec (p : Page S) (t : STw ℓ I) (x : Wrd I) :=
  (sections _ _).obj ((p.slot x).obj t)

/-- Turn to a new page (restriction and/or shift). -/
structure Turn (p : Page S) (t : STw ℓ I) (q : Page S) (u : STw ℓ I) : Prop where
  step (x : Wrd I) : QSlot.Step (S.X x) t p.ps u q.ps

/-- Restriction, i.e. turning at cost zero. -/
abbrev Edge (p q : Page S) := S.Restr p.ps q.ps

variable {p q r : Page S}

def Turn.hom (h : p.Turn t q u) (x : Wrd I) :
    p.sec t x ⟶ q.sec u x :=
  (sections _ _).map (h.step x).hom

lemma Turn.up (p : Page S) (l : t ≤ u) : p.Turn t p u := ⟨fun _ => .inc l⟩
lemma Edge.turn (e : p.Edge q) (t : STw ℓ I) : p.Turn t q t :=
  ⟨fun x => QSlot.Step.self.mpr (e x)⟩
lemma Turn.trans (h : p.Turn t q u) (k : q.Turn u r v) : p.Turn t r v :=
  ⟨fun _ => (h.step _).trans (k.step _)⟩
lemma Turn.le (h : p.Turn t q u) : t ≤ u := (h.step 1).le

@[simp] lemma Turn.hom_self (h : p.Turn t p t) (x : Wrd I) :
    h.hom x = 𝟙 _ := by simp [hom]

@[reassoc] lemma Turn.hom_trans (h : p.Turn t q u) (k : q.Turn u r v) (x : Wrd I) :
    h.hom x ≫ k.hom x = (h.trans k).hom x := by
  simp [hom, ← Functor.map_comp]

lemma Turn.of_stamp (h : QSlot.Stamp t p.ps u q.ps) : p.Turn t q u :=
  ⟨fun _ => h.step⟩

def read (p : Page S) (t : STw ℓ I) (f : p.slot x ⟶ p.slot y) :
    p.sec t x ⟶ p.sec t y :=
  (sections _ _).map (f.app t)

def sendUp (p : Page S) (t u : STw ℓ I) {d} (f : Sat (p.slot x) (p.slot y) d)
    (h : t + d ≤ u) : p.sec t x ⟶ p.sec u y :=
  (sections _ _).map (f.app t u h)


@[simp] lemma read_id (p : Page S) (t : STw ℓ I) (x : Wrd I) :
    p.read t (𝟙 (p.slot x)) = 𝟙 _ := by simp [read]

@[simp] lemma read_zero (p : Page S) (t : STw ℓ I) (x y : Wrd I) :
    p.read t (0 : p.slot x ⟶ p.slot y) = 0 := by simp [read]

lemma read_add (p : Page S) (t : STw ℓ I) (f g : p.slot x ⟶ p.slot y) :
    p.read t (f + g) = p.read t f + p.read t g := by simp [read]

@[reassoc] lemma read_read (p : Page S) (t : STw ℓ I)
    (f : p.slot x ⟶ p.slot y) (g : p.slot y ⟶ p.slot z) :
    p.read t f ≫ p.read t g = p.read t (f ≫ g) := by simp [read]

@[reassoc] lemma read_sendUp (p : Page S) (t u : STw ℓ I)
    (f : p.slot x ⟶ p.slot y) {d} (g : Sat (p.slot y) (p.slot z) d) (h) :
    p.read t f ≫ p.sendUp t u g h = p.sendUp t u (g.prepend f) h := by simp [read, sendUp]

@[reassoc] lemma sendUp_read (p : Page S) (t u : STw ℓ I)
    {d} (f : Sat (p.slot x) (p.slot y) d) (h) (g : p.slot y ⟶ p.slot z) :
    p.sendUp t u f h ≫ p.read u g = p.sendUp t u (f.append g) h := by simp [read, sendUp]


lemma sendUp_relax_ofNat (p : Page S) (t u : STw ℓ I)
    (f : p.slot x ⟶ p.slot y) {d} (hd : 0 ≤ d) (l : t + d ≤ u) :
    p.sendUp t u ((Sat.ofNat f).relax hd) l =
      p.read t f ≫ (Turn.up p ((le_add_of_nonneg_right hd).trans l)).hom y := by
  simp [sendUp, read, Turn.hom, QSlot.Step.hom_eq_map]


@[reassoc]
lemma Edge.turn_read (e : p.Edge q) (t : STw ℓ I)
    {f : p.slot x ⟶ p.slot y} {g : q.slot x ⟶ q.slot y}
    (he : S.res x e ≫ g = f ≫ S.res y e) :
    (e.turn t).hom x ≫ q.read t g = p.read t f ≫ (e.turn t).hom y := by
  simp only [Turn.hom, QSlot.Step.hom_eq_res, read, ← Functor.map_comp, ← NatTrans.comp_app]
  rw [show QSlot.res _ _ _ _ ≫ g = _ from he]

@[reassoc]
lemma Turn.hom_read (h : p.Turn t q u) (a : r.Edge p) (b : r.Edge q)
    {f : p.slot x ⟶ p.slot y} {g : q.slot x ⟶ q.slot y} {k : r.slot x ⟶ r.slot y}
    (ha : S.res x a ≫ f = k ≫ S.res y a) (hb : S.res x b ≫ g = k ≫ S.res y b) :
    h.hom x ≫ q.read u g = p.read t f ≫ h.hom y := by
  simp only [Turn.hom, read, ← Functor.map_comp]
  congr 1
  rw [← cancel_epi ((S.res x a).app t),← Category.assoc, ← Category.assoc,
    ← NatTrans.comp_app, ha, NatTrans.comp_app, Category.assoc]
  have e (w) : (S.res w a).app t ≫ (h.step w).hom =
      (S.res w b).app t ≫ (q.slot w).map (homOfLE h.le) :=
    (h.step w).move.res_sat (a w) (b w) ..

  rw [Category.assoc, e, ← Category.assoc, e, Category.assoc, g.naturality,
      ← Category.assoc, ← NatTrans.comp_app, hb, NatTrans.comp_app, Category.assoc]

end Page
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax
