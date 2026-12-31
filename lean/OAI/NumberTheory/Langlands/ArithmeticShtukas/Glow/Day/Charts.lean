module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Day.Rig

/-!
# Packet charts

Internal section of the vertical detection argument. Suppose two
value readings (indexed by seeds and packets) compare whenever the
combined tapes differ by a permutation. We restrict to a test
range which can depend on the seed. Then they continue to
compare when moving a test increment from packet to seed. On these
moved readings this is natural also as the increment varies.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Day

open _root_.CategoryTheory LatticeModifications Cube PIT Wall Emission Supply

variable {I : Type} {A : Ac.{0}} [Tensor A] {T : Theme I} {x : Years A T}
  {r : Roster} {S : Wall.Shape r} [Serre.Available.{0}]
  {d : Day S x} {p q : Pass x}
  {C : Type} [Category.{0} C]

abbrev Reading (d : Day S x) (p : Pass x) (C : Type) [Category.{0} C] :=
  d.Seed p ⥤ d.Pack p ⥤ C

abbrev read (F : d.Reading p C) (y : d.Seed p) (X : d.Pack p) :=
  (F.obj y).obj X

abbrev along (F : d.Reading p C) {y z : d.Seed p} {X Y : d.Pack p}
    (u : y ⟶ z) (f : X ⟶ Y) : read F y X ⟶ read F z Y :=
  (F.map u).app X ≫ (F.obj z).map f

variable (F : d.Reading q C) (G : d.Reading p C)

structure Passage (d : Day S x) (q p : Pass x) (R : d.Seed q → d.Pack q → Prop) where
  y : d.Seed q
  X : d.Pack q
  z : d.Seed p
  Y : d.Pack p
  test : R y X
  rib : Rib (wx y X).box (wx z Y).box
  label : (wx y X).tag = (wx z Y).tag

/-- Comparing with any same-label permutation out of the test range. -/
structure Chart (R : d.Seed q → d.Pack q → Prop) where
  iso (a : d.Passage q p R) : read F a.y a.X ≅ read G a.z a.Y
  natural (a b : d.Passage q p R)
      {u : a.y ⟶ b.y} {f : a.X ⟶ b.X}
      {u' : a.z ⟶ b.z} {f' : a.Y ⟶ b.Y} {g g'} :
    Turn u f g → Turn u' f' g' →
    a.rib.band.seq g' = g.seq b.rib.band →
    along F u f ≫ (iso b).hom = (iso a).hom ≫ along G u' f'

namespace Vessel

variable {n : ℕ} {w : Col → ℚ} {a : d.Q.Yaw}
    (v : d.Vessel p q n w a) (k : Spar (d.ed q)) {e : ℚ}

/-- Comparing after the move. Uses original seeds (no trimming explicit). -/
structure Map (F : d.Reading q C) (G : d.Reading p C)
    (h : 0 ≤ e) (test : d.Seed p → d.Pack q → Prop) where
  i s y X (hx : test y X) :
    read F (v.ride s y) X ≅ read G y ((v.tack k e s).obj X)
  seed {X y z} s (f : d.Air p y z) (hx : test y X) (hz : test z X) :
    (F.map (drift (v.across s f))).app X ≫ (i s z X hz).hom =
    (i s y X hx).hom ≫ (G.map (drift f)).app _
  packet {X Y} s y (f : X ⟶ Y) (hx : test y X) (hy : test y Y) :
    (F.obj _).map f ≫ (i s y Y hy).hom =
    (i s y X hx).hom ≫ (G.obj y).map ((v.tack k e s).map f)
  cube {s t X} (l : s ⟶ t) y (hx : test y X) :
    (F.map (drift (v.along (Cube.le l) y))).app X ≫ (i t y X hx).hom =
    (i s y X hx).hom ≫ (G.obj y).map ((v.step k h l).app X)

variable {F G} {test : d.Seed p → d.Pack q → Prop} {R : d.Seed q → d.Pack q → Prop}

lemma of_chart (h : 0 ≤ e) (k₁ : k.fee e = a) (c : Chart F G R)
    (b : ∀ s y X, test y X → R (v.ride s y) X) :
    Nonempty (v.Map k F G h test) := by
  let a' s y X (hx : test y X) : d.Passage q p R :=
    ⟨_,_,_,_,b s _ _ hx,v.slip k e s y X, v.equal k e k₁ s y X⟩
  let i s y X hx : read F (v.ride s y) X ≅ read G y ((v.tack k e s).obj X) :=
    c.iso (a' s y X hx) ≪≫ ((G.mapIso (v.cast y)).symm.app _)
  have nat {s t y z X Y} (hx : test y X) (hy : test z Y)
      {u f u' f'} (l : v.Paths k e (s := s) (t := t) (y := y) (z := z)
        (X := X) (Y := Y) u f u' f')
      {d : y ⟶ z}
      (comm : d ≫ (v.cast z).hom = (v.cast y).hom ≫ u') :
      Day.along F u f ≫ (i t z Y hy).hom =
        (i s y X hx).hom ≫ Day.along G d f' := by
    obtain ⟨_,_,r,w,j⟩ := l
    change _ ≫ (c.iso (a' t z Y hy)).hom ≫ (G.map (v.cast z).inv).app _ =
      ((c.iso (a' s y X hx)).hom ≫ (G.map (v.cast y).inv).app _) ≫ _
    rw [← Category.assoc,c.natural (a' _ _ X hx) (a' _ _ Y hy) r w j,
      Category.assoc (c.iso _).hom,Category.assoc (c.iso _).hom]
    congr 1
    have e : u' ≫ (v.cast z).inv = (v.cast y).inv ≫ d := by
      rw [← cancel_epi (v.cast y).hom, Iso.hom_inv_id_assoc,
        ← Category.assoc,← comm,Category.assoc,Iso.hom_inv_id,Category.comp_id]
    have E := congrArg G.map e
    rw [G.map_comp,G.map_comp] at E
    unfold Day.along
    rw [Category.assoc,(G.map (v.cast z).inv).naturality,
      ← Category.assoc,← NatTrans.comp_app,E,NatTrans.comp_app,Category.assoc]
  refine ⟨⟨i,?_,?_,?_⟩⟩
  · intro X y z s f hx hz
    have g := nat hx hz (v.paths_across k e s f (𝟙 X)) (v.comm f)
    simpa only [Day.along,CategoryTheory.Functor.map_id,Category.comp_id] using g
  · intro X Y s y f hx hy
    simpa [Day.along] using
      nat hx hy (v.paths_packet k e s y f) (d := 𝟙 _) (by simp)
  · intro s t X l y hx
    simpa [Day.along] using
      nat hx hx (v.paths_step k e h l y X) (d := 𝟙 _) (by simp)

end Vessel

open Cache Peak Rees
variable {H : Heart} (B : Mint H) {K : Type}

abbrev Fare (K : Type) (B : Mint H) := Row K B.metal.C.Obj

def freight (d : Day S x) := (d.right.sheet d.y.P.Yaw * d.sat.sheet 0 * d.static.val).box

/-- Paid row reading which identifies positive evaluations with the bourse row,
compatibly for arrows represented by tapes. -/
structure PassageBill (b : Bourse (d.active p) d.y H K) (j c : ℚ)
    (F : d.Reading p (Fare K B)) where
  i (y X) : d.positive p c y X → Readout b j (d.lot p y X) (read F y X)
  pays {y z X Y} {u : y ⟶ z} {f : X ⟶ Y} {g} (h : Turn u f g)
    (hx : d.positive p c y X) (hy : d.positive p c z Y) :
    Recorded (i y X hx) (i z Y hy) (along F u f) (g.wr d.freight)

variable {B} {b : Bourse (d.active q) d.y H K} {c j : ℚ}
    {F : d.Reading q (Fare K B)} {G : d.Reading p (Fare K B)}

private lemma ready (a : d.Passage q p (d.positive q c)) :
    d.positive p c a.z a.Y := by
  change Margin _ _ (wx a.z a.Y).tag
  rw [← a.label]
  exact a.test

private abbrev rightLot (a : d.Passage q p (d.positive q c)) :=
  rebox q (d.lot p a.z a.Y)

lemma billed
    (h : PassageBill B b j c F) (k : PassageBill B (rebase p b) j c G)

    {ok} (s : Account b j ok)
    (v : ∀ y X, d.positive q c y X → ok (d.lot q y X)) :
    Nonempty (Chart F G (d.positive q c)) := by
  let i (a : d.Passage q p (d.positive q c)) :
      Readout b j (rightLot a) (read G a.z a.Y) := k.i _ _ (ready a)
  have w := fun a : d.Passage q p (d.positive q c) => s.swap (h.i a.y a.X a.test) (i a)
    (v _ _ a.test) a.label rfl (a.rib.wr d.freight)
  choose e r using fun a => (w a).2
  refine ⟨⟨e, ?_⟩⟩
  intro a b u f u' f' g g' p q comm
  have z : Recorded (i a) (i b) (along G u' f') (g'.wr d.freight) :=
    k.pays q _ _
  refine s.square (v _ _ a.test) (v _ _ b.test) (w a).1 (w b).1
    (h.pays p _ _) (r b) (r a) z ?_
  erw [Rib.band_wr,Rib.band_wr]
  erw [← Tape.wr_seq,← Tape.wr_seq,comm]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Day
