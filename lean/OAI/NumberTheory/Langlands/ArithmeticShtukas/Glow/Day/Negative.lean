module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Day.Charts
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Liberty

/-!
# Two-scale comparison on raw seeds
A packet chart without requiring seed functoriality.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Day

open _root_.CategoryTheory LatticeModifications Cube PIT Wall Emission Supply DG

variable {I : Type} {A : Ac.{0}} [Tensor A] {T : Theme I} {x : Years A T}
  {r : Roster} {S : Wall.Shape r} [Serre.Available.{0}]
  {d : Day S x} {p q : Pass x}

@[instance_reducible]
def net (d : Day S x) (p : Pass x) : Graph :=
  ⟨d.Seed p,d.Air p⟩

def netting {C : Type} [Category.{0} C] (F : d.Seed p ⥤ C) :
    (d.net p).Rep C where
  obj := F.obj
  map g := F.map (drift g)

variable {C : Type} [Category.{0} C]

abbrev Iris (d : Day S x) (p : Pass x) (C : Type) [Category.{0} C] :=
  (d.net p).Rep (d.Pack p ⥤ C)

abbrev point (F : d.Iris p C) (y : d.Seed p) (X : d.Pack p) :=
  (F.obj y).obj X

abbrev mark (d : Day S x) := (d.kiosk (Pass.orig _)).left.batch

abbrev leftTape {y z} (g : d.Air p y z) (X : d.Pack p) :=
  (g.shoot.tape.wl d.mark).wr X.val.box

abbrev rightTape (y : d.Seed p) {a b} (f : MX d.M a b) :=
  (f.tape (fun _ => ())).wl (d.mark.mul y.grain.box)

inductive Tilt (F : d.Iris p C) :
    {y z : d.Seed p} → {X Y : d.Pack p} →
    (point F y X ⟶ point F z Y) → Tape d.M (wx y X).box (wx z Y).box → Prop
  | seed {y z} (g : d.Air p y z) X :
      Tilt F ((F.map g).app X) (leftTape g X)
  | packet {X Y} (y) {f : X ⟶ Y} {g} :
      Edict.Line f g → Tilt F ((F.obj y).map f) (rightTape y g)

structure Lens (F : d.Iris q C) (G : d.Iris p C)
    (R : d.Seed q → d.Pack q → Prop) where
  iso (a : d.Passage q p R) : point F a.y a.X ≅ point G a.z a.Y
  natural (a b : d.Passage q p R) {u v g l} :
    Tilt F u g → Tilt G v l → a.rib.band.seq l = g.seq b.rib.band →
    u ≫ (iso b).hom = (iso a).hom ≫ v

private lemma tilt_turn {F : d.Reading p C} {y z X Y}
    {u : point (netting F) y X ⟶ point (netting F) z Y} {g}
    (t : Tilt (netting F) u g) :
    ∃ a b, Turn a b g ∧ along F a b = u := by
  cases t with
  | seed f X =>
    refine ⟨drift f, 𝟙 _,⟨_,MX.id _ _,rfl,⟨.id _,rfl⟩,?_⟩,?_⟩
    · change pair _ _ (Tape.id _ _) = _
      rw [pair,Tape.wl_id,Tape.seq_id]; rfl
    · rw [along,CategoryTheory.Functor.map_id,Category.comp_id]
      rfl
  | packet y h =>
    refine ⟨𝟙 _, _,⟨_,_,still _,h,?_⟩,?_⟩
    · rw [show (calm y).shoot.tape = Tape.id _ _ from Shoot.tape_id y.grain,
        pair,Tape.wl_id,Tape.wr_id,Tape.id_seq]
      rfl
    · rw [along,F.map_id,NatTrans.id_app,Category.id_comp]
      rfl

theorem Chart.lens {F : d.Reading q C} {G : d.Reading p C} {R}
    (c : Chart F G R) :
    Nonempty (Lens (netting F) (netting G) R) := by
  refine ⟨⟨c.iso, ?_⟩⟩
  intro a b u v g l h k e
  obtain ⟨_,_,h',rfl⟩ := tilt_turn h
  obtain ⟨_,_,k',rfl⟩ := tilt_turn k
  exact c.natural a b h' k' e

namespace Vessel
variable {n : ℕ} {w : Col → ℚ} {a : d.Q.Yaw}
    (v : d.Vessel p q n w a) (k : Spar (d.ed q)) {e : ℚ}

/-- Packet isomorphisms, natural at the trimmed seeds. -/
structure Focus (F : d.Iris q C) (G : d.Iris p C)
    (h : 0 ≤ e) (test : d.Seed p → d.Pack q → Prop) where
  i s y X (hx : test y X) :
    point F (v.ride s y) X ≅ point G (v.trim y) ((v.tack k e s).obj X)
  seed {X y z} s (f : d.Air p y z) (hx : test y X) (hz : test z X) :
    (F.map (v.across s f)).app X ≫ (i s z X hz).hom =
    (i s y X hx).hom ≫ (G.map (v.replace f)).app _
  packet {X Y} s y (f : X ⟶ Y) (hx : test y X) (hy : test y Y) :
    (F.obj _).map f ≫ (i s y Y hy).hom =
    (i s y X hx).hom ≫ (G.obj _).map ((v.tack k e s).map f)
  cube {s t X} (l : s ⟶ t) y (hx : test y X) :
    (F.map (v.along (Cube.le l) y)).app X ≫ (i t y X hx).hom =
    (i s y X hx).hom ≫ (G.obj _).map ((v.step k h l).app X)

theorem focus {F : d.Iris q C} {G : d.Iris p C} {test R} (h : 0 ≤ e)
    (f : k.fee e = a) (c : Lens F G R)
    (t : ∀ s y X, test y X → R (v.ride s y) X) :
    Nonempty (v.Focus k F G h test) := by
  let P s y X (hx : test y X) : d.Passage q p R :=
    ⟨_,_,_,_,t s y X hx,v.slip k e s y X,v.equal k e f s y X⟩
  refine ⟨⟨fun s y X hx => c.iso (P s y X hx),?_,?_,?_⟩⟩
  · intro X y z s g hx hz
    refine c.natural (P s y X hx) (P s z X hz) (.seed _ _) (.seed _ _) ?_
    have r := (v.apart s y).slide_first d.mark (v.apart s z) (v.replace g).shoot
      (Tape.id d.M X.val.box)
    simp only [pair,Tape.wl_id,Tape.seq_id] at r
    exact r
  · intro X Y s y g hx hy
    refine c.natural (P s y X hx) (P s y Y hy) (.packet _ (.rep g))
        (.packet _ (v.line_tack k (.rep g) e s)) ?_
    have r := (v.apart s y).slide_first d.mark (v.apart s y)
      (Shoot.id d.M _) (((d.ed q).program.rep g).tape (fun _ => ()))
    rw [Apart.first, Tape.shoot_tape, Shoot.tape_id, Tape.wr_id,
      Tape.id_seq,Rib.band_rewind] at r
    simp only [pair,Tape.wl_id,Tape.wr_id,Tape.id_seq] at r
    exact r
  · intro s z X l y hx
    refine c.natural (P s y X hx) (P z y X hx) (.seed _ _)
        (.packet _ (v.line_step k h l X)) ?_
    have r := (v.apart s y).slide_second d.mark (v.apart z y) X.val.box (v.chute (Cube.le l))
    simp only [pair,Tape.wl_id,Tape.wr_id,Tape.id_seq,Tape.seq_id] at r
    exact r

end Vessel
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Day

end

/-!
# Developing a packet negative

Comparison through unary reading. For naturality it suffices that each
of the two passages admits one path around the tape square.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Day

open _root_.CategoryTheory LatticeModifications Cube PIT Wall Emission Supply DG

variable {I : Type} {A : Ac.{0}} [Tensor A] {T : Theme I} {x : Years A T}
  {r : Roster} {S : Wall.Shape r} [Serre.Available.{0}]
  {d : Day S x} {p q : Pass x}

variable (d)
abbrev item := Sheet d.M.N d.Q.Yaw
abbrev reader := d.dep.paint.bill.reader
abbrev white : d.item → Prop := PIT.Lit d.dep.layer.st d.dep.layer.head
abbrev domain (s : d.item) := d.dep.layer.head.Live s.tag
abbrev film (s : d.item) := d.mint.up.obj (d.reader.obj s)

variable {d}

def track (s t : d.item) (f : Tape d.M s.box t.box) : d.film s ⟶ d.film t :=
  d.mint.up.map (d.reader.map s t f.mx)

abbrev awake (d : Day S x) (p) (y : d.Seed p) (X : d.Pack p) := d.domain (wx y X)

structure Negative (F : d.Iris p d.mint.metal.C.Obj) where
  lane : PIT.Passage d.M d.Q.Yaw
  reads : lane.Reads d.reader d.dep.layer.st d.dep.layer.head
  same (s t : d.item) (f) : d.white s → d.white t → s.tag = t.tag → lane.pass false s t f
  i y X : d.awake p y X → (point F y X ≅ d.film (wx y X))
  white {y X} : d.awake p y X → d.white (wx y X)
  neg {y z X Y} {u : point F y X ⟶ point F z Y} {g} :
    Tilt F u g → ∀ hx hy, lane.pass false (wx y X) (wx z Y) g.mx ∧
      u ≫ (i z Y hy).hom = (i y X hx).hom ≫ track _ _ g

namespace Negative

variable {F : d.Iris q d.mint.metal.C.Obj} {G : d.Iris p d.mint.metal.C.Obj}

lemma comp (n : Negative F) {s t u : d.item} {f : Tape d.M s.box t.box}
    {g : Tape d.M t.box u.box} (a : d.white s) (b : d.white t) (c : d.white u)
    (h : n.lane.pass false s t f.mx) (k : n.lane.pass false t u g.mx) :
    track s t f ≫ track t u g = track s u (f.seq g) :=
  ((d.mint.up.map_comp _ _).symm.trans
    (congrArg d.mint.up.map (n.reads.seq a b c h k).2.symm))

private lemma undo (n : Negative F) {s t : d.item} (a : d.white s) (b : d.white t)
    (e : s.tag = t.tag) {f : Tape d.M s.box t.box} {g : Tape d.M t.box s.box}
    (h : f.seq g = Tape.id _ _) :
    track s t f ≫ track t s g = 𝟙 _ := by
  rw [n.comp a b a (n.same _ _ _ a b e) (n.same _ _ _ b a e.symm),h]
  exact (congrArg d.mint.up.map (n.reads.id _ a).2).trans (d.mint.up.map_id _)

omit [Serre.Available] in
private lemma square {C : Type} [Category.{0} C] {S T U V W X Y Z : C}
    {a : S ≅ U} {b : T ≅ V} {c : W ≅ Y} {d : X ≅ Z}
    {e : U ≅ Y} {g : V ≅ Z}
    {f : S ⟶ T} {h : W ⟶ X} {k : U ⟶ V} {l : Y ⟶ Z}
    (i : f ≫ b.hom = a.hom ≫ k) (j : h ≫ d.hom = c.hom ≫ l)
    (s : k ≫ g.hom = e.hom ≫ l) :
    f ≫ (b ≪≫ g ≪≫ d.symm).hom = (a ≪≫ e ≪≫ c.symm).hom ≫ h := by
  rw [← cancel_mono d.hom]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← Category.assoc,i,Category.assoc,s,j,Iso.inv_hom_id_assoc]

theorem lens (n : Negative F) (m : Negative G) :
    Nonempty (Lens F G (d.awake q)) := by
  let P := d.Passage q p (d.awake q)
  have r (a : P) : d.awake p a.z a.Y := by
    unfold awake domain; rw [← a.label]; exact a.test
  have w (a : P) := n.white a.test
  have z (a : P) := m.white (r a)
  let i (a : P) : d.film (wx a.y a.X) ≅ d.film (wx a.z a.Y) :=
    ⟨track _ _ a.rib.band,track _ _ a.rib.rewind,n.undo (w a) (z a) a.label a.rib.band_rewind,
      n.undo (z a) (w a) a.label.symm a.rib.rewind_band⟩
  refine ⟨⟨fun a => n.i _ _ a.test ≪≫ i a ≪≫ (m.i _ _ (r a)).symm, ?_⟩⟩
  intro a b u v g l t s e
  obtain ⟨h,j⟩ := n.neg t a.test b.test
  obtain ⟨h',j'⟩ := m.neg s (r a) (r b)
  refine square j j' ?_
  change _ ≫ track _ _ b.rib.band = track _ _ a.rib.band ≫ _
  rw [n.comp (w a) (w b) (z b) h (n.same _ _ _ (w b) (z b) b.label),
      m.comp (w a) (z a) (z b) (m.same _ _ _ (w a) (z a) a.label) h',e]

end Negative
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Day

end
