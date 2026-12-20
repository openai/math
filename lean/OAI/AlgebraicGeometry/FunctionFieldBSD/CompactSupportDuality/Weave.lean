module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportDuality.Pair
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportDuality.Column

/-! # Maps of extensions in frame coordinates -/

@[expose] public noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Function OAI.NumberTheory.Transcendence AGp OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Flat

open La Sel Depot

variable {p : ℕ} [Fact p.Prime] {X Y X' Y' : AGp (Sp (G p))}

variable {R S : Type} [CommRing R] [CommRing S] {s : G p →+* R} {t : G p →+* S}
variable [IsLocalRing R] [IsLocalRing S]

structure Unwind (B : Biext X Y) (x : X.ratPt) (A : Album p) where
  val {R : Type} [CommRing R] [IsLocalRing R] {s : G p →+* R}
    (h : Seed s) (y : Y.atPt s) (a : Ink R) : A.val s
  move {R S : Type} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]
    {s : G p →+* R} {t : G p →+* S}
    (h : Seed s) (k : Seed t) (φ : R →+* S) (e : φ.comp s = t)
    (y : Y.atPt s) (a : Ink R) :
    val k (Y.mapPt φ e y) (gap B.L φ (X.ratMap _ x) y + Ink.map φ a) =
      A.move φ e (val h y a)
  add {R : Type} [CommRing R] [IsLocalRing R] {s : G p →+* R}
    (h : Seed s) (y y' : Y.atPt s) (a a' : Ink R) :
    val h (y+y') (B.r (X.ratMap _ x) y y' + a + a') =
      val h y a + val h y' a'


variable {B : Biext X Y} {x : X.ratPt} {A : Album p}

def thread (D : Skein B x) : Law (unitsAlbum p) (plain D.G) :=
  Law.modeled D.i (fun _ => (D.i.pt _).comp (gmPt _).symm.toAddMonoidHom)
    (fun _ a => congrArg (D.i.pt _) ((gmPt _).symm_apply_apply a).symm)

lemma proj_thread (D : Skein B x) (h : Seed s) (a : Ink R) :
    D.p.pt _ ((thread D).act h a) = 0 :=
  (D.seq.exact _).apply_apply_eq_zero ((gmPt _).symm a)

lemma ink_thread (D : Skein B x) (h : Seed s) (a : Ink R) :
    D.ink ((thread D).act h a) = a :=
  (D.ink_i ((Ink.toric _).symm a)).trans (AddEquiv.apply_symm_apply ..)

omit [Fact p.Prime] in
lemma ink_mapPt (D : Skein B x) (φ : R →+* S) (e : φ.comp s = t) (w : D.G.atPt s) :
    D.ink (D.G.mapPt φ e w) =
      gap B.L φ (X.ratMap _ x) (D.p.pt _ w) + Ink.map φ (D.ink w) :=
  D.ink_map ..

namespace Unwind

variable (u : Unwind B x A) (D : Skein B x)

def fn (h : Seed s) : D.G.atPt s →+ A.val s :=
  AddMonoidHom.mk' (fun w => u.val h (D.p.pt _ w) (D.ink w))
    (fun _ _ => by rw [map_add,D.ink_add,u.add])

lemma run (h : Seed s) (w : D.G.atPt s) :
    u.fn D h w = u.val h (D.p.pt _ w) (D.ink w) := rfl

def law : Law (plain D.G) A :=
  Law.make {
    act := u.fn D
    move h k φ e w := by
      change u.fn D k (D.G.mapPt φ e w) = _
      rw [run,run,Hom.pt_mapPt, ink_mapPt,u.move h] }

lemma apply (h : Seed s) (w : D.G.atPt s) :
    (u.law D).act h w = u.val h (D.p.pt _ w) (D.ink w) := rfl

lemma edge (e : Law (unitsAlbum p) A)
    (he : ∀ {R : Type} [CommRing R] [IsLocalRing R] {s : G p →+* R}
      (h : Seed s) (a : Ink R), u.val h 0 a = e.act h a) :
    (u.law D).pocket.comp D.i.pocket = e.pocket := by
  refine Law.joint ((u.law D).comp (thread D)) e ?_
  intro R _ _ s h a
  let a' : Ink R := a
  exact (u.apply D h ((thread D).act h a')).trans
    ((congrArg₂ (u.val h) (proj_thread D h a') (ink_thread D h a')).trans (he h a'))

end Unwind

structure Shuttle (B : Biext X Y) (x : X.ratPt) (C : Biext X' Y') (x' : X'.ratPt)
    (g : Law (plain Y) (plain Y')) where
  val {R : Type} [CommRing R] [IsLocalRing R] {s : G p →+* R}
    (h : Seed s) (y : Y.atPt s) (a : Ink R) : Ink R
  move {R S : Type} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]
    {s : G p →+* R} {t : G p →+* S}
    (h : Seed s) (k : Seed t) (φ : R →+* S) (e : φ.comp s = t)
    (y : Y.atPt s) (a : Ink R) :
    val k (Y.mapPt φ e y) (gap B.L φ (X.ratMap _ x) y + Ink.map φ a) =
      gap C.L φ (X'.ratMap _ x') (g.act h y) + Ink.map φ (val h y a)
  add {R : Type} [CommRing R] [IsLocalRing R] {s : G p →+* R}
    (h : Seed s) (y z : Y.atPt s) (a b : Ink R) :
    val h (y+z) (B.r (X.ratMap _ x) y z + a + b) =
      C.r (X'.ratMap _ x') (g.act h y) (g.act h z) + val h y a + val h z b
  zero {R : Type} [CommRing R] [IsLocalRing R] {s : G p →+* R}
    (h : Seed s) (a : Ink R) :
    val h 0 a = p • a

namespace Shuttle

variable {C : Biext X' Y'} {x' : X'.ratPt} {g : Law (plain Y) (plain Y')}
  (r : Shuttle B x C x' g) (D : Skein B x) (W : Skein C x')

def unwind : Unwind B x (plain W.G) where
  val h y a := W.pt (g.act h y) (r.val h y a)
  move h k φ e y a := by
    change _ = W.G.mapPt φ e (W.pt _ _)
    apply W.ext_pt
    · rw [Hom.pt_mapPt,W.p_pt,W.p_pt]
      exact g.move h k φ e y
    · rw [ink_mapPt,W.ink_pt,W.p_pt,W.ink_pt]
      exact r.move h k φ e y a
  add h y z a b := by
    apply W.ext_pt
    · rw [map_add,map_add,W.p_pt,W.p_pt,W.p_pt]
    · rw [W.ink_add,W.p_pt,W.p_pt,W.ink_pt,W.ink_pt,W.ink_pt,r.add]

def pocket : D.G.pocket.Hom W.G.pocket := ((r.unwind W).law D).pocket

lemma edge :
    (r.pocket D W).comp D.i.pocket = W.i.pocket.comp (power p).pocket := by
  refine (r.unwind W).edge D ((thread W).comp (power p)) ?_
  intro R _ _ s h a
  change W.pt (g.act h 0) (r.val h 0 a) = (thread W).act h (p • a)
  apply W.ext_pt
  · rw [W.p_pt,map_zero,proj_thread]
  · rw [W.ink_pt,r.zero,ink_thread]

lemma proj :
    W.p.pocket.comp (r.pocket D W) = g.pocket.comp D.p.pocket :=
  Law.joint ((Law.raw W.p).comp ((r.unwind W).law D))
    (g.comp (.raw D.p)) (fun h w => W.p_pt (g.act h (D.p.pt _ w)) (r.val h _ _))

lemma ends (u : Unwind C x' A)
    (e : ∀ {R : Type} [CommRing R] [IsLocalRing R] {s : G p →+* R}
      (h : Seed s) (y : Y.atPt s) (a : Ink R),
      u.val h (g.act h y) (r.val h y a) = 0) :
    (u.law W).pocket.comp (r.pocket D W) = 0 := by
  refine Law.joint ((u.law W).comp ((r.unwind W).law D)) (Law.zero _ _) ?_
  intro R _ _ s h w
  change (u.law W).act h (W.pt (g.act h (D.p.pt _ w)) (r.val h _ _)) = 0
  rw [Unwind.apply,W.p_pt,W.ink_pt,e]

end Shuttle

end OAI.AlgebraicGeometry.FunctionFieldBSD.Flat
