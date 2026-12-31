module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Trio.Plate.Wide
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Trio.Twist

/-!
# Sharing the stage with a spectator
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Trio
open scoped Ac _root_.Topology
open ArithmeticIntersections FundamentalCurve Filter

variable [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] (c : Trio) {X Y Z : c.B.R.N}

namespace Plate
variable {c} (P : c.Plate)

/-- The tight wire with spectator. -/
abbrev slot (V) := P.obj ⊗ₒ V
abbrev snip (V) (Q : c.Plate) (z) := P.cut Q z ▷ₐ V
abbrev needle (V) (s) (z) := P.shift s z ▷ₐ V
abbrev inc (V) (Q : c.Plate) := c.up P.size Q.size ▷ₐ V

/-- Jet. -/
def side (V) (z : c.Pt) {t} (ht : 0 < t) (x : c.S.pred X) :
    Sb (c.EV t (c.G X ⊗ₒ P.slot V)) :=
  c.post (tAssoc _ _ _).hom (c.A.R.cyl V (P.tight z ht x))

lemma side_down (V z) {s t} (hs : 0 < s) (ht : 0 < t) (h : s ≤ t) (x : c.S.pred X) :
    (c.A.W.down h _).push (P.side V z ht x) = P.side V z hs x := by
  unfold side tight wide
  rw [c.post_down,← c.A.R.cyl_push_down,c.post_down,c.sp_down ht z hs]

lemma side_free (V z) {t} (ht : 0 < t) (x : c.S.pred X) :
    c.A.R.SupportsSb ⊥ (P.side V z ht x) :=
  c.post_free _ _ (c.cyl_free _ (c.post_free _ _ (c.sp_free ..)) _)

lemma side_carries (Q : c.Plate) (V) (z y) {t} (ht : 0 < t) (x : c.S.pred X)
    (f : Mor P.obj Q.obj)
    (h : c.sends (c.G X ◁ₐ f) (P.tight z ht x) (Q.tight y ht x)) :
    c.sends (c.G X ◁ₐ (f ▷ₐ V)) (P.side V z ht x) (Q.side V y ht x) :=
  c.sends_square _ _ (tAssoc_nat ..) (c.sends_cyl h V)

lemma side_snip [HaveTight] [LevelSourceAPI] {P Q : c.Plate} {z y t}
    (h : P.Catch Q z y t) (ht : 0 < t) (V) (x : c.S.pred X) :
    c.sends (c.G X ◁ₐ P.snip V Q y) (P.side V z ht x) (Q.side V y ht x) :=
  P.side_carries Q _ _ _ _ _ _ (h.jet _ _ _)

lemma side_needle [HaveTight] {s} (hs : 0 ≤ s) (V z) {t} (ht : 0 < t) (x : c.S.pred X) :
    c.sends (c.G X ◁ₐ P.needle V s z) (P.side V z ht x) (P.side V z ht x) :=
  P.side_carries P _ _ _ _ _ _ (P.tight_shift _ _ hs _)

variable {U V W : c.A.N} (j : IsoA U (V ⊗ₒ W)) (z : c.Pt) {t : ℝ} (ht : 0 < t)

/-- Switch to a larger spectator U. -/
def expand : IsoA (P.slot U) (P.slot V ⊗ₒ W) :=
  ((tLeft _).iso j).trans (tAssoc _ _ _).symm

lemma expand_inv :
    (P.expand j).inv = (tAssoc _ _ _).hom ≫ₐ P.obj ◁ₐ j.inv := rfl

lemma twist_wr (Q : c.Plate) (f : Mor P.obj Q.obj) :
    c.twist (P.expand j) (Q.expand j) ((f ▷ₐ V) ▷ₐ W) = f ▷ₐ U := by
  rw [twist,Q.expand_inv]
  rw [raₐ% tAssoc_nat,tMap_aid,wr_seq_wl,← wl_seq_wr,
    ← Mor.seq_assoc (tAssoc ..).hom, ← expand_inv]; simp

private lemma side_move_aux (f : Mor U V) (x : c.S.pred X) :
    c.post (c.G X ◁ₐ (P.obj ◁ₐ f)) (P.side U z ht x) ≤ P.side V z ht x := by
  rw [side, side, ← c.post_seq, ← tAssoc_nat,tMap_aid,c.post_seq]
  exact c.post_mono _ (c.A.R.cyl_natural ..)

lemma side_move (i : IsoA U V) (x : c.S.pred X) :
    c.post (c.G X ◁ₐ (P.obj ◁ₐ i.hom)) (P.side U z ht x) = P.side V z ht x := by
  apply le_antisymm (P.side_move_aux ..)
  have h := c.post_mono (c.G X ◁ₐ (P.obj ◁ₐ i.hom)) (P.side_move_aux z ht i.inv x)
  rwa [← c.post_seq,← wl_seq,← wl_seq,i.inv_hom,tMap_aid,tMap_aid,c.post_id] at h

lemma side_expand (x : c.S.pred X) :
    P.side U z ht x =
      c.post ((tAssoc _ _ _).hom ≫ₐ c.G X ◁ₐ (P.expand j).inv)
        (c.A.R.cyl W (P.side V z ht x)) := by
  rw [← P.side_move z ht j.symm x, P.expand_inv, wl_seq,
    ← Mor.seq_assoc, c.post_seq]
  refine congrArg (c.post (_ ◁ₐ (_ ◁ₐ j.inv))) ?_
  rw [side,side,c.cyl_post,← c.post_seq,tPentagon,c.post_seq]
  exact congrArg _ (c.A.R.cyl_assoc ..).symm

lemma sends_expand (Q : c.Plate) (f : Mor (P.slot V) (Q.slot V)) (x : c.S.pred X)
    (h : c.sends (c.G X ◁ₐ f) (P.side V z ht x) (Q.side V z ht x)) :
    c.sends (c.G X ◁ₐ c.twist (P.expand j) (Q.expand j) (f ▷ₐ W))
      (P.side U z ht x) (Q.side U z ht x) := by
  rw [P.side_expand j, Q.side_expand j]
  refine c.sends_square _ _ ?_ (c.sends_cyl h W)
  rw [raₐ% tAssoc_nat, Mor.seq_assoc,← wl_seq,← wl_seq,twist]; simp

end Plate

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Trio
