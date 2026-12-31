module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Transmit
public import OAI.NumberTheory.Langlands.WireSys.WireFlag
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Hub.Packed
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TilePrice
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TiltBonus
import OAI.NumberTheory.Langlands.ClearRank
import OAI.NumberTheory.Langlands.RankSubScore
import OAI.NumberTheory.Langlands.IsRankSub.RankSubspace
import OAI.NumberTheory.Langlands.ScoreComplete
import OAI.NumberTheory.Langlands.ScoreTensorSpace
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree

/-!
# Clear flags on old wires
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim

open Arith
open scoped Ac

variable {O : Arith} {A B : O.B}

/-- Bundle neutrality. -/
abbrev Smooth (A : O.B) := Bundle.Neutral A

namespace Hub

variable (k : Hub O)

/-- A clear cut. -/
def Light (p : k.wire.pred A) : Prop := (k.m.bundle A).Clear p

/-- All levels clear. -/
def White (z : k.wire.Silk A) : Prop := ∀ t, k.Light (z.ge t)

theorem mild (ha : Smooth A) : (k.m.bundle A).Neutral :=
  (k.strong.neutral_iff _).mpr ha

variable {k}

theorem Light.iso {p : k.wire.pred A} (hp : k.Light p) (e : IsoA A B) :
    k.Light (k.wire.map e.hom p) :=
  (d_gen_iso (k.m.bundleT.iso e) p).trans hp

private theorem clear_right {R : Arith} {A B : R.Bundle} {p : A.Cut}
    (hp : A.Clear p) (hb : B.Neutral) :
    (A.tensor B).Clear ((tRight B.gen).sub p) := by
  unfold Bundle.Clear at *
  have hr : A.Rational p := by
    rw [← Bundle.d_ne_bot, hp]; simp
  rw [Bundle.d_right_sub _ _ hr, hp, hb.d_top_zero, zero_mul, zero_mul, add_zero]

theorem Light.cyl {p : k.wire.pred A} (hp : k.Light p) (hb : Smooth B) :
    k.Light (k.wire.ten.cyl B p) := by
  change (k.m.bundle (A ⊗ₒ B)).Clear
    ((k.F.mul A B).hom.push ((tRight _).sub p))
  rw [show (k.F.mul A B).hom = _ from Mor.aid_seq _]
  exact (d_gen_iso (k.m.bundleT.mul A B) _).trans (clear_right hp (k.mild hb))

namespace White

variable {x y : k.wire.Silk A}

theorem slide (hx : k.White x) (e : IsoA A B) : k.White (k.wire.slide e x) :=
  fun t => (hx t).iso e

theorem fstF (hx : k.White x) (hb : Smooth B) : k.White (k.wire.fstF B x) :=
  fun t => (hx t).cyl hb

theorem sndF (hx : k.White x) (hb : Smooth B) : k.White (k.wire.sndF B x) :=
  fun t => ((hx t).cyl hb).iso _

private theorem sub (k : Hub O) (ha : Smooth A) :
    IsRankSub {p : k.wire.pred A | k.Light p} :=
  (k.mild ha).isRankSub_clear

theorem zero (ha : Smooth A) : k.White (0 : k.wire.Silk A) :=
  fun t => (sub k ha).over_zero t

theorem add (hx : k.White x) (hy : k.White y) (ha : Smooth A) :
    k.White (x + y) :=
  fun t => Score.Over.add (F := x.toScore) (G := y.toScore) (sub k ha) hx hy t

theorem scale (hx : k.White x) (ha : Smooth A) (r : ℝ) :
    k.White (x.scale r) :=
  fun t => Score.Over.scale (F := x.toScore) (sub k ha) hx r t

theorem closed (ha : Smooth A) : IsClosed {x : k.wire.Silk A | k.White x} := by
  have h := sub k ha
  have iso : Isometry h.emb.mapScore2 :=
    Isometry.of_dist_eq fun _ _ => by rw [RankHom.dist_mapScore2, h.emb_scale,
      Real.sqrt_one, one_mul]
  convert iso.isClosedEmbedding.isClosed_range using 1
  exact Set.ext fun x => ⟨fun hx => ⟨_, h.emb_mapScore2 x hx⟩,
    by rintro ⟨y,rfl⟩; exact fun t => h.emb_mem (y.ge t)⟩

end White
end Hub

theorem Smooth.tensor [Full O] (ha : Smooth A) (hb : Smooth B) :
    Smooth (A ⊗ₒ B) :=
  Bundle.Neutral.tensor ha hb

/-- A hub with spectator. -/
structure Screen (O : Arith) extends Hub O where
  H : R.Spectator

namespace Screen

variable (s : Screen O)

abbrev W := s.H.wire s.m.bundleT
abbrev box (A : O.B) := s.obj s.H.obj A

theorem mass (A : O.B) : s.W.mass A = Bundle.rank A :=
  (s.H.mass_wire ..).trans (s.m.rank_eq _)

def Lit (p : s.W.pred A) : Prop := (s.box A).Clear p

variable {s}

theorem Lit.iso {p : s.W.pred A} (hp : s.Lit p) (e : IsoA A B) :
    s.Lit (s.W.map e.hom p) :=
  (s.d_iso s.H.obj e p).trans hp

theorem Lit.cyl {p : s.W.pred A} (hp : s.Lit p) (hb : Smooth B) :
    s.Lit (s.W.ten.cyl B p) := by
  change s.Lit ((Tile.ten s.F s.H.obj.gen).cyl B p)
  rw [s.cyl_pack]
  exact (s.d_pack s.H.obj _).trans (Hub.clear_right hp (s.mild hb))

end Screen

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim
