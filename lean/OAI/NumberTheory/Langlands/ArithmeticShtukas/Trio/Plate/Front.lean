module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Trio.Plate.Side

/-!
# Front-facing jet: slot on the left
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Trio
open scoped Ac _root_.Topology
open ArithmeticIntersections FundamentalCurve Filter

variable [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] (c : Trio) {X Y Z : c.B.R.N}

namespace Plate
variable {c} (P : c.Plate) (V : c.A.N)
  (z : c.Pt) {t : ℝ} (ht : 0 < t)

def front (x : c.S.pred X) : Sb (c.EV t (P.slot V ⊗ₒ c.G X)) :=
  c.post (tBraid _ _).hom (P.side V z ht x)

lemma front_down (x : c.S.pred X) {s} (hs : 0 < s) (h : s ≤ t) :
    (c.A.W.down h _).push (P.front V z ht x) = P.front V z hs x := by
  rw [front,c.post_down,P.side_down V z hs ht h]; rfl

lemma front_free (x : c.S.pred X) : c.A.R.SupportsSb ⊥ (P.front V z ht x) :=
  c.post_free _ _ (P.side_free ..)

lemma front_sends (x : c.S.pred X) (Q : c.Plate) (y) (u : Mor (P.slot V) (Q.slot V))
    (h : c.sends (c.G X ◁ₐ u) (P.side V z ht x) (Q.side V y ht x)) :
    c.sends (u ▷ₐ c.G X) (P.front V z ht x) (Q.front V y ht x) :=
  c.sends_square _ _ (tBraid_nat ..) h

lemma front_post_rank (f : Mor (c.G X) (c.G Y)) (x : c.S.pred X) :
    rk (c.post (P.slot V ◁ₐ f) (P.front V z ht x)) =
      rk (c.post (f ▷ₐ P.obj) (P.tight z ht x)) * c.A.W.rank V := by
  rw [front, ← c.post_seq,← tBraid_nat,c.post_seq,c.post_rank]
  rw [side, ← c.post_seq]
  rw [show aid (P.slot V) = aid P.obj ⊗ₐ aid V from (tMap_aid ..).symm,
    ← tAssoc_nat,c.post_seq,c.post_rank,← c.cyl_post]
  exact c.A.R.sb_cyl ..

lemma front_push [HaveTight] (x : c.S.pred X) (f : Mor X Y) :
    t * rk (c.S.map (f ▷ₐ c.tape.tight P.f) (c.residue (P.jet P.size x))) * c.A.W.rank V ≤
      rk (c.post (P.slot V ◁ₐ c.G.map f) (P.front V z ht x)) := by
  rw [front_post_rank]
  apply mul_le_mul_of_nonneg_right _ (c.A.W.rank_nonneg _)
  rw [← c.post_rank _ (c.G.mul _ _), ← c.post_seq, c.G.mul_nat_right,c.post_seq]
  unfold tight wide
  rw [← c.post_seq (c.G.mul _ _).inv, IsoA.inv_hom, c.post_id]
  exact c.first z ht _ (P.jet_cover le_rfl x)

lemma front_rank [HaveTight] (x : c.S.pred X) :
    rk (P.front V z ht x) =
      t * rk (c.residue (P.jet P.size x)) * c.A.W.rank V := by
  have e := P.front_post_rank V z ht (Y := X) (aid _) x
  rw [tMap_aid,tMap_aid,c.post_id,c.post_id] at e
  rw [e,tight,wide,c.residue_rank, ← c.rk_sp z ht (P.jet_cover le_rfl x)]
  exact congrArg (· * c.A.W.rank V) (c.post_rank _ (c.G.mul _ _).symm)

lemma front_miss [HaveTight] (x y : c.S.pred X) (hy : c.J.mem y)
    (f : Mor (c.G X) (c.G Y)) (kill : c.post f (c.sp z ht y) = ⊥) :
    rk (c.post (P.slot V ◁ₐ f) (P.front V z ht x)) ≤
      t * dist (P.jet P.size x) (c.S.ten.cyl (c.tape.tight P.f) y) * c.A.W.rank V := by
  rw [front_post_rank]
  apply mul_le_mul_of_nonneg_right _ (c.A.W.rank_nonneg _)
  have near : dist (P.tight z ht x) (c.A.R.cyl P.obj (c.sp z ht y)) ≤
      t * dist (P.jet P.size x) (c.S.ten.cyl (c.tape.tight P.f) y) := by
    have h := (c.post_dist (c.G.mul X (c.tape.tight P.f)).inv ..).trans
      (c.dist_sp z ht (P.jet_cover le_rfl x) (c.J.cyl _ hy))
    rw [c.sp_cyl ht z _ hy] at h
    rw [show c.A.R.cyl P.obj (c.sp z ht y) =
        c.post (c.G.mul X (c.tape.tight P.f)).inv (c.post (c.G.mul _ _).hom _) from
          (c.post_inv _ _).symm]
    exact h
  apply le_trans _ ((c.post_dist (f ▷ₐ _) ..).trans near)
  rw [← c.cyl_post, kill, c.A.R.cyl_bot, dist_comm]
  exact le_of_eq ((rdist_of_le bot_le).trans (by
    rw [show rk (⊥ : Sb _) = 0 from Length.sb_bot .., sub_zero])).symm

end Plate

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Trio
