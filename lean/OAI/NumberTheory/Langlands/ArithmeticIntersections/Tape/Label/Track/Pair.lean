module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Track.StackProof

/-! Two columns: exact overlap and containment for either grade. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Track

open RowGeometry
open Arith Profile Set
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {l : t.Label G} {p : Nat.Primes} {h : P.Eval p → G} {e : P.Eval p}
variable [LengthComplete R.G] [EvalRank] (r : Track l h e)
variable {U V W : Tile G L} {a b d : ℝ}
variable (U : Tile G L) (s : Stride p)
variable [HaveTapeDepth]

lemma pair (a0 : 0 ≤ a) (b0 : 0 ≤ b) (long : U.H p * (a+b) ≤ d) :
    let E := r.tile U
    let F := r.tile (U.forward s (h e))
    rk (E.rect a d ⊓ F.rect b d) = t.mult * a * b * U.load p ∧
      E.tri (U.D p) (a+b) ≤ E.rect a d ⊔ F.rect b d ∧
      E.rect a d ⊓ F.rect b d ≤ E.tri (U.H p) (a+b) := by
  have d0 := (mul_nonneg U.Hpos.le (add_nonneg a0 b0)).trans long
  exact (r.paid s 0).exact_overlap U a0 ⟨fun _ => b,fun _ => b0⟩ d0
    (by rw [Stride.span,mul_zero,zero_mul,add_zero];exact long)

lemma pair_left (a0 : 0 ≤ a) (b0 : 0 ≤ b) (d0 : 0 ≤ d) :
    (r.tile U).rect a d ⊓ (r.tile (U.forward s (h e))).rect b d ≤
      (r.tile U).tri (U.H p) (a+b) := by
  let D := U.H p * (a+b)
  exact (inf_le_inf ((r.tile U).mono a0 d0 le_rfl (le_max_left d D))
    ((r.tile _).mono b0 d0 le_rfl (le_max_left ..))).trans
      (r.pair U s a0 b0 (le_max_right ..)).2.2

lemma pair_right (a0 : 0 ≤ a) (b0 : 0 ≤ b) (d0 : 0 ≤ d) :
    (r.tile U).rect a d ⊓ (r.tile (U.forward s (h e))).rect b d ≤
      (r.tile (U.forward s (h e))).tri (U.H p) (a+b) := by
  rw [← gap_nonpos]
  refine U.vanish
    (fun V => gap ((r.tile V).rect a d ⊓ (r.tile (V.forward s (h e))).rect b d)
      ((r.tile (V.forward s (h e))).tri (U.H p) (a+b)))
    (t.mult * logPrime p * ((a+b)^2 / 2)) ?_ ?_
  · intro V vu
    refine (gap_mono_left (r.pair_left V s a0 b0 d0) _).trans ?_
    refine (gap_anti_right
      ((r.tile _).tri_mono V.Dpos (V.Dle.trans (Tile.Hmono vu)) le_rfl) _).trans ?_
    rw [← (r.forward_share V s).tri,gap_eq,
      sup_eq_left.mpr ((r.tile V).tri_mono V.Dpos V.Dle le_rfl),
      (r.tile V).rank_tri V.Hpos (add_nonneg a0 b0),
      (r.tile V).rank_tri V.Dpos (add_nonneg a0 b0),
      tile,sheet_rate]
    have le := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left V.size_le
        (mul_nonneg (mul_nonneg r.val.tape.mult_pos.le (logPrime_pos p).le)
          (show 0 ≤ (a+b)^2 / 2 by positivity))) V.band.moment_pos.le
    unfold Tile.D Tile.H FBand.moment at *
    linarith
  · intro V X Y j
    have h' : Halves (V.forward s (h e)).cell (X.forward s (h e)).cell (Y.forward s (h e)).cell :=
      j.shift _
    rw [(r.tile_split j).rect a0 d0,(r.tile_split h').rect b0 d0,
      (r.tile_split j).meet ((r.tile _).home_rect a0 d0) ((r.tile _).home_rect a0 d0)
        (r.forward_home X s ((r.tile _).home_rect b0 d0))
        (r.forward_home Y s ((r.tile _).home_rect b0 d0)),
      (r.tile_split h').tri U.Hpos]
    exact (le_add_of_nonneg_right (gap_nonneg ..)).trans (gap_sup_add_gap_inf ..)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Track
