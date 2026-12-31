module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Track.SlotLoss
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Tile

/-!
# Accuracy of lowering

For whole band flags the radial projection has the exact drop
at sufficiently long windows. This gives accuracy of lowering caps
for every tile inside the band.
-/

@[expose] public section
noncomputable section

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

include r in
omit [LengthComplete R.G] [EvalRank] in
lemma tile_pitch (U : Tile G L) : Pitched p U.cell :=
  (r.band_pitch U.band).mono U.fits

abbrev tile (U : Tile G L) := r.sheet (r.tile_pitch U)

lemma tile_split (j : Halves U.cell V.cell W.cell) :
    (r.tile U).Split (r.tile V) (r.tile W) :=
  r.sheet_split _ j

lemma tile_lowers (U : Tile G L) {D : ℝ} (pos : 0 < D) (le : D ≤ U.D p) (b0 : 0 ≤ b) :
    (r.tile U).Lowers (r.jump b) D b ((r.down b).tile U) :=
  r.sheet_lowers pos le _ (U.fits.trans (r.band_sub _)) b0

lemma forward_share (U : Tile G L) (s : Stride p) :
    (r.tile U).Share (r.tile (U.forward s (h e))) (U.D p) :=
  r.share_shift (r.tile_pitch U) s.n U.Dpos (U.aperture_low s _)

lemma forward_home (U : Tile G L) (s : Stride p) {x : r.S}
    (hx : (r.tile (U.forward s (h e))).Home x) : (r.tile U).Home x := by
  obtain ⟨a,a0,d,d0,z⟩ := hx
  let b := a + d / U.D p
  have b0 : 0 ≤ b := add_nonneg a0 (div_nonneg d0 U.Dpos.le)
  refine ⟨b,b0,d,d0,z.trans ((r.forward_share U s).symm.interleave a0 d0 ?_)⟩
  rw [show b-a = d/U.D p from by unfold b;ring, mul_div_cancel₀ _ U.Dpos.ne']

variable [HaveTapeDepth]

lemma loss_eq (a0 : 0 ≤ a) (b0 : 0 ≤ b) (I : FBand L)
    (dep : (b * logPrime p + a * logPrime p) * I.upper ≤ d) :
    r.loss I a d b = t.mult * a * b * logPrime p * I.moment := by
  have rw0 : 0 ≤ b * logPrime p := mul_nonneg b0 pp.le
  have d0 : 0 ≤ d := le_trans
    (mul_nonneg (add_nonneg rw0 (mul_nonneg a0 pp.le)) I.upper_pos.le) dep
  rcases a0.eq_or_lt with he|ap
  · rw [←he,loss,RowGeometry.Flag.age_zero _ d0,(r.commutes b).bot,
      RowGeometry.Flow.rk_bot,RowGeometry.Flow.rk_bot]
    ring
  let B : Box L := ⟨I,a,ap⟩
  have long : B.upperDepth p (b * logPrime p - 0) ≤ d-0 := by simpa [Box.upperDepth] using dep
  rw [show r.loss I a d b = _ from
        r.loss_ker B rw0 b0 (sub_zero _) (sub_zero d) d0,
      r.val.tape.depth.len_ker r.val.mem e B rw0 long]
  simp only [Box.moment,B]
  ring

lemma band_accurate (a0 : 0 ≤ a) (b0 : 0 ≤ b) (I : FBand L) :
    (r.band I).Accurate (r.jump b) (logPrime p * I.lower) b a
      (t.mult * a * b * logPrime p * I.len * I.moment) := by
  refine (r.band_lowers b0 I).accurate (T := _)
    a0 (fun d hd => (r.loss_eq a0 b0 I hd).trans_le ?_)
  rw [band_rate]
  have h := mul_le_mul_of_nonneg_left I.moment_sub_le (show 0 ≤ t.mult * a * b * logPrime p from
    mul_nonneg (mul_nonneg (mul_nonneg r.val.tape.mult_pos.le a0) b0) pp.le)
  linarith

lemma tile_accurate (U : Tile G L) (a0 : 0 ≤ a) (b0 : 0 ≤ b) :
    (r.tile U).Accurate (r.jump b) (U.D p) b a
      (t.mult * a * b * logPrime p * U.band.len * U.band.moment) := by
  let j := Halves.diff U.fits
  exact (r.sheet_split (r.band_pitch _) j).accurate
    (r.sheet_lowers U.Dpos le_rfl _ (j.right.trans (r.band_sub _)) b0) a0
    (r.band_accurate a0 b0 U.band)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Track
