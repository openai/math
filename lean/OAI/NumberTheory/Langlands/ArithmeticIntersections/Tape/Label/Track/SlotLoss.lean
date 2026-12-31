module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Track.SlotAge
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.FBand.Bisect

/-!
# The loss lower bound

Kernels in slots include at least the predicted mass. Indeed they measure
the drop in rank of rectangles under radial projection. Shared triangles
give the bound using the **lower** local depth rate. Refining the spatial
band yields the integral prediction exactly.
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
variable {I J K : FBand L} {a d s : ℝ}

variable {r : Track l h e}

omit [Group G] [BorelSpace G] [IsTopologicalGroup G] in
lemma cuts (q : I.Bisect J K) : Halves (strip I.lo I.hi : Cell G)
    (strip J.lo J.hi) (strip K.lo K.hi) := by
  refine ⟨?_,Set.disjoint_left.mpr fun _ j k => Set.disjoint_left.mp q.disjoint j k⟩
  ext z
  change z.1.toAdd ∈ I.region ↔ z.1.toAdd ∈ J.region ∪ K.region
  rw [q.region]

variable [LengthComplete R.G] [EvalRank] (r)

lemma band_split (q : I.Bisect J K) :
    (r.band I).Split (r.band J) (r.band K) :=
  r.sheet_split (r.band_pitch I) (cuts q)

lemma band_rate (I : FBand L) : (r.band I).rate = t.mult * I.len := by
  rw [band,sheet_rate,size_strip]
  exact congrArg _ (max_eq_left I.len_pos.le)

def loss (I : FBand L) (a d s) :=
  rk ((r.band I).rect a d) - rk (r.jump s ((r.band I).rect a d))

lemma loss_add (a0 : 0 ≤ a) (d0 : 0 ≤ d) (s) (q : I.Bisect J K) :
    r.loss J a d s + r.loss K a d s ≤ r.loss I a d s := by
  have spl := r.band_split q
  unfold loss
  rw [(r.band I).rank a0 d0,(r.band J).rank a0 d0,(r.band K).rank a0 d0,
    spl.rate,spl.rect a0 d0,(r.commutes s).sup]
  let x := r.jump s ((r.band J).rect a d)
  let y := r.jump s ((r.band K).rect a d)
  linarith [rk_sup_add_rk_inf x y,RowGeometry.rk_ge (x ⊓ y)]

lemma band_lowers (s0 : 0 ≤ s) (I : FBand L) :
    (r.band I).Lowers (r.jump s) (logPrime p * I.lower) s ((r.down s).band I) :=
  r.sheet_lowers (mul_pos pp I.lower_pos) le_rfl _ (r.band_sub I) s0

lemma loss_lower (a0 : 0 ≤ a) (s0 : 0 ≤ s)
    (dep : logPrime p * I.upper * (a+s) ≤ d) :
    t.mult * a * (s * logPrime p) * I.moment ≤ r.loss I a d s := by
  let C := t.mult * a * (s * logPrime p)
  have cn : 0 ≤ C := mul_nonneg (mul_nonneg r.val.tape.mult_pos.le a0)
    (mul_nonneg s0 pp.le)
  have z := add_nonneg a0 s0
  have d0 := (mul_nonneg (mul_pos pp I.upper_pos).le z).trans dep
  rw [← sub_nonpos]
  refine FBand.vanish (fun J => C * J.moment - r.loss J a d s) C ?_ ?_
  · intro J ji
    have le := J.lower_lt_upper.le.trans (FBand.upper_mono ji)
    have len := (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left le pp.le) z).trans dep
    have loss : C * (J.len * J.lower) ≤ r.loss J a d s := by
      refine le_trans ?_ ((r.band_lowers s0 J).le_loss a0 len)
      rw [band_rate]
      unfold C
      exact le_of_eq (by ring)
    exact (sub_le_sub_left loss _).trans (by
      rw [← mul_sub,mul_assoc C J.len]
      exact mul_le_mul_of_nonneg_left J.moment_sub_le cn)
  · intro X J K q _
    rw [q.moment]
    linarith [r.loss_add a0 d0 s q]

variable {b u w : ℝ}

lemma loss_ker (B : Box L) (le : u ≤ w) (s0 : 0 ≤ s)
    (step : w-u = s * logPrime p) (dt : b-a = d) (d0 : 0 ≤ d) :
    r.loss B.band B.age d s = e.len (t.radSR p p B u w a b).ker.obj := by
  obtain ⟨k⟩ := r.val.tape.balloon r.val.mem
  have kk := r.shown_ker (B := B) k dt le s0 step
  have hx := ((r.down s).shown_bot k dt).gap kk
  have bot := e.subrank_bot (Place.isLocal_reduce (P.place p) a b (t.S B u).obj)
  change e.len (⊥ : t.SlotCut p B u a b).obj = 0 at bot
  rw [e.gap_eq (Place.isLocal_reduce ..),sup_bot_eq,bot,sub_zero,
    gap_eq,sup_eq_left.mpr (r.jump_panel s0 _ _),
    ← full,((r.down s).band B.band).rank B.pos.le d0] at hx
  rw [loss,(r.band B.band).rank B.pos.le d0,hx,r.full]
  rfl

include r in
lemma ker_lower (B : Box L) (le : u ≤ w) (dep : B.upperDepth p (w-u) ≤ b-a) :
    t.mult * B.moment * (w-u) ≤ e.len (t.radSR p p B u w a b).ker.obj := by
  let s := (w-u)/logPrime p
  have s0 : 0 ≤ s := div_nonneg (sub_nonneg.mpr le) pp.le
  have step : w-u = s * logPrime p := (div_mul_cancel₀ _ pp.ne').symm
  have len : logPrime p * B.band.upper * (B.age+s) ≤ b-a := by
    apply le_trans _ dep
    rw [Box.upperDepth,step]
    exact le_of_eq (by ring)
  rw [← r.loss_ker B le s0 step rfl
    ((mul_nonneg (mul_pos pp B.band.upper_pos).le (add_nonneg B.pos.le s0)).trans len)]
  apply le_trans _ (r.loss_lower B.pos.le s0 len)
  rw [Box.moment,step]
  exact le_of_eq (by ring)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Track
