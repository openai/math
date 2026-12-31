module

public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Construction.Track.Positions
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Construction.Track.Rooms

/-!
# Velocity comparison, young and old

Start with the newest chart, where we have the whole-space comparison
from synchronization. Descend recursively to a parent using locking
of the insertion and size and Lipschitz bounds for the readings.
The descent bill grows exponentially with age (even after retirement);
we will only need it down to some age proportional to the slot index.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.Tropical
open OAI.Analysis.Calculus.JetBounds OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.StableCascade
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

noncomputable section

namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Construction.Track

open Analysis.AsymptoticField StableCascade.PhysicalCascade Locking Set Filter StableCascade.Calendar
open ReturningProfiles (Decays)
open scoped Analysis.VectorCalculus.FastVector

variable [Scale] [p : Params] [Calendar] [Almanac] [Markers] [Cinema]
variable {i : ℕ} {x x' : Track i} {σ : ℕ}
variable (q : Pair x x' σ) {b e j : ℕ} {u : ℝ}

section
variable (x)

/-- Velocity in raw coordinates. -/
@[expose] public def read (b : ℕ) (t : ℝ) : Flow :=
  (x.slot b t).pull (x.v t)

private theorem pull_read (b t) :
    (x.insert b t).pull (x.read b t) = x.read (b+1) t := by
  rw [read, read, ← Frame.pull_comp, x.slot_insert]

private theorem read_new (e j u y) :
    x.read e (x.when e j u) y = x.U e (x.sliceTime e j u) (x.sway e (x.when e j u) + y) := by
  rw [read, Frame.pull, x.slot_posn, x.U_lab, ← x.when_lab]
  rfl

end

variable [Separated p] [Funded i]

private theorem read_jet (hb : b ≤ e) {t} (ht : t ∈ x.epoch e) :
    JetBoundOn 1 1 1 (x.read b t) univ (big 910 i * stretch i b e ^ 4) := by
  intro y _
  have h := x.sharp ht ((x.slot b t).space y)
  refine ((x.slot b t).jet_pull
    ((h.scale (show 1 ≤ stretch i b e ^ 2 by bank [])).shrink ?_)).weaken ?_
  all_goals rw [x.len_slot]; bank [x.stretches hb]

variable [Snapshots i]

namespace Pair

private theorem newest (e) (hj : j < K i) (hu : u ∈ Icc 0 1) (y) :
    ‖x.read e (x.when e j u) y - x'.read (e+σ) (x'.when (e+σ) j u) y‖ ≤ big 911 i * q.δ e := by
  let t := x'.when (e+σ) j u
  let a := x.sway e (x.when e j u)
  let a' := x'.sway (e+σ) t
  let z := a + y - a'
  have xy : ‖x.read e (x.when e j u) y - x'.read (e+σ) t z‖ ≤ q.δ e := by
    unfold t
    rw [x.read_new, x'.read_new, show a' + z = a + y by unfold z; abel]
    exact (q.matchesAt e).speed j hj u hu _
  have gap : ‖z - y‖ ≤ q.δ e := by
    rw [show z - y = a - a' by unfold z; abel, ← dist_eq_norm]
    exact q.sway_lock e hj hu
  have ht : t ∈ x'.epoch (e+σ) := x'.plate_sub hj (x'.when_mem _ hj hu)
  have move := (read_jet le_rfl ht).norm_sub_le_unit le_rfl convex_univ
    (mem_univ z) (mem_univ y)
  rw [stretch_self] at move
  exact ((norm_sub_le_norm_sub_add_norm_sub ..).trans (add_le_add xy move)).trans (by bank [gap])

variable [Stamped i]

private theorem descent (hb : b ≤ e) (hj : j < K i) (hu : u ∈ Icc 0 1) (y) :
    ‖x.read b (x.when e j u) y - x'.read (b+σ) (x'.when (e+σ) j u) y‖ ≤
      big 920 i * q.δ b * stretch i b e ^ 8 * (1 + ‖y‖) := by
  induction hb using Nat.decreasingInduction generalizing y with
  | self => exact (q.newest e hj hu y).trans (by bank [])
  | of_succ b hb ih =>
    change b+1 ≤ e at hb
    let t := x.when e j u
    let t' := x'.when (e+σ) j u
    let f := x.insert b t
    let g := x'.insert (b+σ) t'
    have ht := x.plate_sub hj (x.when_mem e hj hu)
    have ht' := x'.plate_sub hj (x'.when_mem (e+σ) hj hu)
    have hb' : b+σ ≤ e+σ := by omega
    have lock : Locks f g (q.δ b) := q.insert_lock hb hj hu
    obtain ⟨z, rfl⟩ : ∃ z, f.space z = y := ⟨_, f.space_space_symm y⟩
    -- Child comparison; change the insertion frame on the second reading.
    let v := x.read b t
    let w := x'.read (b+σ) t'
    have child : ‖f.pull v z - g.pull w z‖ ≤
        big 920 i * q.δ (b+1) * stretch i (b+1) e ^ 8 * (1 + ‖z‖) := by
      unfold f g v w
      rw [x.pull_read, x'.pull_read, add_right_comm b σ]
      exact ih z
    have move := (lock.jet_pull_sub (k := 0) (x := z) (v := w)
      (le_refl 0) one_pos (by simp) (by simp)
      ((read_jet hb' ht').subset (subset_univ _))).norm_le
    rw [Pi.sub_apply, norm_sub_rev, stretch_shift] at move

    have gap := (norm_sub_le_norm_sub_add_norm_sub ..).trans (add_le_add child move)
    rw [← Pi.sub_apply, ← f.pull_sub, f.norm_pull, Pi.sub_apply] at gap
    have len : f.l ∈ Icc (1 / (2 * ratio i)) (2 / ratio i) := by
      unfold f
      rw [x.len_insert]
      exact x.good.out_len b
    have hc : ‖f.c‖ ≤ acr 1062 i := x.offset_small hb ht
    have posn := f.dist_space_center z
    rw [dist_eq_norm] at posn
    have s : stretch i b e = stretch i (b+1) e * ratio i := by
      rw [stretch, stretch, show e-b = e-(b+1)+1 by omega, pow_succ]
    norm_num at gap
    bank [gap, posn, hc, len.1, len.2, s, q.anti (show b ≤ b+1 by omega)]

end Pair

/-!
## Locking throughout every layer

Use descent until the exponential descent fee (eighth power of
`stretch`) times the comparison price first gets to the order of
inverse stretch (a ninth-root cutoff), though we can afford to wait
for both slot and child to retire. Then compare at this cutoff and
use small remaining time to pay the further change at a fixed
physical point.

One subtlety: a point outside the child room of one history could
be inside the child room of the second. To see that this can't be
by too much, even for the first few slot indices where the
exponential bound may have a huge coefficient, use the nominal
placement at retirement.
-/

private def Clear (x : Track i) (b : ℕ) (t : ℝ) (y : R3) :=
  cabin i * x.ℓ (b+1) / 10 ≤ dist ((x.slot b t).space y) (x.center (b+1) t)

private theorem safe {b b' : ℕ} {t t' : ℝ} {y : R3}
    (ht : x.τ (b + maxAge + 1) ≤ t) (ht' : x'.τ (b' + maxAge + 1) ≤ t')
    (hy : cabin i * x.ℓ (b+1) ≤ dist ((x.slot b t).space y) (x.center (b+1) t)) :
    Clear x' b' t' y := by
  rw [x.child_gap, x.len_step] at hy
  rw [Clear, x'.child_gap, x'.len_step]
  have dist : dist y (x.insert b t).c ≤
      dist y (x'.insert b' t').c + ((vpow 0.1 i)⁻¹ + (vpow 0.1 i)⁻¹) :=
    (dist_triangle ..).trans (add_le_add le_rfl
      ((dist_triangle_right ..).trans (add_le_add (x'.last_nominal ht') (x.last_nominal ht))))
  bank [hy, dist, (x.good.out_len b).1, (x'.good.out_len b').2, (x'.out b').pos]

variable [Stamped i]

private theorem late (x : Track i) {b d e : ℕ} {s t : ℝ} {y : R3}
    (hd : b + maxAge + 1 ≤ d) (he : d < e)
    (hs : s ∈ x.epoch d) (ht : t ∈ x.epoch e) (hy : Clear x b t y) :
    dist (x.read b t y) (x.read b s y) ≤ high 951 i / stretch i b d := by
  have hst := hs.2.trans ((x.strict.monotone he).trans ht.1)
  have old := (x.strict.monotone (show b + maxAge ≤ d by omega)).trans hs.1
  have slot : x.slot b s = x.slot b t := Frame.ext rfl rfl (x.retired old (old.trans hst)) rfl
  rw [dist_eq_norm, read, read, slot, ← Pi.sub_apply, ← Frame.pull_sub, Frame.norm_pull,
    x.len_slot]
  have elapsed := (sub_le_sub_right (x.alive ht).2.le s).trans (x.prefix_left hs.1)
  have z := sub_nonneg.mpr hst
  have paid := (x.time_jet (x.alive hs).1 hst ht.2 ((x.slot b t).space y)).norm_le
  have margin := x.margin_child (show b ≤ e by omega) ht (fun _ => hy)
  bank [z, elapsed, paid, margin, x.stretches (show b ≤ d by omega)]

namespace Pair

omit [Stamped i] [Snapshots i] [Funded i] in
/-- First epoch at or past the cutoff, or use the last one. -/
private theorem cutoff (hb : b ≤ e) :
    ∃ d ∈ Icc b e,
      q.δ b * stretch i b d ^ 8 ≤
        big 1122 i * (q.δ b + q.δ b ^ (1/9:ℝ)) ∧
      (d < e → b + maxAge + 1 ≤ d ∧ 1 ≤ q.δ b * stretch i b d ^ 9) := by
  have exists_cut : ∃ d, b ≤ d ∧
      (d < e → b + maxAge + 1 ≤ d ∧ 1 ≤ q.δ b * stretch i b d ^ 9) :=
    ⟨e, hb, fun h => (Nat.lt_irrefl _ h).elim⟩
  let d := Nat.find exists_cut
  obtain ⟨hb', hd⟩ := Nat.find_spec exists_cut
  have he : d ≤ e := Nat.find_min' exists_cut ⟨hb, fun h => (Nat.lt_irrefl _ h).elim⟩
  refine ⟨d, ⟨hb', he⟩, ?_, hd⟩
  rcases le_or_gt d (b + maxAge + 1) with h|h
  · bank [young (i := i) h]
  obtain ⟨k, hk⟩ : ∃ k, d = k+1 := ⟨d-1, by omega⟩
  have low : q.δ b * stretch i b k ^ 9 < 1 :=
    lt_of_not_ge fun bad => Nat.find_min exists_cut (show k < d by omega)
      ⟨by omega, fun _ => ⟨by omega, bad⟩⟩
  rw [hk, stretch_next i (by omega)]
  bank [low]

include q

public theorem layers :
    ∃ δ : ℕ → ℝ, Decays δ ∧
      ∀ b, ∀ e ≥ b, ∀ j < K i, ∀ u ∈ Icc 0 1, ∀ y : R3, ‖y‖ ≤ cabin i →
      (b < e → cabin i * x.ℓ (b+1) ≤
        dist ((x.slot b (x.when e j u)).space y) (x.center (b+1) (x.when e j u))) →
      dist (x.read b (x.when e j u) y) (x'.read (b+σ) (x'.when (e+σ) j u) y) ≤ δ b := by
  have h := q.decay.rpow (Eventually.of_forall fun b => (q.pos b).le)
    (by norm_num : (0:ℝ) < 1/9)
  refine ⟨_, (q.decay.add h).const_mul (show 0 ≤ big 1125 i from (scalePower_pos ..).le), ?_⟩
  intro b e hb j hj u hu y hy lower
  obtain ⟨d, ⟨hbd, hde⟩, price, cutoff⟩ := q.cutoff hb
  have direct := q.descent hbd hj hu y
  rw [← dist_eq_norm] at direct
  rcases hde.eq_or_lt with rfl|he
  · exact direct.trans (by bank [price, hy])
  obtain ⟨hd, hc⟩ := cutoff he
  have ht := x.plate_sub hj (x.when_mem e hj hu)
  have ht' := x'.plate_sub hj (x'.when_mem (e+σ) hj hu)
  have lo := lower (by omega)
  have clear := safe ((x.strict.monotone (hd.trans he.le)).trans ht.1)
    ((x'.strict.monotone (show b+σ + maxAge + 1 ≤ e+σ by omega)).trans ht'.1) lo
  apply (dist_triangle4 _ (x.read b (x.when d j u) y)
    (x'.read (b+σ) (x'.when (d+σ) j u) y) _).trans
  have late := x.late hd he (x.plate_sub hj (x.when_mem _ hj hu)) ht
    (y := y) (by unfold Clear; bank [lo])
  have late' := x'.late (by omega) (by omega)
    (x'.plate_sub hj (x'.when_mem (d+σ) hj hu)) ht' clear
  rw [stretch_shift, dist_comm] at late'
  exact (add_le_add (add_le_add late direct) late').trans (by bank [hc, price, hy])

end Pair

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Construction.Track
