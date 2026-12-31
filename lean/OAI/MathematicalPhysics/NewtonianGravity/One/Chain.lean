module

public import OAI.MathematicalPhysics.NewtonianGravity.One.Kit
public import OAI.MathematicalPhysics.NewtonianGravity.One.ModeLinear
import OAI.MathematicalPhysics.NewtonianGravity.Est

@[expose] public section
noncomputable section
set_option maxSynthPendingDepth 3

/-!
## Compact normalized period products

Splitting off the leading mode in outward scalar transfer and dividing by
second-mode decay leaves an operator with compact range after adjoining
one limiting operator. We use this compactification to handle all
schedules together.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.One.HalfModes

open Filter Set Topology
open scoped FastNormed FastBox FastBoxCLM

variable {p P : ℕ} {A : Type}

open RowEnd

private lemma diag_single (j : Fin p) (x) :
    RowEnd.diag (Pi.single j 1) 0 x = x.1 j • RowEnd.horiz j := by
  refine Prod.ext (PiLp.ext fun i => ?_) (PiLp.ext fun i => ?_)
  · rw [diag_fst_apply]
    change _ = _ * (PiLp.single 2 j 1 : V p) i
    rw [Pi.single_apply, PiLp.single_apply]
    split
    · subst i; rw [one_mul, mul_one]
    · rw [zero_mul, mul_zero]
  · rw [diag_snd_apply]
    change 0 * _ = _ * 0
    rw [zero_mul, mul_zero]

private lemma channel_diag (M : HalfModes p P A) (j) :
    M.channel j = M.base * diagL (Pi.single j 1, 0) * M.base.inverse := by
  refine ContinuousLinearMap.ext fun x => ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp,
    diagL_pair, diag_single, map_smul]
  rfl

variable [NeZero p] {M : HalfModes p P A} {m : Mass (SplitIx p)}

private lemma weight_diag (n) (χ) :
    M.weight n χ = (M.rate 1 ^ n,
      M.base * diagL (M.slow n, M.fast n χ) * M.base.inverse) := by
  rw [diagL_pair]; rfl

lemma Valid.combine_weight (h : M.Valid m) (n) (χ) :
    M.combine (M.weight n χ) = M.cycle n χ := by
  have h1 := pow_ne_zero n (h.rate_pos 1).ne'
  have haux :
      (Pi.single 0 1, 0) + (M.rate 1 ^ n) • (M.slow n, M.fast n χ) =
        (fun i => M.rate i ^ n, fun i => χ / M.rate i ^ n) := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · change (Pi.single 0 1 : Fin p → ℝ) i + _ * M.slow n i = M.rate i ^ n
      rw [Pi.single_apply, slow]
      split
      · subst i; rw [mul_zero, add_zero, h.rate_zero, one_pow]
      · rw [zero_add, div_pow, mul_div_cancel₀ _ h1]
    · change 0 + _ * M.fast n χ i = _
      rw [fast, zero_add, mul_pow, div_mul_eq_div_div, mul_div_cancel₀ _ h1]
  rw [weight_diag, combine, channel_diag]
  dsimp only
  rw [← smul_mul_assoc, ← add_mul, ← mul_smul_comm,
    ← mul_add, ← map_smul, ← map_add, haux, diagL_pair]
  rfl

lemma continuous_combine (M : HalfModes p P A) : Continuous M.combine :=
  continuous_const.add (continuous_fst.smul continuous_snd)

private lemma tendsto_slow (h : M.Valid m) (hp : 2 ≤ p) :
    Tendsto M.slow atTop (𝓝 (Pi.single 1 1)) := by
  have hv : (1 : Fin p).val = 1 := Nat.mod_eq_of_lt hp
  have h01 := Layout.Kit.zero_lt_one_fin hp
  refine tendsto_pi_nhds.mpr fun i => ?_
  rw [Pi.single_apply]
  split
  · subst i
    simp only [slow, ite_eq_right h01.ne', div_self (h.rate_pos 1).ne', one_pow]
    exact tendsto_const_nhds
  · rename_i h1
    by_cases h0 : i = 0
    · subst i; simp only [slow, ite_true]; exact tendsto_const_nhds
    simp only [slow, ite_eq_right h0]
    have hle : 1 ≤ i := by
      change (1 : Fin p).val ≤ i.val
      rw [hv]
      exact Nat.pos_of_ne_zero fun e => h0 (Fin.ext e)
    exact tendsto_pow_atTop_nhds_zero_of_lt_one
      (div_pos (h.rate_pos _) (h.rate_pos _)).le
      ((div_lt_one (h.rate_pos _)).mpr (h.rate_anti (hle.lt_of_ne (Ne.symm h1))))

variable [Finite A]

local notation "Words" => (Σ n, Fin n → A)

private lemma length_tendsto : Tendsto (fun w : Words => w.1) cofinite atTop := by
  refine tendsto_atTop.2 fun n => ?_
  let f : (Σ k : Fin n, Fin k.val → A) → Words := fun w => ⟨w.1, w.2⟩
  refine mem_cofinite.mpr ((Set.finite_range f).subset ?_)
  rintro ⟨k, w⟩ h
  exact ⟨⟨⟨k, Nat.lt_of_not_ge h⟩, w⟩, rfl⟩

variable [Nonempty A]

private lemma tendsto_fast (h : M.Valid m) :
    Tendsto (fun w : Words => M.fast w.1 (M.prodChi w.2)) cofinite (𝓝 0) := by
  refine tendsto_pi_nhds.mpr fun i => ?_
  obtain ⟨a, ha⟩ := Finite.exists_max M.chi
  have hc (b) : 0 ≤ M.chi b := (h.chi_pos b).le
  let d := M.rate i * M.rate 1
  have hd : 0 < d := mul_pos (h.rate_pos _) (h.rate_pos _)
  have hg : M.chi a < d := by
    rcases le_total (M.rate i) (M.rate 1) with hij | hij
    · exact (h.gap a i).trans_le (by
        rw [sq]; exact mul_le_mul_of_nonneg_left hij (h.rate_pos _).le)
    · exact (h.gap a 1).trans_le (by
        rw [sq]; exact mul_le_mul_of_nonneg_right hij (h.rate_pos _).le)
  have hg' := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg (hc _) hd.le)
    ((div_lt_one hd).mpr hg)
  refine squeeze_zero (fun w => ?_) (fun w => ?_) (hg'.comp length_tendsto)
  · exact div_nonneg (h.prodChi_pos _).le (pow_nonneg hd.le _)
  · have he : M.prodChi w.2 ≤ ∏ _j : Fin w.1, M.chi a :=
      Finset.prod_le_prod₀ (fun _ _ => hc _) (fun _ _ => ha _)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at he
    rw [Function.comp_apply, div_pow]
    exact div_le_div_of_nonneg_right he (pow_nonneg hd.le _)

/-- Normalized period transfers have compact range including the limiting kernel. -/
lemma Valid.weights_compact (h : M.Valid m) (hp : 2 ≤ p) : IsCompact M.weights := by
  unfold weights
  apply Tendsto.isCompact_insert_range_of_cofinite
  have h01 := Layout.Kit.zero_lt_one_fin hp
  have hlt := (h.rate_anti h01).trans_eq h.rate_zero
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (h.rate_pos _).le hlt
  rw [limit, channel_diag]
  simp only [weight_diag]
  have hg := ((tendsto_slow h hp).comp length_tendsto).prodMk_nhds (tendsto_fast h)
  have hd := (diagL.continuous.tendsto _).comp hg
  exact (ht.comp length_tendsto).prodMk_nhds ((hd.const_mul _).mul_const _)

end OAI.MathematicalPhysics.NewtonianGravity.One.HalfModes

/-!
## Joining the outward periods, physical orientation

Here we prove the **exact** straight transfers along songs.
First we check how to read tips/velocities at a single slot,
particularly when in a past period. We check equality of the scalar
rows computed from each of the two adjacent legs for every encounter
(including entries at period boundaries and the center). This gives
the play identities. Finally we record slope freedom for the first legs.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Layout.Kit

open scoped FastNormed FastBox FastBoxCLM

variable {p r : ℕ} [NeZero p]

local notation "Row" => SiteRow (Fin p)

/-- Tip pair in physical time. -/
structure Across (l : Leg p) (m : Mass (SplitIx p)) (g : Gain) (t : ℝ)
    (x y : TipRow p) : Prop where
  step : l.stepS m g t x.1 = y.1
  split : x.2 = l.splitVS m t x.1
  arrival : y.2 = g.2⁻¹ * l.endVS t x.1

omit [NeZero p] in
lemma reverse_across (l : Leg p) {m : Mass (SplitIx p)} (hm : m.Pos)
    {g : Gain} (hg : g.Pos) {t : ℝ} (ht : 0 < t) (x : Row) :
    Across l.reverse m g⁻¹ (t / g.time)
      (SiteRow.rev (l.stepS m g t x), -(g.2⁻¹ * l.endVS t x))
      (SiteRow.rev x, -(l.splitVS m t x)) := by
  constructor <;> dsimp only
  · exact l.stepS_reverse hm ht hg x
  · rw [Leg.stepS_apply, SiteRow.rev_scale, l.reverse.splitVS_scale (hg.rescale_inv t),
      l.splitVS_reverse hm ht, mul_neg]
  · rw [Leg.stepS_apply, SiteRow.rev_scale, l.reverse.endVS_scale (hg.rescale_inv t),
      l.endVS_reverse hm ht, Prod.snd_inv, inv_mul_cancel_left₀ (inv_ne_zero hg.2.ne')]

namespace Slot
variable {K : Kit p r} (q : K.Slot)

/-- Physical gain. -/
def gain : Gain :=
  if q.side = .future then q.gainOut else q.gainOut⁻¹

lemma gain_positive : q.gain.Pos := by
  unfold gain
  split
  · exact q.gain_pos
  · exact q.gain_pos.inv

lemma after_eq (m x) :
    q.after m x = q.out.stepS m q.gainOut (q.dur m) (q.before m x) := by
  rw [out, gainOut, dur, before, after, HalfModes.pre_succ, mul_apply_eq_comp]

lemma row_near (m) :
    q.row m q.side = orient q.side * q.before m := by rw [row, ite_eq_left rfl]

private lemma flip_ne (s : Side) : s.flip ≠ s := by cases s <;> decide

lemma row_far (m) :
    q.row m q.side.flip = orient q.side * q.after m := by rw [row, ite_eq_right (flip_ne _)]

lemma tip_near (m x) :
    q.tip m q.side x =
      (orient q.side (q.before m x),
        q.side.time 1 * q.out.splitVS m (q.dur m) (q.before m x)) := by
  rw [tip, q.row_near, vel, ite_eq_left rfl]; rfl

lemma tip_far (m x) :
    q.tip m q.side.flip x =
      (orient q.side (q.after m x),
        q.side.time 1 * (q.gainOut.2⁻¹ * q.out.endVS (q.dur m) (q.before m x))) := by
  rw [tip, q.row_far, vel, ite_eq_right (flip_ne _)]; rfl

lemma across {m} (hm : K.Accept m) (x) :
    Across q.leg m q.gain (q.time m)
      (q.tip m .future x) (q.tip m .past x) := by
  have h := q.tip_near m x
  have h' := q.tip_far m x
  rw [q.after_eq] at h'
  rw [leg, gain, time]
  cases hs : q.side
  · simp only [hs, Side.flip, Side.time, one_mul] at h h'
    rw [h, h']
    simp only [orient, ite_true, one_apply_eq_self]
    constructor <;> simp only
  · simp only [hs, Side.flip, Side.time, neg_one_mul] at h h'
    rw [h, h']
    exact reverse_across q.out hm.pos q.gain_pos (q.dur_pos hm) _

end Slot

variable (K : Kit p r)

lemma slot_physical {w : Song r} (hw : w.toTheme = K.T) (e) :
    (K.slot w.tape e).gain = w.step e := by
  rw [Slot.gain, K.slot_side, K.slot_gain hw, Song.step]
  cases e.side <;> rfl

lemma across {m} (hm : K.Accept m) {w : Song r} (hw : w.toTheme = K.T) (e) (x) :
    Across (K.plan.leg e) m (w.step e) (K.plan.time m w.tape e)
      (K.plan.full m w.tape e .future x) (K.plan.full m w.tape e .past x) := by
  rw [K.plan_leg w.tape, ← K.slot_physical hw, K.plan_time,
    K.plan_full, K.plan_full, Slot.full_eq, Slot.full_eq]
  exact Slot.across _ hm _

/-! ### Adjacency across periods -/

def multiplier (t : Tape r) (s : Side) (n : ℕ) : ℝ :=
  (K.mode s).prodChi (fun j : Fin n => t s (j.val / 2))

def cycles (t : Tape r) (s : Side) (n : ℕ) : RowEnd p :=
  (K.mode s).cycle n (K.multiplier t s n)

/-- Product up to the beginning of this edge's period. -/
def previous (t : Tape r) (e : Edge) :=
  K.cycles t e.side (e.i / K.T.P)

lemma cycles_zero (t s) : K.cycles t s 0 = 1 := by
  rw [cycles, multiplier, HalfModes.prodChi_zero]
  exact (K.valid s).cycle_zero

lemma cycles_succ {m} (hm : K.Accept m) (t s n) :
    K.cycles t s (n + 1) =
      (K.mode s).pre m (t s (n / 2)) (Fin.last _) * K.cycles t s n := by
  rw [cycles, multiplier, HalfModes.prodChi_succ]
  exact (hm.valid s).cycle_succ n _ (K.multiplier t s n)

lemma slot_cycles (t e) :
    (K.slot t e).half.combine (K.weight t e) = K.previous t e :=
  (K.valid e.side).combine_weight (e.i / K.T.P) (K.multiplier t e.side _)

lemma slot_letter' (t e) :
    (K.slot t e).letter = t e.side (e.i / K.T.P / 2) := by
  rw [slot_letter, Theme.K, Nat.div_div_eq_div_mul, Nat.mul_comm]

lemma previous_zero (t s) : K.previous t ⟨s, 0⟩ = 1 := by
  simp only [previous, Nat.zero_div, K.cycles_zero]

lemma before_zero (m t s) : (K.slot t ⟨s, 0⟩).before m = 1 := by
  simp only [Slot.before, K.slot_phase, K.phase_zero, Fin.castSucc_zero, HalfModes.pre_zero]

lemma advance {m} (hm : K.Accept m) (t s i) :
    (K.slot t ⟨s, i⟩).after m * K.previous t ⟨s, i⟩ =
      (K.slot t ⟨s, i + 1⟩).before m * K.previous t ⟨s, i + 1⟩ := by
  simp only [Slot.after, Slot.before, Slot.half, K.slot_side,
    K.slot_letter', K.slot_phase, previous]
  rcases K.tick i with ⟨e, f⟩ | ⟨e, f, g⟩
  · rw [e, f]
  · rw [e, f, Fin.castSucc_zero, HalfModes.pre_zero, one_mul, g, K.cycles_succ hm]

lemma through (m t e s x) :
    K.plan.full m t e s x =
      (K.slot t e).tip m s (K.previous t e (orient e.side x)) := by
  rw [K.plan_full, Slot.full_eq, K.slot_cycles, K.slot_side]

lemma row_near (m t e x) :
    (K.plan.full m t e e.side x).1 =
      orient e.side ((K.slot t e).before m (K.previous t e (orient e.side x))) := by
  rw [through, ← K.slot_side t, Slot.tip_near]

lemma row_far (m t e x) :
    (K.plan.full m t e e.side.flip x).1 =
      orient e.side ((K.slot t e).after m (K.previous t e (orient e.side x))) := by
  rw [through, ← K.slot_side t, Slot.tip_far]

omit [NeZero p] in
lemma orient_twice (s) (x : Row) : orient s (orient s x) = x := by
  cases s
  · rfl
  · exact SiteRow.rev_rev x

lemma row_center (m t s x) :
    (K.plan.full m t ⟨s, 0⟩ s x).1 = x := by
  refine (K.row_near ..).trans ?_
  rw [K.before_zero, K.previous_zero, one_apply_eq_self, one_apply_eq_self,
    orient_twice]

lemma row_advance {m} (hm : K.Accept m) (t) (s : Side) (i x) :
    (K.plan.full m t ⟨s, i⟩ s.flip x).1 =
      (K.plan.full m t ⟨s, i + 1⟩ s x).1 := by
  refine (K.row_far ..).trans (Eq.trans ?_ (K.row_near ..).symm)
  dsimp only
  apply congrArg (orient s)
  rw [← mul_apply_eq_comp, K.advance hm, mul_apply_eq_comp]

lemma row_enc {m} (hm : K.Accept m) (t e s x) :
    (K.plan.full m t e s x).1 =
      (K.plan.full m t (edge (e.enc s)) .future x).1 := by
  cases s
  · rw [show edge (e.enc .future) = e from e.edge_src]
  · rcases e with ⟨(_ | _), i⟩
    · exact K.row_advance hm t .future i x
    cases i with
    | zero => exact (K.row_center ..).trans (K.row_center m t .future x).symm
    | succ i =>
      rw [show edge ((Edge.mk .past (i + 1)).enc .past) = ⟨.past, i⟩ by rfl]
      exact (K.row_advance hm t .past i x).symm

/-! ### Assembling spatial layouts -/

section
variable {d : ℕ}

/-- Central rows, including the central widths. -/
def source (w : Song r) (y v : Row) (u : ℝ) (i : Fin d) : Row :=
  if i.val = 0 then K.first
  else if i.val = 1 then h w.c • (y + u • v)
  else h w.c ^ 2 • K.plan.z y v u

lemma component (m) (w : Song r) (y v u e s) (i : Fin d) :
    let t := K.plan.tip d m w y v u e s
    (t.1 i, t.2 i) = K.plan.full m w.tape e s (K.source w y v u i) := by
  simp only [Blueprint.tip, Blueprint.assemble, WithLp.ofLp_toLp, Prod.mk.eta, source]
  split
  · rfl
  split <;> rw [map_smul] <;> rfl

variable {m : Mass (SplitIx p)} (hm : K.Accept m)
include hm

lemma play_row (w : Song r) (y v u) (e : Edge) (s) (i : Fin d) :
    (K.plan.play d m w y v u).y (e.enc s) i =
      (K.plan.full m w.tape e s (K.source w y v u i)).1 := by
  rw [K.row_enc hm, ← K.component]; rfl

lemma play_src (w : Song r) (y v u) (e : Edge) (i : Fin d) :
    (K.plan.play d m w y v u).y e.src i =
      (K.plan.full m w.tape e .future (K.source w y v u i)).1 := by
  rw [show e.src = e.enc .future by rfl, K.play_row hm]

lemma transfer {w : Song r} (hw : w.toTheme = K.T) (y v u e) :
    let L := K.plan.play d m w y v u
    (L.leg e).step m (w.step e) (L.time e) (L.y e.src) = L.y e.dst := by
  dsimp only
  funext i
  rw [Leg.step_row _ hm.pos, K.play_src hm, show e.dst = e.enc .past by rfl, K.play_row hm]
  dsimp only [Blueprint.play]
  exact (K.across hm hw e _).step

lemma tip {w : Song r} (hw : w.toTheme = K.T) (y v u e s) :
    let L := K.plan.play d m w y v u
    K.plan.tip d m w y v u e s = (L.y (e.enc s), L.vel m (w.step e) e s) := by
  refine Prod.ext (funext fun i => ?_) (PiLp.ext fun i => ?_) <;> dsimp only
  · rw [K.play_row hm, ← K.component]
  · refine (congrArg Prod.snd (K.component m w y v u e s i)).trans ?_
    cases s
    · rw [Layout.vel, Leg.splitV_row, K.play_src hm]
      exact (K.across hm hw e _).split
    · rw [Layout.vel, PiLp.smul_apply, Leg.endV_row, K.play_src hm]
      exact (K.across hm hw e _).arrival

end

/-! ### Differences of slopes at the center -/

private lemma ratio {a : ℝ} (ha : a ≠ 0) (x y : ℝ) :
    (a * x)⁻¹ * (a * y) = x⁻¹ * y := by
  rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left₀ ha]

namespace Slot
variable {K} (q : K.Slot)

lemma slope (m x y) :
    (q.tip m q.side x).2⁻¹ * (q.tip m q.side y).2 -
    (q.tip m q.side.flip x).2⁻¹ * (q.tip m q.side.flip y).2 =
      q.out.slopeDiff m (q.dur m) (q.before m x) (q.before m y) := by
  have hs : q.side.time 1 ≠ 0 := by
    cases q.side
    · exact one_ne_zero
    · exact neg_ne_zero.mpr one_ne_zero
  rw [q.tip_near, q.tip_near, q.tip_far, q.tip_far]
  dsimp only
  rw [ratio hs, ratio hs, ratio (inv_ne_zero q.gain_pos.2.ne')]
  rfl

end Slot

lemma slope_through (m t e s x) :
    K.plan.slope m t e s x =
      let v (y) := ((K.slot t e).tip m s (K.previous t e (orient e.side y))).2
      (v K.first)⁻¹ * v x := by
  dsimp only
  rw [← through, ← through]
  rfl

lemma slope_zero (m t s x) :
    K.plan.slope m t ⟨s, 0⟩ s x - K.plan.slope m t ⟨s, 0⟩ s.flip x =
      (K.mode s).slope m (t s 0) (K.firstOut s) (orient s x) := by
  simp only [slope_through, previous_zero, one_apply_eq_self]
  refine ((K.slot t ⟨s, 0⟩).slope m (orient s K.first) (orient s x)).trans ?_
  rw [K.before_zero, one_apply_eq_self, one_apply_eq_self]
  simp only [Slot.out, Slot.dur, Slot.half, slot_phase, phase_zero,
    slot_letter, slot_side, Nat.zero_div]
  rfl

lemma slopes (t : Tape r) (f : Side → ℝ) :
    ∃ y ∈ K.plan.space, ∀ s,
      K.plan.slope K.m t ⟨s, 0⟩ s y - K.plan.slope K.m t ⟨s, 0⟩ s.flip y = f s := by
  obtain ⟨y, hy, h1, h2⟩ := K.seed.slopes (t .future 0) (t .past 0) (f .future) (f .past)
  refine ⟨y, hy, fun s => ?_⟩
  rw [slope_zero]
  cases s
  · exact h1
  · exact h2

end OAI.MathematicalPhysics.NewtonianGravity.One.Layout.Kit

/-!
## Row independence with bounds

We exhibit the rows at an arbitrary encounter as the (centrally
scaled) first columns of a conformally symplectic matrix. In the
two-leaf spatial case there is also a zero row. This gives angular
momentum zero. To bound the cost of extracting a dual family of rows,
use the outward decomposition at this encounter:

* undo the partial period (bounded cost);
* project onto the p leading modes, undo their rates;
* invert the leading p-by-p minor of the central frame in mode
  coordinates (bounded cost);
* undo the central widths.

The rates have enough room by choice of tempo. This gives moderate
bounds even arbitrarily far down a tail.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Layout

open Set ContinuousLinearMap
open scoped FastNormed FastBox FastBoxCLM

variable {p d : ℕ}

local notation "Row" => SiteRow (Fin p)

private def Columns (w : ℝ) (y : Y (Fin p) d) (B : RowEnd p) : Prop :=
  ∀ i : Fin d, y i =
    if hi : i.val < p then (w ^ i.val) • B.col ⟨i.val, hi⟩ else 0

namespace Columns
variable {w : ℝ} {y : Y (Fin p) d} {B : RowEnd p}

private lemma act (h : Columns w y B) (L : RowEnd p) {y' : Y (Fin p) d}
    (h' : ∀ i, y' i = L (y i)) : Columns w y' (L * B) := by
  intro i
  rw [h', h i]
  split
  · rw [map_smul, RowEnd.col_mul]
  · rw [map_zero]

private lemma angular (h : Columns w y B) {c} (hB : B.Multiplies c) :
    Y.angular y = 0 := by
  suffices hz : ∀ i j, RowEnd.Ω p (y i) (y j) = 0 from
    PiLp.ext fun k => (Y.angular_apply y k).trans (hz _ _)
  intro i j
  rw [h i, h j]
  split
  · split
    · rw [map_smul, map_smul, smul_apply, hB.omega_col_col, smul_zero, smul_zero]
    · rw [map_zero]
  · rw [map_zero]; rfl

/-- Undo coordinate scaling; drop excess coordinates or pad with zeros. -/
private def narrow (p d : ℕ) (w : ℝ) : V p →L[ℝ] (Fin d → ℝ) :=
  pi (fun i => if hi : i.val < p then
    (w ^ i.val)⁻¹ • EuclideanSpace.proj ⟨i.val, hi⟩ else 0)

private lemma narrow_apply (x : V p) (i : Fin d) :
    narrow p d w x i =
      if hi : i.val < p then (w ^ i.val)⁻¹ * x ⟨i.val, hi⟩ else 0 := by
  rw [narrow, pi_apply]
  split <;> rfl

private lemma narrow_single (hw : 0 < w) (i : Fin d) (hi : i.val < p) :
    narrow p d w (w ^ i.val • EuclideanSpace.single ⟨i.val, hi⟩ 1) = Pi.single i 1 := by
  funext j
  rw [narrow_apply, Pi.single_apply]
  by_cases e : j = i
  · subst j
    rw [dite_eq_left hi, ite_eq_left rfl, PiLp.smul_apply, PiLp.single_apply, ite_eq_left rfl,
      smul_eq_mul, inv_mul_cancel_left₀ (pow_ne_zero _ hw.ne')]
  rw [ite_eq_right e]
  split
  · rw [PiLp.smul_apply, PiLp.single_apply, ite_eq_right, smul_zero, mul_zero]
    exact fun h => e (Fin.ext (congrArg (@Fin.val p) h))
  · rfl

private lemma norm_narrow (hd : d ≤ 3) (hw : 0 < w)
    {S : ℝ} (hs : 1 ≤ S) (hw' : w⁻¹ ≤ S) :
    ‖narrow p d w‖ ≤ S ^ 2 := by
  refine opNorm_le_bound _ (sq_nonneg _) fun x =>
    (pi_norm_le_iff_of_nonneg (mul_nonneg (sq_nonneg _) (norm_nonneg _))).mpr fun i => ?_
  have h' := pow_le_pow_left₀ (inv_pos.mpr hw).le hw' i.val
  have hi : i.val ≤ 2 := Nat.lt_succ_iff.mp (i.isLt.trans_le hd)
  have he := h'.trans (pow_le_pow_right₀ hs hi)
  rw [narrow_apply]
  split
  · rw [← inv_pow, norm_mul, Real.norm_of_nonneg (pow_nonneg (inv_pos.mpr hw).le _)]
    exact mul_le_mul he (PiLp.norm_apply_le _ _) (norm_nonneg _) (sq_nonneg _)
  · rw [norm_zero]; exact mul_nonneg (sq_nonneg _) (norm_nonneg _)

private lemma poised (h : Columns w y B) (hd : d ≤ 3)
    (hw : 0 < w) {S : ℝ} (hs : 1 ≤ S) (hw' : w⁻¹ ≤ S)
    {c} (hB : B.Multiplies c) (A : Row →L[ℝ] V p)
    (ha : ∀ i, A (B.col i) = EuclideanSpace.single i 1)
    {b} (hb : S ^ 2 * ‖A‖ ≤ b) :
    Poised y b := by
  refine ⟨h.angular hB, ?_, (narrow p d w).comp A, ?_, ?_⟩
  · intro i hi
    rw [h i, dite_eq_right (Nat.not_lt.mpr hi)]
  · exact (opNorm_comp_le ..).trans
      ((mul_le_mul_of_nonneg_right (norm_narrow hd hw hs hw') (norm_nonneg _)).trans hb)
  · intro i hi
    rw [comp_apply, h i, dite_eq_left hi, map_smul A, ha, narrow_single hw i hi]

end Columns

private def drop (L : RowEnd p) : Row →L[ℝ] V p :=
  (fst ℝ _ _).comp L.inverse

private def diagBound (p : ℕ) : ℝ :=
  ‖(RowEnd.diagBlockL (p := p))‖

open RowEnd

private lemma dual (L Z : RowEnd p) (f g : Fin p → ℝ)
    (hL : L.IsInvertible) (hZ : Z.topLeft.IsInvertible) (hf : ∀ i, f i ≠ 0) :
    let A := Z.topLeft.inverse.comp ((diagBlock f⁻¹).comp (drop L))
    ∀ i, A ((L * diag f g * Z).col i) = EuclideanSpace.single i 1 := by
  have hd (x) : drop L (L x) = x.1 := by
    rw [drop, comp_apply, hL.inverse_apply_eq.mpr rfl]
    rfl
  have he (x) : diagBlock f⁻¹ (diagBlock f x) = x := PiLp.ext fun i => by
    rw [diagBlock_apply, diagBlock_apply, Pi.inv_apply, inv_mul_cancel_left₀ (hf i)]
  dsimp only
  intro i
  rw [col_mul, mul_apply_eq_comp, comp_apply, comp_apply, hd, diag_apply, he]
  exact hZ.inverse_apply_eq.mpr rfl

private lemma norm_diagBlock {f : Fin p → ℝ} {S : ℝ} (hs : 0 ≤ S)
    (hf : ∀ i, ‖f i‖ ≤ S) : ‖diagBlock f‖ ≤ diagBound p * S :=
  diagBlockL.le_opNorm_of_le ((pi_norm_le_iff_of_nonneg hs).mpr hf)

private lemma Columns.spectral {L Z : RowEnd p} {f g : Fin p → ℝ}
    {w : ℝ} {y : Y (Fin p) d}
    (h : Columns w y (L * diag f g * Z)) (hd : d ≤ 3)
    (hw : 0 < w) {S : ℝ} (hs : 1 ≤ S) (hw' : w⁻¹ ≤ S)
    {c} (hB : (L * diag f g * Z).Multiplies c)
    (hL : L.IsInvertible) (hZ : Z.topLeft.IsInvertible)
    {a b} (ha : ‖drop L‖ ≤ a) (hb : ‖Z.topLeft.inverse‖ ≤ b)
    (hf : ∀ i, 0 < f i) (hf' : ∀ i, (f i)⁻¹ ≤ S) :
    Poised y (b * diagBound p * a * S ^ 4) := by
  have hD : ‖diagBlock f⁻¹‖ ≤ diagBound p * S :=
    norm_diagBlock (zero_le_one.trans hs) fun i => by
      rw [Pi.inv_apply, Real.norm_of_nonneg (inv_pos.mpr (hf _)).le]
      exact hf' i
  let D := (diagBlock f⁻¹).comp (drop L)
  refine h.poised hd hw hs hw' hB (Z.topLeft.inverse.comp D)
    (dual L Z f g hL hZ (fun i => (hf i).ne')) ?_
  est [opNorm_comp_le Z.topLeft.inverse D,
    show ‖D‖ ≤ _ from opNorm_comp_le (diagBlock f⁻¹) (drop L), hD, ha, hb, hs]

namespace Kit

private lemma orient_invertible (s : Side) : (orient (p := p) s).IsInvertible := by
  cases s
  · exact symplectic_one.isInvertible
  · exact multiplies_rev.isInvertible (neg_ne_zero.mpr one_ne_zero)

private lemma orient_multiplies (s : Side) : (orient (p := p) s).Multiplies (s.time 1) := by
  cases s
  · exact symplectic_one.multiplies
  · exact multiplies_rev

variable {r : ℕ} [NeZero p] (K : Kit p r)

private def Slot.left {K : Kit p r} (q : K.Slot) : RowEnd p :=
  orient q.side * q.before K.m * q.half.base

private def right (s : Side) (B : RowEnd p) : RowEnd p :=
  (K.mode s).base.inverse * (orient s * B)

/-- Transfer to the edge's inner end. -/
private def innerMap (t : Tape r) (e : Edge) : RowEnd p :=
  orient e.side * (K.slot t e).before K.m * K.previous t e * orient e.side

private lemma innerMap_row (t e x) :
    (K.plan.full K.m t e e.side x).1 = K.innerMap t e x := by
  simp only [K.row_near, innerMap, mul_apply_eq_comp]

private lemma innerMap_multiplies (t e) : ∃ c, (K.innerMap t e).Multiplies c :=
  let q := K.slot t e
  let h := orient_multiplies (p := p) e.side
  let h1 := (K.valid q.side).multiplies_pre K.pos q.letter q.phase.castSucc
  let n := e.i / K.T.P
  let h2 := (K.valid e.side).multiplies_cycle n (K.multiplier t e.side n)
  ⟨_, ((h.mul h1).mul h2).mul h⟩

private lemma innerMap_factor (t e B) :
    ∃ g : Fin p → ℝ,
      K.innerMap t e * B =
        (K.slot t e).left *
          diag (fun i => (K.mode e.side).rate i ^ (e.i / K.T.P)) g *
          K.right e.side B := by
  let n := e.i / K.T.P
  refine ⟨fun i => K.multiplier t e.side n / (K.mode e.side).rate i ^ n, ?_⟩
  simp only [innerMap, Slot.left, Slot.half, K.slot_side,
    previous, cycles, HalfModes.cycle, right, n, mul_assoc]

private lemma Slot.left_invertible {K : Kit p r} (q : K.Slot) :
    q.left.IsInvertible :=
  let h := K.valid q.side
  ((orient_invertible q.side).comp (h.isInvertible_pre K.pos q.letter q.phase.castSucc)).comp
    h.isInvertible_base

variable {y v : SiteRow (Fin p)} (hv : K.plan.frame y v)
include hv

private lemma right_invertible (s) {u} (hu : |u| ≤ 1) :
    (K.right s (K.arc y v u)).topLeft.IsInvertible :=
  (K.frame_arc hv s hu).leading.invertible

private lemma right_bound (s) :
    ∃ b, ∀ u : ℝ, |u| ≤ 1 →
      ‖(K.right s (K.arc y v u)).topLeft.inverse‖ ≤ b := by
  have hc : Continuous (fun u => (K.right s (K.arc y v u)).topLeft) :=
    continuous_topLeft.comp (continuous_const.mul
      (continuous_const.mul (K.continuous_arc y v)))
  simp only [abs_le, ← mem_Icc]
  refine isCompact_Icc.exists_bound_of_continuousOn fun u hu => ?_
  exact (((K.right_invertible hv s (abs_le.mpr hu)).contDiffAt_map_inverse
    (n := 0)).continuousAt.comp (x := u) hc.continuousAt).continuousWithinAt

private lemma source_columns (hd : d ≤ 3) (w : Song r) (u) :
    Columns (h w.c) (K.source (d := d) w y v u) (K.arc y v u) := by
  rintro ⟨(_ | _ | _ | _), hi⟩
  · dsimp only
    rw [dite_eq_left (NeZero.pos _), pow_zero, one_smul]
    exact (K.arc_zero hv u).symm
  · dsimp only
    have h1 : (⟨1, K.hp⟩ : Fin p) = 1 := Fin.ext (Nat.mod_eq_of_lt K.hp).symm
    rw [dite_eq_left (show 1 < p from K.hp), h1, K.arc_one hv, pow_one]
    rfl
  · change h w.c ^ 2 • K.plan.z y v u =
      if h2 : 2 < p then _ else _
    rw [K.z_eq]
    split
    · rename_i hp
      have h2 : (⟨2, hp⟩ : Fin p) = 2 := Fin.ext (Nat.mod_eq_of_lt hp).symm
      rw [← h2]
    · rw [smul_zero]
  · omega

omit [NeZero p] hv in
private lemma inner_surjective : Function.Surjective (fun e : Edge => e.enc e.side)
  | .ofNat n => ⟨⟨.future, n⟩, rfl⟩
  | .negSucc n => ⟨⟨.past, n + 1⟩, rfl⟩

lemma poised (hd : d ≤ 3) :
    ∃ C : ℝ, ∀ w : Song r, w.toTheme = K.T →
      ∀ u : ℝ, |u| ≤ 1 → ∀ i,
        Poised ((K.plan.play d K.m w y v u).y i) (C * w.L i ^ K.η) := by
  obtain ⟨a, ha⟩ := Finite.exists_le fun q : K.Slot => ‖drop q.left‖
  obtain ⟨b', hb'⟩ := Classical.axiomOfChoice (K.right_bound hv)
  obtain ⟨b, hb⟩ := Finite.exists_le b'
  refine ⟨b * diagBound p * a, ?_⟩
  intro w hw u hu i
  obtain ⟨e, he⟩ := inner_surjective i
  let B := K.innerMap w.tape e * K.arc y v u
  have cols : Columns (h w.c) ((K.plan.play d K.m w y v u).y i) B :=
    (K.source_columns hv hd w u).act _ (fun j => by
      rw [← he, K.play_row K.accept, K.innerMap_row])
  obtain ⟨c, hc⟩ : ∃ c, B.Multiplies c := by
    obtain ⟨_, h⟩ := K.innerMap_multiplies w.tape e
    exact ⟨_, h.mul (K.central_arc hv hu).symplectic.multiplies⟩
  let S := w.L i ^ (K.η / 4)
  have hs : 1 ≤ S := Real.one_le_rpow (w.one_le_L _) (by have := K.η_pos; positivity)
  have hs' : (h w.c)⁻¹ ≤ S := by
    simpa only [pow_zero, inv_one, mul_one] using K.loss hw i (Nat.zero_le _) e.side 0
  obtain ⟨g, hg⟩ := K.innerMap_factor w.tape e (K.arc y v u)
  change B = _ at hg
  rw [hg] at cols hc
  have hpow : S ^ 4 = w.L i ^ K.η := by
    unfold S
    rw [← Real.rpow_mul_natCast (w.L_pos i).le]
    norm_num
  rw [← hpow]
  let q := K.slot w.tape e
  have hf (j) := pow_pos ((K.valid e.side).rate_pos j) (e.i / K.T.P)
  refine cols.spectral hd (h_pos _) hs hs' hc q.left_invertible
    (K.right_invertible hv _ hu) (ha q) ((hb' _ _ hu).trans (hb _)) hf ?_
  intro j
  have hn : e.i / K.T.P ≤ i.natAbs := by
    rw [← he]; exact (Nat.div_le_self ..).trans (e.le_natAbs_enc _)
  have h1 : 1 ≤ (h w.c)⁻¹ := (one_le_inv₀ (h_pos _)).mpr (h_le _)
  exact (le_mul_of_one_le_left (inv_pos.mpr (hf j)).le h1).trans
    (K.loss hw i hn e.side j)

end Kit
end OAI.MathematicalPhysics.NewtonianGravity.One.Layout
