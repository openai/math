module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Bands.Score
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Bands.Prefix.Prefix
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Bands.Collision.Collision

/-!
# Local digit earning certificate

For a given round (observing one particular difference), choose a place
over a prime p in the pool. In each lane we charge against a potential.
This starts at the point score of that lane and ends at zero
when all k digit layers are recorded. It depends only on the digit counts
in the lane.

Pay for a forward-axis record of the next digit, at fixed distance α.
The local through-cost is bounded above by α log p minus the drop in
potential. The bound applies regardless of what other letters are recorded
already, given that tags and earlier records persist as required.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Bands

open NumberField H MeasureTheory Filter Prefix
open Real (exp log)

variable {K : Type} [Field K] [NumberField K] [Places K]

public abbrev Slot.Tag (u : Slot K) {A : Type} (X : Stock K A) (e : Axis) (x : A → 𝓞 K) : Prop :=
  X.Tagged e u.color.toAlgHom u.band u.m x

namespace Round

variable [IsGalois ℚ K] (r : Round K) {I : Type}

@[expose] public section

structure Pair (e : Axis) {A : Type} (X : Stock K A) (x y : A → 𝓞 K) : Prop where
  incoming : r.u.Tag X e x
  prior (t) : t ∈ r.s → (r.L t).Tag X e y

omit [IsGalois ℚ K] in
lemma Pair.continues {r : Round K} {e : Axis} {A} {X Y : Stock K A} {x y}
    (p : r.Pair e X x y) (s : X.Continues e Y) : r.Pair e Y x y :=
  ⟨p.incoming.continues s, fun t m => (p.prior t m).continues s⟩

structure Certificate (p : Nat.Primes) (v : FPlace K) (e : Axis)
    (b : Module.Basis I ℤ (𝓞 K)) (φ : (I → ℕ) → ℝ) : Prop where
  start : φ 0 = r.point v
  stop : φ (fun _ => r.k) = 0
  fee {A} {X : Stock K A} {x y n j n'} : r.Pair e X x y → Opened p b e X (y-x) n →
    Step n j n' →
    X.through (some (.full v))
        {Obs.record (r.α p • e.val).place (letter p b (y-x) j (n j))} ≤
      r.α p * log p + φ n' - φ n

end

variable {r} {v : FPlace K} {e : Axis}

section
variable {A} {X : Stock K A} {y : A → 𝓞 K} {P : Page} (h : r.Valid)
  (prior : ∀ t ∈ r.s, (r.L t).Tag X e y)
  (ur : v.ramificationIdx ℚ = 1)
include h prior ur

lemma band (j : ℕ) {i : Band} {base : ℝ} (ri : base ∈ i.range) :
    ∃ w : Band, base ∈ w.range ∧ w.Inside i ∧
      ∀ w' : Band, w'.sub w →
        algebraMap _ _ (Ink.xi v.p (-j)) ^ r.hit v j base ∣
          Twist.unscrew (hue_unram ur r.u.color.toAlgHom)
            ((X.alg v).twistProj P (w'.cell e) ((X.mic v).readK y)) := by
  unfold hit
  by_cases hz : r.L.part r.s (r.want v j) (base / v.p ^ j) = 0
  · obtain ⟨w, a, b⟩ := Band.exists_mem_inside ri
    exact ⟨w, a, b, fun _ _ => by rw [hz, pow_zero]; exact one_dvd _⟩
  obtain ⟨t, m, want', rt, eq⟩ := Plan.unique h.spaced hz
  let b := (r.L t).band.up (pow_pos (Ink.p_pos v.p) j)
  have rb : base ∈ b.range := (Band.mem_up _).mpr rt
  obtain ⟨a, lo, ar⟩ := exists_between (max_lt ri.1 rb.1)
  obtain ⟨d, rd, hi⟩ := exists_between (lt_min ri.2 rb.2)
  obtain ⟨ia, ba⟩ := max_lt_iff.mp lo
  obtain ⟨di, db⟩ := lt_min_iff.mp hi
  rw [eq]
  refine ⟨⟨a, d, i.pos.trans ia, ar.trans rd⟩, ⟨ar, rd⟩, ⟨ia, di⟩, fun w hw => ?_⟩
  have color : v.frobOver ℚ ^ j * (r.L t).color = r.u.color := by
    rw [← want', want, mul_inv_cancel_left]
  exact (prior t m).echo ur j (fun x => DFunLike.congr_fun color x)
    (show w.Inside b from ⟨ba.trans_le hw.1, hw.2.trans_lt db⟩)

lemma many (J : Finset ℕ+) {i : Band} {base : ℝ} (ri : base ∈ i.range) :
    ∃ w : Band, base ∈ w.range ∧ w.Inside i ∧
      ∀ j ∈ J, algebraMap _ _ (Ink.xi v.p (-(j:ℤ))) ^ r.hit v j base ∣
        Twist.unscrew (hue_unram ur r.u.color.toAlgHom)
          ((X.alg v).twistProj P (w.cell e) ((X.mic v).readK y)) := by
  induction J using Finset.induction_on generalizing i with
  | empty =>
    obtain ⟨w, a, b⟩ := Band.exists_mem_inside ri
    exact ⟨w, a, b, fun _ m => (Finset.notMem_empty _ m).elim⟩
  | @insert j J _ ih =>
    obtain ⟨z, rz, zi, d⟩ := band h (P := P) prior ur j ri
    obtain ⟨w, rw', wz, ds⟩ := ih rz
    refine ⟨w, rw', wz.trans zi, fun l m => ?_⟩
    rcases Finset.mem_insert.mp m with rfl | m
    · exact d w ⟨wz.1.le, wz.2.le⟩
    · exact ds l m

end

/-! ## Potential -/

variable (r v)
open Collision

def fill (x : (↥r.u.powers) → ℕ) (j : ℕ+) :=
  if m : j ∈ r.u.powers then x ⟨j, m⟩ else 0

def loads (w : ℝ) : ℕ+ → ℕ :=
  r.fill fun j => r.hit v j.val w

lemma loads_eq (w : ℝ) {j} (m : j ∈ r.u.powers) : r.loads v w j = r.hit v j w :=
  _root_.dite_eq_left m

lemma span (w : ℝ) : r.u.m * ∑ j ∈ r.u.powers, r.loads v w j ≤ r.k := by
  rw [Finset.sum_congr rfl (fun _ m => r.loads_eq v w m)]
  exact Nat.mul_le_mul_left _ (r.hit_bound ..)

def depth := max (r.k * log v.p) (r.α v.p * r.u.band.b)

variable {v} (ur : v.ramificationIdx ℚ = 1)

def condition (m : ℕ+ → ℕ) := J (hue_unram ur r.u.color.toAlgHom) r.u.m r.u.powers m

variable (b : Module.Basis I ℤ (𝓞 K))

open Classical in
/-- Remaining density to be earned. -/
def rem (n : I → ℕ) (w : ℝ) :=
  if w ∈ r.u.band.range then
    Ink.len (mat v.p b (r.depth v) n) (r.condition ur (r.loads v w))
  else 0

lemma measurable_rem (n) : Measurable (r.rem ur b n) := by
  unfold rem
  apply Measurable.ite measurableSet_Ioo _ measurable_const
  exact (measurable_of_countable
    (fun x => Ink.len (mat v.p b (r.depth v) n) (r.condition ur (r.fill x)))).comp
    (_root_.Measurable.of_eval (fun _ => r.measurable_hit v _))

lemma rem_start (w) :
    r.rem ur b 0 w = ∑ j ∈ r.u.powers, r.price v j w := by
  unfold rem
  split
  · rename_i m
    rw [mat_zero, condition, colength, Nat.cast_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    simp [Round.price, Slot.part, m, r.loads_eq v w hj]
  · rename_i m
    exact (Finset.sum_eq_zero (fun _ _ => outside _ _ _ m)).symm

lemma rem_stop (w) : r.rem ur b (fun _ => r.k) w = 0 := by
  unfold rem
  split
  · rw [mat_const]
    exact Ink.len_zero (contains _ (r.span v w) (le_max_left ..))
  · rfl

lemma integrable_rem (n) (e : Axis) :
    Integrable (fun q => r.rem ur b n (horizontal e q)) (r.shell v.p e).μ := by
  have h := integrable_finsetSum r.u.powers (fun j _ => r.integrable v e j)
  refine h.mono' ((r.measurable_rem ur b n).comp (by fun_prop)).aestronglyMeasurable
    (.of_forall fun q => ?_)
  rw [← r.rem_start ur b]
  unfold rem
  split
  · rw [Real.norm_of_nonneg (Ink.len_nonneg ..), mat_zero]
    exact Ink.len_le_top _ (thin _)
  · simp

/-! ## Incremental budget -/

variable {r b}

lemma saving (h : r.Valid) {A} {X : Stock K A} {x y} (pair : r.Pair e X x y)
    {n j n'} (h₀ : Opened v.p b e X (y-x) n) (step : Step n j n')
    (P : Page) (q : Plane) :
    ∃ o : Etch v.p (𝓞 K), o.Pass P q ((X.mic v).comp (y-x)) ∧
      Ink.len (o.kernel q) ((row v.p b j (n j+1)).ker (pitch (r.α v.p • e.val) q)) ≤
        (pitch (r.α v.p • e.val) q)⁺ + r.rem ur b n' (horizontal e q) -
          r.rem ur b n (horizontal e q) := by
  rw [pitch_smul, pitch_axis]
  unfold rem
  split
  next m =>
    -- Interaction: echo factors and incoming tag
    let w := horizontal e q
    obtain ⟨B, mB, hi, ds⟩ := many h (P := P) pair.prior ur r.u.powers m
    obtain ⟨o, pass, val⟩ := test (hue_unram ur r.u.color.toAlgHom) (X.mic v)
      (s := r.u.powers) (n := r.loads v w) (old := y)
      (Band.mem_cell.mpr mB) ((pair.incoming v P B hi).unscrew _)
      (fun j hj => by rw [r.loads_eq v w hj]; exact ds j hj)
    refine ⟨(etch v.p b (r.depth v) n).concat o, ?_, ?_⟩
    · rw [Tests.pass_concat]
      exact ⟨h₀.pass (r.u.band.pos.trans m.1) _, pass⟩
    rw [Tests.kernel_concat, kernel, val]
    have hz : r.α v.p * w ≤ r.depth v :=
      le_max_of_le_right (mul_le_mul_of_nonneg_left m.2.le (r.α_pos v.p).le)
    exact deduct step hz (thin _) (covers _ (h.fits v.p m))
  -- No interaction
  rcases lt_or_ge 0 (horizontal e q) with hm|hm
  · refine ⟨etch v.p b (r.α v.p * horizontal e q) n, h₀.pass hm _, ?_⟩
    rw [kernel, row, DRow.ker_linear, add_zero, sub_zero]
    exact coordinate le_rfl
  · have hz := mul_nonpos_of_nonneg_of_nonpos (r.α_pos v.p).le hm
    refine ⟨Tests.empty, Tests.pass_empty, ?_⟩
    simp [row, DRow.ker_linear, Ink.panel_nonpos hz]

include ur in
public theorem certificate (h : r.Valid) (e : Axis) (b : Module.Basis I ℤ (𝓞 K)) :
    ∃ φ, r.Certificate v.p v e b φ := by
  let s := r.shell v.p e
  let u := r.α v.p • e.val
  have hp := (s.integrable_pitch u).pos_part
  have hr n := r.integrable_rem ur b n e
  refine ⟨fun n => ∫ q, r.rem ur b n (horizontal e q) ∂s.μ, ?_, ?_, ?_⟩
  · simp_rw [rem_start]
    rw [integral_finsetSum _ (fun j _ => r.integrable v e j)]
    exact Finset.sum_congr rfl fun j _ => r.score_eq v e j
  · simp [rem_stop]
  · intro A X x y n j n' pair ho step
    have fee := through_letter b v X (y-x) j (n j) default s u
      ((hp.add (hr n')).sub (hr n)) (saving ur h pair ho step default)
    rw [integral_sub' (hp.add (hr n')) (hr n), integral_add' hp (hr n'),
      s.integral_pitch_pos, show ‖u‖ = r.α v.p from by
        rw [norm_smul, e.prop, mul_one, Real.norm_of_nonneg (r.α_pos v.p).le]] at fee
    rw [mul_comm]
    exact fee

end Round
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Bands
