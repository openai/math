module

public import OAI.MathematicalPhysics.NewtonianGravity.Four.Streams.Figures
import OAI.MathematicalPhysics.NewtonianGravity.Four.Lifetime
import OAI.MathematicalPhysics.NewtonianGravity.Four.Flow
import OAI.MathematicalPhysics.NewtonianGravity.One.Rates.Clock
import OAI.MathematicalPhysics.NewtonianGravity.FlowBasic

@[expose] public section

namespace OAI.MathematicalPhysics.NewtonianGravity.Four.Streams

open Set Filter Topology
noncomputable section

variable {o : Oracle}

/-- Reduce the error `f` to the error `g`, computably mapping
approximants backwards. -/
def Shorter {α β : Type} [Rep α] [Rep β] (o : Oracle) (f : α → ℝ) (g : β → ℝ) : Prop :=
  ∃ (K : ℝ) (φ : β → α), 0 ≤ K ∧ Comp o φ ∧ ∀ b, f (φ b) ≤ K * g b

def Compares {α β : Type} [Rep α] [Rep β] (o : Oracle) (f : α → ℝ) (g : β → ℝ) : Prop :=
  Shorter o f g ∧ Shorter o g f

abbrev Below (x : ℝ) := {q : ℚ // q < x}
def gap (x : ℝ) (q : Below x) : ℝ := x - q.val

section
variable {α β γ : Type} [Rep α] [Rep β] [Rep γ] {f : α → ℝ} {g : β → ℝ} {e : γ → ℝ}
  {x y : ℝ}

private lemma Shorter.trans (h : Shorter o f g) (j : Shorter o g e) : Shorter o f e := by
  obtain ⟨K, φ, k, c, p⟩ := h
  obtain ⟨L, ψ, l, d, q⟩ := j
  refine ⟨_, _, mul_nonneg k l, c.comp d, fun i => ?_⟩
  rw [mul_assoc]
  exact (p _).trans (mul_le_mul_of_nonneg_left (q i) k)

private lemma Shorter.le {φ : β → α} (c : Comp o φ) (h : ∀ i, f (φ i) ≤ g i) : Shorter o f g :=
  ⟨_, _, zero_le_one, c, fun i => (h i).trans_eq (one_mul _).symm⟩

private lemma Shorter.nat (h : Shorter o f g) (hn : ∀ i, 0 ≤ g i) :
    ∃ (K : ℕ) (φ : β → α), Comp o φ ∧ ∀ b, f (φ b) ≤ K * g b := by
  obtain ⟨K, φ, -, c, p⟩ := h
  obtain ⟨M, hM⟩ := exists_nat_ge K
  exact ⟨M, φ, c, fun i => (p i).trans (mul_le_mul_of_nonneg_right hM (hn i))⟩

private lemma Shorter.sol (h : Shorter o (gap x) (gap y)) : SolLE o x y := by
  obtain ⟨K, φ, c, p⟩ := h.nat fun q => sub_nonneg.mpr q.2.le
  exact ⟨K, fun q => (φ q).1, by effective, fun q => ⟨(φ q).2, p q⟩⟩

lemma Compares.trans (h : Compares o f g) (j : Compares o g e) : Compares o f e :=
  ⟨h.1.trans j.1, j.2.trans h.2⟩

lemma Compares.sol (h : Compares o (gap x) (gap y)) : Sol o x y := ⟨h.1.sol, h.2.sol⟩
end

/-- A baseline error, `2^{-i}`. -/
def tiny (i : ℕ) : ℝ := bill (Real.log 2) i

private lemma tiny_pos (i) : 0 < tiny i := Real.exp_pos _

private lemma tiny_tendsto : Tendsto tiny atTop (𝓝 0) := by
  unfold tiny
  simp_rw [Frame.bill_nat]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

private lemma tiny_anti : Antitone tiny :=
  fun _ _ h => bill_anti Frame.log_pos (Nat.cast_le.mpr h)

private lemma tiny_cost (i : ℕ) : cost (fun t => bill (Real.log 2) t) i = tiny i * 2 := by
  simp_rw [cost, tiny, Frame.bill_nat, pow_add, tsum_mul_left, ← one_div, tsum_geometric_two]

@[local effective] private lemma tiny_comp : Comp o tiny := by
  unfold tiny
  simp_rw [Frame.bill_nat]
  effective
  exact fun _ => two_ne_zero

private lemma tiny_small (K : ℝ) {ε : ℝ} (hp : 0 < ε) : ∃ i, K * tiny i < ε :=
  ((tiny_tendsto.const_mul K).eventually (gt_mem_nhds (by rwa [mul_zero]))).exists

private lemma shorter_tiny {x : ℝ} : Shorter o (gap x) tiny ↔ Comp o x := by
  constructor
  · intro h
    obtain ⟨K, φ, c, p⟩ := h.nat fun _ => (tiny_pos _).le
    suffices Comp o (fun _ : ℕ => x) from this.app (Comp.nat_val 0)
    refine Comp.of_error (s := fun _ i => (φ i).1) (e := fun _ i => K * tiny i)
      (by effective) (by effective) (fun _ i => ?_) (fun _ _ => tiny_small _)
    rw [abs_of_pos (sub_pos.mpr (φ i).2)]
    exact p i
  · intro h
    have test : Comp o (fun i (q : ℚ) => x - tiny i < q ∧ (q : ℝ) < x) := by effective
    obtain ⟨φ, c, p⟩ := test.search fun i => exists_rat_btwn (sub_lt_self _ (tiny_pos i))
    exact Shorter.le (φ := fun i => ⟨φ i, (p i).2⟩) (by effective)
      (fun i => (sub_lt_comm.mp (p i).1).le)

private lemma start_above {x b : ℝ} (cx : Comp o (lower x)) (h : b < x) :
    ∃ a : ℕ → ℚ, Comp o a ∧ Monotone a ∧ (∀ i, (a i : ℝ) ∈ Ico b x) ∧
      Tendsto (fun i => (a i : ℝ)) atTop (𝓝 x) := by
  obtain ⟨f, cf, mf, hf, tf⟩ := cx.approx_lower'
  obtain ⟨n, hn⟩ := eventually_atTop.1 (tf.eventually (lt_mem_nhds h))
  exact ⟨fun i => f (i+n), by effective, fun _ _ h => mf (Nat.add_le_add_right h _),
    fun _ => ⟨(hn _ (Nat.le_add_left ..)).le, hf _⟩, tf.comp (tendsto_add_atTop_nat n)⟩

/-! ## Lifetime, block and slot tails -/

section
open One.Rates

variable {N d : ℕ} {m : Mass (Fin N)} {x : Phase (Fin N) d} {s : Side} {b : ℝ} {S t : ℕ → ℝ}

-- Compare lifetime gaps with the weight tails.
-- We use a computable sequence of positive rational surviving
-- times (or zero) at or beyond the first cut and tending to lifetime.
private lemma blocks (cm : Comp o m) (cx : Comp o x)
    (h : Reads m s x b S t) (hs : Summable (One.Rates.weight b S)) :
    Compares o (gap ((m.vf d).life s x).toReal) (cost (One.Rates.weight b S)) := by
  let T := ((m.vf d).life s x).toReal
  have fin := h.finite_iff.mpr hs
  have pos : 0 < T := ENNReal.toReal_pos ((m.vf d).life_pos s h.ordinary).ne' fin
  have left : Comp o (lower T) := Comp.lower_life_real cm cx fin
  obtain ⟨a, ca, -, ha, ta⟩ := start_above left (max_lt pos (h.cut_lt fin 0))
  have live (i) : (a i : ℝ) ∈ Ico 0 T := ⟨(le_max_left ..).trans (ha i).1, (ha i).2⟩
  let D i := m.endDiam s x (a i)
  have cd : Comp o D := by
    unfold D Mass.endDiam
    effective
    exact fun i => ((m.vf d).time_mem_times_of_finite fin (live i).1).mpr (live i).2
  constructor
  · -- Outrun a given block, by seeing large diameter.
    have td : Tendsto D atTop atTop := by
      refine h.tendsto_diam.comp ?_
      rw [VF.endFilter, endFilter, ite_eq_right fin]
      exact tendsto_nhdsWithin_iff.mpr ⟨ta, Eventually.of_forall fun i => (ha i).2⟩
    obtain ⟨M, -, after⟩ := h.after_block
    have test : Comp o (fun j i : ℕ => (M : ℝ)^j < D i) := by effective
    obtain ⟨φ, c, p⟩ := test.search fun _ => (td.eventually (eventually_gt_atTop _)).exists
    obtain ⟨K, hk, hi⟩ := h.tail_upper hs
    refine ⟨K, fun j => ⟨a (φ j), (ha _).2⟩, hk.le, by effective, fun j => ?_⟩
    have aft := after j _ ((le_max_right ..).trans (ha (φ j)).1) (p j)
    exact (sub_le_sub_left aft _).trans (hi j)
  · -- From an approximation, read a diameter to bound block index.
    obtain ⟨n, before⟩ := eventually_atTop.mp (h.before_block hs)
    have test : Comp o (fun (q : Below T) (z : ℕ × ℕ) =>
        (q.1 : ℝ) < a z.1 ∧ n ≤ z.2 ∧ D z.1 < z.2) := by effective
    obtain ⟨φ, c, p⟩ := test.search (by
      intro q
      obtain ⟨i, hi⟩ := (ta.eventually (lt_mem_nhds q.2)).exists
      obtain ⟨j, hj⟩ := exists_nat_gt (D i)
      exact ⟨(i, max n j), hi, le_max_left .., hj.trans_le (Nat.cast_le.mpr (le_max_right ..))⟩)
    obtain ⟨r, hr, lo⟩ := h.lower
    refine ⟨r⁻¹, fun q => (φ q).2, inv_nonneg.mpr hr.le, by effective, fun q => ?_⟩
    rw [le_inv_mul_iff₀ hr]
    obtain ⟨hiq, hj, low⟩ := p q
    have bef := hiq.le.trans (before _ hj _ (live _) low)
    exact (h.tail_lower hs lo _).trans (sub_le_sub_left bef _)

end

variable {N d : ℕ} {m : Mass (Fin N)} {x : Phase (Fin N) d} {s : Side} {time : ℕ → ℝ}
variable {a b : ℝ} {F : Frame .expl a b}

namespace Frame

def tail (P : Track) := cost (due P (Real.log 2))

private lemma tail_succ (P : Track) (t) :
    tail P (t+1) = ∑' i, bill (Real.log 2) (P.finish (t+i)) := by
  simp only [tail, cost, Nat.add_right_comm _ 1, due_succ]

private lemma base_comp : Comp o F.base := by unfold base; effective

/-- Comparing lifetime errors with *slot* tails. -/
lemma Valid.life (cm : Comp o m) (cx : Comp o x)
    {P : Track} (h : F.Valid P) (hd : Summable (due P (Real.log 2)))
    (obs : One.Rates.Reads m s x 1 (F.signed P) time) :
    Compares o (gap ((m.vf d).life s x).toReal) (tail P) := by
  have hs := (h.affordable log_pos hd).summable
  refine (blocks cm cx obs (by rw [price_eq]; exact hs)).trans ?_
  rw [price_eq]
  exact ⟨⟨_, F.base, F.factor_nonneg _, base_comp, fun _ => (h.bound log_pos hd _).total⟩,
    Shorter.le Comp.id (h.due_le hs)⟩
end Frame

/-! ## Solovay equivalence via pulses -/

/-- Effective modulus for a sequence tending to infinity.
We won't require the sequence itself to be available. -/
def Fast (o : Oracle) (l : ℕ → ℕ) : Prop :=
  ∃ f : ℕ → ℕ, Comp o f ∧ ∀ i j, f i ≤ j → i ≤ l j

lemma Fast.mono {l} {v : Oracle} (h : Fast o l) (ho : Comp v o) : Fast v l :=
  let ⟨_, c, p⟩ := h; ⟨_, c.mono ho, p⟩

/-- Round requests upwards to powers of two (allow zero). -/
private lemma round_up {d : ℕ → ℚ} (cd : Comp o d) (hd : ∀ i, d i ∈ Icc 0 1) :
    ∃ w : ℕ → ℕ, Comp o w ∧ ∀ i,
      d i ≤ weight (w i) ∧ weight (w i) ≤ 2 * (d i : ℝ) := by
  let amt (n : ℕ) : ℚ := if n = 0 then 0 else (2:ℚ)⁻¹ ^ (n-1)
  have cw (n) : (amt n : ℝ) = weight n := by
    cases n with
    | zero => exact Rat.cast_zero
    | succ n =>
      rw [show amt (n+1) = (2:ℚ)⁻¹ ^ n from rfl, weight]
      push_cast; rfl
  have test : Comp o (fun i n => d i ≤ amt n ∧ amt n ≤ 2 * d i) := by
    dsimp [amt]
    effective
  obtain ⟨w, cw', hw⟩ := test.search (by
    intro i
    rcases (hd i).1.eq_or_lt with he | hp
    · exact ⟨0, by rw [← he, mul_zero]; exact ⟨le_rfl, le_rfl⟩⟩
    obtain ⟨n, h1, h2⟩ := exists_nat_pow_near_of_lt_one (y := 2⁻¹)
      hp (hd i).2 (by norm_num) (by norm_num)
    rw [pow_succ, ← div_eq_mul_inv, div_lt_iff₀' (by norm_num)] at h1
    exact ⟨n+1, h2, h1.le⟩)
  refine ⟨w, cw', fun i => ?_⟩
  rw [← cw]
  exact_mod_cast hw i

variable {α : ℝ} {w k : ℕ → ℕ}

private lemma increments {q : ℕ → ℚ} (cq : Comp o q) (mq : Monotone q)
    (hq : ∀ i, (q i : ℝ) ∈ Ico (α-1) α)
    (tq : Tendsto (fun i => (q i : ℝ)) atTop (𝓝 α)) :
    ∃ w : ℕ → ℕ, Comp o w ∧ (Summable fun i => weight (w i)) ∧
      ∀ j, cost (fun i => weight (w i)) j ∈ Icc (α - q j) (2 * (α - q j)) := by
  let d i := q (i+1) - q i
  have dn (i) : 0 ≤ d i := sub_nonneg.mpr (mq i.le_succ)
  obtain ⟨w, cw, hw⟩ := round_up (o := o) (d := d) (by unfold d; effective)
    (fun i => ⟨dn i, Rat.cast_le (K := ℝ) |>.mp (by
      rw [Rat.cast_one, show d i = _ - _ from rfl, Rat.cast_sub, sub_le_comm]
      exact (sub_le_sub_right (hq _).2.le _).trans (hq _).1)⟩)
  have telesc (n) : ∑ i ∈ Finset.range n, (d i : ℝ) = q n - (q 0 : ℝ) := by
    simp_rw [d, Rat.cast_sub]
    exact Finset.sum_range_sub (fun i => (q i : ℝ)) n
  have hd : HasSum (fun i => (d i : ℝ)) (α - q 0) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun i => Rat.cast_nonneg.mpr (dn i))]
    simp_rw [telesc]
    exact tq.sub_const _
  have sw := (hd.summable.mul_left 2).of_nonneg_of_le
    (fun _ => weight_nonneg _) (fun i => (hw i).2)
  refine ⟨w, cw, sw, fun j => ?_⟩
  have hj := (hasSum_nat_add_iff' j).mpr hd
  rw [telesc, sub_sub_sub_cancel_right] at hj
  simp_rw [Nat.add_comm _ j] at hj
  have sum := (summable_cost sw j).hasSum
  exact ⟨hasSum_le (fun i => (hw _).1) hj sum, hasSum_le (fun i => (hw _).2) sum (hj.mul_left 2)⟩

/-- Pulse requests to encode a Solovay class via slot dues.

The reference oracle for the comparisons can be any larger oracle as
long as the clock has an effective modulus there. Neither the clock
nor even the slot dues have to be computable there. -/
lemma pulse_requests (F : Frame .expl a b) (cα : Comp o (lower α)) :
    ∃ w : ℕ → ℕ, Comp o w ∧ (Summable fun i => weight (w i)) ∧
      ∀ {v : Oracle} {k}, Comp v o → Clock k → Fast v k →
        Compares v (Frame.tail (F.pulse (emit k w))) (gap α) := by
  obtain ⟨q, cq, mq, hq, tq⟩ := start_above cα (sub_lt_self _ one_pos)
  obtain ⟨w, cw, sw, tails⟩ := increments cq mq hq tq
  refine ⟨w, cw, sw, ?_⟩
  rintro v k c h ⟨f, cf, fast⟩
  have cv := cq.mono c
  let w' := emit k w
  have se : Summable (fun t => weight (w' t)) := (h.hasSum_emit sw).summable
  have tail (t) : cost (fun i => weight (w' i)) t = cost (fun i => weight (w i)) (k t) :=
    h.tail_emit sw t
  have anti := cost_anti sw (fun _ => weight_nonneg _)
  constructor
  · -- To use an approximation, advance far enough in the clock
    -- that the request tail (plus ticket overhead) is small.
    have test : Comp v (fun (p : Below α) i => (p.1 : ℝ) < q i - tiny i) := by effective
    obtain ⟨g, cg, hit⟩ := test.search (fun p =>
      ((tq.sub tiny_tendsto).eventually (lt_mem_nhds (by rw [sub_zero]; exact p.2))).exists)
    refine ⟨2, fun p => f (g p) + 1, zero_le_two, by effective, fun p => ?_⟩
    let i := g p
    let t := f i
    have overtakes : i ≤ k t := fast i t le_rfl
    rw [Frame.tail_succ]
    refine (F.pulse_bound se t).total.trans ?_
    rw [tail, tiny_cost]
    refine (add_le_add
      (mul_le_mul_of_nonneg_right (tiny_anti (overtakes.trans (h.le t))) zero_le_two)
      ((anti overtakes).trans (tails i).2)).trans ?_
    unfold gap
    linear_combination 2 * (hit p).le
  · -- To approximate from a slot index, use the same index in
    -- the approximation; the clock can be no faster.
    refine Shorter.le (φ := fun t => ⟨q t, (hq t).2⟩) (by effective) (fun t => ?_)
    exact (((tails t).1.trans (anti (h.le t))).trans_eq (tail t).symm).trans (F.pulse_pay se t)

/-! ## Withdrawal tracks

The lifetime computes a modulus for withdrawal targets tending
to infinity (with all clock repetitions), and vice versa. This
information is just a modulus for the levels themselves, even
on the original timeline before slowing down.
-/

variable {l : ℕ → ℕ}

lemma Fast.pred (h : Fast o k) : Fast o (fun t => k t - 1) := by
  obtain ⟨f, c, p⟩ := h
  exact ⟨fun i => f (i+1), by effective, fun _ _ ht =>
    Nat.le_sub_one_of_lt (p _ _ ht)⟩

/-- Invariant under slowdown. The subtle direction is how to
obtain *original* level moduli given only the clock and withdrawal
moduli, **not** the clock. -/
private lemma Clock.fast_target (hk : Clock k) (fk : Fast o k)
    (hl : Stair l) (cl : Comp o l) :
    Fast o (target (fun t => l (k t))) ↔ Fast o l := by
  obtain ⟨f, cf, hf⟩ := fk
  have h := hk.stretch hl
  constructor
  · -- Find enough high entries in the original sequence so that
    -- they're high on the whole persistence interval after slowdown.
    rintro ⟨g, cg, hg⟩
    -- Given i, test high level from n to max (f n) (g (f n)).
    -- Then from f n to this maximum the slowed sequence has
    -- high level too (clock ≥ n then; also count ≤ slot index).
    -- By target modulus g and persistence, this extends to
    -- the whole slowed tail, and hence the original tail
    -- starting at f n.
    have test : Comp o (fun i n => ∀ t ≤ max (f n) (g (f n)), n ≤ t → i ≤ l t) := by effective
    obtain ⟨φ, c, p⟩ := test.search (by
      intro i
      obtain ⟨n, hn⟩ := eventually_atTop.mp (hl.tendsto.eventually (eventually_ge_atTop i))
      exact ⟨n, fun t _ => hn t⟩)
    refine ⟨_, cf.comp c, fun i j hj => ?_⟩
    obtain ⟨s, -, rfl⟩ := hk.permanent j
    exact h.persist (le_max_left (f (φ i)) (g (f (φ i))))
      (fun t lo hi => p i _ ((hk.le t).trans hi) (hf _ _ lo))
      (fun t ht => hg _ _ ((le_max_right ..).trans ht)) s (hj.trans (hk.le s))
  · rintro ⟨g, cg, hg⟩
    refine ⟨_, cf.comp cg, fun i t ht => ?_⟩
    exact (hg i _ (hf _ _ ht.step)).trans
      ((h.target_level t).symm.trans_le (h.le _))

namespace Frame

variable {y : ℕ → ℝ}

private lemma ticket_comp : Comp o F.ticket := by
  have eq : F.ticket = fun t => if t = 0 then 0 else F.aim (t-1) := funext (by
    rintro (_|t) <;> rfl)
  rw [eq]
  unfold aim base
  effective

-- Tail control to modulus: tiny dues preclude withdrawals
-- targeting too far back. Conversely the modulus controls
-- tails by charging to late enough tickets.
private lemma revise_tiny (hl : Stair l) :
    Shorter o (tail (F.revise l y)) tiny ↔ Fast o (target l) := by
  constructor
  · intro h
    obtain ⟨K, g, cg, hg⟩ := h.nat (fun _ => (tiny_pos _).le)
    have ct : Comp o F.ticket := ticket_comp
    have test : Comp o (fun i j => K * tiny j < tiny (F.ticket i)) := by effective
    obtain ⟨φ, c, p⟩ := test.search fun _ => tiny_small _ (tiny_pos _)
    refine ⟨_, cg.comp c, fun i t ht => le_of_not_gt fun hlo => ?_⟩
    apply ((hg _).trans_lt (p i)).not_ge
    obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le ht.step
    have sum := summable_cost (F.revise_cost (y := y) hl _ log_pos).summable (g (φ i))
    refine le_trans ?_ (sum.le_tsum n (fun _ _ => bill_nonneg _ _))
    rw [← hn]
    exact tiny_anti (F.strict_ticket.monotone hlo.le)
  · rintro ⟨f, cf, hf⟩
    refine ⟨4, fun i => f i+1, by norm_num, by effective, fun i => ?_⟩
    rw [tail_succ]
    refine (F.revise_bound hl _ log_pos (hf i)).total.trans_eq ?_
    rw [tiny_cost]
    ring

/-- Lifetime information of a revisable sequence with levels
`l` stretched by a clock `k`. -/
lemma revise_life (cm : Comp o m) (cx : Comp o x)
    (hk : Clock k) (fk : Fast o k) (hl : Stair l) (cl : Comp o l)
    (hy : ∀ t, y t ∈ Icc a b)
    (obs : One.Rates.Reads m s x 1 (F.signed (F.revise (fun t => l (k t)) y)) time) :
    Comp o ((m.vf d).life s x).toReal ↔ Fast o l := by
  have h := hk.stretch hl
  have hcost := F.revise_cost (y := y) h _ log_pos
  have p := (F.revise_valid hy (by simp)).life cm cx hcost.summable obs
  rw [← shorter_tiny, ← hk.fast_target fk hl cl, ← F.revise_tiny (y := y) h]
  exact ⟨p.2.trans, p.1.trans⟩

end Frame

/-! ## Revisions for a prescribed degree

Use one priority process both to encode the degree (a c.e.
set) and to handle a limsup stream available from it. Make sure
it has an effective modulus in that degree.
-/

namespace Priority

variable {B : Oracle}

attribute [local effective] level_comp

/-- Given a limsup cut in the jump relative to a c.e. degree,
generate a revisable sequence with level-modulus information of
exactly that degree over B. -/
lemma degree_revisions {C : Oracle} {a b : ℚ} {r : ℝ}
    (h : Ce B C) (hr : r ∈ Icc (a : ℝ) b)
    (cr : Comp (jump (ojoin B C)) (upper r)) :
    ∃ (l : ℕ → ℕ) (y : ℕ → ℚ), Comp B l ∧ Comp B y ∧
      Revisions a b r l (fun t => y t) ∧
      ∀ {o : Oracle}, Comp o B → (Fast o l ↔ Comp o C) := by
  obtain ⟨z, cz, hz⟩ := exists_stream (a := a) (b := b) (l := fun _ : ℕ => a)
    (by effective) cr.const (fun _ => ⟨le_rfl, hr.2, hr.1⟩)
  -- Approximate both the stream and the prescribed oracle with
  -- modulus in the c.e. degree. This gives a modulus for the
  -- priority levels. Conversely, any such level-modulus suffices
  -- to find correct oracle answers.
  let g i := (z 0 i, C i)
  have : Comp (ojoin B C) C := Comp.ojoin_right
  obtain ⟨s, m, cs, cm, h⟩ := h.approx (g := g) (by unfold g; effective)
  let y t i := s i t
  have cy : Comp B y := by unfold y; effective
  have stable : Stable y g := fun i => eventually_atTop.mpr ⟨m i, h i⟩
  refine ⟨level y, _, by effective, by effective, stable.revisions Prod.fst (hz 0), ?_⟩
  intro o hb
  constructor
  · rintro ⟨f, cf, hf⟩
    have := cy.mono hb
    refine Comp.implement (fun i => (y (f (i+1)) i).2) (by effective) (funext fun i => ?_)
    exact congrArg Prod.snd (stable.correct_of_high fun _ hu => hf _ _ hu.le)
  · intro hc
    have : Comp o m := cm.mono (by effective)
    have test : Comp o (fun i n => ∀ j ≤ i, m j ≤ n) := by effective
    obtain ⟨f, cf, hf⟩ := test.search (fun i =>
      ((eventually_all_finite (finite_Iic i)).mpr fun j _ => eventually_ge_atTop (m j)).exists)
    exact ⟨fun i => f i + i, by effective, fun i _ =>
      high_by (fun _ ht _ hj => h _ _ ((hf i _ hj).trans ht))⟩

end Priority

end
end OAI.MathematicalPhysics.NewtonianGravity.Four.Streams
