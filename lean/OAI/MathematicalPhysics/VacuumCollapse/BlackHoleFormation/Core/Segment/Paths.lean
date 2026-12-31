module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Segment.Plan

/-!
# Trajectories and synchronization

* Draft a path forward: it can actually proceed as long as it stays within
  the one-cycle input bounds.
* General block iteration `propagate`: propagate an auxiliary condition
  and an energy budget at seams of such a draft (potentially tracking
  energy of a difference). There is additionally a stronger return
  to half-budget on a sublattice (using the full block estimate).
* Apply once to guarantee infinite progress and once to compare two drafts,
  getting `Machine.lines`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Segment

set_option autoImplicit false

noncomputable section

open SmoothBranching

open Filter Set SmoothBranching.PDE SmoothBranching.Interior SmoothBranching.Interior.Nonlinear
open scoped ContDiff Topology Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

local notation "X" => V 4
local notation "Z" => V 10
local notation "Field" => X → Z

open SmoothBranching.Interior.Plant (Input)
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

structure Draft (s : Plant P) (a : ℕ) (z : Input) extends Plant.Path where
  data : ℕ → State Z
  initial : data a = z.data
  first : lam a = z.lam
  update : ∀ i, a ≤ i → lam (i+1) = lam i * s.gain i (w i)
  reset : ∀ i, a ≤ i → data (i+1) = s.reset (w i)
  solve : ∀ i, a ≤ i → Start s i (data i) (lam i) →
    Controlled s i s.j (lam i) (w i) ∧ state (w i) 0 = data i

variable {s : Plant P} {a B i k : ℕ} {ε : ℝ} {z : Input}

def Draft.Active (t : Draft s a z) (i : ℕ) : Prop :=
  Controlled s i s.j (t.lam i) (t.w i) ∧ state (t.w i) 0 = t.data i

def Draft.p (t : Draft s a z) (i : ℕ) := pert s i (t.lam i) (t.w i)

namespace Machine

variable (h : Machine s k ε B a)
include h

lemma draft (z : Input) : Nonempty (Draft s a z) := by
  -- As in Nonlinear.trajectory, choose even when the bound does not apply.
  have choices (i) (d : Input) : ∃ w, a ≤ i → Start s i d.data d.lam →
      Controlled s i s.j d.lam w ∧ state w 0 = d.data := by
    by_cases hi : a ≤ i ∧ Start s i d.data d.lam
    · obtain ⟨w, hw⟩ := (h.slot i hi.1).solve hi.2
      exact ⟨w, fun _ _ => hw⟩
    · exact ⟨0, fun p q => (hi ⟨p, q⟩).elim⟩
  choose f solve using choices
  let step i d := Plant.Input.mk (s.reset (f i d)) (d.lam * s.gain i (f i d))
  let seq := Nat.rec (motive := fun _ => Input) z (fun n => step (n+a))
  let d i := seq (i-a)
  have init : d a = z := congrArg seq (Nat.sub_self a)
  have next (i) (hi : a ≤ i) : d (i+1) = step i (d i) := by
    calc
      _ = seq (i-a+1) := congrArg seq (by omega : i+1-a = i-a+1)
      _ = step (i-a+a) (d i) := rfl
      _ = _ := by rw [Nat.sub_add_cancel hi]
  exact ⟨⟨⟨fun i => f i (d i), fun i => (d i).lam⟩,
    fun i => (d i).data, congrArg Input.data init, congrArg Input.lam init,
    fun i hi => congrArg Input.lam (next i hi), fun i hi => congrArg Input.data (next i hi),
    fun i hi => solve i (d i) hi⟩⟩

lemma slowed : ε ≤ 1 := h.small.trans (by norm_num)

lemma decay : rate s ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr
    ((mul_pos (by norm_num) h.margin).trans h.period).le)

lemma finish : s.T ∈ s.I := s.J_sub h.margin (s.T_mem_J h.margin h.period)

/-- Previous return seam before `i+1`. -/
lemma previous (hi : a ≤ i) : ∃ b ∈ Icc (i+1-B) i, a ≤ b ∧ B ∣ b-a ∧
    (B ∣ i+1-a → b = i+1-B) := by
  let b := B*((i-a)/B)+a
  have e : (i-a)%B + b = i := by
    unfold b
    rw [← add_assoc, Nat.mod_add_div, Nat.sub_add_cancel hi]
  have r := Nat.mod_lt (i-a) h.stride
  have lo : a ≤ b := Nat.le_add_left ..
  have dvd : B ∣ b-a := by
    unfold b
    rw [Nat.add_sub_cancel]
    exact dvd_mul_right ..
  refine ⟨b, ⟨by omega, by omega⟩, lo, dvd, fun r' => ?_⟩
  have sub : B ∣ i+1-b := by
    rw [show i+1-b = (i+1-a)-(b-a) by omega]
    exact Nat.dvd_sub r' dvd
  have ge := Nat.le_of_dvd (by omega) sub
  omega

variable [FiniteDimensional ℝ P] [FinitePropagation]

lemma stitch {t : Draft s a z} (hi : a ≤ i) (u : t.Active i) (v : t.Active (i+1)) :
    s.Join (t.w i) (t.w (i+1)) ∧ s.Join (t.p i) (t.p (i+1)) :=
  glue_now h.margin h.period u.1 v.1 (t.update i hi) (v.2.trans (t.reset i hi))
    (h.matchesAll ..) (h.matchesAll ..)

structure Shift (t : Draft s a z) (m : ℕ) (ε D : ℝ) (d : ℕ → State Z)
    (v : ℕ → Field) (i : ℕ) : Prop where
  active : t.Active i
  reg : Regular s.I (v i)
  start : state (v i) 0 = d i
  stop : d (i+1) = s.reset (v i)
  err : s.err i m (t.p i) (v i) ≤ ε * (D/4)

/-- Block propagation at order m with budget D.
`t` is the draft, providing actual principal coefficients.
`v` is a family obeying the equation with small error, `d` its initial data.
All this is needed at each cycle only *if* we are within the
working energy budget (looser than D) and have an auxiliary invariant Q. -/
lemma propagate (t : Draft s a z)
    {m} (hm : m ≤ s.j) (ends : ∀ i, a ≤ i → EndsAt s m ε B i)
    {D} (dp : 0 ≤ D) (d : ℕ → State Z) (v : ℕ → Field) (Q : ℕ → Prop)
    (initial : energy m (d a) ≤ D) (qa : Q a)
    (step : ∀ i, a ≤ i → energy m (d i) ≤ 2*D/ε → Q i →
      Shift t m ε D d v i ∧ Q (i+1)) :
    ∀ i, a ≤ i → energy m (d i) ≤ 2*D/ε ∧ Q i ∧
      (a < i → B ∣ i-a → energy m (d i) ≤ D/2) := by
  have ep := h.pos
  have double : D ≤ 2*D := by rw [two_mul]; exact le_add_of_nonneg_right dp
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    rcases hn.eq_or_lt with eq | lt
    · subst n
      exact ⟨initial.trans ((le_div_iff₀ ep).mpr
        ((mul_le_of_le_one_right dp h.slowed).trans double)),
        qa, fun lt => (lt_irrefl _ lt).elim⟩
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hi := Nat.le_of_lt_succ lt
    obtain ⟨b, range, lo, dvd, ret⟩ := h.previous hi
    have bi := range.2
    have hb : energy m (d b) ≤ D := by
      rcases lo.eq_or_lt with e|e
      · subst b; exact initial
      exact ((ih b (by omega) lo).2.2 e dvd).trans (half_le_self dp)
    have move {j} (aj : a ≤ j) (ji : j ≤ i) :=
      step j aj (ih j (Nat.lt_succ_of_le ji) aj).1 (ih j (Nat.lt_succ_of_le ji) aj).2.1
    have shift {j} (hj : j ∈ Icc b i) := (move (lo.trans hj.1) hj.2).1

    let c := if b = i+1-B then ε/4 else 1
    have cp : 0 ≤ c := by unfold c; split <;> positivity
    have result : ε * energy m (d (i+1)) ≤ c*D + ε*(D/4) := by
      apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_left hb cp) le_rfl)
      rw [(move hi le_rfl).1.stop, ← (move lo bi).1.start]
      apply ends i hi b range t.p v
      · intro j hj
        have sh := shift hj
        have g := sh.active.1
        refine ⟨g.reg, sh.reg, g.symm, ?_, sh.err⟩
        exact ((g.reg.full_mono (s.range h.margin h.period)
          (Nat.sub_le_sub_right hm 1)).trans g.perturbation).trans (h.fixed j).le
      · exact fun _ hj hj' => (shift hj').start.trans (shift hj).stop
      · rintro j ⟨bj, ji⟩
        exact (h.stitch (lo.trans bj) (shift ⟨bj, ji.le⟩).active
          (shift ⟨Nat.le_succ_of_le bj, ji⟩).active).2
    refine ⟨(le_div_iff₀' ep).mpr (result.trans ?_), (move hi le_rfl).2, fun _ r => ?_⟩
    · have q : ε/4 ≤ 1 := (div_le_self ep.le (by norm_num)).trans h.slowed
      have c1 : c ≤ 1 := by unfold c; split <;> [exact q; exact le_rfl]
      rw [show ε * (D/4) = (ε/4)*D by ring, two_mul]
      exact add_le_add (mul_le_of_le_one_left dp c1) (mul_le_of_le_one_left dp q)
    · apply le_of_mul_le_mul_left (result.trans _) ep
      rw [show c = ε/4 from ite_eq_left (ret r)]
      exact le_of_eq (by ring)

/-! ### Infinite paths -/

lemma board (t : Draft s a z) (sm : Small s.j ε z) :
    Boarded s ε B a z t.toPath ∧ ∀ i, a ≤ i → t.Active i := by
  have ep := h.pos
  let D := ε^11 / 4
  have limit : 2*D/ε ≤ ε^10 := by
    apply (div_le_iff₀ ep).mpr
    rw [show 2*D = ε^10*ε/2 by unfold D; ring]
    exact half_le_self (by positivity)
  have pay : ε^13 ≤ ε*(D/4) := by
    calc
      _ = ε^12 * ε := pow_succ ..
      _ ≤ ε^12 * (1/16) := mul_le_mul_of_nonneg_left h.small (by positivity)
      _ = _ := by unfold D; ring
  let Q i := GoodState (t.data i) ∧ |t.lam i| ≤ ε^20
  have initial : energy s.j (t.data a) ≤ D := by rw [t.initial]; exact sm.bound
  have qa : Q a := by unfold Q; rw [t.initial, t.first]; exact ⟨sm.good, sm.lam⟩
  have step i (hi : a ≤ i) (b : energy s.j (t.data i) ≤ 2*D/ε) (q : Q i) :
      Shift t s.j ε D t.data t.w i ∧ Q (i+1) := by
    have active := t.solve i hi
      ⟨q.1, by rw [h.fixed]; exact b.trans limit, by rw [h.fixed]; exact q.2⟩
    have reg := active.1.sol.regular
    refine ⟨⟨active, reg, active.2, t.reset i hi,
      active.1.err.trans (by rw [h.fixed]; exact pay)⟩, ?_, ?_⟩
    · rw [t.reset i hi]
      exact reg.reset h.finish ⟨h.cutoff.2, h.cutoff.1⟩
    · rw [t.update i hi, abs_mul]
      have le := ((h.slot i hi).gain active.1).trans h.decay
      exact (mul_le_of_le_one_right (abs_nonneg _) le).trans q.2

  have through := h.propagate t le_rfl h.high (by unfold D; positivity : 0 ≤ D)
    t.data t.w Q initial qa step
  have act i hi := (step i hi (through i hi).1 (through i hi).2.1).1.active
  have next i (hi : a ≤ i) := act (i+1) (Nat.le_succ_of_le hi)
  refine ⟨⟨(act a le_rfl).2.trans t.initial, t.first, fun i hi => (act i hi).1.sol, t.update,
    fun i hi => (next i hi).2.trans (t.reset i hi),
    fun i hi => (h.stitch hi (act i hi) (next i hi)).1,
    fun i hi => (through i hi).2.1.2, ?_, ?_⟩, act⟩
  · exact fun i hi x hx => ((act i hi).1.jet x hx).trans (by rw [h.fixed])
  · intro i hi dvd
    change energy _ (state (t.w i) 0) ≤ _
    rw [(act i hi.le).2]
    exact ((through i hi.le).2.2 hi dvd).trans (le_of_eq (by unfold D; ring))

/-! ### Synchronization at the lower order -/

lemma compare {y} (t : Draft s a y) (u : Draft s a z)
    (sy : Small s.j ε y) (sz : Small s.j ε z) :
    let D := cost k ε y z
    (∀ i, a < i → B ∣ i-a →
      cost k ε (seam t.toPath i) (seam u.toPath i) ≤ D/2) ∧
    ∀ i, a ≤ i → ∀ x ∈ slab s.J,
      jnorm (k-3) (t.w i - u.w i) x ≤ (ε^4)⁻¹ * D := by
  intro D
  let d i := t.data i - u.data i
  let v i := t.w i - u.w i
  have ep := h.pos
  have wt : weight ε y.lam z.lam ≤ D := le_max_right ..
  have dp : 0 ≤ D := le_trans (by unfold weight; positivity) wt
  have initial : energy k (d a) ≤ D := by
    unfold d
    rw [t.initial, u.initial]
    exact le_max_left ..

  -- Scalar-weight budget with one quarter reserved to pay for errors.
  have qp : 0 < rate s := Real.exp_pos _
  let p (n : ℕ) := rate s ^ n * (3 * D/4) + D/4
  have dp' : 0 ≤ 3 * D / 4 := by positivity
  have init : p 0 = D := by unfold p; ring
  have decay m n (le : m ≤ n) : p n ≤ p m :=
    add_le_add (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one qp.le h.decay le) dp') le_rfl
  let Q i := weight ε (t.lam i) (u.lam i) ≤ p (i-a)
  have qa : Q a := by unfold Q; rw [t.first, u.first, Nat.sub_self, init]; exact wt

  have ta := (h.board t sy).2
  have ua := (h.board u sz).2
  have tr i hi := (ta i hi).1.sol.regular
  have ur i hi := (ua i hi).1.sol.regular
  have state_eq i (hi : a ≤ i) : state (v i) 0 = d i := by
    have hx := s.J_sub h.margin (s.zero_mem_J h.margin h.period)
    unfold v d
    rw [(tr i hi).state_sub (ur i hi) s.isOpen_I hx, (ta i hi).2, (ua i hi).2]
  have pay i (hi : a ≤ i) (b : energy k (d i) ≤ 2*D/ε) (q : Q i) :=
    (h.slot i hi).pay (ta i hi).1 (ua i hi).1
      ((congrArg (energy k) (state_eq i hi)).trans_le b)
      (le_trans q ((decay 0 _ (Nat.zero_le _)).trans init.le))

  have step i (hi : a ≤ i) (b : energy k (d i) ≤ 2*D/ε) (q : Q i) :
      Shift t k ε D d v i ∧ Q (i+1) := by
    have r := pay i hi b q
    refine ⟨⟨ta i hi, (tr i hi).sub (ur i hi), state_eq i hi, ?_, r.1.trans ?_⟩, ?_⟩
    · unfold v d
      rw [t.reset i hi, u.reset i hi, (tr i hi).reset_sub (ur i hi) h.finish]
    · calc
        _ = ε * (ε * D) := by ring
        _ ≤ ε * ((1/4) * D) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (h.small.trans (by norm_num)) dp) ep.le
        _ = _ := by ring
    · unfold Q
      rw [t.update i hi, u.update i hi]
      apply (r.2.1.trans (add_le_add (mul_le_mul_of_nonneg_left q qp.le) le_rfl)).trans
      apply le_of_eq
      rw [show i+1-a = i-a+1 by omega]
      unfold p
      rw [pow_succ]
      ring
  have through := h.propagate t h.order h.low dp d v Q initial qa step

  refine ⟨?_, fun i hi => (pay i hi (through i hi).1 (through i hi).2.1).2.2⟩
  intro i hi dvd
  obtain ⟨_, q, ret⟩ := through i hi.le
  refine max_le ?_ (le_trans q ?_)
  · change energy k (state (t.w i) 0 - state (u.w i) 0) ≤ _
    rw [(ta i hi.le).2, (ua i hi.le).2]
    exact ret hi dvd
  · apply (decay B _ (Nat.le_of_dvd (Nat.sub_pos_of_lt hi) dvd)).trans
    have le : rate s ^ B ≤ 1/3 := h.long.trans (by norm_num)
    exact (add_le_add (mul_le_mul_of_nonneg_right le dp') le_rfl).trans
      (le_of_eq (by ring))

public theorem lines : ∃ run, Lines s k ε B a run :=
  let f z := Classical.choice (h.draft z)
  ⟨fun z => (f z).toPath, fun z sm => (h.board (f z) sm).1,
    fun y z hy hz => (h.compare (f y) (f z) hy hz).1,
    fun y z hy hz => (h.compare (f y) (f z) hy hz).2⟩

end Machine

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Segment
