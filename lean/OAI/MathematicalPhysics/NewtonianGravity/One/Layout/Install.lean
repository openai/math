module

public import OAI.MathematicalPhysics.NewtonianGravity.One.LayoutSetup
import OAI.MathematicalPhysics.NewtonianGravity.One.Uniform
import OAI.MathematicalPhysics.NewtonianGravity.One.Control
import OAI.MathematicalPhysics.NewtonianGravity.IndexNC
import OAI.MathematicalPhysics.NewtonianGravity.One.Train
import OAI.MathematicalPhysics.NewtonianGravity.Est

noncomputable section
set_option maxSynthPendingDepth 3

/-!
## Controlling scalar-row transfer in a physical window

A physical window of two period lengths contains an aligned full
period. Apply period controllability there, reversing on the past
side when needed. On any final remainder run the control equation
backwards with zero duration change.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Layout.Kit

open Filter
open scoped FastNormed FastBox FastBoxCLM FastRow

variable {p r : ℕ}

local notation "End" => RowEnd p

/-! ### Locating the period -/

/-- Align a period within any two-period interval. -/
lemma aligned (j : ℤ) (P : ℕ) (hp : 0 < P) :
    ∃ b d : ℕ, b + P + d = 2 * P ∧ ∃ q : ℤ, j + b = (P : ℤ) * q := by
  have hp' : 0 < (P : ℤ) := by omega
  have hlo := Int.emod_nonneg j hp'.ne'
  have hhi := Int.emod_lt_of_pos j hp'
  have h := Int.emod_add_mul_ediv j P
  let d := (j % (P : ℤ)).toNat
  refine ⟨P - d, d, by omega, (j / P) + 1, ?_⟩
  rw [mul_add, mul_one]
  omega

section
variable [NeZero p] (K : Kit p r)

def letter (t : Tape r) (s : Side) (n : ℕ) := t s (n / 2)

lemma slot_aligned (t) (s) (n : ℕ) (i : Fin K.T.P) :
    K.slot t ⟨s, i.val + K.T.P * n⟩ = (s, letter t s n, i) := by
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · rw [← Slot.letter, slot_letter']
    dsimp only
    rw [Nat.add_mul_div_left _ _ K.period_pos, Nat.div_eq_of_lt i.isLt, zero_add]
    rfl
  · refine Fin.ext ?_
    change (_ + _ * _) % _ = _
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]

lemma slot_future (t) (n : ℕ) (i : Fin K.T.P) :
    K.slot t (edge ((K.T.P : ℤ) * n + i.val)) =
      (.future, letter t .future n, i) := by
  rw [add_comm, ← Int.natCast_mul, ← Int.natCast_add]
  exact K.slot_aligned ..

lemma slot_past (t) (n : ℕ) (i : Fin K.T.P) :
    K.slot t (edge ((K.T.P : ℤ) * Int.negSucc n + i.val)) =
      (.past, letter t .past n, i.rev) := by
  have h : (K.T.P : ℤ) * Int.negSucc n + i.val =
      Int.negSucc (i.rev.val + K.T.P * n) := by
    rw [show Int.negSucc n = -(↑n + 1) by omega, mul_neg, mul_add, mul_one, ← Int.natCast_mul,
      Fin.val_rev]
    omega
  rw [h]
  exact K.slot_aligned ..

end

variable [NeZero p] {K : Kit p r}

def Slot.control (q : K.Slot) :=
  q.leg.Control K.m q.gain (q.time K.m)

/-! ### Working on windows -/

/-- Control with cost bound b. -/
def Drive (K : Kit p r) (t : Tape r) (j : ℤ) (n : ℕ) (b : ℝ) (X Y : End) : Prop :=
  ∃ (F : ℕ → End) (u : ℕ → ℝ), F 0 = X ∧ F n = Y ∧
    (∀ i ≤ n, (F i).Hamiltonian ∧ ‖F i‖ ≤ b) ∧
    ∀ i < n, (K.slot t (edge (j + i))).control (u i) (F i) (F (i + 1)) ∧ |u i| ≤ b

namespace Drive
variable {t : Tape r} {j : ℤ} {n m : ℕ} {b : ℝ} {X Y Z : RowEnd p}

lemma mono (h : K.Drive t j n b X Y) {c} (hc : b ≤ c) : K.Drive t j n c X Y := by
  obtain ⟨F, u, h0, h1, hf, hu⟩ := h
  exact ⟨F, u, h0, h1, fun i hi => ⟨(hf i hi).1, (hf i hi).2.trans hc⟩,
    fun i hi => ⟨(hu i hi).1, (hu i hi).2.trans hc⟩⟩

lemma left (h : K.Drive t j n b X Y) : X.Hamiltonian ∧ ‖X‖ ≤ b := by
  obtain ⟨F, u, rfl, -, hf, -⟩ := h
  exact hf 0 (Nat.zero_le _)

lemma append (h : K.Drive t j n b X Y) (g : K.Drive t (j + n) m b Y Z) :
    K.Drive t j (n + m) b X Z := by
  obtain ⟨F, u, h0, h1, hf, hu⟩ := h
  obtain ⟨G, v, g0, g1, hg, hv⟩ := g
  let H i := if i < n then F i else G (i - n)
  have hl (i) (hi : i ≤ n) : H i = F i := by
    rcases Nat.lt_or_eq_of_le hi with h | rfl
    · exact ite_eq_left h
    · simp only [H, ite_eq_right (Nat.lt_irrefl _), Nat.sub_self, g0, h1]
  have hr (i) : H (n + i) = G i := by
    simp only [H, ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right ..)), Nat.add_sub_cancel_left]
  refine ⟨H, fun i => if i < n then u i else v (i - n),
    (hl 0 (Nat.zero_le _)).trans h0, (hr m).trans g1, ?_, ?_⟩
  · intro i hi
    dsimp only [H]
    split
    · exact hf _ (by omega)
    · exact hg _ (by omega)
  · intro i hi
    dsimp only
    by_cases lt : i < n
    · rw [hl i lt.le, hl (i + 1) lt, ite_eq_left lt]
      exact hu i lt
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.not_lt.mp lt)
      rw [Nat.add_assoc, hr, hr, ite_eq_right lt, Nat.add_sub_cancel_left, Int.natCast_add,
        ← add_assoc]
      exact hv k (by omega)

lemma of_fin (F : Fin (n + 1) → End) (u : Fin n → ℝ)
    (h0 : F 0 = X) (h1 : F (Fin.last _) = Y)
    (hf : ∀ i, (F i).Hamiltonian ∧ ‖F i‖ ≤ b)
    (hu : ∀ i, (K.slot t (edge (j + (i : Fin n).val))).control
      (u i) (F i.castSucc) (F i.succ) ∧ |u i| ≤ b) :
    K.Drive t j n b X Y := by
  refine ⟨fun i => if h : i < n + 1 then F ⟨i, h⟩ else 0,
    fun i => if h : i < n then u ⟨i, h⟩ else 0, ?_, ?_, ?_, ?_⟩ <;> dsimp only
  · rw [dite_eq_left (Nat.succ_pos _)]
    exact h0
  · rw [dite_eq_left (Nat.lt_succ_self _)]
    exact h1
  · intro i hi
    rw [dite_eq_left (Nat.lt_succ_of_le hi)]
    exact hf _
  · intro i hi
    rw [dite_eq_left hi, dite_eq_left (Nat.lt_succ_of_lt hi), dite_eq_left (Nat.succ_lt_succ hi)]
    exact hu ⟨i, hi⟩

lemma refl (hx : X.Hamiltonian ∧ ‖X‖ ≤ b) : K.Drive t j 0 b X X :=
  ⟨fun _ => X, fun _ => 0, rfl, rfl, fun _ _ => hx, fun i hi => (Nat.not_lt_zero i hi).elim⟩

lemma single (hx : X.Hamiltonian ∧ ‖X‖ ≤ b) (hy : Y.Hamiltonian ∧ ‖Y‖ ≤ b)
    (hc : (K.slot t (edge j)).control 0 X Y) :
    K.Drive t j 1 b X Y := by
  refine ⟨fun i => if i = 0 then X else Y, fun _ => 0, rfl, rfl, ?_, ?_⟩ <;> dsimp only
  · intro i _
    split
    · exact hx
    · exact hy
  · intro i hi
    obtain rfl := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)
    rw [Int.natCast_zero, add_zero, abs_zero]
    exact ⟨hc, (norm_nonneg _).trans hx.2⟩

lemma zero (hb : 0 ≤ b) : K.Drive t j n b 0 0 :=
  ⟨fun _ => 0, fun _ => 0, rfl, rfl,
    fun _ _ => ⟨RowEnd.ham_zero, (norm_zero.trans_le hb)⟩,
    fun _ _ => ⟨Leg.control_zero .., abs_zero.trans_le hb⟩⟩

end Drive

/-! ### Pulling back through any residual steps -/

namespace Slot
variable (q : K.Slot)

def pull : End →L[ℝ] End :=
  RowEnd.transport (q.leg.stepS K.m q.gain (q.time K.m))

lemma ham_pull {X : End} (hx : X.Hamiltonian) : (q.pull X).Hamiltonian :=
  (q.leg.multiplies_stepS K.pos q.gain
    (q.time_pos K.accept)).ham_transport q.gain_positive.multiplier_pos.ne' hx

lemma control_pull (X) : q.control 0 (q.pull X) X := by
  have h := q.leg.isInvertible_stepS K.pos q.gain_positive (q.time_pos K.accept)
  rw [control, Leg.Control, pull, zero_smul, add_zero, RowEnd.mul_transport h]

end Slot

variable (K)

lemma back {c : ℝ} (hc : 1 ≤ c) (h : ∀ q : K.Slot, ‖q.pull‖ ≤ c)
    (t j n) (X : End) (hx : X.Hamiltonian) :
    ∃ Y, K.Drive t j n (c ^ n * ‖X‖) Y X := by
  induction n generalizing X with
  | zero =>
    rw [pow_zero, one_mul]
    exact ⟨X, Drive.refl ⟨hx, le_rfl⟩⟩
  | succ n ih =>
    let q := K.slot t (edge (j + n))
    have hy : ‖q.pull X‖ ≤ c * ‖X‖ :=
      (q.pull.le_opNorm _).trans (mul_le_mul_of_nonneg_right (h q) (norm_nonneg _))
    have hn : 1 ≤ c ^ n := one_le_pow₀ hc
    obtain ⟨Z, hZ⟩ := ih _ (q.ham_pull hx)
    rw [pow_succ]
    have hb : c ^ n * ‖q.pull X‖ ≤ c ^ n * c * ‖X‖ := by est [hc, hy, hn]
    refine ⟨Z, (hZ.mono hb).append ?_⟩
    exact Drive.single ⟨q.ham_pull hx, by est [hc, hy, hn]⟩ ⟨hx, by est [hc, hn]⟩ (q.control_pull X)

/-! ### Driving through the full period -/

def HasPeriod (j : ℤ) (t : Tape r) (c : ℝ) : Prop :=
  ∀ X : End, X.Hamiltonian → K.Drive t j K.T.P (c * ‖X‖) 0 X

lemma future (a) :
    ∀ᶠ c in atTop, ∀ n t, letter t .future n = a →
      K.HasPeriod ((K.T.P : ℤ) * n) t c := by
  obtain ⟨b, hb⟩ := (K.valid .future).controllable a
  refine (eventually_ge_atTop b).mono fun c hc n t ha X hx => ?_
  obtain ⟨F, u, h0, h1, hf, hu, hcost⟩ := hb 0 X RowEnd.ham_zero hx
  rw [norm_zero, zero_add] at hcost
  refine Drive.of_fin F u h0 h1 (fun i => ⟨hf i, ?_⟩) ?_
  · est [norm_le_pi_norm F i, hcost, hc]
  · intro i
    rw [K.slot_future, ha]
    refine ⟨hu i, ?_⟩
    est [norm_le_pi_norm u i, hcost, hc]

def rev : End →L[ℝ] End := RowEnd.transport SiteRow.rev

omit [NeZero p] in
lemma rev_eq (X : End) : rev X = SiteRow.rev * X * SiteRow.rev := by
  rw [rev, RowEnd.transport_apply, RowEnd.rev_inverse]

omit [NeZero p] in
lemma rev_twice (X : End) : rev (rev X) = X := by
  rw [rev, ← RowEnd.transport_mul (RowEnd.multiplies_rev.isInvertible
    (neg_ne_zero.mpr one_ne_zero)), RowEnd.rev_rev, RowEnd.transport_one]

omit [NeZero p] in
lemma rev_ham {X : End} (h : X.Hamiltonian) : (rev X).Hamiltonian := by
  rw [rev_eq]
  exact h.rev

lemma past_step (a) (i : Fin K.T.P) {U V : End} {dt : ℝ}
    (h : ((K.mode .past).route i).Control K.m ((K.mode .past).gain a)
      ((K.mode .past).dur K.m a i) dt U V) :
    Slot.control (K := K) (.past, a, i) (dt / ((K.mode .past).gain a).time) (rev V) (rev U) := by
  rw [rev_eq, rev_eq]
  exact h.reverse K.pos ((K.valid .past).gain_pos a) ((K.valid .past).duration_pos a i)

/-- Start at the target, reversed, and use controllability of the period
in outward orientation. Reverse resulting trajectory. -/
lemma past (a) :
    ∀ᶠ c in atTop, ∀ n t, letter t .past n = a →
      K.HasPeriod ((K.T.P : ℤ) * Int.negSucc n) t c := by
  obtain ⟨b, hb⟩ := (K.valid .past).controllable a
  let τ := ((K.mode .past).gain a).time
  have hp : 0 < τ := ((K.valid .past).gain_pos a).time_pos
  let r := ‖rev (p := p)‖
  let B := |b| * r
  refine ((eventually_ge_atTop (r * B)).and (eventually_ge_atTop (τ⁻¹ * B))).mono ?_
  rintro c ⟨hc, hc'⟩ n t ha X hx
  obtain ⟨F, u, h0, h1, hf, hu, hcost⟩ := hb (rev X) 0 (rev_ham hx) RowEnd.ham_zero
  rw [norm_zero, add_zero] at hcost
  have h : ‖F‖ + ‖u‖ ≤ B * ‖X‖ := by
    unfold B
    rw [mul_assoc]
    exact hcost.trans (mul_le_mul (le_abs_self _) (rev.le_opNorm X)
      (norm_nonneg _) (abs_nonneg _))
  refine Drive.of_fin (fun i => rev (F i.rev)) (fun i => u i.rev / τ) ?_ ?_ ?_ ?_
  · rw [Fin.rev_zero, h1, map_zero]
  · rw [Fin.rev_last, h0, rev_twice]
  · intro i
    refine ⟨rev_ham (hf i.rev), ?_⟩
    unfold r at hc
    est [rev.le_opNorm (F i.rev), norm_le_pi_norm F i.rev, h, hc]
  · intro i
    rw [K.slot_past, ha, Fin.rev_castSucc, Fin.rev_succ]
    refine ⟨K.past_step a i.rev (hu i.rev), ?_⟩
    rw [abs_div, abs_of_pos hp]
    est [norm_le_pi_norm u i.rev, h, hp, hc']

lemma periods : ∀ᶠ c in atTop, ∀ q t, K.HasPeriod ((K.T.P : ℤ) * q) t c := by
  have h1 := eventually_all.mpr K.future
  have h2 := eventually_all.mpr K.past
  refine (h1.and h2).mono fun c hc q t => ?_
  cases q with
  | ofNat n => exact hc.1 _ n t rfl
  | negSucc n => exact hc.2 _ n t rfl

lemma drive :
    ∃ C : ℝ, ∀ t j (X : End), X.Hamiltonian →
      K.Drive t j K.T.K (C * ‖X‖) 0 X := by
  have pulls : ∀ᶠ c in atTop, ∀ q : K.Slot, ‖q.pull‖ ≤ c :=
    eventually_all.mpr fun q => eventually_ge_atTop _
  obtain ⟨c, hc, hp, h⟩ :=
    ((eventually_ge_atTop 1).and (K.periods.and pulls)).exists
  have hc0 : 0 ≤ c := zero_le_one.trans hc
  refine ⟨c * c ^ K.T.K, fun t j X hx => ?_⟩
  obtain ⟨b, d, len, q, split⟩ := aligned j K.T.P K.period_pos
  change b + K.T.P + d = K.T.K at len
  obtain ⟨Y, hy⟩ := K.back hc h t (j + ((b + K.T.P : ℕ) : ℤ)) d X hx
  have hg := hp q t Y hy.left.1
  rw [← split] at hg
  rw [mul_assoc]
  let B := c ^ K.T.K * ‖X‖
  have bd : c ^ d * ‖X‖ ≤ B :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hc (by omega)) (norm_nonneg _)
  have pos : 0 ≤ B := mul_nonneg (pow_nonneg hc0 _) (norm_nonneg _)
  have hy' := hy.mono (bd.trans (le_mul_of_one_le_left pos hc))
  have hg' := hg.mono (mul_le_mul_of_nonneg_left (hy.left.2.trans bd) hc0)
  have h0 : K.Drive t j b (c * B) 0 0 := Drive.zero (mul_nonneg hc0 pos)
  have hw := (h0.append hg').append hy'
  rw [len] at hw
  exact hw

lemma steer :
    ∃ C : ℝ, ∀ (w : Song r), w.toTheme = K.T → Steer K.plan K.m w C := by
  obtain ⟨C, h⟩ := K.drive
  refine ⟨C, fun w hw j X hx => ?_⟩
  rw [hw]
  obtain ⟨F, u, h0, h1, hf, hu⟩ := h w.tape j X hx
  refine ⟨F, u, h0, h1, hf, fun i hi => ?_⟩
  dsimp only
  rw [← K.slot_physical hw, K.plan_leg w.tape, K.plan_time]
  exact hu i hi

end OAI.MathematicalPhysics.NewtonianGravity.One.Layout.Kit

/-!
## Installing the pair of outward bases

Finishes `Layout.setup`: choose period length, tempo and the ingredients
of the blueprint, using `PeriodSpec` and `CenterSpec`.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Layout

open Filter Set
open Three (Knobs hierarchy)

lemma Kit.strong {p d r : ℕ} [NeZero p] (K : Kit p r) (hd : d = 2 ∨ d = 3) :
    Strong K.plan d K.m K.T K.η where
  times := K.timetable
  control := K.steer
  width := fun _ hw => K.width_edge hw
  clears := K.clears
  poised := fun h => K.poised h (by omega)
  visits := K.visits

/-- There is room by increasing the step. -/
lemma tempo {p r N d : ℕ} {pal : Palette r} (hp : pal.Good N d)
    (n : ℕ) (C : ℝ) (rate : Fin p → ℝ) (k : Knobs) :
    ∃ l : ℕ, 0 < l ∧
      let t : Theme r := ⟨pal, l, n⟩
      (∀ a, C < (t.gain a).1) ∧ (∀ a, C < (t.gain a).2) ∧
      2 ≤ t.R ^ k.s ∧ 2 ≤ t.R ^ (k.η / 4) ∧ (∀ i, (rate i)⁻¹ ≤ t.R ^ (k.η / 4)) := by
  let t (l) : Theme r := ⟨pal, l, n⟩
  have hg {x : ℝ} (h : 0 < x) : Tendsto (fun l => (t l).R ^ x) atTop atTop := by
    refine (tendsto_pow_atTop_atTop_of_one_lt
      (Real.one_lt_rpow one_lt_two h)).congr' (Eventually.of_forall fun l => ?_)
    rw [← Real.rpow_mul_natCast zero_lt_two.le, mul_comm,
      Real.rpow_natCast_mul zero_lt_two.le]
    rfl
  have h1 : ∀ᶠ l in atTop, ∀ a, C < ((t l).gain a).1 := eventually_all.mpr fun a => by
    have ha : 0 < 1 - 2 * (pal.θ a : ℝ) :=
      sub_pos.mpr ((lt_div_iff₀' zero_lt_two).mp (hp a).2.1)
    simp only [Theme.gain_fst]
    exact (hg ha).eventually (eventually_gt_atTop C)
  have h2 : ∀ᶠ l in atTop, ∀ a, C < ((t l).gain a).2 :=
    eventually_all.mpr fun a => (hg (hp a).1).eventually (eventually_gt_atTop C)
  have hs : 0 < k.s := div_pos (k.lo_pos _) (by norm_num)
  have he : 0 < k.η / 4 := div_pos (k.lo_pos _) (by norm_num)
  have h3 := (hg hs).eventually (eventually_ge_atTop 2)
  have h4 := (hg he).eventually (eventually_ge_atTop 2)
  have h5 : ∀ᶠ l in atTop, ∀ i, (rate i)⁻¹ ≤ (t l).R ^ (k.η / 4) :=
    eventually_all.mpr fun i => (hg he).eventually (eventually_ge_atTop _)
  exact ((eventually_gt_atTop 0).and
    (h1.and (h2.and (h3.and (h4.and h5))))).exists

/-- Install the blueprints by choosing period length and step sizes. -/
public theorem setup (period : PeriodSpec) (center : CenterSpec) (P : Problem) :
    ∃ n : ℕ, ∃ l : Knobs → ℕ, ∃ (hp : 0 < n) (hl : ∀ k, 0 < l k),
      Problem.Blueprints { P with period := n, period_pos := hp, l, l_pos := hl } := by
  have hp : 0 < P.D.p := Nat.lt_trans (by decide) P.hp
  let : NeZero P.D.p := ⟨hp.ne'⟩
  have hm := P.t.sep_pos P.m_pos
  obtain ⟨n, hn, rate, C, _, modes⟩ := period P.D.p P.hp P.sep hm
  let : NeZero n := ⟨hn.ne'⟩
  obtain ⟨l, hl⟩ := Classical.axiomOfChoice (tempo P.good n C rate)
  let Q := { P with period := n, period_pos := hn, l := l, l_pos := fun k => (hl k).1 }
  refine ⟨n, l, hn, Q.l_pos, Eventually.of_forall fun k => ?_⟩
  let t := Q.theme k
  have : NeZero t.P := ⟨hn.ne'⟩
  obtain ⟨-, h1, h2, hs, hw, hr⟩ := hl k
  -- Install the periods with distinct first targets.
  let leaf : Side → Fin P.D.p
    | .future => ⟨0, hp⟩
    | .past => ⟨1, P.hp⟩
  obtain ⟨M, hM⟩ := Classical.axiomOfChoice fun s =>
    modes (leaf s) _ t.gain h1 h2 (fun a _ _ => t.runs_gain a)
  have he (s) := (hM s).2.2.2
  have first (s) : ((M s).route 0).leaf = leaf s :=
    congrArg Leg.leaf (hM s).2.2.1
  have hne : ((M .future).route 0).leaf ≠ ((M .past).route 0).leaf := by
    rw [first, first]
    exact fun h => zero_ne_one (congrArg Fin.val h)
  -- Tests over all outward words give open sets. Thus get central data.
  have hv (s) := (he s).valid.self_of_nhds
  have ho (s) := (hv s).isOpen_frame hm P.hp
  obtain ⟨r, hseed⟩ := center P.hp hm _ _ (hv .future) (hv .past) hne (ho _) (ho _)
  let K : Kit P.D.p P.r := {
    T := t
    m := P.sep
    mode := M
    first := r
    σ := k.s
    η := k.η
    hp := P.hp
    pos := hm
    seed := hseed
    regular := he
    gain := fun s => (hM s).1
    same := fun s => (hM s).2.1.trans (hM .future).2.1.symm
    η_pos := k.lo_pos _
    ample := hs
    wide := hw
    room := fun s i => by rw [(hM s).2.1]; exact hr i }
  have : Q.BlueprintsAt k K.plan :=
    ⟨K.valid_plan, K.predictable, K.strong P.D.hd⟩
  exact @select_spec _ ⟨K.plan⟩ (Q.BlueprintsAt k) ⟨_, this⟩

end OAI.MathematicalPhysics.NewtonianGravity.One.Layout
