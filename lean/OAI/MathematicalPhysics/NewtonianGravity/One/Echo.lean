module

public import OAI.MathematicalPhysics.NewtonianGravity.Test
import OAI.MathematicalPhysics.NewtonianGravity.NC.List
import OAI.MathematicalPhysics.NewtonianGravity.NC.RunsQ

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Echo

variable {N : ℕ}

/-! ## Encoding and decoding -/

/-- Encode even unbounded operands in a bounded interval. -/
def snow (x : ℝ) : ℝ := x / (1 + |x|)

def digit (x : ℝ) (k : ℕ) : Bool := decide (⌊x * 2 ^ (k + 1)⌋ % 2 = 1)

/-- Score bits and shifted operand bits, interleaved.
One blank sublane avoids special treatment of N=0. -/
def ghost (m : Fin N → ℝ) (z u : ℝ) : Ghost := fun n =>
  if n % 3 = 0 then digit ((u + 2) / 8) (n / 3)
  else if n % 3 = 1 then digit ((u + 2 + snow z) / 8) (n / 3)
  else if h : (n / 3) % (N + 1) < N then
    digit ((u + 2 + snow (m ⟨_, h⟩)) / 8) ((n / 3) / (N + 1))
  else false

def readLane (b : Ghost) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range k, (b i).toNat / (2 : ℝ) ^ (i + 1)

def estZ (τ : Ghost) (k : ℕ) : ℝ :=
  8 * (readLane (fun i => τ (3 * i + 1)) k - readLane (fun i => τ (3 * i)) k)

def estMass (τ : Ghost) (j : Fin N) (k : ℕ) : ℝ :=
  8 * (readLane (fun i => τ (3 * ((N + 1) * i + j) + 2)) k - readLane (fun i => τ (3 * i)) k)

def Faithful (m : Fin N → ℝ) (z : ℝ) (τ : Ghost) : Prop :=
  ∀ k, |estZ τ k - snow z| ≤ 8 / 2 ^ k ∧ ∀ j, |estMass τ j k - snow (m j)| ≤ 8 / 2 ^ k

/-- Guard at a score: the relevant prefix is stable through
a little interval. -/
def guard (m : Fin N → ℝ) (z : ℝ) (h : ℕ) (τ : Ghost) (score : ℝ) : Prop :=
  ∀ u, |u - score| ≤ ((h : ℝ) ^ 60)⁻¹ →
    u ∈ Set.Icc 0 1 ∧
      (ghost m z u).take (7 * h.size) = τ.take (7 * h.size)

open Filter NC Set

variable (m : Fin N → ℝ) (z : ℝ)

/-! ## Binary prefixes -/

private def chop (x : ℝ) (k : ℕ) : ℤ := ⌊x * 2 ^ k⌋

private theorem chop_succ (x : ℝ) (k : ℕ) :
    chop x (k + 1) = chop x k * 2 + (digit x k).toNat := by
  have h := Int.floor_div_natCast (x * 2 ^ (k + 1)) 2
  push_cast at h
  rw [show x * 2 ^ (k + 1) / 2 = x * 2 ^ k by rw [pow_succ]; ring] at h
  unfold chop digit
  rw [h, Bool.toNat]
  simp only [Bool.cond_eq_ite, decide_eq_true_eq]
  split <;> omega

private theorem chop_zero {x : ℝ} (hx : x ∈ Ico 0 1) : chop x 0 = 0 := by
  rw [chop, pow_zero, mul_one]
  exact Int.floor_eq_zero_iff.mpr hx

private theorem lane_chop {x : ℝ} (hx : x ∈ Ico 0 1) (k : ℕ) :
    readLane (digit x) k * 2 ^ k = chop x k := by
  induction k with
  | zero =>
    rw [readLane, Finset.range_zero, Finset.sum_empty, zero_mul, chop_zero hx, Int.cast_zero]
  | succ k ih =>
    rw [readLane, Finset.sum_range_succ, add_mul, div_mul_cancel₀ _ (by positivity), pow_succ,
      ← mul_assoc, chop_succ]
    push_cast
    rw [← ih]
    rfl

private theorem lane_order {L R s : ℝ} (hL : L ∈ Ico 0 1) (hR : R ∈ Ico 0 1)
    (hs : s ∈ Icc L R) {k : ℕ} (h : ∀ i ≤ k, digit L i = digit R i) :
    digit s k = digit L k := by
  have eq : chop L (k + 1) = chop R (k + 1) := by
    suffices ∀ i ≤ k + 1, chop L i = chop R i from this _ le_rfl
    intro i hi
    induction i with
    | zero => exact (chop_zero hL).trans (chop_zero hR).symm
    | succ i ih =>
      rw [chop_succ, chop_succ, ih (Nat.le_of_succ_le hi), h i (Nat.succ_le_succ_iff.mp hi)]
  have mono : Monotone (fun x => chop x (k + 1)) :=
    fun _ _ hx => Int.floor_mono (mul_le_mul_of_nonneg_right hx (by positivity))
  have he := le_antisymm ((mono hs.2).trans_eq eq.symm) (mono hs.1)
  exact congrArg (fun n : ℤ => decide (n % 2 = 1)) he

/-! ## Lanes -/

theorem abs_snow_lt (x : ℝ) : |snow x| < 1 := by
  have hp : 0 < 1 + |x| := by positivity
  rw [snow, abs_div, abs_of_pos hp, div_lt_one hp]
  exact lt_add_of_pos_left _ zero_lt_one

theorem snow_mul (x : ℝ) : snow x * (1 + |x|) = x :=
  div_mul_cancel₀ _ (by positivity)

theorem thaw (x : ℝ) : snow x / (1 - |snow x|) = x := by
  apply (div_eq_iff (sub_pos.mpr (abs_snow_lt x)).ne').mpr
  have hp : (0 : ℝ) < 1 + |x| := by positivity
  rw [snow, abs_div, abs_of_pos hp, one_sub_div hp.ne', add_sub_cancel_right, mul_one_div]

private theorem snow_sub (x y : ℝ) : |snow x - snow y| ≤ 2 * |x - y| := by
  have ident : (snow x - snow y) * (1 + |x|) = (x - y) - snow y * (|x| - |y|) := by
    linear_combination snow_mul x - snow_mul y
  have bound : |snow y * (|x| - |y|)| ≤ |x - y| := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_snow_lt y).le).trans
      (abs_abs_sub_abs_le_abs_sub ..)
  calc |snow x - snow y|
    _ ≤ |snow x - snow y| * (1 + |x|) :=
      le_mul_of_one_le_right (abs_nonneg _) (le_add_of_nonneg_right (abs_nonneg _))
    _ ≤ _ := by
      rw [← abs_of_pos (show 0 < 1 + |x| by positivity), ← abs_mul, ident, two_mul]
      exact (abs_sub ..).trans (add_le_add_right bound _)

private theorem score_eq (u : ℝ) (i : ℕ) :
    ghost m z u (3 * i) = digit ((u + 2) / 8) i := by simp [ghost]

private theorem input_eq (u : ℝ) (i : ℕ) :
    ghost m z u (3 * i + 1) = digit ((u + 2 + snow z) / 8) i := by
  rw [ghost, ite_eq_right (by omega), ite_eq_left (by omega), show (3 * i + 1) / 3 = i by omega]

private theorem third (u : ℝ) (n : ℕ) :
    ghost m z u (3 * n + 2) =
      if h : n % (N + 1) < N then
        digit ((u + 2 + snow (m ⟨_, h⟩)) / 8) (n / (N + 1))
      else false := by
  rw [ghost, ite_eq_right (by omega), ite_eq_right (by omega)]
  simp only [show (3 * n + 2) / 3 = n by omega]

private theorem mass_eq (u : ℝ) (j : Fin N) (i : ℕ) :
    ghost m z u (3 * ((N + 1) * i + j) + 2) = digit ((u + 2 + snow (m j)) / 8) i := by
  have h : j.val < N + 1 := Nat.lt_succ_of_lt j.isLt
  rw [third, Nat.add_comm _ (j : ℕ), Nat.add_mul_div_left _ _ (Nat.succ_pos _),
    Nat.div_eq_of_lt h, zero_add]
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h, j.isLt, ↓reduceDIte, Fin.eta]

private theorem score_ok {u : ℝ} (hu : u ∈ Icc 0 1) : (u + 2) / 8 ∈ Ico 0 1 := by
  constructor <;> linarith only [hu.1, hu.2]

private theorem offset_ok {u : ℝ} (hu : u ∈ Icc 0 1) (v : ℝ) :
    (u + 2 + snow v) / 8 ∈ Ico 0 1 := by
  obtain ⟨h, h'⟩ := abs_lt.mp (abs_snow_lt v)
  constructor <;> linarith only [hu.1, hu.2, h, h']

private theorem lane_error {x : ℝ} (hx : x ∈ Ico 0 1) (k : ℕ) :
    (x - readLane (digit x) k) * 2 ^ k ∈ Ico 0 1 := by
  rw [sub_mul, lane_chop hx]
  exact ⟨sub_nonneg.mpr (Int.floor_le _), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)⟩

private theorem est_err {u : ℝ} (hu : u ∈ Icc 0 1) (v : ℝ) (k : ℕ) :
    |8 * (readLane (digit ((u + 2 + snow v) / 8)) k - readLane (digit ((u + 2) / 8)) k) - snow v| ≤
      8 / 2 ^ k := by
  have h := lane_error (offset_ok hu v) k
  have h' := lane_error (score_ok hu) k
  have p : (0 : ℝ) < 2 ^ k := by positivity
  rw [le_div_iff₀ p, ← abs_of_pos p, ← abs_mul, abs_le]
  constructor
  · linear_combination 8 * h.2.le + 8 * h'.1
  · linear_combination 8 * h.1 + 8 * h'.2.le

theorem faithful_ghost {u : ℝ} (hu : u ∈ Icc 0 1) :
    Faithful m z (ghost m z u) := by
  intro k
  simp only [estZ, estMass, score_eq, input_eq, mass_eq]
  exact ⟨est_err hu _ _, fun _ => est_err hu _ _⟩

/-! ## Convexity of prefix fibers -/

private theorem third_cases (n : ℕ) :
    (∀ u, ghost m z u (3 * n + 2) = false) ∨ ∃ (j : Fin N) (i : ℕ), n = (N + 1) * i + j := by
  by_cases h : n % (N + 1) < N
  · exact .inr ⟨⟨_, h⟩, _, (Nat.div_add_mod n _).symm⟩
  · left
    intro u
    rw [third, dite_eq_right h]

theorem ordConnected_ghost (k : ℕ) (w : List Bool) :
    OrdConnected {u ∈ Icc 0 1 | (ghost m z u).take k = w} := by
  constructor
  rintro a ⟨ha, ha'⟩ b ⟨hb, hb'⟩ u hu
  refine ⟨⟨ha.1.trans hu.1, hu.2.trans hb.2⟩, Eq.trans (List.map_congr_left ?_) ha'⟩
  have hw := List.map_inj_left.mp (ha'.trans hb'.symm)
  simp only [List.mem_range] at hw ⊢
  have step (idx : ℕ → ℕ) (val : ℝ → ℝ) (hi : Monotone idx)
      (he : ∀ x i, ghost m z x (idx i) = digit (val x) i)
      (hv : Monotone val) (va : val a ∈ Ico 0 1) (vb : val b ∈ Ico 0 1)
      (i : ℕ) (hik : idx i < k) :
      ghost m z u (idx i) = ghost m z a (idx i) := by
    rw [he, he]
    apply lane_order va vb ⟨hv hu.1, hv hu.2⟩
    intro j hj
    rw [← he, ← he]
    exact hw _ ((hi hj).trans_lt hik)
  have h3 : Monotone (fun i => 3 * i : ℕ → ℕ) := fun _ _ h => Nat.mul_le_mul_left _ h
  have hval (c : ℝ) : Monotone (fun x => (x + 2 + c) / 8) :=
    fun _ _ h => div_le_div_of_nonneg_right (add_le_add_left (add_le_add_left h _) _) (by norm_num)
  intro r hr
  obtain ⟨n, h⟩ : ∃ n, r = 3 * n ∨ r = 3 * n + 1 ∨ r = 3 * n + 2 := ⟨r / 3, by omega⟩
  rcases h with rfl | rfl | rfl
  · exact step _ _ h3 (score_eq m z) (by simpa only [add_zero] using hval 0)
      (score_ok ha) (score_ok hb) n hr
  · exact step _ _ (h3.add_const 1) (input_eq m z) (hval _) (offset_ok ha _) (offset_ok hb _) n hr
  rcases third_cases m z n with h | ⟨j, i, rfl⟩
  · exact (h u).trans (h a).symm
  · exact step (fun i => 3 * ((N + 1) * i + j) + 2) _
      (fun _ _ h => Nat.add_le_add_right (h3 (Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _)) _)
      (fun x => mass_eq m z x j) (hval _) (offset_ok ha _) (offset_ok hb _) i hr

/-! ## Stability

Perturbing all operands by a small amount generally doesn't correspond to
changing just the score. But *each bit separately* reduces to this case.
-/

private theorem offset_shift {x x' s s' ε : ℝ}
    (hx : |x - x'| ≤ ε) (hs : |s - s'| ≤ ε) :
    ∃ u, |u - s| ≤ 3 * ε ∧ u + 2 + snow x = s' + 2 + snow x' := by
  refine ⟨s' - (snow x - snow x'), ?_, by abel⟩
  rw [sub_right_comm]
  refine (abs_sub ..).trans ?_
  rw [abs_sub_comm s' s]
  calc
    _ ≤ ε + 2 * ε := add_le_add hs ((snow_sub x x').trans
      (mul_le_mul_of_nonneg_left hx zero_le_two))
    _ = _ := by ring

private theorem stable {m' : Fin N → ℝ} {z' s s' ε : ℝ}
    {τ : Ghost} {h : ℕ} (hg : guard m z h τ s)
    (hm : ∀ i, |m i - m' i| ≤ ε) (hz : |z - z'| ≤ ε) (hs : |s - s'| ≤ ε)
    (he : 3 * ε ≤ ((h : ℝ) ^ 60)⁻¹) :
    (ghost m' z' s').take (7 * h.size) = τ.take (7 * h.size) := by
  apply List.map_congr_left
  intro n hn
  have guard_eq u (hu : |u - s| ≤ 3 * ε) : ghost m z u n = τ n :=
    List.map_inj_left.mp (hg u (hu.trans he)).2 n hn
  have hw : |s' - s| ≤ 3 * ε :=
    (abs_sub_comm ..).trans_le (hs.trans
      (le_mul_of_one_le_left ((abs_nonneg _).trans hs) (by norm_num)))
  unfold ghost at guard_eq ⊢
  by_cases h0 : n % 3 = 0
  · simp only [ite_eq_left h0] at guard_eq ⊢
    exact guard_eq _ hw
  simp only [ite_eq_right h0] at guard_eq ⊢
  by_cases h1 : n % 3 = 1
  · obtain ⟨u, hu, heq⟩ := offset_shift hz hs
    simp only [ite_eq_left h1] at guard_eq ⊢
    rw [← guard_eq u hu, heq]
  simp only [ite_eq_right h1] at guard_eq ⊢
  by_cases hi : n / 3 % (N + 1) < N
  · obtain ⟨u, hu, heq⟩ := offset_shift (hm ⟨_, hi⟩) hs
    simp only [dite_eq_left hi] at guard_eq ⊢
    rw [← guard_eq u hu, heq]
  simp only [dite_eq_right hi] at guard_eq ⊢
  exact guard_eq _ hw

/-! ## Depth and precision -/

theorem depth_le (B : ℕ) : ∀ᶠ h : ℕ in atTop, ghostBits (B * h) ≤ 7 * h.size := by
  filter_upwards [eventually_ge_atTop (2 ^ (6 * (B.size + 2)))] with h hh
  have h1 := Nat.lt_size.mpr hh
  have h2 := size_mul B h
  have h3 := size_add (B * h) 1
  rw [Nat.size_one] at h3
  unfold ghostBits
  omega

variable {α : Type} {C : Ctx α}

theorem poly_le_two_pow_sqrt {f : α → ℕ} (hf : C.Poly f)
    (hn : Tendsto C.n C.l atTop) :
    ∀ᶠ a in C.l, f a ≤ 2 ^ (C.n a).sqrt := by
  have h := hf.size_polylog
  obtain ⟨k, hk⟩ := Polylog.rate (h.mul h) (1 / 2) (half_pos zero_lt_one)
  filter_upwards [hk, (tendsto_natCast_atTop_atTop.comp hn).eventually
    (eventually_ge_atTop (k * 2))] with a hk hk'
  rw [zero_add, one_div, ← div_eq_inv_mul] at hk
  apply le_of_lt
  exact Nat.size_le.mp <| Nat.le_sqrt.mpr <| (Nat.cast_le (α := ℝ)).mp (hk.trans
    ((add_le_add le_rfl ((le_div_iff₀ zero_lt_two).mpr hk')).trans_eq (add_halves _)))

/-! ## NC -/

private theorem runs_digit {x : α → ℝ} {i : α → ℕ}
    (hx : RunsQ .nc C x) (hi : Runs .nc C i) (hp : C.Poly i) :
    Runs .nc C (fun a => digit (x a) (i a)) := by
  unfold digit; nc

private theorem runs_bit {w : α → Fin N → ℝ} {z s : α → ℝ} {i : α → ℕ}
    (hw : ∀ j, RunsQ .nc C (fun a => w a j))
    (hz : RunsQ .nc C z) (hs : RunsQ .nc C s) (hi : Runs .nc C i) (hp : C.Poly i) :
    Runs .nc C (fun a => ghost (w a) (z a) (s a) (i a)) := by
  have hp' : C.Poly (fun a => i a / 3) :=
    hp.mono (Eventually.of_forall (fun _ => Nat.div_le_self ..))
  unfold ghost snow
  refine Runs.ite (by nc) (runs_digit (by nc) (by nc) hp') ?_
  refine Runs.ite (by nc) (runs_digit (by nc) (by nc) hp') ?_
  refine Runs.dite (by nc) ?_ (Runs.const _)
  have e := Ext.pull C (Subtype.val : {a // i a / 3 % (N + 1) < N} → α)
  have hw' : RunsQ .nc (C.pull Subtype.val)
      (fun a : {a // i a / 3 % (N + 1) < N} => w a.val ⟨_, a.property⟩) := by
    apply RunsQ.eval_finite (fun j => (hw j).lift e)
    nc
  exact runs_digit (by nc) (by nc) ((e.poly hp').mono
    (Eventually.of_forall fun _ => Nat.div_le_self ..))

private theorem runs_prefix {w : α → Fin N → ℝ} {z s : α → ℝ} {k : α → ℕ}
    (hw : ∀ j, RunsQ .nc C (fun a => w a j))
    (hz : RunsQ .nc C z) (hs : RunsQ .nc C s)
    (hk : Runs .nc C k) (hp : C.Poly k) :
    Runs .nc C (fun a => (ghost (w a) (z a) (s a)).take (k a)) := by
  apply Runs.list hk hp
  intro _ _ _ e i hi hlt
  exact runs_bit (fun j => (hw j).lift e) (hz.lift e) (hs.lift e) hi
    ((e.poly hp).mono (hlt.mono fun _ => Nat.le_of_lt))

theorem free {m : Fin N → ℝ} {G : Set ℝ} {C : Ctx α} {z score : α → ℝ}
    {τ : α → Ghost} {h : α → ℕ}
    (hz : Sample C m G z) (hs : HasSample C score)
    (hh : Slot C h) (hp : ∀ᶠ a in C.l, 0 < h a)
    (hg : ∀ᶠ a in C.l, guard m (z a) (h a) (τ a) (score a)) :
    Runs .nc C (fun a => (τ a).take (7 * (h a).size)) := by
  choose m' hm' em using hz.mass
  obtain ⟨z', hz', ez⟩ := hz.invariant
  obtain ⟨s', hs', es⟩ := hs
  obtain ⟨hh, bh⟩ := hh
  have hr := runs_prefix (k := fun a => 7 * (h a).size) (w := fun a j => m' j a) hm' hz' hs'
    (by nc) ((IsPoly.const 7).mul bh.size)
  apply hr.congr
  have b : C.Poly (fun a => 3 * (h a) ^ 60) := (IsPoly.const _).mul (bh.pow _)
  filter_upwards [poly_le_two_pow_sqrt b hz.tendsto, hp, hg, eventually_all.mpr em, ez, es]
    with a hb hp hg em ez es
  apply stable _ _ hg em ez es
  rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast hb

theorem runs_index {τ : α → Ghost} {k i : α → ℕ}
    (h : Runs .nc C (fun a => (τ a).take (k a))) (hi : Runs .nc C i)
    (hi' : ∀ᶠ a in C.l, i a < k a) :
    Runs .nc C (fun a => τ a (i a)) := by
  have : Runs .nc C (fun a => ((τ a).take (k a))[i a]?.getD false) := by nc
  exact this.congr (hi'.mono fun a ha => by
    simp [Ghost.take, ha])

private theorem runs_lane {τ : α → Ghost} {k : α → ℕ}
    (hk : Slot C k) (h : Runs .nc C (fun a => (τ a).take (3 * k a)))
    (c : ℕ) (hc : c < 3) :
    RunsQ .nc C (fun a => readLane (fun i => τ a (3 * i + c)) (k a)) := by
  apply RunsQ.sum_range hk.runs hk.poly
  intro _ _ _ e i hi hi'
  have bi := (e.poly hk.poly).mono (hi'.mono fun _ => Nat.le_of_lt)
  have bit := runs_index (i := fun a => 3 * i a + c) (h.lift e) (by nc)
    (hi'.mono fun _ ha => by omega)
  nc

theorem runsQ_estZ {C : Ctx α} {τ : α → Ghost} {k : α → ℕ}
    (hk : Slot C k) (h : Runs .nc C (fun a => (τ a).take (3 * k a))) :
    RunsQ .nc C (fun a => estZ (τ a) (k a)) :=
  RunsQ.mul (by nc) ((runs_lane hk h 1 (by decide)).sub (runs_lane hk h 0 (by decide)))

end OAI.MathematicalPhysics.NewtonianGravity.One.Echo
