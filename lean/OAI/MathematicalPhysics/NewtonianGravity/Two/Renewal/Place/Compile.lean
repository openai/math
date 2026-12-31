module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Place.Schedule
import OAI.MathematicalPhysics.NewtonianGravity.Two.Ops
import OAI.MathematicalPhysics.NewtonianGravity.Bound

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Place

set_option maxSynthPendingDepth 3

open Exec Job Set Filter Metric

variable {d : ℕ} {c : Config d}

local notation "P" => PC d
local notation "Chart" => PC d ≃ PC d

/-! ## Powers of the resolution -/

/-- The scale `N^k`, where `N = 16^n`. -/
def tier (n k : ℕ) : ℝ := (resolution n : ℝ) ^ k

/-- The precision `N^{-k}`. -/
def tiny (n k : ℕ) : ℝ := (tier n k)⁻¹

private theorem one_resolution (n : ℕ) : 1 ≤ (resolution n : ℝ) := by
  have h : 1 ≤ resolution n := Nat.one_le_pow n 16 (by decide)
  exact_mod_cast h

theorem one_tier (n k : ℕ) : 1 ≤ tier n k := one_le_pow₀ (one_resolution n)

theorem tier_pos (n k : ℕ) : 0 < tier n k := lt_of_lt_of_le zero_lt_one (one_tier n k)

theorem tiny_pos (n k : ℕ) : 0 < tiny n k := inv_pos.mpr (tier_pos ..)

theorem tiny_le (n k : ℕ) : tiny n k ≤ 1 := inv_le_one_of_one_le₀ (one_tier ..)

theorem tier_mono (n : ℕ) {i j : ℕ} (h : i ≤ j) : tier n i ≤ tier n j :=
  pow_le_pow_right₀ (one_resolution n) h

theorem tiny_anti (n : ℕ) {i j : ℕ} (h : i ≤ j) : tiny n j ≤ tiny n i :=
  (inv_le_inv₀ (tier_pos ..) (tier_pos ..)).mpr (tier_mono n h)

theorem tier_zero (n : ℕ) : tier n 0 = 1 := pow_zero _
theorem tier_one (n : ℕ) : tier n 1 = resolution n := pow_one _
theorem tier_add (n i j : ℕ) : tier n (i + j) = tier n i * tier n j := pow_add ..

theorem tier_tiny (n k : ℕ) : tier n k * tiny n k = 1 :=
  mul_inv_cancel₀ (tier_pos ..).ne'

theorem tiny_add (n i j : ℕ) : tiny n (i + j) = tiny n i * tiny n j := by
  unfold tiny
  rw [tier_add, mul_inv]

theorem tier_tiny_add (n i j : ℕ) : tier n i * tiny n (i + j) = tiny n j := by
  rw [tiny_add, ← mul_assoc, tier_tiny, one_mul]

theorem eventually_tier (a : ℝ) : ∀ᶠ n in atTop, a ≤ tier n 1 := by
  simp only [tier_one]
  exact resolution_limit.eventually (eventually_ge_atTop a)

theorem tier_gain {n i j : ℕ} {a : ℝ} (ha : a ≤ tier n 1) (h : i < j) :
    a * tier n i ≤ tier n j :=
  calc
    _ ≤ tier n (i + 1) := by
      rw [tier_add, mul_comm (tier ..)]
      exact mul_le_mul_of_nonneg_right ha (tier_pos ..).le
    _ ≤ _ := tier_mono n h

theorem tiny_gain {n i j : ℕ} {a : ℝ} (ha : a ≤ tier n 1) (h : i < j) :
    a * tiny n j ≤ tiny n i := by
  refine (mul_le_mul ha (tiny_anti n h) (tiny_pos ..).le (tier_pos ..).le).trans ?_
  rw [Nat.succ_eq_add_one, Nat.add_comm, tier_tiny_add]

private theorem cast_tier (n k : ℕ) : ((resolution n ^ k : ℕ) : ℝ) = tier n k :=
  Nat.cast_pow ..

theorem tier_bits (n k : ℕ) : tier n k = 2 ^ (4 * k * n) := by
  unfold tier resolution
  rw [Nat.cast_pow, Nat.mul_right_comm, pow_mul _ (4 * n), pow_mul _ 4]
  norm_num

private theorem dyad_tier (n k bits : ℕ) : DyadAt bits (tier n k) := by
  rw [← cast_tier]
  exact DyadAt.natCast _

private theorem dyad_tiny (n k : ℕ) : DyadAt (4 * k * n) (tiny n k) := by
  rw [tiny, tier_bits]
  exact DyadAt.inv_two_pow _

/-! ## Changing units of a kick -/

/-- Resizing factor on the time when changing coordinates via `z ↦ S • z`. -/
def factor (S : ℝ) : Gen d → ℝ
  | .ct | .q _ | .p _ => S
  | .qs _ | .ps _ | .mix .. => 1
  | .qc _ | .pc _ => S⁻¹

theorem factor_cases (S : ℝ) (g : Gen d) :
    factor S g = S ∨ factor S g = 1 ∨ factor S g = S⁻¹ := by
  cases g <;> simp only [factor, true_or, or_true]

theorem factor_step {S : ℝ} (hS : S ≠ 0) (g : Gen d) (t : ℝ) (z : P) :
    g.step (factor S g * t) (S • z) = S • g.step t z := by
  suffices h : factor S g • g.X (S • z) = S • g.X z by
    rw [Gen.step, Gen.step, mul_comm, mul_smul, h, smul_add, smul_comm S t]
  have key : S⁻¹ * S ^ 2 = S := by rw [sq, ← mul_assoc, inv_mul_cancel₀ hS, one_mul]
  cases g <;>
    simp only [Gen.X, factor, one_mul, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
      smul_eq_mul, mul_pow, smul_neg, smul_add, smul_smul, ← mul_assoc, key]

/-! ## Compilation -/

/-- Sufficient budget for a data-unit word. Length `≤ N`, time per step
`≤ N^10`, all times dyadic with denominator `2^(Bn)`. -/
structure Budget (n B : ℕ) (w : Word d) : Prop where
  length : (w.length : ℝ) ≤ tier n 1
  coeffs : ∀ a ∈ w, |a.2| ≤ tier n 10 ∧ DyadAt (B * n) a.2

private theorem Budget.dyadic {n B : ℕ} {w : Word d} (hw : Budget n B w) : w.Dyadic :=
  fun a ha => (hw.coeffs a ha).2.isDyad

/-- Sufficient prefix bound (data units). -/
private def Trace (c : Config d) (K : Set P) (f : Chart) (w : Word d) : Prop :=
  ∀ v : Word d, v <+: w → Small c K (f.trans v.equiv) (c.N ^ 20)

private def time (n : ℕ) (a : Gen d × ℝ) : ℝ :=
  (factor (tiny n 24) a.1 * a.2) * tiny n 34

private def block (n : ℕ) (a : Gen d × ℝ) : Word d :=
  List.replicate (resolution n ^ 34) (a.1, time n a)

variable {s : Setup d} {n B : ℕ} {w : Word d} {K : Set (PC d)} {f : PC d ≃ PC d}

private theorem time_virtual (hn : 4 * 24 + B + 4 * 34 ≤ n)
    (a : Gen d × ℝ) (ha : |a.2| ≤ tier n 10) (da : DyadAt (B * n) a.2) :
    Virtual (n ^ 2) (a.1, time n a) := by
  have h : |factor (tiny n 24) a.1| ≤ tier n 24 ∧
      DyadAt (4 * 24 * n) (factor (tiny n 24) a.1) := by
    rcases factor_cases (tiny n 24) a.1 with h | h | h <;> rw [h]
    · rw [abs_of_pos (tiny_pos ..)]
      exact ⟨(tiny_le ..).trans (one_tier ..), dyad_tiny ..⟩
    · rw [abs_one]
      exact ⟨one_tier .., DyadAt.one⟩
    · rw [tiny, inv_inv, abs_of_pos (tier_pos ..)]
      exact ⟨le_rfl, dyad_tier ..⟩
  constructor
  · change |time n a| ≤ _
    rw [time, abs_mul, abs_mul, abs_of_pos (tiny_pos ..)]
    have hp := mul_le_mul h.1 ha (abs_nonneg _) (tier_pos ..).le
    rw [← tier_add] at hp
    exact (mul_le_mul_of_nonneg_right hp (tiny_pos n 34).le).trans (tier_tiny n 34).le
  · refine ((h.2.mul da).mul (dyad_tiny n 34)).mono ?_
    rw [← Nat.add_mul, ← Nat.add_mul, sq]
    exact Nat.mul_le_mul_right _ hn

private theorem blocks_length {α β : Type} (l : List α) (g : α → List β)
    (k : ℕ) (hg : ∀ a, (g a).length = k) :
    (l.flatMap g).length = l.length * k := by
  induction l with
  | nil => exact (Nat.zero_mul _).symm
  | cons a l ih =>
    rw [List.flatMap_cons, List.length_append, ih, hg, List.length_cons,
      Nat.add_mul, Nat.one_mul, Nat.add_comm]

private theorem compile_cost (hn : 4 * 24 + B + 4 * 34 ≤ n) (hw : Budget n B w) :
    Cost (s.cfg n) 1 (w.flatMap (block n)) where
  virtual i hi := by
    obtain ⟨a, ha, h⟩ := List.mem_flatMap.mp hi
    obtain ⟨-, rfl⟩ := List.mem_replicate.mp h
    exact time_virtual hn a (hw.coeffs a ha).1 (hw.coeffs a ha).2
  length := by
    rw [blocks_length w (block n) (resolution n ^ 34) (fun _ => List.length_replicate),
      Nat.cast_mul, cast_tier, Nat.cast_one, one_mul]
    refine (mul_le_mul_of_nonneg_right hw.length (tier_pos ..).le).trans ?_
    rw [← tier_add]
    exact tier_mono n (by decide : 1 + 34 ≤ 38)

private theorem replicate_act (k : ℕ) (g : Gen d) (t : ℝ) (z : P) :
    Word.act (List.replicate k (g, t)) z = g.step (k * t) z := by
  induction k generalizing z with
  | zero => rw [Nat.cast_zero, zero_mul, Gen.step_zero]; rfl
  | succ k ih =>
    rw [List.replicate_succ, Word.act_cons, ih, ← Gen.step_add, Nat.cast_succ,
      add_mul, one_mul, add_comm]

private theorem chamber_apply (n : ℕ) (f : Chart) (z : P) :
    chamber (resolution n) f z = tiny n 24 • f z :=
  dil_apply (tiny_pos n 24).ne' _

private theorem chamber_bound (h : Small (s.cfg n) K f (tier n 20)) :
    Small (s.cfg n) K (chamber (resolution n) f) (resolution n : ℝ)⁻¹ := by
  intro x hx
  rw [show ⇑(chamber (resolution n) f) = fun z => tiny n 24 • f z from
    funext (chamber_apply n f)]
  refine ((h x hx).const_smul _).mono ?_
  rw [abs_of_pos (tiny_pos ..), mul_comm, tier_tiny_add n 20 4, ← tier_one]
  exact tiny_anti n (by decide : 1 ≤ 4)

/-- Each new placement interpolates between the two original ones. -/
private theorem block_interpolate (n : ℕ) (a : Gen d × ℝ) (f : Chart) (k : ℕ) :
    ⇑((chamber (resolution n) f).trans
        (Word.equiv (List.replicate k (a.1, time n a)))) =
      fun z =>
        let r := k * tiny n 34
        (1 - r) • (chamber (resolution n) f z)
          + r • (chamber (resolution n) (f.trans (Word.equiv [a])) z) := by
  funext z
  rw [Equiv.trans_apply, Word.coe_equiv, replicate_act]
  have he : chamber (resolution n) (f.trans (Word.equiv [a])) z =
      a.1.step (factor (tiny n 24) a.1 * a.2) (chamber (resolution n) f z) := by
    rw [chamber_apply, chamber_apply, factor_step (tiny_pos ..).ne']
    rfl
  dsimp only
  rw [he, Gen.step, Gen.step, smul_add, ← add_assoc, ← add_smul, sub_add_cancel, one_smul,
    smul_smul, time, mul_assoc (k : ℝ) (tiny ..), mul_comm (tiny ..)]

private theorem block_moves (a : Gen d × ℝ)
    (start : Small (s.cfg n) K f (tier n 20))
    (finish : Small (s.cfg n) K (f.trans (Word.equiv [a])) (tier n 20)) :
    Moves (s.cfg n) K f (f.trans (Word.equiv [a])) (block n a) where
  endpoint := by
    refine Equiv.ext (fun z => ?_)
    rw [show (s.cfg n).N = resolution n from rfl, block, block_interpolate]
    dsimp only
    rw [cast_tier, tier_tiny, sub_self, zero_smul, zero_add, one_smul]
  small x hx v hv := by
    obtain ⟨len, hv'⟩ := List.prefix_replicate_iff.mp hv
    have len' : (v.length : ℝ) ≤ tier n 34 := by
      rw [← cast_tier]; exact Nat.cast_le.mpr len
    have hr := mul_nonneg (Nat.cast_nonneg (α := ℝ) v.length) (tiny_pos n 34).le
    have hr' := (mul_le_mul_of_nonneg_right len' (tiny_pos n 34).le).trans (tier_tiny ..).le
    rw [hv', show (s.cfg n).N = resolution n from rfl, block_interpolate]
    refine (((chamber_bound start x hx).const_smul _).add
      ((chamber_bound finish x hx).const_smul _)).mono ?_
    rw [abs_of_nonneg hr, abs_of_nonneg (sub_nonneg.mpr hr'), ← add_mul,
      sub_add_cancel, one_mul]

private theorem compile_moves (hw : Trace (s.cfg n) K f w) :
    Moves (s.cfg n) K f (f.trans w.equiv) (w.flatMap (block n)) := by
  induction w generalizing f with
  | nil =>
    refine ⟨rfl, fun x hx v hv => ?_⟩
    rw [List.prefix_nil.mp hv]
    exact chamber_bound (hw [] List.nil_prefix) x hx
  | cons a w ih =>
    have start : Small (s.cfg n) K f (tier n 20) := hw [] List.nil_prefix
    have first := block_moves a start (hw [a] ⟨_, rfl⟩)
    rw [List.flatMap_cons, show a :: w = [a] ++ w from rfl, Word.equiv_append,
      ← Equiv.trans_assoc]
    refine first.trans (ih ?_)
    rintro v ⟨u, hu⟩
    exact hw (a :: v) ⟨u, by rw [List.cons_append, hu]⟩

/-- Compile a data-unit word for all uses (with prefix bounds). -/
private theorem converter (s : Setup d) (B : ℕ) :
    ∀ᶠ n in atTop, ∀ w : Word d, Budget n B w →
      ∃ v, Cost (s.cfg n) 1 v ∧ ∀ {K : Set P} {f : Chart}, Trace (s.cfg n) K f w →
        Moves (s.cfg n) K f (f.trans w.equiv) v := by
  filter_upwards [eventually_ge_atTop (4 * 24 + B + 4 * 34)] with n hn
  exact fun _ hw => ⟨_, compile_cost hn hw, compile_moves⟩

/-! ## Elementary motions -/

private theorem play (s : Setup d) (B : ℕ) (R : ℝ) :
    ∀ᶠ n in atTop, ∀ v : Word d, v.length ≤ B →
      (∀ a ∈ v, |a.2| ≤ B ∧ DyadAt (B * n) a.2) →
      CanRun (s.cfg n) R v := by
  let k := s.k + 1
  obtain ⟨M, hM⟩ := Word.exists_cBound d k B B R
  filter_upwards [converter s B, eventually_tier B,
    eventually_tier (k.factorial * M * max 1 R ^ k)] with n conv hb bound
  intro v len coeffs
  have budget : Budget n B v :=
    ⟨(Nat.cast_le.mpr len).trans hb,
      fun a ha => ⟨(coeffs a ha).1.trans (hb.trans (tier_mono n (by decide))), (coeffs a ha).2⟩⟩
  obtain ⟨_, cost, move⟩ := conv _ budget
  refine ⟨_, cost, fun f K hf => move ?_⟩
  intro w hw x hx
  have h := hM w (hw.length_le.trans len) (fun a ha => (coeffs a (hw.subset ha)).1)
    (f x) (hf x hx).norm_le
  exact (h.comp (hf x hx)).mono (bound.trans (tier_mono n (by decide : 1 ≤ 20)))

private theorem coord {u t : ℝ} (hu : IsDyad u) (ht : IsDyad t) :
    ∀ᶠ n in atTop,
      |u + tier n 8 * t| ≤ tier n 10 ∧ DyadAt n (u + tier n 8 * t) := by
  obtain ⟨i, hu⟩ := isDyad_iff.mp hu
  obtain ⟨j, ht⟩ := isDyad_iff.mp ht
  filter_upwards [eventually_tier (|u| + |t|), eventually_ge_atTop i,
    eventually_ge_atTop j] with n h hi hj
  constructor
  · refine (abs_add_le ..).trans (le_trans ?_ (tier_gain h (by decide : 8 < 10)))
    rw [abs_mul, abs_of_pos (tier_pos ..), add_mul, mul_comm |t|]
    exact add_le_add (le_mul_of_one_le_right (abs_nonneg _) (one_tier ..)) le_rfl
  · exact (hu.mono hi).add (((dyad_tier n 8 0).mul ht).mono (by simpa only [zero_add] using hj))

private theorem translate_budget {u t : P} (hu : DyadPoint u) (ht : DyadPoint t) :
    ∀ᶠ n in atTop, Budget n 1 (Word.translate (u + tier n 8 • t)) := by
  filter_upwards [eventually_tier (↑(d * 2) : ℝ),
    eventually_all.mpr fun i => coord (hu.1 i) (ht.1 i),
    eventually_all.mpr fun i => coord (hu.2 i) (ht.2 i)] with n hn hq hp
  constructor
  · unfold Word.translate Word.separate
    rw [blocks_length _ _ 2, List.length_finRange]
    · exact hn
    · exact fun _ => rfl
  · intro a ha
    rw [one_mul]
    obtain ⟨i, -, hi⟩ := List.mem_flatMap.mp ha
    rcases List.mem_cons.mp hi with rfl | hi'
    · exact ⟨(abs_neg _).le.trans (hp i).1, (hp i).2.neg⟩
    · obtain rfl := List.mem_singleton.mp hi'
      exact hq i

/-- Words of constant-field kicks have additive costs on bounds for all jets. -/
private theorem bound_const_word {R C : ℝ}
    (hw : ∀ a ∈ w, ∃ u : P, ‖u‖ ≤ C ∧ ∀ z, a.1.step a.2 z = z + u)
    (hf : Small c K f R) :
    Small c K (f.trans w.equiv) (R + w.length * C) := by
  induction w generalizing f R with
  | nil =>
    rw [List.length_nil, Nat.cast_zero, zero_mul, add_zero]
    exact hf
  | cons a w ih =>
    obtain ⟨⟨u, hu, e⟩, hw'⟩ := List.forall_mem_cons.mp hw
    rw [List.length_cons, Nat.cast_succ, add_comm _ (1 : ℝ), add_mul, one_mul, ← add_assoc]
    suffices h : Small c K (f.trans (Word.equiv [a])) (R + C) from ih hw' h
    intro x hx
    rw [show ⇑(f.trans (Word.equiv [a])) = fun z => f z + u from funext (fun _ => e _)]
    exact (hf x hx).add ((CBound.const u).mono hu)

private theorem translate_const (v : P) (a) (ha : a ∈ Word.translate v) (z : P) :
    a.1.step a.2 z = z + a.2 • a.1.X 0 := by
  obtain ⟨i, -, hi⟩ := List.mem_flatMap.mp ha
  rcases List.mem_cons.mp hi with rfl | hi'
  · rfl
  obtain rfl := List.mem_singleton.mp hi'
  rfl

private theorem translate_trace {v : P}
    (hn : 2 ≤ tier n 1) (fields : ∀ g : Gen d, ‖g.X 0‖ ≤ tier n 1)
    (hw : Budget n B (Word.translate v)) (hf : Small (s.cfg n) K f (tier n 5)) :
    Trace (s.cfg n) K f (Word.translate v) := by
  intro w pre
  refine (bound_const_word (C := tier n 11) ?_ hf).mono ?_
  · intro a ha
    have h := pre.subset ha
    refine ⟨_, ?_, translate_const v a h⟩
    rw [norm_smul, Real.norm_eq_abs, tier_add n 10 1]
    exact mul_le_mul (hw.coeffs a h).1 (fields _) (norm_nonneg _) (tier_pos ..).le
  · refine le_trans ?_ (tier_gain hn (by decide : 12 < 20))
    rw [two_mul]
    refine add_le_add (tier_mono n (by decide)) ?_
    rw [tier_add n 1 11]
    exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr pre.length_le).trans hw.length)
      (tier_pos ..).le

theorem motions : Motions where
  play := play
  shift {d} s u t hu ht := by
    filter_upwards [converter s 1, translate_budget hu ht, eventually_tier 2,
      eventually_all.mpr fun g : Gen d => eventually_tier ‖g.X 0‖] with n conv hw hn fields
    obtain ⟨_, cost, move⟩ := conv _ hw
    refine ⟨_, cost, fun f K hf => ?_⟩
    let v := u + tier n 8 • t
    have e : tr f (u + (s.cfg n).N ^ 8 • t) = f.trans (Word.translate v).equiv :=
      Equiv.ext (fun _ => (Word.act_translate ..).symm)
    rw [e]
    exact move (translate_trace hn fields hw hf)

/-! ## Reducing packet jobs to data-unit approximation -/

variable {L : Layout d} {I J : Type}

/-- Raw approximation in data units, to `C^k` precision `N^{-D}`.
Bound placements at all word prefixes by `N^10`. -/
structure Approx (A : Pattern L I J) (k D n : ℕ) (w : Word d) : Prop where
  close (i : I) (x : P) : x ∈ A.patch i →
    CBound k (fun z => w.act (z + A.seed i) + - A.offset (resolution n) i -
      L.model (resolution n) (A.role i) z) x (tiny n D)
  prefixes (i : I) (x : P) : x ∈ A.patch i → ∀ v : Word d, v <+: w →
    CBound k (fun z => v.act (z + A.seed i)) x (tier n 10)

/-- Data-unit approximation theorem. -/
def Approximation : Prop :=
  ∀ {d : ℕ}, 2 ≤ d → ∀ {L : Layout d} {I J : Type} [Finite I] [Finite J]
    (A : Pattern L I J), A.Valid → ∀ k D, ∃ B, ∀ᶠ n in atTop,
      ∃ w, Budget n B w ∧ Approx A k D n w

private def amplification (k : ℕ) (R : ℝ) : ℝ := k.factorial * max 1 R ^ k

private theorem amplify {k : ℕ} {R T : ℝ} {x : P} {f g : P → P}
    (hf : CBound k f x R) (hg : CBound k g (f x) T) :
    CBound k (fun z => g (f z)) x (amplification k R * T) := by
  rw [amplification, mul_right_comm]
  exact hg.comp hf

private theorem model_room (L : Layout d) (k : ℕ) (R : ℝ) :
    ∀ᶠ n in atTop, ∀ (b : Fin L.n) (f g : P → P) (x : P),
      CBound k f x R →
      CBound k (fun z => g z - L.model (resolution n) b (f z)) x 1 →
      CBound k g x (tier n 5) := by
  refine eventually_all.mpr fun b => ?_
  obtain ⟨B, hB⟩ : ∃ B, ∀ a ∈ L.h b, |a.2| ≤ B := by
    obtain ⟨B, hB⟩ := ((L.h b).finite_toSet.image (fun a => |a.2|)).bddAbove
    exact ⟨B, fun _ ha => hB (mem_image_of_mem _ ha)⟩
  obtain ⟨M, hM⟩ := Word.exists_cBound d k (L.h b).length B R
  filter_upwards [eventually_tier (1 + amplification k R * M)] with n hn
  intro f g x hf hg
  have shrink : CBound k (fun z => tiny n 4 • f z) x R := by
    refine (hf.const_smul _).mono ?_
    rw [abs_of_pos (tiny_pos ..)]
    exact mul_le_of_le_one_left hf.nonneg (tiny_le ..)
  have model : CBound k (fun z => L.model (resolution n) b (f z)) x
      (amplification k R * M * tier n 4) := by
    have h := amplify shrink (hM _ le_rfl hB _ shrink.norm_le)
    refine (h.const_smul (tier n 4)).mono ?_
    rw [abs_of_pos (tier_pos ..), mul_comm]
  have := hg.add model
  simp only [sub_add_cancel] at this
  refine this.mono (le_trans ?_ (tier_gain hn (by decide : 4 < 5)))
  rw [add_mul, one_mul]
  exact add_le_add (one_tier ..) le_rfl

theorem Approximation.placement (h : Approximation) : Placement := by
  intro d hd s L I J _ _ A valid
  let D := 3 * s.C * s.D
  let k := s.k + 1
  obtain ⟨B, exists_approx⟩ := h hd A valid k (D + 1)
  filter_upwards [exists_approx, converter s B, model_room L k s.R,
    eventually_tier (amplification k s.R)] with n approx conv room hn
  obtain ⟨w, hw, ha⟩ := approx
  obtain ⟨v, cost, move⟩ := conv _ hw
  let g (i : I) :=
    ((Equiv.addRight (A.seed i)).trans w.equiv).trans
      (Equiv.addRight (- A.offset (resolution n) i))
  refine ⟨⟨v, g⟩, cost, ?_, ?_, ?_⟩
  · intro i
    have dyad : DyadPoint (A.offset (resolution n) i) :=
      (valid.tags _).smul (dyad_tier n 8 0).isDyad
    exact ((Exact.addRight (valid.seeds i)).trans (Exact.word hw.dyadic)).trans
      (Exact.addRight dyad.neg)
  · intro i f x hf hx
    have close : CBound k (fun z => (f.trans (g i)) z -
        L.model (resolution n) (A.role i) (f z)) x (tiny n D) :=
      (amplify hf (ha.close _ _ hx)).mono (tiny_gain hn (Nat.lt_succ_self D))
    have δ : (s.cfg n).δ = tiny n D := by rw [tiny, tier, pow_mul]; rfl
    rw [δ]
    exact ⟨room _ _ _ _ hf (close.mono (tiny_le ..)), close⟩
  · intro i f K hf maps
    have e : tr (f.trans (g i)) (A.offset (resolution n) i) =
        (tr f (A.seed i)).trans w.equiv :=
      Equiv.ext (fun _ => neg_add_cancel_right ..)
    change Moves _ _ _ (tr (f.trans (g i)) (A.offset (resolution n) i)) v
    rw [e]
    apply move
    intro u hu x hx
    exact (amplify (hf x hx) (ha.prefixes _ _ (maps hx) u hu)).mono
      (tier_gain hn (by decide : 10 < 20))

end OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Place
