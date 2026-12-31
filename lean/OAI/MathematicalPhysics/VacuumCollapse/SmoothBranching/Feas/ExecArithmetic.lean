module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ExecSession

/-!
# FEAS arithmetic

* Ring and lattice operations on computable reals, also inverse when
  separated from zero.
* Vector arithmetic and complex numbers.
* Approximate decisions (overlapping branches) and approximate rounding.
* Interactions with exact integers.
* Square root.
* Some operations over fixed finite types (including matrix inverse).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped FilterAll Ultra.Grow
open Ultra

variable {M : Model} {P : Plan} {W : Work}
variable {x y : Var ℝ}

/-! ## Approximations -/

theorem Comp.of_approx
    (mod : ∀ [Point], Active W → x ≲[P.poly] 1) (r : ExactRat P W y)
    (err : ∀ [Point], Active W → x - y ≺[P.poly] 1) :
    Comp P W x :=
  comp_real.mpr ⟨.of mod, y, r, .of err⟩

theorem ExactRat.feasible (P : Plan) (r : ExactRat P W x)
    (m : ∀ [Point], Active W → x ≲[P.poly] 1) :
    Comp P W x :=
  r.comp (.of m)

/-! ## Constants -/

theorem Plan.std_bound (P : Plan) [Point] {x : Hy ℝ} (hx : Std P.stage x) :
    x ≲[P.poly] 1 := by
  ugrow [P.huge_base _ (hx.map abs), P.same_base]

theorem Modest.std {a : Hy ℝ} (ha : Std P.stage a) : Modest P W a :=
  .of fun _ => P.std_bound ha

theorem ExactRat.ofNat {n : ℕ} [n.AtLeastTwo] :
    ExactRat M W (OfNat.ofNat n) :=
  (ExactRat.rat (OfNat.ofNat n)).congr (here_all Rat.cast_ofNat n)

theorem ExactRat.decimal {m e : ℕ} {s : Bool} :
    ExactRat M W (OfScientific.ofScientific m s e) :=
  (ExactRat.rat (OfScientific.ofScientific m s e)).congr
    (here_all Rat.cast_ofScientific ..)

namespace Comp

theorem nat_std {n : Hy ℕ} (hn : Std P.stage n) :
    Comp P W (n : Var ℝ) :=
  (ExactRat.nat (.std hn)).comp (.std (hn.map Nat.cast))

theorem int_std {n : Hy ℤ} (hn : Std P.stage n) :
    Comp P W (n : Var ℝ) :=
  (ExactRat.int_std hn).comp (.std (hn.map Int.cast))

theorem rat_std {q : Hy ℚ} (hq : Std P.stage q) :
    Comp P W (q : Var ℝ) :=
  (ExactRat.rat_std hq).comp (.std (hq.map Rat.cast))

theorem nat (n : ℕ) : Comp P W (n : Var ℝ) := nat_std (.const _)

theorem int (n : ℤ) : Comp P W (n : Var ℝ) := int_std (.const _)

theorem rat (q : ℚ) : Comp P W (q : Var ℝ) := rat_std (.const _)

theorem ofNat {n : ℕ} [n.AtLeastTwo] :
    Comp P W (OfNat.ofNat n : Var ℝ) :=
  ExactRat.ofNat.comp (.std (.const _))

theorem decimal {m e : ℕ} {s : Bool} :
    Comp P W (OfScientific.ofScientific m s e : Var ℝ) :=
  ExactRat.decimal.comp (.std (.const _))

theorem base : Comp P W (P.base : Var ℝ) :=
  (ExactRat.nat .base).feasible P (fun _ => P.same_base.1)

theorem index : Comp P W (P.index : Var ℝ) :=
  (ExactRat.nat .index).feasible P (fun _ => P.same_index.1)

/-! ## Arithmetic -/

private theorem sub_real (hx : Comp P W x) (hy : Comp P W y) :
    Comp P W (x - y) := by
  obtain ⟨u, ru, eu⟩ := hx.approx
  obtain ⟨v, rv, ev⟩ := hy.approx
  refine of_approx (fun a => ?_) (ru.sub rv) (fun a => ?_)
  · ugrow [hx.bound a, hy.bound a]
  · have : Ev ((x - y) - (u - v) = (x - u) - (y - v)) := .of_forall (sub_sub_sub_comm x y u v)
    ugrow [this, eu.strict a, ev.strict a]

theorem mul (hx : Comp P W x) (hy : Comp P W y) :
    Comp P W (x * y) := by
  obtain ⟨u, ru, eu⟩ := hx.approx
  obtain ⟨v, rv, ev⟩ := hy.approx
  refine of_approx (fun a => ?_) (ru.mul rv) (fun a => ?_)
  · ugrow [hx.bound a, hy.bound a]
  · have : Ev (x * y - u * v = (x - u) * y + u * (y - v)) := .of_forall (by intro; ring)
    ugrow [this, eu.strict a, ev.strict a, hx.bound a, hy.bound a]

section
variable {E : Hy Type}
    [∀ [UIdx], NormedAddCommGroup E] [∀ [UIdx], NormedSpace ℝ E]
    [∀ [UIdx], Coords E] [∀ [UIdx], CoordSpace E]
    {v w : Vars E}

theorem sub (hv : Comp P W v) (hw : Comp P W w) :
    Comp P W (v - w) :=
  of_coord fun i => ((hv.coord i).sub_real (hw.coord i)).congr
    (here_all (CoordSpace.coord0_sub ..).symm)

theorem smul (hx : Comp P W x) (hv : Comp P W v) :
    Comp P W (x • v) :=
  of_coord fun i => (hx.mul (hv.coord i)).congr
    (here_all (CoordSpace.coord0_smul ..).symm)

theorem neg (hv : Comp P W v) : Comp P W (-v) :=
  (zero.sub hv).congr (here_all zero_sub _)

theorem add (hv : Comp P W v) (hw : Comp P W w) :
    Comp P W (v + w) :=
  (hv.sub hw.neg).congr (here_all sub_neg_eq_add ..)

end

/-- Inverse when separated. -/
theorem inv (hx : Comp P W x)
    (sep : ∀ [Point], Active W → 1 ≲[P.poly] x) :
    Comp P W x⁻¹ := by
  obtain ⟨u, ru, eu⟩ := hx.approx
  refine of_approx (fun a => ?_) ru.inv (fun a => ?_)
  · ugrow [sep a]
  · have nz : Ev (x ≠ 0 ∧ u ≠ 0) := by ugrow [sep a, eu.strict a]
    have : Ev (x⁻¹ - u⁻¹ = - (x - u) / (x * u)) :=
      nz.mono fun h => (inv_sub_inv h.1 h.2).trans (congrArg (· / _) (neg_sub ..).symm)
    ugrow [this, sep a, eu.strict a]

theorem div (hx : Comp P W x) (hy : Comp P W y)
    (sep : ∀ [Point], Active W → 1 ≲[P.poly] y) :
    Comp P W (x / y) :=
  (hx.mul (hy.inv sep)).congr (here_all (div_eq_mul_inv ..).symm)

theorem div_two (hx : Comp P W x) : Comp P W (x / 2) :=
  hx.div .ofNat fun _ => by ugrow []

theorem abs (hx : Comp P W x) : Comp P W |x| := by
  obtain ⟨u, ru, eu⟩ := hx.approx
  refine of_approx (fun a => ?_) ru.abs (fun a => ?_)
  · ugrow [hx.bound a]
  · have : Ev (|(|x| - |u|)| ≤ |x - u|) := .of_forall (abs_abs_sub_abs_le_abs_sub ..)
    ugrow [this, eu.strict a]

theorem min (hx : Comp P W x) (hy : Comp P W y) :
    Comp P W (min x y) :=
  ((hx.add hy).sub (hy.sub hx).abs).div_two.congr (here_all by
    dsimp only
    rw [← two_nsmul_inf_eq_add_sub_abs_sub, two_nsmul, add_self_div_two])

theorem max (hx : Comp P W x) (hy : Comp P W y) :
    Comp P W (max x y) :=
  (hx.neg.min hy.neg).neg.congr (here_all by simp [min_neg_neg])

theorem pow (hx : Comp P W x) (n : ℕ) : Comp P W (x ^ n) := by
  induction n with
  | zero => exact one.congr (here_all (pow_zero _).symm)
  | succ n ih => exact (ih.mul hx).congr (here_all (pow_succ ..).symm)

/-! ## Complex arithmetic -/

section
open scoped ComplexConjugate
variable {z w : Var ℂ}

theorem ofReal (hx : Comp P W x) : Comp P W (x : Var ℂ) :=
  complex hx zero

theorem I : Comp P W Complex.I :=
  complex zero one

theorem one_complex : Comp P W (1 : Var ℂ) :=
  complex one zero

theorem ofNat_complex {n : ℕ} [n.AtLeastTwo] :
    Comp P W (OfNat.ofNat n : Var ℂ) :=
  (ofNat (n := n)).ofReal.congr (here_all Complex.ofReal_ofNat _)

theorem rat_complex (q : ℚ) : Comp P W (q : Var ℂ) :=
  (rat q).ofReal.congr (here_all Complex.ofReal_ratCast _)

theorem «conj» (hz : Comp P W z) : Comp P W (conj z) :=
  complex hz.re hz.im.neg

theorem mul_complex (hz : Comp P W z) (hw : Comp P W w) :
    Comp P W (z * w) :=
  complex
    (by simp only [Complex.mul_re]; exact (hz.re.mul hw.re).sub (hz.im.mul hw.im))
    (by simp only [Complex.mul_im]; exact (hz.re.mul hw.im).add (hz.im.mul hw.re))

theorem normSq (hz : Comp P W z) : Comp P W (Complex.normSq z) :=
  (hz.re.mul hz.re).add (hz.im.mul hz.im)

theorem inv_complex (hz : Comp P W z)
    (sep : ∀ [Point], Active W → 1 ≲[P.poly] ‖z‖) :
    Comp P W z⁻¹ := by
  have ns : ∀ [Point], Active W → 1 ≲[P.poly] Complex.normSq z := fun a => by
    simp only [Complex.normSq_eq_norm_sq]
    ugrow [sep a]
  simp only [Complex.inv_def]
  exact hz.conj.mul_complex (hz.normSq.inv ns).ofReal

theorem div_complex (hz : Comp P W z) (hw : Comp P W w)
    (sep : ∀ [Point], Active W → 1 ≲[P.poly] ‖w‖) :
    Comp P W (z / w) := by
  simp only [div_eq_mul_inv]
  exact hz.mul_complex (hw.inv_complex sep)

theorem pow_complex (hz : Comp P W z) (n : ℕ) : Comp P W (z ^ n) := by
  induction n with
  | zero => exact one_complex.congr (here_all (pow_zero _).symm)
  | succ n ih => exact (ih.mul_complex hz).congr (here_all (pow_succ ..).symm)

end

end Comp

/-! ## Standard steps -/

/-- Convenience for step sizes/tolerances. -/
abbrev Plan.step (P : Plan) (m : Hy ℕ) : Var ℝ := ((P.base : ℝ) ^ m)⁻¹

namespace Plan
variable (P) (m : Hy ℕ)

theorem step_pos : Across (0 < P.step m) :=
  filter_all _ => inv_pos.mpr (pow_pos (one_pos.trans_le ¡P.one_le_base) _)

theorem step_add (n : Hy ℕ) : Across (P.step (m + n) = P.step m * P.step n) :=
  filter_all _ => by intro; simp only [step, pow_add, mul_inv]

theorem step_le_one : Across (P.step m ≤ 1) :=
  filter_all _ => inv_le_one_of_one_le₀ (one_le_pow₀ ¡P.one_le_base)

theorem step_anti {m n : Hy ℕ} (h : Ev (n ≤ m)) :
    Across (P.step m ≤ P.step n) :=
  filter_all _ => inv_anti₀ (pow_pos (one_pos.trans_le ¡P.one_le_base) _)
    (pow_le_pow_right₀ ¡P.one_le_base ¡h)

theorem same_step [Point] {m : Hy ℕ} (hm : Std P.k m) :
    P.step m ≐[P.poly] 1 := by
  unfold step
  ugrow [P.same_pow hm]

theorem step_succ [Point] : P.step (m + 1) ≺ P.step m := by
  have : Ev (P.step (m + 1) = P.step m * (P.base : ℝ)⁻¹) := by
    simpa only [step, pow_one] using (P.step_add m 1).ev
  ugrow [this, (P.step_pos m).ev, P.huge.one_strict]

end Plan

theorem ExactRat.base_pow {m : Hy ℕ} (hm : Std M.stage m) :
    ExactRat M W ((M.base : ℝ) ^ m) :=
  (ExactRat.nat (Safe.base.pow hm)).congr (here_all Nat.cast_pow ..)

theorem ExactRat.step {m : Hy ℕ} (hm : Std P.stage m) :
    ExactRat P W (P.step m) :=
  (base_pow hm).inv

theorem Comp.step_stage {m : Hy ℕ} (hm : Std P.stage m) :
    Comp P W (P.step m) :=
  (ExactRat.step hm).feasible P fun _ => by ugrow [(P.step_pos m).ev, (P.step_le_one m).ev]

theorem Comp.step {m : Hy ℕ} (hm : Std P.k m) :
    Comp P W (P.step m) :=
  step_stage (hm.mono P.early.le)

theorem Comp.base_pow {m : Hy ℕ} (hm : Std P.k m) :
    Comp P W ((P.base : ℝ) ^ m) :=
  (ExactRat.base_pow (hm.mono P.early.le)).feasible P fun _ => (P.same_pow hm).1

/-- Uniform estimate: below any given separated magnitude by a little-oh. -/
theorem exists_step (sep : ∀ [Point], Active W → 1 ≲[P.poly] x) :
    ∃ m : Hy ℕ, Std P.k m ∧ ∀ [Point], Active W → P.step m ≺ x := by
  have : Modest P W x⁻¹ := .of fun a => by ugrow [sep a]
  obtain ⟨m, hm, b⟩ := this
  refine ⟨m + 1, hm.map _, fun a => (P.step_succ m).trans_bound ?_⟩
  unfold Plan.step
  ugrow [sep a, b.ev a]

theorem Active.cut_iff [Point] {p : Var Prop} :
    Active (cut W p) ↔ Active W ∧ Ev p :=
  ev_and

/-! ## Decisions -/

namespace Comp

/-- An executable test for positivity; reliable on rows where the input
is not negligible. -/
theorem soft_pos (hx : Comp P W x) :
    ∃ p : Var Prop, Flag P W p ∧
      ∀ [Point], Active W → 1 ≲[P.poly] x → Ev (p ↔ 0 < x) := by
  obtain ⟨u, ru, eu⟩ := hx.approx
  refine ⟨_, ExactRat.zero.lt ru, fun a sep => ?_⟩
  rw [ev_iff]
  constructor <;> intro e <;> ugrow [e, sep, eu.strict a]

/-- A one-sided separation suffices to get an exact decision. -/
theorem pos (hx : Comp P W x)
    (sep : ∀ [Point], Active W → Ev (0 < x) → 1 ≲[P.poly] x) :
    Flag P W (0 < x) := by
  obtain ⟨m, hm, s⟩ := exists_step (W := cut W (0 < x)) (x := x) (P := P)
    (fun a => (Active.cut_iff.mp a).elim sep)
  obtain ⟨u, ru, eu⟩ := hx.approx
  apply ((ExactRat.step (hm.mono P.early.le)).lt ru).congr
  refine .of fun a => ev_iff.mpr ⟨fun e => ?_, fun e => ?_⟩
  · ugrow [e, eu.strict a, P.same_step hm, (P.step_pos m).ev]
  · ugrow [e, eu.strict a, sep a e, s (Active.cut_iff.mpr ⟨a, e⟩)]

theorem lt (hx : Comp P W x) (hy : Comp P W y)
    (sep : ∀ [Point], Active W → Ev (x < y) → 1 ≲[P.poly] y - x) :
    Flag P W (x < y) :=
  ((hy.sub hx).pos (fun a h => sep a (h.mono sub_pos.mp))).congr (here_all sub_pos)

theorem le (hx : Comp P W x) (hy : Comp P W y)
    (sep : ∀ [Point], Active W → Ev (y < x) → 1 ≲[P.poly] x - y) :
    Flag P W (x ≤ y) :=
  (hy.lt hx sep).not.congr (here_all not_lt)

theorem is_zero (hx : Comp P W x)
    (sep : ∀ [Point], Active W → Ev (x ≠ 0) → 1 ≲[P.poly] x) :
    Flag P W (x = 0) :=
  (hx.abs.pos (fun a h => by ugrow [sep a (h.mono abs_pos.mp)])).not.congr
    (here_all (not_congr abs_pos).trans not_not)

theorem eq (hx : Comp P W x) (hy : Comp P W y)
    (sep : ∀ [Point], Active W → Ev (x ≠ y) → 1 ≲[P.poly] x - y) :
    Flag P W (x = y) :=
  ((hx.sub hy).is_zero (fun a h => sep a (h.mono sub_ne_zero.mp))).congr
    (here_all sub_eq_zero)

theorem inv_of_bound (hx : Comp P W x)
    (b : ∀ [Point], Active W → x⁻¹ ≲[P.poly] 1) :
    Comp P W x⁻¹ := by
  have sep : ∀ [Point], Active W → Ev (x ≠ 0) → 1 ≲[P.poly] x :=
    fun a h => by ugrow [b a, h]
  apply branch (hx.is_zero sep)
  · exact Comp.zero.congr (here_all by
      have h : x = 0 := (¿(here_cut _))
      simp [h])
  · exact (hx.mono (.cut _)).inv (fun a => (Active.cut_iff.mp a).elim sep)

/-- An approximate decision on overlapping thresholds, using a
normalized argument. -/
theorem soft_bit (hx : Comp P W x) :
    ∃ p : Var Prop, Flag P W p ∧ Here W (p → 0 < x) ∧ Here W (¬p → x < 1) := by
  obtain ⟨u, ru, eu⟩ := hx.approx
  have e : Here W (|x - u| < 1 / 2) := .of fun a => by ugrow [eu.strict a]
  refine ⟨_, (ExactRat.one.div (.ofNat (n := 2))).lt ru, ?_, ?_⟩
  · exact here_all by intro h; linarith only [h, (abs_lt.mp ¿e).1]
  · exact here_all by intro h; linarith only [h, (abs_lt.mp ¿e).2]

/-- Glue across overlapping cases. -/
theorem soft_branch {E : Hy Type} [∀ [UIdx], Coords E] {z : Vars E}
    (hx : Comp P W x)
    (lo : Comp P (cut W (x < 1)) z)
    (hi : Comp P (cut W (0 < x)) z) :
    Comp P W z :=
  let ⟨_, f, t, e⟩ := hx.soft_bit
  branch f (hi.mono (.cut_mono t)) (lo.mono (.cut_mono e))

end Comp

/-! ## Naturals and integers -/

variable {n : Var ℕ} {i : Var ℤ}

theorem Modest.lt_D (h : Modest P W n) : Here W (n < P.D) :=
  .of fun a => by
    have : Ev ((n : ℝ) < P.D) := by ugrow [P.strict_D, P.huge_D.pos, h.bound a]
    exact this.mono Nat.cast_lt.mp

theorem Model.D_lt (M : Model) : Across (M.D < M.cap) := by
  simpa only [pow_one] using M.D_pow_lt (.const 1)

theorem Modest.lt_cap (h : Modest P W n) : Here W (n < P.cap) :=
  here_all lt_trans ¿h.lt_D ¡P.D_lt

theorem Modest.safe (h : Modest P W n) (r : Runs P W n) : Safe P W n :=
  Safe.D.down r (here_all le_of_lt ¿h.lt_D)

theorem Runs.feasible (P : Plan) (r : Runs P W n)
    (b : ∀ [Point], Active W → ↑n ≲[P.poly] 1) : Comp P W (n : Var ℝ) :=
  (ExactRat.nat ((Modest.of b).safe r)).feasible P b

theorem Safe.feasible (P : Plan) (r : Safe P W n)
    (b : ∀ [Point], Active W → ↑n ≲[P.poly] 1) : Comp P W (n : Var ℝ) :=
  (ExactRat.nat r).feasible P b

namespace ExactRat

theorem ceil (h : ExactRat M W x) : Safe M W ⌈x⌉₊ := by
  refine (Safe.ite (h.le (nat h.floor)) h.floor (h.floor.add .one)).congr ?_
  exact here_all by
    dsimp only
    have e := Nat.floor_le_ceil x
    split
    next h => exact le_antisymm e (Nat.ceil_le.mpr h)
    next h =>
      have : ⌊x⌋₊ < ⌈x⌉₊ := lt_of_not_ge (mt Nat.ceil_le.mp h)
      refine le_antisymm this (Nat.ceil_le.mpr ?_)
      simpa only [Nat.cast_add, Nat.cast_one] using (Nat.lt_floor_add_one x).le

theorem int (hp : Safe M W i.toNat) (hn : Safe M W (-i).toNat) :
    ExactRat M W i :=
  ((nat hp).sub (nat hn)).congr (here_all by
    dsimp only
    exact_mod_cast Int.toNat_sub_toNat_neg i)

theorem toNat (h : ExactRat M W i) : Safe M W i.toNat :=
  h.ceil.congr (here_all Nat.ceil_intCast i)

theorem natAbs (h : ExactRat M W i) : Safe M W i.natAbs :=
  h.abs.floor.congr (here_all by
    dsimp only
    rw [← Int.cast_abs, ← Nat.cast_natAbs, Nat.floor_natCast])

theorem floor_int (h : ExactRat M W x) : ExactRat M W ⌊x⌋ :=
  int
    (h.floor.congr (here_all (Int.floor_toNat x).symm))
    (h.neg.ceil.congr (here_all by dsimp only; rw [← Int.ceil_toNat, Int.ceil_neg]))

theorem ceil_int (h : ExactRat M W x) : ExactRat M W ⌈x⌉ :=
  h.neg.floor_int.neg.congr (here_all by simp [Int.floor_neg])

end ExactRat

namespace Comp

theorem int_exact (hi : Comp P W (i : Var ℝ)) : ExactRat P W i := by
  obtain ⟨u, ru, e⟩ := hi.approx
  have b : Here W (|(i : ℝ) - u| < 1 / 2) := .of fun a => by ugrow [e.strict a]
  refine (ru.add (ExactRat.one.div (ExactRat.ofNat (n := 2)))).floor_int.congr ?_
  exact here_all by
    dsimp only
    rw [Int.cast_inj, Int.floor_eq_iff]
    constructor <;> linarith only [abs_lt.mp ¿b]

theorem safe (hn : Comp P W (n : Var ℝ)) : Safe P W n := by
  have h := hn.congr (y := ↑(n : ℤ)) (here_all (Int.cast_natCast _).symm)
  exact h.int_exact.toNat.congr (here_all Int.toNat_natCast n)

/-- Round to within any fixed radius greater than a half. -/
theorem round_int (hx : Comp P W x) (r : ℝ) (hr : 1 / 2 < r) :
    ∃ i : Var ℤ, Comp P W (i : Var ℝ) ∧ Here W (|x - i| < r) := by
  obtain ⟨u, ru, e⟩ := hx.approx
  let i : Var ℤ := ⌊u + 1 / 2⌋
  have d : Here W (|x - i| < r) := by
    have b : Here W (|x - u| < r - 1 / 2) := .of fun a => by
      ugrow [e.strict a, sub_pos.mpr hr]
    exact here_all by
      obtain ⟨l, h⟩ := Int.floor_eq_iff.mp (show ⌊u + 1 / 2⌋ = i from rfl)
      exact abs_lt.mpr ⟨by linarith only [l, (abs_lt.mp ¿b).1],
        by linarith only [h, (abs_lt.mp ¿b).2]⟩
  refine ⟨i, (ru.add (ExactRat.one.div .ofNat)).floor_int.feasible P fun a => ?_, d⟩
  ugrow [d.ev a, hx.bound a]

theorem toNat (hi : Comp P W (i : Var ℝ)) :
    Comp P W (i.toNat : Var ℝ) :=
  (hi.max zero).congr (here_all by
    dsimp only
    exact_mod_cast (Int.toNat_eq_max i).symm)

theorem natAbs (hi : Comp P W (i : Var ℝ)) :
    Comp P W (i.natAbs : Var ℝ) :=
  hi.abs.congr (here_all by simp)

theorem round_nat (hx : Comp P W x) (nonneg : Here W (0 ≤ x)) (r : ℝ) (hr : 1 / 2 < r) :
    ∃ n : Var ℕ, Comp P W (n : Var ℝ) ∧ Here W (|x - n| < r) := by
  obtain ⟨i, hi, d⟩ := hx.round_int r hr
  refine ⟨_, hi.natAbs, ?_⟩
  exact here_all by
    dsimp only
    rw [Nat.cast_natAbs, Int.cast_abs]
    exact lt_of_le_of_lt (by
      simpa only [abs_of_nonneg ¿nonneg] using abs_abs_sub_abs_le_abs_sub x (i : ℝ)) (¿d)

end Comp

theorem Runs.by_ge (bound : Here W (n < M.cap))
    (test : ∀ ⦃U⦄, U ⊒[M] W → ∀ i : Var ℕ, Runs M U i → Flag M U (i ≤ n)) :
    Runs M W n := by
  apply by_eq bound
  intro U e i hi
  have b : Flag M U (∃ j < M.cap, i < j ∧ j ≤ n) :=
    Flag.ex _ fun _ d j hj => ((hi.mono d).lt hj).and (test (d.trans e) j hj)
  apply ((test e i hi).and b.not).congr
  exact here_all ⟨fun h =>
    le_antisymm (le_of_not_gt fun g => h.2 ⟨n, ¿(bound.mono e), g, le_rfl⟩) h.1,
    fun eq => ⟨le_of_eq eq.symm, fun ⟨_, _, l, r⟩ => (l.trans_le (r.trans_eq eq)).false⟩⟩

/-! ## Square root -/

theorem Runs.sqrt (h : Runs M W n) : Runs M W n.sqrt := by
  apply by_ge (here_all lt_of_le_of_lt n.sqrt_le_self ¿h.bound)
  intro U e i hi
  apply (hi.le ((h.mono e).div hi)).congr
  exact here_all by
    dsimp only
    rcases Nat.eq_zero_or_pos i with g | g
    · simp [g]
    · rw [Nat.le_sqrt, Nat.le_div_iff_mul_le g]

theorem Safe.sqrt (h : Safe M W n) : Safe M W n.sqrt :=
  h.down h.run.sqrt (here_all Nat.sqrt_le_self _)

private theorem sqrt_floor (x : ℝ) : ⌊x⌋₊.sqrt = ⌊Real.sqrt x⌋₊ := by
  rcases le_total 0 x with h | h
  · apply eq_of_forall_le_iff
    intro m
    rw [Nat.le_sqrt', Nat.le_floor_iff h, Nat.cast_pow,
      Nat.le_floor_iff (Real.sqrt_nonneg _), Real.le_sqrt (Nat.cast_nonneg _) h]
  · rw [Nat.floor_of_nonpos h, Real.sqrt_eq_zero_of_nonpos h]
    simp

theorem ExactRat.floor_sqrt (h : ExactRat M W x) : Safe M W ⌊Real.sqrt x⌋₊ :=
  h.floor.sqrt.congr (here_all sqrt_floor _)

open Real

private theorem neglig_sqrt_sub_sqrt (P : Plan) [Point] {x y : Hy ℝ}
    (h : x - y ≺[P.poly] 1) : √x - √y ≺[P.poly] 1 := by
  have : Ev (|(√x + √y) * (√x - √y)| ≤ |x - y|) := .of_forall (by
    intro
    rw [← sq_sub_sq, Real.sq_sqrt', Real.sq_sqrt']
    exact abs_max_sub_max_le_abs ..)
  ugrow [this, h]

theorem Comp.sqrt (hx : Comp P W x) : Comp P W (√x) := by
  obtain ⟨u, ru, e⟩ := hx.approx
  have d : ExactRat P W P.D := .nat .D
  have n : Safe P W ⌊P.D * √u⌋₊ :=
    ((d.mul d).mul ru).floor_sqrt.congr (here_all by
      dsimp only
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul_self (by positivity)])
  refine of_approx (fun a => by ugrow [hx.bound a]) ((ExactRat.nat n).div d)
    (fun a => ?_)
  let q : Hy ℝ := ⌊P.D * √u⌋₊ / (P.D : ℝ)
  have b : Ev (|(P.D : ℝ) * (√u - q)| < 1) := filter_all _ => by
    dsimp only [q]
    rw [mul_sub, mul_div_cancel₀ _ (ne_of_gt ¡P.huge_D.pos)]
    rw [abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le (by positivity)))]
    exact sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one _)
  have : Ev (√x - q = (√x - √u) + (√u - q)) :=
    .of_forall (sub_add_sub_cancel ..).symm
  change √x - q ≺[P.poly] 1
  ugrow [this, neglig_sqrt_sub_sqrt P (e.strict a), b, P.strict_D]

theorem Comp.norm_complex {z : Var ℂ} (hz : Comp P W z) : Comp P W ‖z‖ :=
  hz.normSq.sqrt.congr (here_all by
    dsimp only
    rw [Complex.normSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)])

/-! ## Fixed finite types and matrices -/

open scoped Matrix.Norms.Elementwise

section
variable {E : Hy Type}
    [∀ [UIdx], NormedAddCommGroup E] [∀ [UIdx], NormedSpace ℝ E]
    [∀ [UIdx], Coords E] [∀ [UIdx], CoordSpace E]
    {I : Type}

theorem Comp.sum (s : Finset I) (f : Vars (I → E))
    (h : ∀ i ∈ s, Comp P W (f i)) :
    Comp P W (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact .zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem Comp.sum_univ [Fintype I] (f : Vars (I → E))
    (h : ∀ i, Comp P W (f i)) :
    Comp P W (∑ i, f i) :=
  sum _ _ (fun i _ => h i)

theorem Comp.sup' {s : Finset I} (ne : s.Nonempty) (f : Var (I → ℝ))
    (h : ∀ i ∈ s, Comp P W (f i)) :
    Comp P W (s.sup' ne f) := by
  induction ne using Finset.Nonempty.cons_induction with
  | singleton i =>
    simp only [Finset.sup'_singleton]
    exact h i (Finset.mem_singleton_self _)
  | cons i s hi ne ih =>
    classical
    simp only [Finset.cons_eq_insert, Finset.sup'_insert ne] at *
    exact (h i (Finset.mem_insert_self ..)).max
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end

/-- For using `Comp.norm` at a fixed type. -/
class CompNorm (E : Type) [Norm E] [Coords E] : Prop where
  feasible {P : Plan} {W : Work} {x : Var E} : Comp P W x → Comp P W ‖x‖

theorem Comp.norm {E : Type} [Norm E] [Coords E] [CompNorm E]
    {x : Var E} (hx : Comp P W x) : Comp P W ‖x‖ :=
  CompNorm.feasible hx

instance : CompNorm ℝ := ⟨Comp.abs⟩

instance : CompNorm ℂ := ⟨Comp.norm_complex⟩

variable {I J : Type} [Fintype I] [Fintype J]

section
variable {E F : Type} [NormedAddCommGroup E] [Coords E] [CompNorm E]

instance [NormedAddCommGroup F] [Coords F] [CompNorm F] : CompNorm (E × F) :=
  ⟨fun h => h.fst.norm.max h.snd.norm⟩

instance : CompNorm (I → E) where
  feasible {P W x} h := by
    rcases isEmpty_or_nonempty I with e | ne
    · exact Comp.zero.congr (here_all (norm_eq_zero.mpr (Subsingleton.elim _ _)).symm)
    · refine (Comp.sup' Finset.univ_nonempty (fun i => ‖x i‖)
        (fun i _ => (h.app i).norm)).congr ?_
      exact here_all by
        dsimp only
        apply eq_of_forall_ge_iff
        intro
        rw [pi_norm_le_iff_of_nonempty]
        simp

instance : CompNorm (Matrix I J E) :=
  (inferInstance : CompNorm (I → J → E))

end

/-- Computable field operations, for linear algebra over ℝ and ℂ. -/
class CompField (K : Type) [NormedField K] [Coords K] : Prop where
  one {P : Plan} {W : Work} : Comp P W (1 : Var K)
  mul {P : Plan} {W : Work} {a b : Var K} :
    Comp P W a → Comp P W b → Comp P W (a * b)
  inv {P : Plan} {W : Work} {a : Var K} :
    Comp P W a → (∀ [Point], Active W → 1 ≲[P.poly] ‖a‖) → Comp P W a⁻¹

instance : CompField ℝ :=
  ⟨Comp.one, Comp.mul, fun h sep => h.inv fun a => by ugrow [sep a]⟩

instance : CompField ℂ :=
  ⟨Comp.one_complex, Comp.mul_complex, Comp.inv_complex⟩

namespace Comp

variable {K : Type} [NormedField K] [Coords K] [CompField K]

theorem kone : Comp P W (1 : Var K) :=
  CompField.one

theorem kmul {a b : Var K} (ha : Comp P W a) (hb : Comp P W b) :
    Comp P W (a * b) :=
  CompField.mul ha hb

theorem kinv {a : Var K} (ha : Comp P W a)
    (sep : ∀ [Point], Active W → 1 ≲[P.poly] ‖a‖) :
    Comp P W a⁻¹ :=
  CompField.inv ha sep

theorem product {ι : Type} (s : Finset ι) (f : Var (ι → K))
    (h : ∀ i ∈ s, Comp P W (f i)) :
    Comp P W (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact .kone
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self ..)).kmul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem mat_smul {a : Var K} {A : Var (Matrix I J K)}
    (ha : Comp P W a) (hA : Comp P W A) :
    Comp P W (a • A) :=
  matrix_fixed fun i j => ha.kmul (hA.entry i j)

variable [NormedSpace ℝ K] [CoordSpace K]

open scoped Matrix

theorem dot {v w : Var (I → K)} (hv : Comp P W v) (hw : Comp P W w) :
    Comp P W (v ⬝ᵥ w) :=
  sum_univ (fun i => v i * w i) (fun i => (hv.app i).kmul (hw.app i))

theorem mat_mul {L : Type} [Fintype L]
    {A : Var (Matrix I J K)} {B : Var (Matrix J L K)}
    (hA : Comp P W A) (hB : Comp P W B) : Comp P W (A * B) :=
  matrix_fixed fun i k =>
    sum_univ (fun j => A i j * B j k) (fun j => (hA.entry i j).kmul (hB.entry j k))

theorem mulVec {A : Var (Matrix I J K)} {v : Var (J → K)}
    (hA : Comp P W A) (hv : Comp P W v) :
    Comp P W (A *ᵥ v) :=
  pi_fixed fun i => (hA.rows.app i).dot hv

theorem vecMul {v : Var (I → K)} {A : Var (Matrix I J K)}
    (hv : Comp P W v) (hA : Comp P W A) :
    Comp P W (v ᵥ* A) :=
  pi_fixed fun j => hv.dot (pi_fixed fun i => hA.entry i j)

variable [DecidableEq I] {A : Var (Matrix I I K)}

theorem mat_one : Comp P W (1 : Var (Matrix I I K)) := by
  apply matrix_fixed
  intro i j
  by_cases h : i = j
  · simp only [Matrix.one_apply, ite_eq_left h]
    exact .kone
  · simp only [Matrix.one_apply, ite_eq_right h]
    exact .zero

theorem mat_pow (hA : Comp P W A) (n : ℕ) : Comp P W (A ^ n) := by
  induction n with
  | zero => exact mat_one.congr (here_all (pow_zero _).symm)
  | succ n ih => exact (ih.mat_mul hA).congr (here_all (pow_succ ..).symm)

omit [CompField K] [DecidableEq I] in
theorem trace (hA : Comp P W A) : Comp P W A.trace :=
  sum_univ (fun i => A i i) (fun i => hA.entry i i)

theorem det (hA : Comp P W A) : Comp P W A.det := by
  simp only [Matrix.det_apply']
  apply sum_univ
  intro σ
  apply kmul
  · rcases Int.units_eq_one_or σ.sign with s | s
    · simp only [s, Units.val_one, Int.cast_one]
      exact .kone
    · simp only [s, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
      exact kone.neg
  · exact product _ _ fun i _ => hA.entry _ _

theorem adjugate (hA : Comp P W A) : Comp P W A.adjugate := by
  apply matrix_fixed
  intro i j
  simp only [Matrix.adjugate_apply]
  apply det
  apply matrix_fixed
  intro r s
  simp only [Matrix.updateRow_apply]
  split
  · simp only [Pi.single_apply]
    split
    · exact .kone
    · exact .zero
  · exact hA.entry _ _

/-- Inverse in fixed dimension with separated determinant. -/
theorem mat_inv (hA : Comp P W A)
    (sep : ∀ [Point], Active W → 1 ≲[P.poly] ‖A.det‖) :
    Comp P W A⁻¹ := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv]
  exact (hA.det.kinv sep).mat_smul hA.adjugate

end Comp

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas
