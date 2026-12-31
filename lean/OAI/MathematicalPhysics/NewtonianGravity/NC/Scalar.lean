module

public import OAI.MathematicalPhysics.NewtonianGravity.NC.RawQ
public import OAI.MathematicalPhysics.NewtonianGravity.NC.Transport
import OAI.MathematicalPhysics.NewtonianGravity.NC.RunsQ
import OAI.MathematicalPhysics.NewtonianGravity.NC.Runs.RawQRuns
import OAI.MathematicalPhysics.NewtonianGravity.NC.Int
import OAI.MathematicalPhysics.NewtonianGravity.NC.List
import OAI.MathematicalPhysics.NewtonianGravity.Est

/-!
# Scalar computation

Real scalar evaluation is equivalently approximation by `RunsQ`. In particular
a `RunsR` value has moderate magnitude. Arithmetic works by error bounds on the
approximants, needing lower bounds (`Guarded`) for inversion and comparisons.
For sums (`RunsR.real_sum_range`) we transfer integer summation: uniformly round
after scaling to the same dyadic grid, chosen so even the sum of rounding errors
is small.
-/

@[expose] public section
noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.NC
open Filter
open scoped Topology

universe u v

variable {α : Type u} {C : Ctx α} {m : Mode}

/-! For the generic arithmetic API (`RunsR.add`, `RunsR.mul`, etc.) see later files;
here we establish the basic facts for ℝ. -/

variable {x y : α → ℝ}

theorem RunsQ.word_coord {w : α → RWord} (hw : Runs m C w)
    {i : α → ℕ} (hi : Runs m C i) :
    RunsQ m C (fun a =>
      let p := (w a)[i a]?.getD (0, 0)
      p.1 / (p.2 : ℝ)) := by
  have hp := (hw.getElem?_list hi).getD (.const (0, 0))
  exact (intCast hp.fst).div (natCast hp.snd)

/-- Extract a numerator and denominator. -/
private theorem RunsQ.num_den (hx : RunsQ m C x) :
    ∃ p : α → ℤ × ℕ, Runs m C p ∧
      ∀ᶠ a in C.l, x a = (p a).1 / ((p a).2 : ℝ) := by
  obtain ⟨q, hq, he⟩ := hx
  refine ⟨_, hq.rawNum.pair hq.rawDen, he.mono fun a ha => ha.trans ?_⟩
  simp only [RawQ.toRat, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]

@[nc_via] theorem RunsQ.runsR (hx : RunsQ m C x) : RunsR m C x := by
  obtain ⟨p, hp, he⟩ := hx.num_den
  exact (RunsR.unword (X := ℝ) (hp.cons (.const []))).congr (he.mono fun _ h => h.symm)

@[nc_via] theorem RunsQ.runsR_up (hx : RunsQ .nc C x) : RunsR m C x :=
  hx.runsR.up

namespace RunsR

theorem approxQ (hx : RunsR m C x) (k : ℕ) :
    ∃ y, RunsQ m C y ∧ ∀ᶠ a in C.l, |x a - y a| ≤ C.eps k a := by
  obtain ⟨w, hw, ha⟩ := hx k
  exact ⟨_, RunsQ.word_coord hw (.const 0), ha⟩

theorem moderate_abs (hx : RunsR m C x) :
    Moderate C (fun a => |x a|) := by
  obtain ⟨y, hy, ha⟩ := hx.approxQ 0
  obtain ⟨p, hp, he⟩ := hy.num_den
  apply ((Moderate.natCast hp.fst.intNatAbs.small).add (.const 1)).mono
  filter_upwards [he, ha] with a he ha
  rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  have hb : |y a| ≤ |((p a).1 : ℝ)| := by
    rw [he, abs_div, abs_of_nonneg (Nat.cast_nonneg (p a).2 (α := ℝ))]
    rcases Nat.eq_zero_or_pos (p a).2 with h|h
    · rw [h, Nat.cast_zero, div_zero]
      exact abs_nonneg _
    · exact div_le_self (abs_nonneg _) (Nat.one_le_cast.mpr h)
  est [hb, ha, C.eps_le_one 0 a]

theorem upper (hx : RunsR m C x) : Moderate C x :=
  hx.moderate_abs.mono (Eventually.of_forall fun _ => le_abs_self _)

theorem real_natCast {n : α → ℕ} (hn : Runs m C n) :
    RunsR m C (fun a => (n a : ℝ)) :=
  (RunsQ.natCast hn).runsR

theorem real_intCast {n : α → ℤ} (hn : Runs m C n) :
    RunsR m C (fun a => (n a : ℝ)) :=
  (RunsQ.intCast hn).runsR

theorem real_ratCast (q : ℚ) : RunsR m C (fun _ => (q : ℝ)) :=
  (RunsQ.ratCast q).runsR

private theorem magQ (k : ℕ) : RunsQ m C (C.mag k) :=
  (RunsQ.ofNat 2).pow ((Runs.n.add (.const 2)).pow (.const k) (.const _)) (.base k)

@[nc] theorem mag (k : ℕ) : RunsR m C (C.mag k) :=
  (magQ k).runsR

@[nc] theorem eps (k : ℕ) : RunsR m C (C.eps k) :=
  (magQ k).inv.runsR

@[nc low] theorem mag_lift {β : Type v} {D : Ctx β} {p : β → α} (k : ℕ)
    (he : Ext C D p) :
    RunsR m D (fun b => C.mag k (p b)) :=
  (mag k).lift he

@[nc low] theorem eps_lift {β : Type v} {D : Ctx β} {p : β → α} (k : ℕ)
    (he : Ext C D p) :
    RunsR m D (fun b => C.eps k (p b)) :=
  (eps k).lift he

theorem real_add (hx : RunsR m C x) (hy : RunsR m C y) :
    RunsR m C (fun a => x a + y a) := by
  apply of_approx; intro k
  obtain ⟨u, hu, hxu⟩ := hx.approxQ (k+1)
  obtain ⟨v, hv, hyv⟩ := hy.approxQ (k+1)
  refine ⟨_, (hu.add hv).runsR, (hxu.and hyv).mono fun a ha => ?_⟩
  exact (dist_add_add_le ..).trans ((add_le_add ha.1 ha.2).trans (C.eps_add_self k a))

theorem real_neg (hx : RunsR m C x) :
    RunsR m C (fun a => -x a) := by
  apply of_approx; intro k
  obtain ⟨u, hu, hxu⟩ := hx.approxQ k
  refine ⟨_, hu.neg.runsR, hxu.mono fun a h => ?_⟩
  rwa [dist_neg_neg]

@[nc] theorem max (hx : RunsR m C x) (hy : RunsR m C y) :
    RunsR m C (fun a => max (x a) (y a)) := by
  apply of_approx; intro k
  obtain ⟨u, hu, hxu⟩ := hx.approxQ k
  obtain ⟨v, hv, hyv⟩ := hy.approxQ k
  refine ⟨_, (hu.max hv).runsR, (hxu.and hyv).mono fun a ha => ?_⟩
  exact (abs_max_sub_max_le_max ..).trans (max_le ha.1 ha.2)

@[nc] theorem abs (hx : RunsR m C x) :
    RunsR m C (fun a => |x a|) :=
  hx.max hx.real_neg

@[nc] theorem real_norm (hx : RunsR m C x) :
    RunsR m C (fun a => ‖x a‖) := hx.abs

@[nc] theorem min (hx : RunsR m C x) (hy : RunsR m C y) :
    RunsR m C (fun a => min (x a) (y a)) :=
  (hx.real_neg.max hy.real_neg).real_neg.congr
    (Eventually.of_forall fun _ => by est)

theorem real_mul (hx : RunsR m C x) (hy : RunsR m C y) :
    RunsR m C (fun a => x a * y a) := by
  apply of_approx; intro k
  obtain ⟨j, hj⟩ := ((hx.moderate_abs.add hy.moderate_abs).add (.const 1)).guard k
  obtain ⟨u, hu, hxu⟩ := hx.approxQ j
  obtain ⟨v, hv, hyv⟩ := hy.approxQ j
  refine ⟨_, (hu.mul hv).runsR, ?_⟩
  filter_upwards [hxu, hyv, hj] with a hxu hyv h
  rw [Real.dist_eq]
  rw [show x a * y a - u a * v a =
    x a * (y a - v a) + v a * (x a - u a) by est]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul, abs_mul]
  have hv : |v a| ≤ |y a| + 1 := by est [hyv, C.eps_le_one j a]
  rw [add_assoc, add_mul] at h
  exact (add_le_add (mul_le_mul_of_nonneg_left hyv (abs_nonneg _))
    (mul_le_mul hv hxu (abs_nonneg _) (by positivity))).trans h

theorem real_inv (hx : RunsR m C x) (hg : Guarded C (fun a => |x a|)) :
    RunsR m C (fun a => (x a)⁻¹) := by
  apply of_approx; intro k
  have half := hg.mul (.const (by norm_num : (0 : ℝ) < 1/2))
  obtain ⟨j, hj⟩ := (half.min (((Guarded.eps k).mul hg).mul half)).exists_lt
  obtain ⟨u, hu, hxu⟩ := hx.approxQ j
  refine ⟨_, hu.inv.runsR, ?_⟩
  filter_upwards [hxu, hj] with a hxu h
  obtain ⟨h₁, h₂⟩ := lt_min_iff.mp h
  have xpos : 0 < |x a| := by est [h₁, C.eps_pos j a]
  have hu : |x a| * (1/2) < |u a| := by est [hxu, h₁]
  have upos : 0 < |u a| := (by positivity : 0 < |x a| * (1/2)).trans hu
  rw [dist_inv_inv₀ (abs_pos.mp xpos) (abs_pos.mp upos),
    Real.norm_eq_abs, Real.norm_eq_abs, div_le_iff₀ (mul_pos xpos upos), ← mul_assoc]
  exact hxu.trans (h₂.le.trans (mul_le_mul_of_nonneg_left hu.le
    (mul_nonneg (C.eps_pos k a).le xpos.le)))

/-- Compare with gap. The tolerance need not itself be evaluable. -/
theorem test (hx : RunsR m C x) (hy : RunsR m C y)
    {r : α → ℝ} (hr : Guarded C r) :
    ∃ p : α → Prop, Runs m C p ∧
      ∀ᶠ a in C.l, (p a → x a < y a + r a) ∧ (¬p a → y a < x a + r a) := by
  obtain ⟨k, hk⟩ := hr.exists_lt
  obtain ⟨u, hu, hxu⟩ := hx.approxQ (k+1)
  obtain ⟨v, hv, hyv⟩ := hy.approxQ (k+1)
  refine ⟨_, hu.lt hv, ?_⟩
  filter_upwards [hxu, hyv, hk] with a hxu hyv h
  constructor <;> intro h' <;> est [hxu, hyv, h, h', C.eps_add_self k a]

theorem lt (hx : RunsR m C x) (hy : RunsR m C y)
    (hg : Guarded C (fun a => |x a - y a|)) :
    Runs m C (fun a => x a < y a) := by
  obtain ⟨p, hp, he⟩ := hx.test hy hg
  apply hp.iff_congr
  filter_upwards [he] with a h
  constructor
  · intro ha; est [h.1 ha]
  · intro ha
    by_contra hn
    est [ha, h.2 hn]

theorem le (hx : RunsR m C x) (hy : RunsR m C y)
    (hg : Guarded C (fun a => |x a - y a|)) :
    Runs m C (fun a => x a ≤ y a) := by
  have hg' := hg.congr (Eventually.of_forall fun _ => abs_sub_comm ..)
  exact (hy.lt hx hg').not.iff_congr (Eventually.of_forall fun _ => not_lt)

theorem intNear (hx : RunsR m C x) :
    ∃ i : α → ℤ, Runs m C i ∧ ∀ᶠ a in C.l, |(i a : ℝ) - x a| ≤ 0.51 := by
  obtain ⟨k, hk⟩ := (Guarded.const (C := C) (by norm_num : (0 : ℝ) < 0.01)).exists_lt
  obtain ⟨u, hu, hxu⟩ := hx.approxQ k
  refine ⟨_, (hu.add (RunsQ.one.div (.ofNat 2))).floor, ?_⟩
  filter_upwards [hxu, hk] with a hxu h
  est [hxu, h, (Int.floor_eq_iff (a := u a + 1/2)).mp rfl]

theorem int_of_near (hx : RunsR m C x) {i : α → ℤ}
    (hg : Guarded C (fun a => 1/2 - |(i a : ℝ) - x a|)) :
    Runs m C i := by
  obtain ⟨k, hk⟩ := hg.exists_lt
  obtain ⟨u, hu, hxu⟩ := hx.approxQ k
  apply (hu.add (RunsQ.one.div (.ofNat 2))).floor.congr
  filter_upwards [hxu, hk] with a hxu h
  exact Int.floor_eq_iff.mpr ⟨by est [hxu, h], by est [hxu, h]⟩

theorem nat_of_near (hx : RunsR m C x) {n : α → ℕ}
    (hg : Guarded C (fun a => 1/2 - |(n a : ℝ) - x a|)) :
    Runs m C n := by
  have hi : Runs m C (fun a => (n a : ℤ)) :=
    hx.int_of_near (by simpa only [Int.cast_natCast])
  exact hi.intToNat.congr (Eventually.of_forall fun _ => Int.toNat_natCast _)

/-- Round to the grid of step `eps k`, allowing error one grid unit. -/
theorem dyadic (hx : RunsR m C x) (k : ℕ) :
    ∃ i : α → ℤ, Runs m C i ∧
      ∀ᶠ a in C.l, |x a - (i a : ℝ) * C.eps k a| ≤ C.eps k a := by
  obtain ⟨i, hi, he⟩ := ((mag k).real_mul hx).intNear
  refine ⟨i, hi, he.mono fun a h => ?_⟩
  rw [abs_sub_comm]
  unfold Ctx.eps
  rw [← div_eq_mul_inv, div_sub' (C.mag_pos k a).ne', abs_div,
    abs_of_pos (C.mag_pos k a), ← one_div]
  exact div_le_div_of_nonneg_right (h.trans (by norm_num)) (C.mag_pos k a).le

end RunsR

theorem EachR.dyadic {n : α → ℕ} {x : α → ℕ → ℝ}
    (hx : EachR m C n x) (hn : C.Small n) (k : ℕ) :
    ∃ z : α → ℕ → ℤ, Each m C n z ∧
      ∀ᶠ a in C.l, ∀ i < n a, |x a i - (z a i : ℝ) * C.eps k a| ≤ C.eps k a := by
  obtain ⟨z, hz, he⟩ := ((iff_over hn).mp hx).dyadic k
  exact ⟨_, Each.of_over (f := fun a i => z (a, i)) hz, C.eventually_over.mp he⟩

namespace RunsR

/-- Transfer integer summation to real summation by rounding scaled values. -/
theorem sum_range_of_int {m' : Mode} {n : α → ℕ} (hn : C.Small n)
    (hs : ∀ z : α → ℕ → ℤ, Each m C n z →
      Runs m' C (fun a => ∑ i ∈ Finset.range (n a), z a i))
    {x : α → ℕ → ℝ} (hx : EachR m C n x) :
    RunsR m' C (fun a => ∑ i ∈ Finset.range (n a), x a i) := by
  apply of_approx
  intro k
  obtain ⟨j, hj⟩ := (Moderate.natCast hn).guard k
  obtain ⟨z, hz, he⟩ := hx.dyadic hn j
  refine ⟨_, (real_intCast (hs z hz)).real_mul (eps j), ?_⟩
  filter_upwards [he, hj] with a he ha
  rw [Real.dist_eq, Int.cast_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  refine (Finset.sum_le_sum (fun i hi => he i (Finset.mem_range.mp hi))).trans ?_
  rwa [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

theorem real_sum_range {n : α → ℕ} {x : α → ℕ → ℝ}
    (hn : Runs m C n) (hp : C.Poly n) (hx : EachR m C n x) :
    RunsR m C (fun a => ∑ i ∈ Finset.range (n a), x a i) :=
  sum_range_of_int hn.small (fun _ => hn.sum_int hp) hx

end RunsR
end OAI.MathematicalPhysics.NewtonianGravity.NC
