module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Green.API
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Finite-dimensional tests

Bounds above, below and in families for maps from finite-dimensional
spaces. Used for the dichotomy, continuation of bases and controls.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
set_option genSizeOf false

noncomputable section

section

public section

namespace Gauge

open Ultra

theorem ofNorm_separated {E : Type} [NormedAddCommGroup E] :
    (ofNorm (E := E)).Separated :=
  fun _ hx => norm_le_zero_iff.mp hx

section

variable {E : Type} [AddCommGroup E] [Module ℝ E]

theorem Valid.finite_bound [FiniteDimensional ℝ E]
    {F : Type} [AddCommGroup F] [Module ℝ F] {p : Gauge E} {q : Gauge F}
    (hp : p.Valid) (hs : p.Separated) (hq : q.Valid) (A : E →ₗ[ℝ] F)
    (ha : ∀ x, p.mem x → q.mem (A x)) :
    (p.op q).mem A := by
  let := hp.normed hs
  let : FiniteDimensional ℝ hp.Space := inferInstanceAs (FiniteDimensional ℝ hp.dom)
  let L : hp.Space →ₗ[ℝ] hq.Space :=
    A.restrict (p := hp.dom) (q := hq.dom) ha
  let T := L.toContinuousLinearMap
  refine ⟨‖T‖, _root_.norm_nonneg _, fun x c hx => ?_⟩
  let a : hp.Space := ⟨x, c, hx⟩
  exact hq.mono (T a).ball ((T.le_opNorm a).trans
    (mul_le_mul_of_nonneg_left (hp.norm_le hx) (_root_.norm_nonneg _)))

end

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [AddCommGroup F] [Module ℝ F] {p : Gauge F}

theorem Valid.finite_upper (hp : p.Valid) (A : E →ₗ[ℝ] F)
    (ha : ∀ x, p.mem (A x)) : (Gauge.ofNorm.op p).mem A :=
  ofNorm_valid.finite_bound ofNorm_separated hp A (fun x _ => ha x)

/-- Lower bound in a gauge. -/
structure Lower (p : Gauge F) (A : E →ₗ[ℝ] F) (M : ℝ) : Prop where
  pos : 0 < M
  bound {x c} (hx : p (A x) c) : ‖x‖ ≤ M * c

omit [FiniteDimensional ℝ E] in
theorem Lower.injective {A : E →ₗ[ℝ] F} {M} (h : Lower p A M) (hp : p.Valid) :
    Function.Injective A := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  exact norm_le_zero_iff.mp (by simpa only [mul_zero] using h.bound (x := x) (c := 0) (hx ▸ hp.zero))

theorem Valid.finite_lower (hp : p.Valid) (hs : p.Separated)
    (A : E →ₗ[ℝ] F) (hi : Function.Injective A) :
    ∃ M, Lower p A M := by
  have hq : (p.pull A).Valid := hp.pull (map_add _) (map_smul _)
  have hqs : (p.pull A).Separated := fun _ hx => hi ((hs hx).trans (map_zero _).symm)
  obtain ⟨K, hk⟩ := hq.finite_bound hqs ofNorm_valid LinearMap.id
    (fun _ _ => ⟨_, le_rfl⟩)
  have h := (hq.op ofNorm_valid).mono hk (le_max_left K 1)
  exact ⟨_, zero_lt_one.trans_le (le_max_right ..), fun hx => h.2 hx⟩

omit [FiniteDimensional ℝ E] in
theorem Lower.perturb {A B : E →ₗ[ℝ] F} {M}
    (h : Lower p A M) (hp : p.Valid)
    (hε : ofNorm.op p ⇑(B - A) (1 / 2 / M)) :
    Lower p B (2 * M) := by
  refine ⟨mul_pos (by norm_num) h.pos, ?_⟩
  intro x c hx
  have hy := hp.sub hx (hε.2 (show ofNorm x _ from le_rfl))
  rw [LinearMap.sub_apply, sub_sub_cancel] at hy
  have he := h.bound hy
  rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ h.pos.ne'] at he
  linarith only [he]

variable {R : Hy ℝ → Hy ℝ → Prop} {b : Budget}

/-- Pointwise bounds are automatically uniform in finite dimension. -/
theorem finite_uniform [GRel R b] (A : Hy (E →ₗ[ℝ] F))
    {q : Hy (Gauge F)} (hq : EvValid q) {r : Hy ℝ}
    (h : ∀ x : E, GBound R q (A x) r) :
    GBound R (ofNorm.op q) (fun x => A x) r := by
  let e := Module.finBasis ℝ E
  apply ofNorm_valid.evValid.op_of_unit hq (.of_forall fun _ _ _ => map_smul A _ _)
  intro x hx
  have ex : Ev ((∑ i, e.repr x i • A (e i)) = A x) :=
    .of_forall (by intro; simp only [← map_smul, ← map_sum, e.sum_repr])
  refine (hq.sum ?_).congr ex
  intro i _
  obtain ⟨K, hk⟩ := ofNorm_valid.finite_upper (e.coord i) (fun _ => ⟨_, le_rfl⟩)
  have hi : e.repr x i ≲[b] 1 :=
    b.of_bound (bound_one_iff.mpr ⟨_, hx.mono fun hx => hk.2 hx⟩)
  simpa only [one_mul] using hq.smul hi (h (e i))

theorem Valid.finite_stability (hp : p.Valid) (hs : p.Separated)
    {A : E →ₗ[ℝ] F} (hi : Function.Injective A)
    {B : Hy (E →ₗ[ℝ] F)} (h : ∀ x : E, B x - A x ≺₀g[p] 1) :
    ∃ K : ℝ, Ev (Lower p B K) := by
  have hu := finite_uniform (B - A) hp.evValid h
  obtain ⟨M, hm⟩ := hp.finite_lower hs A hi
  have he := (ofNorm_valid.op hp).evValid.little_one.mp hu (1 / 2 / M)
    (div_pos (by norm_num) hm.pos)
  exact ⟨_, he.mono (fun he => hm.perturb hp he)⟩

end Gauge

end
end

/-! ## Impulse response

The positive and negative branches give the stable and past
components of the input. Subtract the full solution from
a forward step to get a homogeneous solution extending
the negative branch with sign reversed.
-/

namespace Green

public section

variable {E : Type} [AddCommGroup E] [Module ℝ E]

/-- Impulse at zero. -/
@[expose] def impulse : E →ₗ[ℝ] (ℤ → E) where
  toFun v n := if n = 0 then v else 0
  map_add' _ _ := by funext n; simp only [Pi.add_apply]; split <;> simp
  map_smul' _ _ := by funext n; simp only [Pi.smul_apply]; split <;> simp

@[expose] def burst (A : Module.End ℝ E) (v : E) (n : ℤ) : E :=
  if n < 0 then 0 else (A ^ n.toNat) v

theorem impulse_eq (v : E) (n : ℤ) :
    impulse v n = if n = 0 then v else 0 := rfl

@[simp] theorem impulse_zero_at (v : E) : impulse v 0 = v := rfl

theorem burst_nat (A : Module.End ℝ E) (v : E) (n : ℕ) :
    burst A v n = (A ^ n) v := by simp [burst]

theorem burst_past {n : ℤ} (hn : n ≤ 0) (A : Module.End ℝ E) (v : E) :
    burst A v n = impulse v n := by
  obtain hn|rfl := lt_or_eq_of_le hn
  · rw [burst, ite_eq_left hn, impulse_eq, ite_eq_right hn.ne]
  · simp [burst]

theorem defect_burst (A : Module.End ℝ E) (v : E) :
    defect A (burst A v) = impulse v := by
  funext n
  obtain hn|hn := le_or_gt n 0
  · rw [defect_apply, burst_past hn, burst, ite_eq_left (by omega), map_zero, sub_zero]
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = (k : ℤ) + 1 := ⟨(n - 1).toNat, by omega⟩
    rw [defect_succ, impulse_eq, ite_eq_right hn.ne', burst_nat,
      ← Nat.cast_succ, burst_nat, pow_succ', Module.End.mul_apply, sub_self]

variable {p q : Gauge E} {A : Module.End ℝ E} {r c : ℝ} {v : E} {x : ℤ → E}

theorem full_impulse (hp : p.Valid) (hv : p v c) : full p r (impulse v) c := by
  refine ⟨hp.nonneg hv, fun n _ => ?_⟩
  by_cases hn : n = 0
  · simpa [hn]
  · rw [impulse_eq, ite_eq_right hn]
    exact hp.zero_of_nonneg (mul_nonneg (hp.nonneg hv) (w_nn ..))

theorem burst_bound (hp : p.Valid) (hv : p v c) : past p r (burst A v) c :=
  ⟨hp.nonneg hv, fun n hn => by rw [burst_past hn]; exact full_at (full_impulse hp hv) n⟩

theorem impulse_future (e : defect A x = impulse v) (n : ℕ) :
    x n = (A ^ n) (x 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, pow_succ', Module.End.mul_apply, ← ih, ← sub_eq_zero,
      ← defect_succ, e, impulse_eq, ite_eq_right (by omega)]

theorem impulse_stable (hp : p.Valid) (hx : (full p r).mem x)
    (e : defect A x = impulse v) : x 0 ∈ Stable p A r :=
  let ⟨_, hx⟩ := hx
  (mem_stable hp).mpr ⟨_, fun n => by rw [← impulse_future e]; exact full_at hx n⟩

theorem impulse_past (hp : p.Valid) (hx : (full p r).mem x)
    (e : defect A x = impulse v) (hv : p.mem v) :
    (past p r).mem (burst A v - x) ∧ defect A (burst A v - x) = 0 :=
  let ⟨_, hx⟩ := hx
  let ⟨_, hv⟩ := hv
  ⟨⟨_, (past_valid hp r).sub (burst_bound hp hv)
    (restrict_window hx (Set.subset_univ _))⟩,
   by rw [map_sub, e, defect_burst, sub_self]⟩

theorem Projects.impulse_eq {π} (h : Projects p A r π)
    (hp : p.Valid) (hx : (full p r).mem x)
    (e : defect A x = impulse v) (hv : p.mem v) : π v = v - x 0 := by
  have h' : v - x 0 ∈ Past p A r :=
    let ⟨hy, ey⟩ := impulse_past hp hx e hv
    (mem_past hp).mpr ⟨_, hy, ey, by rw [Pi.sub_apply, burst_past le_rfl, impulse_zero_at]⟩
  simpa only [map_sub, h.kill (impulse_stable hp hx e), sub_zero] using h.fixes h'

/-- Recover negative branch. -/
theorem Split.impulse_past_eq {M} (s : Split p q A r M) (hp : p.Valid) (hq : q.Valid)
    (hv : p.mem v) (hv' : q.mem v)
    (hx : (past p r).mem x) (e : defect A x = 0) (hx₀ : x 0 = proj p A r v)
    {n : ℤ} (hn : n ≤ 0) :
    x n = (impulse v - green p A r (impulse v)) n := by
  obtain ⟨_, hv'⟩ := hv'
  let y := green p A r (impulse v)
  obtain ⟨b, c⟩ := s.green_eq (full_impulse hq hv')
  have hy : (full p r).mem y := ⟨_, b⟩
  obtain ⟨a, d⟩ := impulse_past hp hy c hv
  have eq := s.projects.impulse_eq hp hy c hv
  have he := s.unique ((past_valid hp r).sub_mem hx a)
    (by rw [map_sub, e, d, sub_self])
    (by rw [Pi.sub_apply, hx₀, eq, Pi.sub_apply, burst_past le_rfl, impulse_zero_at, sub_self])
  rw [sub_eq_zero.mp he, Pi.sub_apply, burst_past hn]
  rfl

end
end Green

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
