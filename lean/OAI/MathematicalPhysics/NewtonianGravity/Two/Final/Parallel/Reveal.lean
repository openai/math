module

public import OAI.MathematicalPhysics.NewtonianGravity.NC.NCAnalysisDefs
public import OAI.MathematicalPhysics.NewtonianGravity.EstimatesDefs
public import OAI.MathematicalPhysics.NewtonianGravity.FastNormed.Basic
import OAI.MathematicalPhysics.NewtonianGravity.NC.NCAnalysisIterate
import OAI.MathematicalPhysics.NewtonianGravity.NC.Power
import OAI.MathematicalPhysics.NewtonianGravity.NC.Derivative
import OAI.MathematicalPhysics.NewtonianGravity.NC.CommonArith
import OAI.MathematicalPhysics.NewtonianGravity.Bound
import OAI.MathematicalPhysics.NewtonianGravity.Est
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Parallel revelation of exponentially decaying recurrences

See `Reveal.solve`. We have a trajectory `x i` with norm exponentially
decaying in level `i`, approximately satisfying `x (i+1) = f i (x i)`.
The update functions are uniformly bounded in C² near zero. Their
Lipschitz constants need not be small. We can evaluate `x 0` and every
`f i` in NC. For a polynomial number of levels we want the final value,
up to (essentially) the recurrence defect amplified exponentially in
the number of levels.

Algorithm: Newton sweeps on an expanding set of levels. In each sweep
we parallelize by solving a triangular linear system via affine products.
The key is an exponentially graded precision invariant allowing the
sweeps to move the level frontier geometrically, despite possible
large error amplification. So only polylogarithmically many sweeps.
-/

noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Parallel.Reveal
open Filter Metric Set NC
open scoped FastNormed

@[expose] public section

def dy (i : ℕ) : ℝ := (2 ^ i)⁻¹
theorem dy_pos (i) : 0 < dy i := inv_pos.mpr (pow_pos (by norm_num) _)
theorem dy_succ (i) : dy (i+1) = dy i / 2 := by
  rw [dy, pow_succ, mul_inv, dy, div_eq_mul_inv]
theorem dy_add (i j) : dy (i+j) = dy i * dy j := by
  simp only [dy, pow_add, mul_inv]

theorem dy_anti : Antitone dy := by
  intro i j hij
  exact inv_anti₀ (pow_pos (by norm_num) _) (pow_le_pow_right₀ (by norm_num) hij)

/-- Numerical parameters. `b` is a fixed constant chosen sufficiently
large. `n` is age (number of levels beyond the seed). `B` is requested
accuracy in bits, including a reserve `b*n` for possible amplification. -/
structure Valid (b n B : ℕ) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℕ → E → E) (x : ℕ → E) : Prop where
  budget : n ≤ B
  smooth (i) : i < n → ∀ z, ‖z‖ ≤ 4 * dy b → CBound 2 (f i) z (2^b / 8)
  defect (i) : i < n → dist (f i (x i)) (x (i+1)) ≤ dy (b + B + 2)
  decay (i) : i ≤ n → ‖x i‖ ≤ dy (b+b+2 + i)

end

/-! ## Schedule

With nominal sweep precision p we maintain error bound 2^-(b + max(i, p-bi)),
combining natural decay with dependence on p. This is the `digits` function.
If the next nominal precision q ≤ p + p/(b+1), then digits for q are
no more than twice the digits for p. `schedule` has this property
while doubling every b+1 steps (until the budget B).
-/

section
variable {b n B p q i : ℕ}

def digits (b p i : ℕ) := b + max i (p - b*i)


theorem digits_le (hp : p ≤ B) (hi : i ≤ B) : digits b p i ≤ b + B := by
  unfold digits
  omega

theorem digits_double (h : q ≤ p + p/(b+1)) :
    digits b q i ≤ digits b p i + digits b p i := by
  have : p/(b+1) ≤ max i (p - b*i) := by
    apply Nat.div_le_of_le_mul
    rw [Nat.add_mul, one_mul]
    exact (show p ≤ b*i + (p - b*i) by omega).trans
      (Nat.add_le_add (Nat.mul_le_mul_left b (le_max_left ..)) (le_max_right ..))
  unfold digits
  omega

theorem digits_next (h : (b+1)*(i+1) ≤ p) :
    digits b p i = b + digits b p (i+1) := by
  unfold digits
  rw [Nat.add_mul, one_mul, Nat.mul_succ] at h
  rw [Nat.mul_succ]
  omega

def raw (b t : ℕ) := (b+1 + t%(b+1)) * 2^(t/(b+1))
def schedule (b B t : ℕ) := min B (raw b t)
def time (b B : ℕ) := (b+1) * B.size

theorem schedule_le (t) : schedule b B t ≤ B := min_le_left ..
theorem schedule_start : schedule b B 0 ≤ b+1 := by simp [schedule, raw]

theorem schedule_end : schedule b B (time b B) = B := by
  apply min_eq_left
  unfold time raw
  rw [Nat.mul_div_cancel_left _ (Nat.succ_pos _)]
  exact (Nat.lt_size_self B).le.trans (Nat.le_mul_of_pos_left _ (by omega))


theorem raw_next (t) : raw b (t+1) = raw b t + 2^(t/(b+1)) := by
  have h := Nat.mod_add_div t (b+1)
  have h' := Nat.mod_add_div (t+1) (b+1)
  unfold raw
  rw [Nat.succ_div] at h' ⊢
  by_cases hc : b+1 ∣ t+1
  · rw [ite_eq_left hc, Nat.mod_eq_zero_of_dvd hc] at h' ⊢
    rw [Nat.mul_succ] at h'
    have ht : t%(b+1) = b := by omega
    rw [ht, Nat.add_zero, pow_succ, ← mul_assoc, Nat.mul_two, Nat.add_mul (b+1) b,
      add_assoc, ← Nat.succ_mul]
  · simp only [ite_eq_right hc, Nat.add_zero] at h' ⊢
    rw [show (t+1)%(b+1) = t%(b+1)+1 by omega, ← Nat.add_assoc, Nat.succ_mul]

theorem schedule_next (t) :
    schedule b B (t+1) ≤ schedule b B t + schedule b B t / (b+1) := by
  unfold schedule
  obtain h | h := le_total B (raw b t)
  · rw [min_eq_left h]
    exact (min_le_left ..).trans (Nat.le_add_right ..)
  · apply (min_le_right ..).trans
    rw [min_eq_right h, raw_next]
    apply Nat.add_le_add_left
    apply (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr
    rw [mul_comm]
    exact Nat.mul_le_mul_right _ (Nat.le_add_right ..)

/-! ## Newton sweep and error recurrence -/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Affine offset. -/
def offset (g : E → E) (u : E) := g u - fderiv ℝ g u u

theorem linear_error {g : E → E} {u v : E} {s : Set E} {K : ℝ}
    (hs : Convex ℝ s) (hg : ∀ z ∈ s, CBound 2 g z K) (hu : u ∈ s) (hv : v ∈ s) (z : E) :
    dist (fderiv ℝ g u z + offset g u) (g v) ≤ K * dist z v + K * dist u v ^ 2 := by
  apply (dist_triangle _ (fderiv ℝ g u v + offset g u) _).trans
  apply add_le_add
  · rw [dist_add_right, dist_eq_norm, ← map_sub, dist_eq_norm]
    exact (fderiv ℝ g u).le_of_opNorm_le ((hg u hu).norm_fderiv_le (by decide)) _
  rw [dist_comm, dist_eq_norm, offset, add_sub_left_comm, ← map_sub,
      ← sub_sub, dist_comm, dist_eq_norm, sq, ← mul_assoc]
  have hc := hs.inter (convex_closedBall u (dist v u))
  refine hc.norm_image_sub_le_of_norm_fderiv_le'
    (fun a ha => (hg a ha.1).contDiffAt.differentiableAt (by simp)) ?_
    ⟨hu, mem_closedBall_self dist_nonneg⟩ ⟨hv, mem_closedBall.mpr le_rfl⟩
  intro y hy
  have hd (a) (ha : a ∈ s) : CBound 1 (fderiv ℝ g) a K := (hg a ha).fderiv

  apply (hs.norm_image_sub_le_of_norm_fderiv_le
    (fun a ha => (hd a ha).contDiffAt.differentiableAt (by simp))
    (fun a ha => (hd a ha).norm_fderiv_le le_rfl) hu hy.1).trans
  apply mul_le_mul_of_nonneg_left _ (hg u hu).nonneg
  rw [← dist_eq_norm, ← dist_eq_norm]
  exact hy.2

def index (n i : ℕ) : Fin (n+1) := ⟨min i n, Nat.lt_succ_of_le (min_le_right ..)⟩

def sweep (f : ℕ → E → E) (seed : E) (u : Fin (n+1) → E) : ℕ → E
  | 0 => seed
  | i+1 => fderiv ℝ (f i) (u (index n i)) (sweep f seed u i)
    + offset (f i) (u (index n i))

def send (b q : ℕ) (f : ℕ → E → E) (seed : E) (u : Fin (n+1) → E) (i : Fin (n+1)) :=
  if (b+1)*i.val ≤ q then sweep f seed u i else 0

def region (b n p : ℕ) (x : ℕ → E) : Set (Fin (n+1) → E) :=
  {u | ∀ i, dist (u i) (x i.val) ≤ dy (digits b p i.val)}

namespace Valid
variable {f : ℕ → E → E} {x : ℕ → E} (h : Valid b n B f x)
  {u : Fin (n+1) → E} (hu : u ∈ region b n p x)
include h

theorem small (hi : i ≤ n) : ‖x i‖ ≤ dy b :=
  (h.decay i hi).trans (dy_anti (by omega))

include hu in
theorem input (i) : ‖u i‖ ≤ 2 * dy b := by
  have hi := h.small (Nat.le_of_lt_succ i.isLt)
  have he := (hu i).trans (dy_anti (Nat.le_add_right ..))
  est [hi, he, norm_le_norm_add_norm_sub (u i) (x i.val)]

include hu in
theorem corrected (hstep : q ≤ p + p/(b+1)) (hq : q ≤ B)
    (hi : i ≤ n) (he : (b+1)*i ≤ q) :
    dist (sweep f (x 0) u i) (x i) ≤ dy (digits b q i) / 2 := by
  induction i with
  | zero =>
    rw [sweep, dist_self]
    exact div_nonneg (dy_pos _).le (by norm_num)
  | succ i ih =>
    have hil : i < n := hi
    have hz := ih hil.le ((Nat.mul_le_mul_left _ (Nat.le_succ i)).trans he)
    have herr : dist (u (index n i)) (x i) ^ 2 ≤ dy (digits b q i) := by
      have hv := hu (index n i)
      rw [show (index n i).val = i from min_eq_left hil.le] at hv
      apply (pow_le_pow_left₀ dist_nonneg hv _).trans
      rw [sq, ← dy_add]
      exact dy_anti (digits_double hstep)
    rw [sweep]
    apply (dist_triangle _ (f i (x i)) _).trans
    have hg := linear_error (convex_closedBall 0 (4 * dy b))
      (fun z hz => h.smooth i hil z (mem_closedBall_zero_iff.mp hz))
      (mem_closedBall_zero_iff.mpr <| (h.input hu (index n i)).trans (by est [dy_pos b]))
      (mem_closedBall_zero_iff.mpr <| (h.small hil.le).trans (by est [dy_pos b]))
      (sweep f (x 0) u i)
    apply (add_le_add hg (h.defect i hil)).trans
    have hdef := dy_anti (Nat.add_le_add_right (digits_le hq (hi.trans h.budget) (b := b)) 2)
    rw [dy_succ (digits b q (i+1) + 1), dy_succ (digits b q (i+1))] at hdef
    have ha : 2^b * dy (digits b q i) = dy (digits b q (i+1)) := by
      rw [digits_next he, dy_add, ← mul_assoc, dy, mul_inv_cancel₀ (by positivity), one_mul]
    apply (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hz (by positivity))
      (mul_le_mul_of_nonneg_left herr (by positivity))) hdef).trans
    est [ha, dy_pos (digits b q (i+1))]

theorem robust (hq : q ≤ B)
    (he : ∀ i, dist (u i) (x i.val) ≤ dy (digits b q i.val) / 2) :
    closedBall u (dy (b+B+1)) ⊆ region b n q x := by
  intro v hv i
  have hl := digits_le hq ((Nat.le_of_lt_succ i.isLt).trans h.budget) (b := b)
  apply (dist_triangle _ (u i) _).trans
  have hd := (dist_le_pi_dist v u i).trans (mem_closedBall.mp hv)
  rw [dy_succ] at hd
  est [hd, he i, dy_anti hl]

theorem start :
    closedBall 0 (dy (b+B+1)) ⊆ region b n (schedule b B 0) x := by
  apply h.robust (schedule_le _)
  intro i
  rw [Pi.zero_apply, dist_zero_left, ← dy_succ]
  apply (h.decay _ (Nat.le_of_lt_succ i.isLt)).trans
  apply dy_anti
  unfold digits
  have := schedule_start (b := b) (B := B)
  omega

include hu in
theorem step (hstep : q ≤ p + p/(b+1)) (hq : q ≤ B) :
    closedBall (send b q f (x 0) u) (dy (b+B+1)) ⊆ region b n q x := by
  apply h.robust hq
  intro i
  have hi := Nat.le_of_lt_succ i.isLt
  unfold send
  split
  · exact h.corrected hu hstep hq hi ‹_›
  · rename_i he
    rw [Nat.add_mul, one_mul] at he
    rw [dist_zero_left, ← dy_succ]
    exact (h.decay _ hi).trans (dy_anti (by unfold digits; omega))

end Valid
end

end

/-! ## Algorithm -/

variable {α : Type} {C : Ctx α} {b : ℕ} {n B : α → ℕ}
  {E : α → Type} [∀ a, NormedAddCommGroup (E a)]
  [∀ a, NormedSpace ℝ (E a)] [∀ a, Coord (E a)]
  {f : ∀ a, ℕ → E a → E a} {x : ∀ a, ℕ → E a}

public structure Ready (C : Ctx α) (b : ℕ) (n B : α → ℕ)
    (f : ∀ a, ℕ → E a → E a) (x : ∀ a, ℕ → E a) : Prop where
  dim : GoodDim .nc C E
  len : Runs .nc C n
  budget : Runs .nc C B
  poly : C.Poly B
  valid : ∀ᶠ a in C.l, Valid b (n a) (B a) (f a) (x a)
  seed : RunsV .nc C (fun a => x a 0)
  eval : ∀ ⦃β : Type⦄ ⦃D : Ctx β⦄ ⦃p⦄, Ext C D p →
    ∀ ⦃i⦄, Runs .nc D i → (∀ᶠ a in D.l, i a < n (p a)) →
      ∀ ⦃z⦄, RunsV .nc D z → (∀ᶠ a in D.l, ‖z a‖ ≤ 4 * dy b) →
        RunsV .nc D (fun a => f (p a) (i a) (z a))

theorem guarded (h : C.Poly n) : Guarded C (fun a => dy (n a)) := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k, hk.mono fun _ h => dy_anti h⟩

theorem runs_schedule {t : α → ℕ} (hB : Runs .nc C B) (ht : Runs .nc C t) (hp : C.Poly t) :
    Runs .nc C (fun a => schedule b (B a) (t a)) := by
  unfold schedule raw
  nc
  exact hp.mono (.of_forall fun _ => Nat.div_le_self ..)

namespace Ready
variable (h : Ready C b n B f x)
include h

theorem lift {β : Type} {D : Ctx β} {p} (he : Ext C D p) :
    Ready D b (fun a => n (p a)) (fun a => B (p a))
      (fun a => f (p a)) (fun a => x (p a)) where
  dim := h.dim.lift he
  len := h.len.lift he
  budget := h.budget.lift he
  poly := he.poly h.poly
  valid := he.tendsto.eventually h.valid
  seed := h.seed.lift he
  eval _ _ _ he' _ hi := by exact fun hk _ hz hs => h.eval (he.trans he') hi hk hz hs

theorem poly_len : C.Poly n := h.poly.mono (h.valid.mono fun _ h => h.budget)

theorem count : C.Poly (fun a => n a + 1) := h.poly_len.add (.const _)

variable {u : ∀ a, Fin (n a + 1) → E a} (hu : RunsV .nc C u)
  (hs : ∀ᶠ a in C.l, ∀ j, ‖u a j‖ ≤ 2 * dy b)
include hu hs

theorem coeff {i} (hi : Runs .nc C i) (hil : ∀ᶠ a in C.l, i a < n a) :
    RunsV .nc C (fun a => fderiv ℝ (f a (i a)) (u a (index _ (i a)))) ∧
    RunsV .nc C (fun a => offset (f a (i a)) (u a (index _ (i a)))) := by
  let z := fun a => u a (index _ (i a))
  have hz : RunsV .nc C z := hu.applyFin h.len.succ h.count _
    (by change Runs _ _ (fun a => min (i a) (n a)); nc [h.len]) h.dim
  have hz' : ∀ᶠ a in C.l, ‖z a‖ ≤ 2 * dy b := hs.mono fun _ h => h _
  have hv := h.eval (.refl C) hi hil hz (hz'.mono fun _ h => by est [h, dy_pos b])
  suffices hd : RunsV .nc C (fun a => fderiv ℝ (f a (i a)) (z a)) from
    ⟨hd, hv.sub (hd.clm_apply hz h.dim h.dim) h.dim⟩
  refine hz.fderiv (s := fun _ => {y | ‖y‖ ≤ 4 * dy b}) ?_ h.dim h.dim
    (.const (dy_pos b)) (.const (2^b / 8)) ?_
  · intro _ _ _ he _ hy hy'
    exact h.eval he (hi.lift he) (he.tendsto.eventually hil) hy hy'
  · filter_upwards [h.valid, hil, hz'] with a ha hi hza y hy
    have hys : ‖y‖ ≤ 4 * dy b := by est [mem_ball.mp hy, hza, norm_le_norm_add_norm_sub y (z a)]
    have hb := ha.smooth _ hi y hys
    exact ⟨hys, by simpa using hb.contDiffAt, hb.bound _ le_rfl⟩

theorem swept {j : ∀ a, Fin (n a + 1)} (hj : Runs .nc C (fun a => (j a).val)) :
    RunsV .nc C (fun a => sweep (f a) (x a 0) (u a) (j a)) := by
  have hjl (a) := Nat.le_of_lt_succ (j a).isLt
  refine RunsV.iter_affine (fun a => sweep (f a) (x a 0) (u a))
    (A := fun a i => fderiv ℝ (f a i) (u a (index _ i)))
    (v := fun a i => offset (f a i) (u a (index _ i)))
    h.dim hj (h.poly_len.mono (.of_forall hjl)) h.seed ?_ ?_
    (.of_forall fun a i _ => by rw [sweep])
  · intro _ _ _ he _ hi hi'
    exact ((h.lift he).coeff (hu.lift he) (he.tendsto.eventually hs) hi
      (hi'.mono fun _ hh => hh.trans_le (hjl _))).1
  · intro _ _ _ he _ hi hi'
    exact ((h.lift he).coeff (hu.lift he) (he.tendsto.eventually hs) hi
      (hi'.mono fun _ hh => hh.trans_le (hjl _))).2

theorem sent {q : α → ℕ} (hq : Runs .nc C q) :
    RunsV .nc C (fun a => send b (q a) (f a) (x a 0) (u a)) := by
  refine RunsV.piFin h.len.succ h.count ?_ h.dim
  intro _ _ _ he j hj
  exact .ite (((Runs.const _).mul hj).le (hq.lift he))
    ((h.lift he).swept (hu.lift he) (he.tendsto.eventually hs) hj) .zero

end Ready

public theorem solve (h : Ready C b n B f x) :
    ∃ y, RunsV .nc C y ∧ ∀ᶠ a in C.l, dist (y a) (x a (n a)) ≤ dy (B a - b*n a) := by
  have ht : Runs .nc C (fun a => time b (B a)) := .mul (.const _) h.budget.size
  have hp : Polylog C.l C.n (fun a => time b (B a)) := .mul (.const _) h.poly.size_polylog
  have guard : Guarded C (fun a => dy (b+B a+1)) := guarded
    (((NC.IsPoly.const _).add h.poly).add (.const 1))
  suffices ∃ u, RunsV .nc C u ∧ ∀ᶠ a in C.l,
      u a ∈ region b (n a) (schedule b (B a) (time b (B a))) (x a) by
    obtain ⟨u, hu, hu'⟩ := this
    refine ⟨_, hu.applyFin h.len.succ h.count (fun a => Fin.last (n a)) h.len h.dim, ?_⟩
    filter_upwards [hu'] with a ha
    rw [schedule_end] at ha
    exact (ha _).trans (dy_anti (by simp [digits]; omega))
  refine RunsV.iter_robust
    (fun a t => region b (n a) (schedule b (B a) t) (x a))
    (h.dim.piFin h.len.succ h.count) ht hp ?_ guard .zero
    (h.valid.mono fun _ h => h.start) ?_
  · obtain ⟨k, hk⟩ := Moderate.const (C := C) (2 * dy b)
    refine ⟨k, ?_⟩
    filter_upwards [h.valid, hk] with a ha hk i _ u hu'
    apply (pi_norm_le_iff_of_nonneg (C.mag_pos k a).le).mpr
    exact fun j => (ha.input hu' j).trans (by est [hk])
  · intro β D p he i hi hi' y hy hy'
    have hl := h.lift he
    have hs := (hl.valid.and hy').mono fun _ h => h.1.input h.2
    have hq := runs_schedule (b := b) hl.budget hi.succ ((he.poly hp.poly).mono hi')
    exact ⟨_, hl.sent hy hs hq, (hl.valid.and hy').mono fun _ ⟨ha, hh⟩ =>
      ha.step hh (schedule_next _) (schedule_le _)⟩

end OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Parallel.Reveal
