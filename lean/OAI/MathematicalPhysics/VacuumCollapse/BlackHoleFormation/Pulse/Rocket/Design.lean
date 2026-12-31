module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Sch.RocketSch
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.JetControl.PulseRocketJetOpenAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Peak
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.JetControl.PulseRocketJetOpen
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.OpticsSelectContact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps

/-!
# Additive steering

Statement of the design problem and its solution.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Rocket

set_option autoImplicit false

noncomputable section
open SmoothBranching SmoothBranching.Extensions

@[expose] public section

/-! ## Parameters of a stationary epoch -/

section

open _root_.Set AP
open scoped _root_.ContDiff

structure Burn (N : ℕ) where
  a : V 3
  m : V N → ℝ

namespace Burn
variable {N : ℕ}

def aspect (b : Burn N) (p : V N) (n : V 3) : ℝ :=
  b.m p / Sch.ell b.a n ^ 3

structure Good (b : Burn N) : Prop where
  pos : Sch.Pos b.a
  cd : ContDiff ℝ ∞ b.m

/-- Top outflow condition for an epoch on the parameter ball. -/
def Out (b : Burn N) : Prop :=
  ∀ p, ‖p‖ ≤ 1 → ∀ n, rad n = 1 →
    ∀ w ∈ Icc 0.8 0.9, Sch.rate b.a (b.m p) n w < 0

/-- Strict increase in mass aspect at a jump. -/
def Jump (b c : Burn N) : Prop :=
  ∀ p, ‖p‖ ≤ 1 → ∀ n, rad n = 1 → b.aspect p n < c.aspect p n

/-- Speed contribution to the profile. -/
def rate (b : Burn N) (p : V N) (n : V 3) : ℝ :=
  Sch.rate b.a (b.m p) n (2 : ℝ)⁻¹

end Burn
end

/-!
## The train design problem

Before propagating anything, the task is additive: combine the speed
profiles of a finite ordered set of epochs. Once this 0th-order design
is in hand the actual finite-duration shape will be constructed by
gliding through these epochs.
-/

open _root_.Set _root_.Filter Topology

def mStart : ℝ := 0.99925
def mEnd : ℝ := 0.9995

variable {N j : ℕ}

def first : Burn N := ⟨0, fun _ => mStart⟩
def last : Burn N := ⟨0, fun _ => mEnd⟩

/-- A course from epoch b to the final rest frame. The intermediate epochs
have positive duration; a terminal jump is also planned. -/
structure Course (b : Burn N) (e : Fin j → Burn N) : Prop where
  good : b.Good
  end_jump : b.Jump last
  valid (i) : (e i).Good
  out (i) : (e i).Out
  start (i) : b.Jump (e i)
  step {i k} : i < k → (e i).Jump (e k)
  stop (i) : (e i).Jump last

def total (e : Fin j → Burn N) : V N → V 3 → ℝ := ∑ i, (e i).rate

def response (e : Fin j → Burn N) (v : V N) (x : V 3) : ℝ :=
  fderiv ℝ (fun p => total e p x) 0 v

/-- We can fix a parameter count N and design such courses for
any small neighborhood requested for the mark. -/
def CanDesign : Prop :=
  ∃ N : ℕ, ∀ n, rad n = 1 → ∀ U ∈ 𝓝 n,
    ∃ e : Fin N → Burn N, Course first e ∧
      (∃ x ∈ U, Peak (total e 0) x) ∧
      JetControl.OnSphere 7 3 (response e)

end

/-!
## Steering kernels

A finite stencil of small velocities suffices. Dual weights for polynomial
interpolation on a simplex of nodes extract any given monomial in the limit.
-/

section
namespace Kernel

open _root_.Filter Topology SmoothBranching.Taylor
open scoped _root_.ContDiff

variable {ι : Type} {l : Filter ι} {r : ι → ℝ} {n : ℕ} {k : ℕ∞ω}

abbrev S (n : ℕ) := through (Fin 3) n

def trunc (m : ℕ) (u : ℝ) : ℝ :=
  ∑ j ∈ Finset.range m, (j + 1 : ℝ) * u ^ j

lemma expansion (m : ℕ) {u : ℝ} (hu : 1 - u ≠ 0) :
    1 / (1 - u) ^ 2 - trunc m u =
      u ^ m * (((m + 1 : ℝ) - m * u) / (1 - u) ^ 2) := by
  induction m with
  | zero => simp [trunc]
  | succ m ih =>
    unfold trunc at *
    rw [Finset.sum_range_succ, ← sub_sub, ih, pow_succ]
    push_cast
    field_simp
    ring

def rem (m : ℕ) (r u : ℝ) :=
  (1 / (1 - r * u) ^ 2 - trunc m (r * u)) / r ^ m

lemma rem_limit (hr : Tendsto r l (𝓝 0)) (hne : ∀ᶠ i in l, r i ≠ 0)
    (m : ℕ) (x : ℝ) :
    TendsCAt k l (fun i => rem m (r i))
      (fun u => u ^ m * (m + 1 : ℝ)) x := by
  have hw : TendsCAt k l (fun i u => r i * u) (fun _ => 0) x := by
    simpa only [zero_mul] using (tendsCAt_const hr).mul
      (tendsCAt_id (x := x) (n := k))
  have hd := (tendsCAt_fixed (c := (1 : ℝ))).sub hw
  have hn := (tendsCAt_fixed (c := (m + 1 : ℝ))).sub
    ((tendsCAt_fixed (c := (m : ℝ))).mul hw)
  refine ((tendsCAt_id.pow m).mul (hn.div (hd.pow 2) (by simp))).congr
    ?_ (.of_forall fun _ => by simp)
  filter_upwards [tendsto_fst.eventually hne,
    hd.tendsto.eventually_ne (by simp : (1 : ℝ) - 0 ≠ 0)] with ⟨i, u⟩ hi hu
  rw [rem, expansion m hu, mul_pow, mul_assoc, mul_div_cancel_left₀ _ (pow_ne_zero _ hi)]

variable {s : Multiset (Fin 3)}

lemma cancel (hs : s.card ≤ n) (x : V 3) (r : ℝ) :
    ∑ t ∈ S n, dual n s t * trunc s.card (r * (x ⬝ᵥ node t)) = 0 := by
  simp only [trunc, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hj := Finset.mem_range.mp hj
  have hp := (isHom_dot_pow (n := j) x).isPoly.const_smul (j + 1 : ℝ)
  have he := (hp.mono (hj.le.trans hs)).sum_dual_scale r s
  rw [hp.coeff_zero hj, smul_zero] at he
  simpa only [dotProduct_smul, smul_eq_mul] using he

def normer (s : Multiset (Fin 3)) : ℝ :=
  s.card.factorial * (fact s : ℝ) * (s.card + 1 : ℝ)

lemma normer_pos (s : Multiset (Fin 3)) : 0 < normer s :=
  mul_pos (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (fact_real_pos _))
    (by positivity)

lemma at_zero (hs : s.card ≤ n) (x : V 3) :
    ∑ t ∈ S n, dual n s t * ((x ⬝ᵥ node t) ^ s.card * (s.card + 1 : ℝ)) =
      normer s * mon s x := by
  simp only [← mul_assoc, ← Finset.sum_mul]
  have hp := ((isHom_dot_pow x).isPoly.mono hs).coeff_eq_sum s
  simp only [smul_eq_mul] at hp
  rw [← hp, coeff_dot_pow x rfl, powMon_eq, normer]
  ring

variable {Q : Type} [AddCommGroup Q] [Module ℝ Q]
  {g : ι → Q → V 3 → ℝ}

lemma mon_limit (hr : Tendsto r l (𝓝 0)) (hne : ∀ᶠ i in l, r i ≠ 0)
    (hl : ∀ i x, IsLinearMap ℝ (fun v => g i v x))
    (v : Multiset (Fin 3) → ι → Q)
    (hv : ∀ t ∈ S n, ∀ i x, g i (v t i) x = 1 / (1 - r i * (x ⬝ᵥ node t)) ^ 2)
    (hs : s.card ≤ n) (c : ℝ) :
    ∃ q : ι → Q, ∀ x, TendsCAt k l (fun i => g i (q i)) (fun y => mon s y • c) x := by
  refine ⟨fun i => (c / normer s) •
    ((r i ^ s.card)⁻¹ • ∑ t ∈ S n, dual n s t • v t i), fun x => ?_⟩
  have ht t : TendsCAt k l (fun i y => rem s.card (r i) (y ⬝ᵥ node t))
      (fun y => (y ⬝ᵥ node t) ^ s.card * (s.card + 1 : ℝ)) x := by
    have h : ContDiff ℝ k (fun y => y ⬝ᵥ node t) := by
      unfold dotProduct; fun_prop
    exact h.contDiffAt.tendsCAt.andThen (rem_limit hr hne _ _)
  refine ((tendsCAt_fixed (c := c / normer s)).mul
    (TendsCAt.sum (s := S n) (fun t _ => (tendsCAt_fixed (c := dual n s t)).mul
      (ht t)))).congr (.of_forall ?_) (.of_forall ?_)
  · rintro ⟨i, y⟩
    let L := (hl i y).mk' _
    change _ = L _
    simp only [rem, ← mul_div_assoc, ← Finset.sum_div, mul_sub,
      Finset.sum_sub_distrib, cancel hs, sub_zero, map_smul, map_sum, smul_eq_mul]
    rw [← div_eq_inv_mul, mul_div_assoc]
    congr 2
    refine Finset.sum_congr rfl (fun t ht => ?_)
    rw [mul_div_assoc, ← hv t ht]; rfl
  · intro y; dsimp only
    rw [at_zero hs, ← mul_assoc, div_mul_cancel₀ _ (normer_pos s).ne',
      mul_comm, smul_eq_mul]

/-- If a linear family produces the steering kernels on a simplex stencil
shrinking to zero, it eventually gives single and paired control. -/
theorem control [JetControl.JetOpenAPI]
    (hr : Tendsto r l (𝓝 0)) (hne : ∀ᶠ i in l, r i ≠ 0)
    (hl : ∀ i x, IsLinearMap ℝ (fun v => g i v x))
    (h : ∀ t ∈ through (Fin 3) 7, ∀ i, ∃ v, ∀ x,
      g i v x = 1 / (1 - r i * (x ⬝ᵥ node t)) ^ 2) :
    ∀ᶠ i in l, JetControl.OnSphere 7 3 (g i) := by
  refine JetControl.JetOpenAPI.attainable JetControl.poly_sphere
    (.of_forall fun i x _ => hl i x) ?_
  rintro ⟨p, hp⟩
  choose! v hv using h
  choose! q hq using fun s (hs : s ∈ S 7) =>
    mon_limit (k := 7) hr hne hl v hv (mem_through.mp hs) (coeff p s)
  refine ⟨fun i => ∑ s ∈ S 7, q s i, fun x _ => ?_⟩
  refine (TendsCAt.sum (fun s hs => hq s hs x)).congr
    (.of_forall ?_) (.of_forall fun y => (hp.eq_sum y).symm)
  rintro ⟨i, y⟩
  exact (map_sum ((hl i y).mk' _) _ _).symm

end Kernel
end

/-! ## A model Morse maximum -/

section

open _root_.Filter Topology SmoothBranching.sph

lemma hess {p : V 2 → V 3} {x : V 2}
    (hp : ContDiff ℝ (2 : ℕ) p)
    (hi : ∀ v, fderiv ℝ p x v = 0 → v = 0) :
    Function.Injective (fderiv ℝ (fderiv ℝ
      (fun y => -(rad (p y - p x) ^ 2))) x) := by
  rw [injective_iff_map_eq_zero]
  let f y := -(rad (p y - p x) ^ 2)
  have hf : ContDiff ℝ (2 : ℕ) f :=
    (contDiff_sq_rad.comp (hp.sub contDiff_const)).neg
  have hc : ContDiffAt ℝ (2 : ℕ) (fun y => f (x + y)) 0 :=
    (hf.comp (contDiff_const.add contDiff_id)).contDiffAt
  intro v hv
  change fderiv ℝ (fderiv ℝ f) x v = 0 at hv
  have hm := ((hp.differentiable (by simp)) x).hasFDerivAt.lim v
    (tendsto_norm_atTop_atTop.comp tendsto_inv_nhdsGT_zero)
  have he : Taylor.piece 2 (fun y => f (x + y)) v = -(rad (fderiv ℝ p x v) ^ 2) := by
    apply Taylor.piece_eq_of_tendsto_scale hc
    simpa only [f, Function.comp_def, inv_inv, rad_smul, mul_pow, sq_abs,
      inv_pow, smul_eq_mul, mul_neg] using
      (((continuous_rad.tendsto _).comp hm).pow 2).neg
  rw [Taylor.piece_diagonal hc, iteratedFDeriv_comp_add_left, add_zero,
    iteratedFDeriv_two_apply, hv] at he
  apply hi
  simpa using he.symm

theorem peak_dipole {n : V 3} (hn : rad n = 1) :
    Peak (fun x => n ⬝ᵥ x) n := by
  have hd : Peak (fun x => -(rad (x - n) ^ 2)) n := by
    refine ⟨hn, fun x _ he => ?_, ?_⟩
    · simpa using pow_pos (rad_pos_iff.mpr (sub_ne_zero.mpr he)) 2
    · let p : Points 2 := ⟨_, rad_eq_one.mp hn⟩
      let i := side p
      let x := proj i n
      have hd : denom i n ≠ 0 := (zero_lt_one.trans_le (denom_side p)).ne'
      have he : param i x = n := param_proj _ p.property hd
      refine ⟨i, x, he, ?_⟩
      rw [← he]
      refine hess (contDiff_param _ _) (fun v hv => ?_)
      have he' : proj i ∘ param (n := 2) i = id := funext (proj_param _)
      have hs := fderiv_comp x
        (contDiffAt_proj i 1 (show denom i (param i x) ≠ 0 from he.symm ▸ hd)).differentiableAt_one
        ((contDiff_param i 1).differentiable one_ne_zero _)
      rw [he', fderiv_id] at hs
      simpa [hv] using DFunLike.congr_fun hs v
  refine hd.transfer (a := 1 / 2) (b := 1) (by norm_num) fun x hx => ?_
  rw [rad_sq, sub_dotProduct, dotProduct_sub, dotProduct_sub,
    rad_eq_one.mp hx, rad_eq_one.mp hn, dotProduct_comm x n]
  ring

end

/-!
## Designing an itinerary

The order of epochs is immaterial to the additive design problem.
Distribute the mass increments evenly and give each epoch an
independent small mass knob. One velocity creates an approximate
dipole with a peak near the target angle. A finer grid of velocities
supplies jet-control kernels via the knobs.
-/

namespace Itinerary

open _root_.Set _root_.Filter Topology
open AP.Sch (ell)
open scoped _root_.ContDiff

variable {N : ℕ}

def Δ (N : ℕ) := (mEnd - mStart) / (N + 1 : ℝ)
def bound (N i : ℕ) := mStart + Δ N * i
def mass (i : Fin N) (p : V N) :=
  bound N i + Δ N * (1 / 2 + p i / 4)

lemma gap : mStart < mEnd := by norm_num [mStart, mEnd]
lemma pos (N) : 0 < Δ N := div_pos (sub_pos.mpr gap) (by positivity)

lemma bound_mono (N) : Monotone (bound N) := fun _ _ h =>
  add_le_add le_rfl (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) (pos N).le)

lemma bound_lo (N i) : mStart ≤ bound N i := le_add_of_nonneg_right
  (mul_nonneg (pos N).le (Nat.cast_nonneg _))

lemma bound_hi (N) : bound N (N + 1) = mEnd := by
  rw [bound, Δ, Nat.cast_add, Nat.cast_one,
    div_mul_cancel₀ _ (by positivity), add_sub_cancel]

def slot (i : Fin N) := Ioo (bound N i) (bound N (i.val + 1))

lemma fits (i : Fin N) {p : V N} (hp : ‖p‖ ≤ 1) : mass i p ∈ slot i := by
  have ht := abs_le.mp ((norm_le_pi_norm p i).trans hp)
  unfold mass slot bound
  rw [Nat.cast_add, Nat.cast_one, mul_add _ _ 1, ← add_assoc]
  exact ⟨lt_add_of_pos_right _ (mul_pos (pos N) (by linarith)),
    add_lt_add_of_le_of_lt le_rfl (mul_lt_mul_of_pos_left (by linarith) (pos N))⟩

lemma mass_cd (i : Fin N) : ContDiff ℝ ∞ (mass i) := by unfold mass; fun_prop

lemma small (i : Fin N) : ∀ᶠ a in 𝓝 (0 : V 3), ∀ p : V N, ‖p‖ ≤ 1 →
    ∀ x, rad x = 1 → ∀ w ∈ Icc 0.8 0.9,
      0 < ell a x ∧
      mass i p / ell a x ^ 3 ∈ slot i ∧
      AP.Sch.rate a (mass i p) x w < 0 := by
  suffices h : ∀ᶠ a in 𝓝 (0 : V 3), ∀ z ∈ Metric.closedBall (0 : V N) 1 ×ˢ
      ({x | rad x = 1} ×ˢ Icc 0.8 0.9),
      0 < ell a z.2.1 ∧
      mass i z.1 / ell a z.2.1 ^ 3 ∈ slot i ∧
      AP.Sch.rate a (mass i z.1) z.2.1 z.2.2 < 0 from
    h.mono fun _ h p hp x hx w hw =>
      h (p, x, w) ⟨mem_closedBall_zero_iff.mpr hp, hx, hw⟩
  refine ((isCompact_closedBall _ _).prod
    ((isCompact_rad_eq _).prod isCompact_Icc)).eventually_all fun z hz => ?_
  have hf := fits i (mem_closedBall_zero_iff.mp hz.1)
  have hm := (bound_lo N _).trans hf.1.le
  rw [← nhds_prod_eq]
  let b := ((0 : V 3), z)
  have he : ContinuousAt (fun y => ell y.1 y.2.2.1) b :=
    continuous_const.add (continuous_fst.dotProduct (continuous_snd.snd.fst))
      |>.continuousAt
  have hc : ContinuousAt (fun y => mass i y.2.1) b :=
    ((mass_cd i).continuous.comp (continuous_snd.fst)).continuousAt
  refine (he.eventually (lt_mem_nhds (by simp [b]))).and
    (((hc.div (he.pow 3) (by simp [b])).eventually
      (isOpen_Ioo.mem_nhds (by simpa [b, slot] using hf))).and ?_)
  refine (((continuousAt_const.sub (he.div_const 2)).sub
    ((continuousAt_snd.snd.snd.mul hc).div (he.pow 2) (by simp [b]))).eventually
      (gt_mem_nhds ?_))
  have := mul_le_mul hz.2.2.1 hm (by norm_num [mStart]) (by
    exact (by norm_num : (0 : ℝ) ≤ 0.8).trans hz.2.2.1)
  simp [b]; unfold mStart at this; linarith

abbrev Node := ↥(Taylor.through (Fin 3) 7)
abbrev Key (N : ℕ) := Fin N ≃ Option Node

def vector (n : V 3) (t : ℝ) : Option Node → V 3
  | none => n
  | some j => (-t) • Taylor.node j.val

variable (u : Key N) (n : V 3)

def plan (t : ℝ) (i : Fin N) : Burn N :=
  ⟨t • vector n t (u i), mass i⟩

lemma vector_cts (j) : Continuous (fun t => vector n t j) := by
  cases j
  · exact continuous_const
  · exact continuous_id.neg.smul continuous_const

lemma course : ∀ᶠ t in 𝓝 (0 : ℝ), Course first (plan u n t) := by
  have ht (i : Fin N) : Tendsto (fun t => (plan u n t i).a) (𝓝 0) (𝓝 0) := by
    have hd : Continuous (fun t => t • vector n t (u i)) :=
      continuous_id.smul (vector_cts n (u i))
    simpa only [plan, zero_smul] using hd.tendsto 0
  filter_upwards [eventually_all.mpr fun i => (ht i).eventually (small i)] with t h
  have hw : (0.8 : ℝ) ∈ Icc 0.8 0.9 := ⟨le_rfl, by norm_num⟩
  refine ⟨⟨AP.Sch.pos_zero, contDiff_const⟩, ?_,
    fun i => ⟨fun x hx => (h i 0 (by simp) x hx _ hw).1, mass_cd i⟩,
    fun i p hp x hx w hw => (h i p hp x hx w hw).2.2, ?_, ?_, ?_⟩
  · intro p _ x _
    simpa [Burn.aspect, first, last] using gap
  · intro i p hp x hx
    have he : first.aspect p x = mStart := by simp [Burn.aspect, first]
    rw [he]
    exact (bound_lo _ _).trans_lt (h i p hp x hx _ hw).2.1.1
  · intro i j hij p hp x hx
    exact (h i p hp x hx _ hw).2.1.2.trans
      ((bound_mono N (show i.val + 1 ≤ j.val from hij)).trans_lt
        (h j p hp x hx _ hw).2.1.1)
  · intro i p hp x hx
    have he : last.aspect p x = mEnd := by simp [Burn.aspect, last]
    rw [he, ← bound_hi N]
    exact (h i p hp x hx _ hw).2.1.2.trans_le
      (bound_mono N (Nat.succ_le_succ i.isLt.le))

-- Extract a kernel exactly, with no restrictions on where the
-- formula is evaluated (using Lean's division by zero convention).

lemma extract (t : ℝ) (j : Fin N) :
    ∃ p, ∀ x, response (plan u n t) p x = 1 / ell (plan u n t j).a x ^ 2 := by
  let e := plan u n t
  refine ⟨Pi.single j (-8 / Δ N), fun x => ?_⟩
  let c (i) := -(Δ N / 8) / ell (e i).a x ^ 2
  let L : V N →L[ℝ] ℝ := ∑ i, c i • ContinuousLinearMap.proj i
  have he : (fun p => total e p x) = (fun p => L p + total e 0 x) := by
    funext p
    simp only [total, Finset.sum_apply, L, sum_apply, smul_apply,
      ContinuousLinearMap.proj_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Burn.rate, AP.Sch.rate, c, e, plan, mass, Pi.zero_apply, smul_eq_mul]
    ring
  rw [response, he, fderiv_add_const, L.fderiv]
  simp only [L, sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)
    (fun i _ h => by rw [Pi.single_eq_of_ne h, mul_zero]), Pi.single_eq_same]
  rw [show c j = -(Δ N / 8) / ell (e j).a x ^ 2 from rfl, div_mul_eq_mul_div]
  congr 1
  field_simp [(pos N).ne']

lemma control [JetControl.JetOpenAPI] :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), JetControl.OnSphere 7 3 (response (plan u n t)) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  refine Kernel.control (r := fun t => t ^ 2) (by simpa using ht.pow 2) ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht using
      pow_ne_zero _ (show 0 < t from ht).ne'
  · intro t x
    unfold response
    exact ⟨map_add _, map_smul _⟩
  · intro s hs t
    obtain ⟨p, hp⟩ := extract u n t (u.symm (some ⟨s, hs⟩))
    refine ⟨p, fun x => (hp x).trans ?_⟩
    simp only [ell, plan, Equiv.apply_symm_apply, vector, smul_dotProduct,
      smul_eq_mul, dotProduct_comm x, neg_mul, mul_neg, pow_two, mul_assoc, sub_eq_add_neg]

def signal (m t d : ℝ) : ℝ :=
  (m * (1 + (t * d) / 2) / (1 + t * d) ^ 2 - 1 / 2) * d

def term (t : ℝ) (i : Fin N) (x : V 3) :=
  signal (mass i 0) t (vector n t (u i) ⬝ᵥ x)

def wave (t : ℝ) (x : V 3) :=
  ∑ i, term u n t i x

lemma wave_limit (x) :
    TendsCAt 2 (𝓝[>] 0) (wave u n) (wave u n 0) x := by
  refine TendsCAt.sum ?_
  intro i _
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hd : TendsCAt 2 (𝓝[>] 0) (fun t y => vector n t (u i) ⬝ᵥ y)
      (fun y => vector n 0 (u i) ⬝ᵥ y) x := by
    have hc : ContDiff ℝ 2 (fun z : V 3 × V 3 => z.1 ⬝ᵥ z.2) := by
      unfold dotProduct; fun_prop
    exact ((tendsCAt_const (((vector_cts n (u i)).tendsto 0).comp ht)).prodMk
      tendsCAt_id).post hc.contDiffAt
  refine ((tendsCAt_const ht).prodMk hd).post (g := fun z => signal (mass i 0) z.1 z.2) ?_
  unfold signal
  fun_prop (disch := simp)

lemma wave_zero (hn : rad n = 1) : Peak (wave u n 0) n := by
  let j := u.symm none
  have hp : mStart < mass j 0 :=
    (bound_lo N _).trans_lt (fits j (by simp)).1
  unfold mStart at hp
  refine (peak_dipole hn).transfer (a := mass j 0 - 1 / 2) (b := 0) (by linarith)
    fun x _ => ?_
  rw [wave, Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · simp [term, j, signal, vector]
  · intro i _ hi
    unfold term
    cases he : u i with
    | none => exact (hi (u.injective (he.trans (u.apply_symm_apply _).symm))).elim
    | some k => simp [signal, vector]

lemma wave_transfer {x : V 3} {t : ℝ} (ht : 0 < t)
    (hc : Course first (plan u n t))
    (hp : Peak (wave u n t) x) :
    Peak (total (plan u n t) 0) x := by
  refine hp.transfer (b := ∑ i : Fin N, (1 - mass i 0) / 2) ht fun y hy => ?_
  rw [wave, Finset.mul_sum, ← Finset.sum_add_distrib]
  simp only [total, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he := (hc.valid i).pos y hy
  simp only [Burn.rate, AP.Sch.rate, plan, ell, smul_dotProduct, smul_eq_mul,
    term, signal] at he ⊢
  field_simp
  ring

end Itinerary

open Itinerary _root_.Set _root_.Filter Topology

public theorem canDesign [JetControl.JetOpenAPI] : CanDesign := by
  refine ⟨Fintype.card (Option Node), fun n hn U hU => ?_⟩
  let u := (Fintype.equivFin (Option Node)).symm
  obtain ⟨x, hx, hp⟩ := (wave_zero u n hn).persist
    (g := wave u n) (fun y _ => wave_limit u n y)
  obtain ⟨t, hj, hc, hp, hU, ht⟩ := ((control u n).and
    (((course u n).filter_mono nhdsWithin_le_nhds).and
      (hp.and ((hx.eventually hU).and self_mem_nhdsWithin)))).exists
  exact ⟨_, hc, ⟨x t, hU, wave_transfer u n ht hc hp⟩, hj⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Rocket
