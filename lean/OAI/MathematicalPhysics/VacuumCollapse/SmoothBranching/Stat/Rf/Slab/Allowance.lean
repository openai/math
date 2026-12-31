module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.FreqBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.LinearFProp
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GaugeUltra
public import Mathlib.LinearAlgebra.AffineSpace.Slope
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.BudgetPow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Localized frequency prices for Rf

In proving the Rf3–8 field estimates, we keep track of frequency ranges and
gauge bounds. Typically a term is negligible (Tiny), or the frequencies
are in some range and the term satisfies some price estimate. It is
convenient to carry this information around *as a single estimate*, with
which we can calculate normally (including sums and products) without
having to refer to the size of prices relative to the Tiny errors.

For a budget `b ≤ poly`:
* `Control b L f x`: x is negligible unless L holds; in that case, x is
  bounded by the fee f (modulo negligible). It has at most polynomial
  growth in any case.
* `Allow b P L f`: a constraint P can be met with a cost x controlled
  that way. In particular `P` might be a gauge bound on a vector.

We can:
* multiply controlled costs (no size assumptions on the fee);
* uniformize such gauge bounds;
* add them, e.g., spend a total fee f on a dyadic sum, paying the summands
  by `d i * f` with d a summable discount.

We also set up response operators with interest (see `collect`), and
prove that allowances are preserved under clocked integration using a
mean value theorem for locally convex spaces (see `ClockOn.mvt`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Slab

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped FilterAll

open Micro Ultra

section
variable [Freq]

def Control (b : Budget) (L : Prop) (f x : Hy ℝ) : Prop :=
  x ≲[poly] 1 ∧ (Tiny x ∨ (L ∧ x ≲[b] f))

def Allow (b : Budget) (P : Hy ℝ → Prop) (L : Prop) (f : Hy ℝ) : Prop :=
  ∃ x : Hy ℝ, Control b L f x ∧ P x

variable {b c : Budget} {L M : Prop} {f g x y : Hy ℝ}

namespace Control

theorem ofTiny (hx : Tiny x) : Control b L f x :=
  ⟨hx.bound, .inl hx⟩

theorem zero : Control b L f 0 := .ofTiny .zero

theorem refl (hf : f ≲[poly] 1) (h : L) : Control b L f f :=
  ⟨hf, .inr ⟨h, .rfl⟩⟩

theorem tiny (hx : Control b L f x) (hl : ¬L) : Tiny x :=
  hx.2.resolve_right (fun h => hl h.1)

theorem bound (hx : Control b L f x) (hf : 1 ≲[poly] f) : x ≲[b] f :=
  hx.2.elim
    (fun h => b.of_bound (show x ≺[poly] f from fun h' => h (hf.trans h')).strict.bound)
    And.right

theorem trans (hx : Control b L f x) (h : L → M ∧ f ≲[b] g) : Control b M g x :=
  ⟨hx.1, hx.2.imp_right fun ⟨hl, hx⟩ => ⟨(h hl).1, hx.trans (h hl).2⟩⟩

theorem pre (hx : Control b L f x) (hb : b ≤ poly) (hy : y ≲[b] x) :
    Control b L f y :=
  ⟨(hy.mono hb).trans hx.1, hx.2.imp (fun h => h.of_bound (hy.mono hb))
    fun ⟨hl, h⟩ => ⟨hl, hy.trans h⟩⟩

theorem pre_base (hx : Control b L f x) (hy : y ≲ x) : Control b L f y :=
  ⟨(poly.of_bound hy).trans hx.1, hx.2.imp (fun h => h.of_bound (poly.of_bound hy))
    fun ⟨hl, h⟩ => ⟨hl, (b.of_bound hy).trans h⟩⟩

theorem add (hx : Control b L f x) (hy : Control b L f y) : Control b L f (x + y) :=
  (bound_total x y).elim
    (fun h => hy.pre_base (h.add .rfl))
    (fun h => hx.pre_base (.add .rfl h))

theorem mul (hx : Control b L f x) (hy : Control b M g y) :
    Control b (L ∧ M) (f * g) (x * y) := by
  refine ⟨hx.1.mul_left hy.1, ?_⟩
  rcases hx.2 with h | ⟨hl, h⟩
  · exact .inl (h.mul_right hy.1)
  rcases hy.2 with k | ⟨hm, k⟩
  · exact .inl (k.mul_left hx.1)
  exact .inr ⟨⟨hl, hm⟩, h.mul k⟩

theorem mono (hx : Control b L f x) (h : b ≤ c) : Control c L f x :=
  ⟨hx.1, hx.2.imp_right fun ⟨hl, k⟩ => ⟨hl, k.mono h⟩⟩

theorem boost (hx : Control b L f x) (h : L → M ∧ f ≺[b] g) :
    Control c M g x :=
  ⟨hx.1, hx.2.imp_right fun ⟨hl, k⟩ => ⟨(h hl).1, c.of_bound
    (show x ≺[b] g from fun h' => (h hl).2 (h'.trans k)).strict.bound⟩⟩

/-- For fixed localization condition and fee,
control is equivalent to a budget relation at some scale. -/
theorem reduce (hb : b ≤ poly) (L : Prop) (f : Hy ℝ) :
    ∃ (R : Hy ℝ → Hy ℝ → Prop) (c : Budget), GRel R c ∧
      ∃ g : Hy ℝ, ∀ x : Hy ℝ, Control b L f x ↔ R x g := by
  by_cases h : L ∧ 1 ≲[poly] f
  · by_cases hf : f ≲[poly] 1
    · exact ⟨b.Bound, b, inferInstance, f, fun _ =>
        ⟨fun hx => hx.bound h.2, fun hx => (refl hf h.1).pre hb hx⟩⟩
    · refine ⟨poly.Bound, poly, inferInstance, 1, fun x =>
        ⟨And.left, fun hx => ⟨hx, .inr ⟨h.1, ?_⟩⟩⟩⟩
      exact b.of_bound (show x ≺[poly] f from fun h => hf (h.trans hx)).strict.bound
  refine ⟨poly.Little, poly, inferInstance, 1, fun x => ⟨fun hx => ?_, ?_⟩⟩
  · rcases hx.2 with hx | ⟨hl, hx⟩
    · exact hx.little
    exact .inr fun he => h ⟨hl, he.trans (hx.mono hb)⟩
  · exact fun hx => .ofTiny (hx.elim Tiny.of_zero id)

end Control

namespace Allow

variable {P Q R : Hy ℝ → Prop}

theorem ofTiny (hx : Tiny x) (h : P x) : Allow b P L f :=
  ⟨_, .ofTiny hx, h⟩

theorem of (hf : f ≲[poly] 1) (h : P f) : Allow b P True f :=
  ⟨_, .refl hf trivial, h⟩

theorem trans (h : Allow b P L f) (k : L → M ∧ f ≲[b] g) : Allow b P M g :=
  let ⟨x, hx, h⟩ := h
  ⟨x, hx.trans k, h⟩

theorem pay (h : Allow b P L f) (k : f ≲[b] g) : Allow b P L g :=
  h.trans fun hl => ⟨hl, k⟩

theorem loc (h : Allow b P L f) (k : L → M) : Allow b P M f :=
  h.trans fun hl => ⟨k hl, .rfl⟩

theorem force (h : Allow b P L f) (k : ¬Allow b P M g) : L :=
  by_contra fun hl => k (h.trans fun hl' => (hl hl').elim)

theorem map (h : Allow b P L f) (k : ∀ x : Hy ℝ, P x → Q x) : Allow b Q L f :=
  let ⟨x, hx, h⟩ := h
  ⟨x, hx, k _ h⟩

theorem prod (h : Allow b P L f) (k : Allow b Q M g)
    (r : ∀ x y : Hy ℝ, P x → Q y → R (x * y)) :
    Allow b R (L ∧ M) (f * g) :=
  let ⟨x, hx, h⟩ := h
  let ⟨y, hy, k⟩ := k
  ⟨_, hx.mul hy, r x y h k⟩

end Allow

variable {E : Hy (Type*)}

/-- Allowance for a gauge bound. -/
abbrev GA (b : Budget) (p : Family (Gauge E)) (v : Family E) :=
  Allow b (GBound b.Bound p v)

namespace Allow

variable {p : Family (Gauge E)} {v w : Family E}

theorem bound (h : GA b p v L f) (hf : 1 ≲[poly] f) : v ≲g[b, p] f :=
  let ⟨_, hx, h⟩ := h
  h.trans (hx.bound hf)

theorem tiny (h : GA b p v L f) (hb : b ≤ poly) (hl : ¬L) : v ≺₀g[poly, p] 1 :=
  let ⟨_, hx, h⟩ := h
  (h.mono hb).trans_rel (hx.tiny hl).little

theorem ofLittle (h : v ≺₀g[poly, p] 1) : GA b p v L f :=
  let ⟨_, hx, k⟩ := h
  .ofTiny (k.elim Tiny.of_zero id) (.of_ball hx)

theorem coarse (h : GA b p v L f) (hb : b ≤ poly) : v ≲g[poly, p] 1 :=
  let ⟨_, hx, h⟩ := h
  (h.mono hb).trans hx.1

theorem congr (h : GA b p v L f) (e : Ev (v = w)) : GA b p w L f :=
  h.map fun _ h => h.congr e

theorem ball (h : GA b p v L f) (hb : b ≤ poly) : Allow b (fun x => Ev (p v x)) L f :=
  let ⟨_, hx, _, hv, hy⟩ := h
  ⟨_, hx.pre hb hy, hv⟩

theorem mono (h : GA b p v L f) (hc : b ≤ c) : GA c p v L f :=
  let ⟨_, hx, h⟩ := h
  ⟨_, hx.mono hc, h.mono hc⟩

/-- Gain lets us change the budget. -/
theorem boost (h : GA b p v L f) (hb : b ≤ poly) (k : L → M ∧ f ≺[b] g) :
    GA c p v M g :=
  let ⟨_, hx, h⟩ := h.ball hb
  ⟨_, hx.boost k, .of_ball h⟩

variable [∀ [UIdx], AddCommGroup E] [∀ [UIdx], Module ℝ E]

theorem zero (hp : EvValid p) : GA b p 0 L f :=
  .ofTiny .zero hp.zero

theorem neg (h : GA b p v L f) (hp : EvValid p) : GA b p (-v) L f :=
  h.map fun _ h => hp.neg h

theorem add (hp : EvValid p) (h : GA b p v L f) (k : GA b p w L f) :
    GA b p (v + w) L f := by
  obtain ⟨x, hx, h⟩ := h
  obtain ⟨y, hy, k⟩ := k
  rcases b.total x y with he | he
  · exact ⟨_, hy, hp.add (h.trans he) k⟩
  exact ⟨_, hx, hp.add h (k.trans he)⟩

theorem sub (hp : EvValid p) (h : GA b p v L f) (k : GA b p w L f) :
    GA b p (v - w) L f := by
  simpa only [sub_eq_add_neg] using h.add hp (k.neg hp)

theorem smul (hp : EvValid p) (hx : Control b M g x) (h : GA b p v L f) :
    GA b p (x • v) (M ∧ L) (g * f) :=
  let ⟨_, hy, h⟩ := h
  ⟨_, hx.mul hy, hp.smul .rfl h⟩

theorem smul_unit (hp : EvValid p) (hx : x ≲[b] 1) (h : GA b p v L f) :
    GA b p (x • v) L f :=
  h.map fun _ h => by simpa only [one_mul] using hp.smul hx h

variable {ι : Hy (Type*)} [∀ [UIdx], Nonempty ι]

theorem uniform_ball (hb : b ≤ poly) (hp : EvValid p)
    (s : Family (ι → Prop)) (v : Family (ι → E))
    (h : ∀ i : Family ι, Ev (s i) → GA b p (v i) L f) :
    Allow b (fun x => Ev (∀ i, s i → p (v i) x)) L f := by
  obtain ⟨R, c, _, g, hg⟩ := Control.reduce hb L f
  have hall : ∀ i : Family ι, Ev (s i) → GBound R p (v i) g :=
    fun i hi =>
      let ⟨x, hx, h⟩ := (h i hi).ball hb
      ⟨x, h, (hg _).mp hx⟩
  obtain ⟨x, hx, _, k⟩ := hp.uniform_const s v g hall
  exact ⟨x, (hg _).mpr hx, k⟩

/-- A common allowance for all inputs. -/
theorem uniform (hb : b ≤ poly) (hp : EvValid p)
    (s : Family (ι → Prop)) (v : Family (ι → E))
    (h : ∀ i : Family ι, Ev (s i) → GA b p (v i) L f) :
    Allow b (fun x => ∀ i : Family ι, Ev (s i) → (v i) ≲g[b, p] x) L f :=
  (uniform_ball hb hp s v h).map fun _ hx i hi =>
    .of_ball (filter_all _j => (¡hx) i ¡hi)

/-- A discount on the summands pays for a sum. -/
theorem sum (hb : b ≤ poly) (hp : EvValid p) {s : Family (Finset ι)}
    (d : Family (ι → ℝ)) (hd : ∀ i : Family ι, Ev (i ∈ s) → Tame (d i))
    (hd₁ : (∑ i ∈ s, |d i|) ≲[b] 1)
    {v : Family (ι → E)}
    (h : ∀ i : Family ι, Ev (i ∈ s) → GA b p (v i) L (d i * f)) :
    GA b p (∑ i ∈ s, v i) L f := by
  obtain ⟨x, hx, k⟩ := uniform_ball (L := L) (f := f) hb hp (fun i => i ∈ s)
    (fun i => (d i)⁻¹ • v i) fun i hi =>
      ((h i hi).smul hp (.refl (hd i hi).inv.1 trivial)).trans fun hl =>
        ⟨hl.2, .of_ev_eq ((hd i hi).nz.mono fun he => inv_mul_cancel_left₀ he f)⟩
  refine ⟨x, hx, (∑ i ∈ s, |d i|) * x, ?_, hd₁.mul_left .rfl⟩
  have hn : Ev (∀ i ∈ s, d i ≠ 0) :=
    ev_forall'.mpr fun i => ev_imp.mpr fun hi => (hd i hi).nz
  filter_upwards [hp.ev, k, hn] with j hp k hn
  rw [Finset.sum_mul]
  refine hp.sum fun i hi => ?_
  simpa only [smul_smul, mul_inv_cancel₀ (hn i hi), one_smul] using hp.smul (d i) (k i hi)

end Allow

end

open Set

/-- A positive clock on an interval, with total elapsed time at most 1. -/
def ClockOn (a b : ℝ) (r : ℝ → ℝ) : Prop :=
  a ≤ b ∧ (∀ t ∈ Icc a b, 0 < r t) ∧ ∃ c : ℝ → ℝ, c b - c a ≤ 1 ∧
    ∀ t ∈ Icc a b, HasDerivWithinAt c (r t) (Icc a b) t

theorem ClockOn.le {a b : ℝ} {r : ℝ → ℝ} (h : ClockOn a b r) : a ≤ b := h.1
theorem ClockOn.pos {a b : ℝ} {r : ℝ → ℝ} (h : ClockOn a b r)
    {t} (ht : t ∈ Icc a b) : 0 < r t := h.2.1 _ ht

theorem ClockOn.one {a b : ℝ} (hab : a ≤ b) (h : b - a ≤ 1) :
    ClockOn a b (fun _ => 1) :=
  ⟨hab, fun _ _ => zero_lt_one, id, h, fun t _ => (hasDerivAt_id t).hasDerivWithinAt⟩

/-! ## Response with interest

Take the response to a source f at interest rate r and normalize by a
multiplier m. We use this with (r,m) = (0,1) (so just the response),
or r = m large positive.

`bridge` below will apply to a normal form correction X. Roughly, to
estimate this normalized response, we only have to pay for mX (and mX
initially, propagated) and impulses with residual source f−DX−rX (D the
evolution operator). The multiplier is absorbed by the short integration
timescale. With X zero we are paying for the ordinary impulses of f.
-/

section Interest

def decay (r t s : ℝ) := Real.exp (r * (s - t))

def tick (r m t s : ℝ) := m * decay r t s

theorem decay_self (r t : ℝ) : decay r t t = 1 := by
  simp only [decay, sub_self, mul_zero, Real.exp_zero]

theorem decay_pos (r t s : ℝ) : 0 < decay r t s := Real.exp_pos _

theorem decay_le {r t s : ℝ} (hr : 0 ≤ r) (hs : s ≤ t) : decay r t s ≤ 1 :=
  Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hr (sub_nonpos.mpr hs))

theorem decay_cancel (r t s : ℝ) : decay r t s * decay r s t = 1 := by
  rw [decay, decay, ← Real.exp_add, ← mul_add, sub_add_sub_cancel, sub_self, mul_zero, Real.exp_zero]

theorem decay_deriv (r t s : ℝ) :
    HasDerivAt (decay r t) (r * decay r t s) s := by
  rw [mul_comm]
  unfold decay
  simpa only [mul_one] using (((hasDerivAt_id' s).sub_const t).const_mul r).exp

private theorem decay_deriv_left (r t s : ℝ) :
    HasDerivAt (fun u => decay r u s) (-r * decay r t s) t := by
  rw [mul_comm]
  unfold decay
  simpa only [mul_neg, mul_one] using (((hasDerivAt_id' t).const_sub s).const_mul r).exp

theorem clockOn_tick (t : ℝ) (ht : t ∈ Icc 0 1) {r m : ℝ}
    (h : (r = 0 ∧ m = 1) ∨ (r = m ∧ 0 < m)) :
    ClockOn 0 t (tick r m t) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, hr⟩
  · unfold tick decay
    simp only [zero_mul, Real.exp_zero, one_mul]
    exact .one ht.1 (by rw [sub_zero]; exact ht.2)
  · exact ⟨ht.1, fun _ _ => mul_pos hr (decay_pos ..), decay r t,
      (sub_le_self _ (decay_pos ..).le).trans (decay_self ..).le,
      fun _ _ => (decay_deriv ..).hasDerivWithinAt⟩

variable {I : Type} (A : ℝ → Op I I)

private def factor (a : ℝ → ℝ) : TrajOp I I :=
  LinearMap.pi fun t => a t • LinearMap.proj t

@[no_expose] def accrue (r : ℝ) : TrajOp I I :=
  factor (fun t => decay r t 0) ∘ₗ respond A 0 ∘ₗ factor (decay r 0)

/-- The normalized response: for an `FGenOn` generator and continuous source f,
returns a solution of `u' = A u - r u + m f` with zero initial data. -/
def collect (r m : ℝ) : TrajOp I I := m • accrue A r

theorem accrue_eq (r : ℝ) (f : Traj I) :
    accrue A r f = fun t => decay r t 0 • respond A 0 (fun s => decay r 0 s • f s) t := by rfl

theorem collect_apply (r m : ℝ) (f : Traj I) (t : ℝ) :
    collect A r m f t = m • accrue A r f t := rfl

attribute [irreducible] accrue collect

theorem accrue_zero (r : ℝ) (f : Traj I) : accrue A r f 0 = 0 := by
  simp only [accrue_eq, respond_self, smul_zero]

theorem collect_normal : collect A 0 1 = respond A 0 := by
  refine LinearMap.ext fun f => funext fun t => ?_
  simp only [collect_apply, accrue_eq, decay, zero_mul, Real.exp_zero, one_smul]

variable {A} {I₀ : Set ℝ} {S : Set I} {f g : Traj I}

private theorem source_cont (r : ℝ) (hf : ContinuousOn f I₀) :
    ContinuousOn (fun s => decay r 0 s • f s) I₀ :=
  ContinuousOn.smul (fun _ _ => (decay_deriv ..).continuousAt.continuousWithinAt) hf

private theorem supported_rsmul {v : Arr I} (a : ℝ) (h : Supported S v) : Supported S (a • v) :=
  fun _ hi => by rw [Pi.smul_apply, h _ hi, smul_zero]

theorem accrue_supported (r : ℝ) (h : FGenOn I₀ S A) (h0 : 0 ∈ I₀)
    (hf : ContinuousOn f I₀) (hk : ∀ t ∈ I₀, Supported S (f t)) :
    ∀ t ∈ I₀, Supported S (accrue A r f t) := by
  intro t ht
  rw [accrue_eq]
  exact supported_rsmul _ (h.respond_supported h0 ht (source_cont r hf)
    (fun _ ht => supported_rsmul _ (hk _ ht)))

private theorem path_rsmul (hy : PathDerivOn I₀ f g) (r : ℝ) :
    PathDerivOn I₀ (r • f) (r • g) :=
  fun i t ht => (hy i t ht).const_smul r

theorem accrue_deriv (r : ℝ) (h : FGenOn I₀ S A) (h0 : 0 ∈ I₀)
    (hf : ContinuousOn f I₀) :
    PathDerivOn I₀ (accrue A r f)
      (fun t => A t (accrue A r f t) + f t - r • accrue A r f t) := by
  rw [accrue_eq]
  refine ((h.respond_deriv h0 (source_cont r hf)).smul
    (fun t _ => (decay_deriv_left r t 0).hasDerivWithinAt)).congr_deriv fun t _ => ?_
  dsimp only
  rw [smul_add, smul_smul, decay_cancel, one_smul, mul_smul, neg_smul,
      sub_eq_add_neg, LinearMap.map_smul_of_tower]

theorem collect_congr (r m : ℝ) (h : FGenOn I₀ S A) (h0 : 0 ∈ I₀)
    (he : EqOn f g I₀) : EqOn (collect A r m f) (collect A r m g) I₀ := by
  intro t ht
  rw [← sub_eq_zero, ← Pi.sub_apply, ← map_sub]
  simp only [collect_apply, accrue_eq]
  have k := h.respond_congr (g := fun s => decay r 0 s • (f - g) s)
    (B := A) (f := 0) (fun _ _ => rfl) h0 continuousOn_const
    (fun s hs => by simp only [Pi.zero_apply, Pi.sub_apply, he hs, sub_self, smul_zero]) ht
  rw [← k, map_zero, Pi.zero_apply, smul_zero, smul_zero]

variable (A)

/-- Bridge for estimating collect of f via correction X. -/
def bridge (r m t : ℝ) (f X : Traj I) : Traj I :=
  fun s => m • decay r t s • prop A t s (accrue A r f s - X s)

theorem bridge_end (r m t : ℝ) (f X : Traj I) :
    bridge A r m t f X t = collect A r m f t - m • X t := by
  rw [bridge, decay_self, prop_self, LinearMap.id_apply, one_smul, smul_sub, collect_apply]

theorem bridge_start (r m t : ℝ) (f X : Traj I) :
    bridge A r m t f X 0 = - (decay r t 0 • prop A t 0 (m • X 0)) := by
  rw [bridge, accrue_zero, zero_sub, map_neg, smul_neg, smul_neg,
    LinearMap.map_smul_of_tower, smul_comm m]

variable {A}

theorem bridge_deriv {r m t : ℝ} (h : FGenOn I₀ S A) (h0 : 0 ∈ I₀) (ht : t ∈ I₀)
    (hf : ContinuousOn f I₀) {X L : Traj I}
    (hX : PathDerivOn I₀ X (fun s => A s (X s) + f s - L s)) :
    PathDerivOn I₀ (bridge A r m t f X)
      (fun s => tick r m t s • prop A t s (L s - r • X s)) := by
  have hv : PathDerivOn I₀ (fun s => prop A t s (accrue A r f s - X s))
      (fun s => prop A t s (L s - r • accrue A r f s)) := by
    refine (h.transport_deriv ht ((accrue_deriv r h h0 hf).sub hX)).congr_deriv fun s _ => ?_
    apply congrArg (prop A t s)
    simp only [Pi.sub_apply, map_sub]
    abel
  refine (path_rsmul (hv.smul (fun _ _ => (decay_deriv ..).hasDerivWithinAt)) m).congr_deriv
    fun s _ => ?_
  dsimp only [Pi.smul_apply, tick]
  rw [mul_comm r, mul_smul, mul_smul, ← smul_add, ← LinearMap.map_smul_of_tower,
    ← map_add, smul_sub, sub_add_sub_cancel]

end Interest

/-! ## Allowances and clocked integration -/

open Filter
open scoped Topology

section

/-- Weak-space derivative condition used to apply MVT. -/
def SlopeTo {E : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    (s : Set ℝ) (t : ℝ) (x : ℝ → E) (v : E) : Prop :=
  Tendsto (slope x t) (𝓝[s \ {t}] t) (𝓝 v)

theorem slopeTo_of_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set ℝ} {t : ℝ} {x : ℝ → E} {v : E} (h : HasDerivWithinAt x v s t) :
    SlopeTo s t x v :=
  hasDerivWithinAt_iff_tendsto_slope.mp h

variable {E : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]

theorem slopeTo_pi {ι : Type*} {s : Set ℝ} {t : ℝ} {x : ℝ → ι → E} {v : ι → E}
    (h : ∀ i, SlopeTo s t (fun t => x t i) (v i)) : SlopeTo s t x v :=
  tendsto_pi_nhds.mpr h

theorem SlopeTo.deriv {s : Set ℝ} {t : ℝ} {x : ℝ → E} {v : E}
    (h : SlopeTo s t x v) (l : E →L[ℝ] ℝ) :
    HasDerivWithinAt (fun t => l (x t)) (l v) s t := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  convert (l.continuous.tendsto _).comp h using 1
  funext u
  rw [slope_def_module, Function.comp_apply, slope_def_module, map_smul, map_sub]

variable [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]

theorem ClockOn.mvt {a b : ℝ} {r : ℝ → ℝ}
    (hr : ClockOn a b r) {x v : ℝ → E} {s : Set E}
    (hconv : Convex ℝ s) (hc : IsClosed s) (hzero : 0 ∈ s)
    (hd : ∀ t ∈ Icc a b, SlopeTo (Icc a b) t x (r t • v t))
    (hv : ∀ t ∈ Icc a b, v t ∈ s) : x b - x a ∈ s := by
  obtain ⟨hle, hp, c, hc₁, hc'⟩ := hr
  by_contra h
  obtain ⟨l, u, hu, hx⟩ := geometric_hahn_banach_closed_point hconv hc h
  have hd' t (ht : t ∈ Icc a b) :
      HasDerivWithinAt (fun t => l (x t) - c t * u) (r t * l (v t) - r t * u) (Icc a b) t := by
    simpa only [map_smul, smul_eq_mul] using! ((hd t ht).deriv l).sub ((hc' t ht).mul_const u)
  have hm := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
    (fun t ht => (hd' t ht).continuousWithinAt)
    (fun t ht => (hd' t (interior_subset ht)).mono interior_subset)
    (fun t ht => sub_nonpos.mpr (mul_le_mul_of_nonneg_left
      (hu _ (hv t (interior_subset ht))).le (hp t (interior_subset ht)).le))
    (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle) hle
  rw [map_sub] at hx
  have hu₀ : 0 < u := (map_zero l).symm.trans_lt (hu _ hzero)
  linarith only [hx, hm, mul_le_mul_of_nonneg_right hc₁ hu₀.le]

theorem ClockOn.mvt_gauge {a b : ℝ} {r : ℝ → ℝ}
    (hr : ClockOn a b r) {x v : ℝ → E} {p : Gauge E} {u : ℝ}
    (hp : p.Valid) (hc : ∀ c, IsClosed {x | p x c})
    (hd : ∀ t ∈ Icc a b, SlopeTo (Icc a b) t x (r t • v t))
    (hv : ∀ t ∈ Icc a b, p (v t) u) : p (x b - x a) u := by
  refine hr.mvt ?_ (hc u)
    (hp.zero_of_nonneg (hp.nonneg (hv _ (left_mem_Icc.mpr hr.le)))) hd hv
  intro x hx y hy a b ha hb hab
  exact hp.mono (hp.add (hp.smul a hx) (hp.smul b hy))
    (by rw [abs_of_nonneg ha, abs_of_nonneg hb, ← add_mul, hab, one_mul])

end

theorem Allow.mvt [Freq] {E : Hy (Type*)}
    [∀ [UIdx], TopologicalSpace E] [∀ [UIdx], AddCommGroup E] [∀ [UIdx], Module ℝ E]
    [∀ [UIdx], IsTopologicalAddGroup E] [∀ [UIdx], ContinuousSMul ℝ E]
    [∀ [UIdx], LocallyConvexSpace ℝ E]
    {b : Budget} (hb : b ≤ poly)
    {p : Family (Gauge E)} (hp : EvValid p) (hc : Ev (∀ c, IsClosed {x | p x c}))
    {s t : Hy ℝ} {r : Hy (ℝ → ℝ)} (hr : Ev (ClockOn s t r))
    {L : Prop} {f : Hy ℝ} {x v : Family (ℝ → E)}
    (hd : Ev (∀ u ∈ Icc s t, SlopeTo (Icc s t) u x (r u • v u)))
    (hv : ∀ u : Hy ℝ, Ev (u ∈ Icc s t) → GA b p (v u) L f) :
    GA b p (x t - x s) L f :=
  (uniform_ball hb hp (fun u => u ∈ Icc s t) v hv).map fun _ h =>
    .of_ball (filter_all _i => (¡hr).mvt_gauge ¡hp ¡hc ¡hd ¡h)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Slab
