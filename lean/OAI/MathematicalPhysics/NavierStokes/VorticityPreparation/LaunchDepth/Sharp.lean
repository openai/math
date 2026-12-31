module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Visit
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.Shade
public import OAI.Analysis.AsymptoticField.SpatialIntegral.Definition
public import OAI.Analysis.AsymptoticField.Derivative


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.Hyperfinite
open OAI.Analysis.AsymptoticField.PlanarIsometry OAI.Analysis.AsymptoticField.SpatialIntegral
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.LaunchDepth

open Analysis.AsymptoticField Asymptotic.Wind Filter Set

/-!
## Suppression masks on disjoint blocks

Abstract assumptions for tracking which suppressions influence a computation.

The application has countably many distinguished bits, each suppressing
a block of depths independently. A window of recent depths in a memory
kernel then has *quiet* mask (invariant under all but finitely many
of those flips); the earlier input has undergone a small contraction.
-/

section
variable {ι : Type}

/-- Unaffected by all sufficiently late flips in a sequence of flip operations. -/
def Quiet {X : Type*} (flips : ℕ → ι → ι) (f : ι → X) : Prop :=
  ∀ᶠ k in atTop, ∀ i, f (flips k i) = f i

variable [Scale] {ι₀ : ℕ → Type} [Model ι ι₀]

/-- Semantics for suppression controlled by bits.

`α` is the coil contraction; `mask` suppresses memory levels and schedule
pieces. The flips model changing a single bit. -/
structure MaskRule (shade : Shade ι) (α : Hyper ℝ) (mask : ι → Mask) where
  flips : ℕ → ι → ι
  /-- Only finitely many flips can affect the mask on a window; the memory
  tail outside is small in spectral scale. -/
  window (a : Hyper ℕ) : ∃ u ≤ a, (u = 0 ∨ ‖(α.ipow (a - u)).col‖ < 1) ∧
    ∀ᶠ k in atTop, ∀ i t, u ≤ t → t ≤ a → mask (flips k i) t = mask i t
  ni : NearlyInternal mask
  fit {f} : NearlyInternal f → Quiet flips f → shade.fit f 0

theorem MaskRule.quiet {shade : Shade ι} {α : Hyper ℝ} {mask : ι → Mask}
    (h : MaskRule shade α mask) (a : Hyper ℕ) :
    Quiet h.flips (fun i => mask i a) :=
  let ⟨_, hu, _, hw⟩ := h.window a
  hw.mono fun _ hk i => hk i a hu le_rfl

end

/-!
## The elementary rates in a hole

Weight counts the exponent on transverse contraction with opposite sign.
Room scaling has weight zero, so axial stretch has weight two.
-/

section
variable [Scale] {I : Type} {I₀ : ℕ → Type} [Model I I₀]

/-- Elementary rates for variation of an empty gap. -/
structure Hole.Spectral (h : Hole I) (s : Single) (shade : Shade I) : Prop where
  wid : shade.fit (fun i => s.wid (h.gap i)) (-1)
  size : shade.fit (fun i => s.size (h.gap i)) 0
  len : shade.fit (fun i => s.len (h.gap i)) 2
  wid_inv : shade.fit (fun i => (s.wid (h.gap i))⁻¹) 1
  size_inv : shade.fit (fun i => (s.size (h.gap i))⁻¹) 0
  len_inv : shade.fit (fun i => (s.len (h.gap i))⁻¹) (-2)

end

/-!
## Admissible functions on a spool

A thread is an algebra of admissible data on one spool, with the
closure properties needed by the tail construction. It need not come
with an actual bandwidth or a preferred coordinate system.

Its distinctive property is about **horizontal averages** on scale
`r`: after averaging with a step `r` (and vertical translation
of comparable or smaller scale), analytic discs throughout the spool
are available at radius `‖r‖`. We also require the average
to be again admissible.

The basic example is given by analyticity along a common family of
leaf motions (compare conormal estimates).
-/

variable [Scale]

/-- Horizontal average with a longitudinal shift. The kernel is
independent of longitude. -/
def hAvg (r s : 𝓡) (k : AsymptoticVector2 × AsymptoticVector2 → 𝓡)
    (f : AsymptoticVector3 → 𝓡) (p : AsymptoticVector3) : 𝓡 :=
  spaceIntegral fun h => k (hor p, h) * f (p + mk3 (r • h) s)

/-- A unit-width kernel supported on unit averaging variables. -/
structure Polar.Window (k : AsymptoticVector2 × AsymptoticVector2 → 𝓡) (B : ℝ) : Prop where
  ni : NearlyInternal k
  disc : DiscMap 𝓡 univ {v | ‖v‖ ≤ 1} k B
  cut : ∀ y h, 1 < ‖h‖ → k (y, h) = 0

/-- Nearly internal functions with bounded analytic discs at radius
(parameter scaling) `r`, intended for `r > 0`. -/
def HasWidth {X : Type} {X₀ : ℕ → Type} [Model X X₀]
    [NormedAddCommGroup X] [NormedSpace 𝓡 X]
    (f : X → 𝓡) (r : ℝ) : Prop :=
  NearlyInternal f ∧ ∃ A, DiscMap 𝓡 univ {v | ‖v‖ ≤ r} f A

/-- Flatness thread: axioms for admissible functions on a spool. -/
structure Thread where
  shade : Shade AsymptoticVector3
  of_slow {f} : HasWidth f 1 → shade.fit f 0
  derivative {f R} : 0 < R → HasWidth f R → shade.fit f 0 →
    ∀ v, shade.fit (dirDerivWithin univ v f) 0
  average {f : AsymptoticVector3 → 𝓡} {A k B r s} :
    NearlyInternal f → (∀ p, ‖f p‖ ≤ A) → shade.fit f 0 →
    r ≠ 0 → ‖r‖ ≤ 1 → ‖s‖ ≤ ‖r‖ → Polar.Window k B →
    shade.fit (hAvg r s k f) 0 ∧
    DiscMap 𝓡 univ {v | ‖v‖ ≤ ‖r‖} (hAvg r s k f) (B * A)

/-- Membership in a thread. Weights on `shade` unused. -/
abbrev Thread.has (T : Thread) (f : AsymptoticVector3 → 𝓡) : Prop := T.shade.fit f 0

/-!
## Flatness in gap parameters

A semantic condition on fields. A field depends on a gap parameter `i`, the
spool label, and two twists `θ` and `φ` (phase shifts, respectively shallow
and deep). Compensate the twists for longitude, making shallow phases and
deep phases *independent of label*, and call the resulting field untwisted.

A field is **flat at weight w** if the untwisted field is

* at each fixed label and twists, spectral at weight `w`,
* at each fixed gap parameter and twists, in a thread (e.g., analytic in leaf coordinates).

For a field at an intermediate step there is also a **debt** condition:
analyticity in twists at widths determined by the finest relevant angular
scale. That scale reflects all potentially active deeper chunks unless
exact alias avoidance for the schedule has improved it to just the
current chunk.
-/

section
variable {ι : Type} {ι₀ : ℕ → Type} [Model ι ι₀]

/-- Data for the flatness test. D is the total winding through gap end,
needed to untwist deep phases. -/
structure Bundle (ι : Type) {ι₀ : ℕ → Type} [Model ι ι₀] where
  shade : Shade ι
  thread : Thread
  D : ι → 𝓡
  ni : NearlyInternal D

/-- Untwisting map. -/
def Bundle.label (b : Bundle ι) (i : ι) (θ φ : 𝓡) (p : AsymptoticVector3) :
    (ι × 𝓡 × 𝓡) × AsymptoticVector3 :=
  ((i, θ - p 2, φ - b.D i * p 2), p)

theorem Bundle.ni_label (b : Bundle ι) (θ φ : 𝓡) (p : AsymptoticVector3) :
    NearlyInternal (fun i => b.label i θ φ p) :=
  (NearlyInternalOn.id.prod ((NearlyInternalOn.const _).prod
    ((NearlyInternalOn.const _).sub (b.ni.mul (NearlyInternalOn.const _))))).prod
      (NearlyInternalOn.const _)

theorem Bundle.ni_label_space (b : Bundle ι) (i : ι) (θ φ : 𝓡) :
    NearlyInternal (b.label i θ φ) :=
  ((NearlyInternalOn.const _).prod (((NearlyInternalOn.const _).sub (NearlyInternalOn.eval 2)).prod
    ((NearlyInternalOn.const _).sub
      ((NearlyInternalOn.const _).mul (NearlyInternalOn.eval 2))))).prod NearlyInternalOn.id

/-- Explicit predicate behind the flat shade. -/
structure Bundle.Flat (b : Bundle ι) (f : (ι × 𝓡 × 𝓡) × AsymptoticVector3 → 𝓡)
    (w : Weight) : Prop where
  spec (θ φ : 𝓡) (p : AsymptoticVector3) : b.shade.fit (fun i => f (b.label i θ φ p)) w
  thread (i : ι) (θ φ : 𝓡) : b.thread.has (fun p => f (b.label i θ φ p))

/-- Analyticity in the two twists. `plot` is a test on curves (e.g., being a
disc). Bandwidth costs are `c` (shallow twist) and `d` (deep twist);
`d = 0` for shallow events. -/
structure TurnDebt {X : Type} (plot : (𝓡 → X) → Prop)
    (c d : ℝ) (f : ι × 𝓡 × 𝓡 → X) : Prop where
  line (i : ι) (θ φ x y : 𝓡) :
    ‖x‖ * c ≤ 1 → ‖y‖ * d ≤ 1 → plot (fun t => f (i, θ + t * x, φ + t * y))
  free : d = 0 → ∀ i θ φ ψ, f (i, θ, φ) = f (i, θ, ψ)
  period (i : ι) (θ φ r s : 𝓡) :
    r ∈ cInt → s ∈ cInt → f (i, θ + r, φ + s) = f (i, θ, φ)

/-- Explicit predicate behind the debt shade. -/
abbrev Debt (c d : ℝ) (f : ι × 𝓡 × 𝓡 → 𝓡) := TurnDebt Disc c d f

/-- Transport the shade laws when changing representation of `fit`. -/
def Shade.resetFit (S : Shade ι) (fit : (ι → 𝓡) → Weight → Prop)
    (e : ∀ f w, S.fit f w ↔ fit f w) : Shade ι where
  fit := fit
  mono h le := (e _ _).mp (S.mono ((e _ _).mpr h) le)
  zero w := (e _ _).mp (S.zero w)
  const c := (e _ _).mp (S.const c)
  add h g := (e _ _).mp (S.add ((e _ _).mpr h) ((e _ _).mpr g))
  mul h g := (e _ _).mp (S.mul ((e _ _).mpr h) ((e _ _).mpr g))
  closed h ht := (e _ _).mp (S.closed (fun n => (e _ _).mpr (h n)) ht)
  ci h hn hb := (e _ _).mp (S.ci (fun x hx => (e _ _).mpr (h x hx)) hn hb)
  isum h hn hb := (e _ _).mp (S.isum (fun x hx => (e _ _).mpr (h x hx)) hn hb)

open Shade

/-- Flat shade; the fit predicate is `Bundle.Flat`. -/
def Bundle.flat (b : Bundle ι) : Shade ((ι × 𝓡 × 𝓡) × AsymptoticVector3) :=
  resetFit
    (both
      (all fun θ => all fun φ => all fun p => b.shade.reindex _ (b.ni_label θ φ p))
      (all fun i => all fun θ => all fun φ =>
        b.thread.shade.atZero.reindex _ (b.ni_label_space i θ φ)))
    b.Flat
    (fun _ _ => ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.spec, h.thread⟩⟩)

variable (ι) in
/-- Debt shade; fit predicate ignores weights. -/
def debt (c d : ℝ) : Shade (ι × 𝓡 × 𝓡) :=
  let line := all fun i : ι => all fun θ => all fun φ => all fun x => all fun y =>
    all fun _ : ‖x‖ * c ≤ 1 => all fun _ : ‖y‖ * d ≤ 1 =>
      discOn (fun t => (i, θ + t * x, φ + t * y))
  let free := all fun _ : d = 0 => all fun i : ι => all fun θ : 𝓡 =>
    all fun φ : 𝓡 => all fun ψ => equal (i, θ, φ) (i, θ, ψ)
  let period := all fun i : ι => all fun θ : 𝓡 => all fun φ : 𝓡 =>
    all fun r => all fun s => all fun _ : r ∈ cInt => all fun _ : s ∈ cInt =>
      equal (i, θ + r, φ + s) (i, θ, φ)
  resetFit
    (both line (both free period))
    (fun f _ => Debt c d f)
    (fun _ _ => ⟨fun h => ⟨h.1, h.2.1, h.2.2⟩,
      fun h => ⟨h.line, h.free, h.period⟩⟩)

/-- Both conditions: fit is (`Bundle.Flat`) ∧ (pointwise `Debt`). -/
def Bundle.sharp (b : Bundle ι) (c d : ℝ) : Shade ((ι × 𝓡 × 𝓡) × AsymptoticVector3) :=
  both b.flat (debt ι c d).byPt

end


namespace Polar
open scoped Topology FastCol

variable {I : Type} {I₀ : ℕ → Type} [Model I I₀] {w : Weight}
variable {A R : ℝ}

section Calculus
variable {X : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X]

lemma dirDerivWithin_deriv {f : X → 𝓡} (hR : 0 < R)
    (hf : DiscMap 𝓡 univ {v | ‖v‖ ≤ R} f A) (v x : X) :
    dirDerivWithin univ v f x = deriv (fun t : 𝓡 => f (x + t • v)) 0 :=
  (hasDerivAt_dirDerivWithin_line
    (hf.differentiableAt (DiscRegion.univ_norm hR) trivial) v).deriv.symm

/-- Pointwise shade condition down a whole line ⟹ fit of the derivative:
shrink the direction to a common disc radius and take the first coefficient. -/
lemma fit_dirDerivWithin (S : Shade I) {f : I → X → 𝓡} (hR : 0 < R)
    (hf : ∀ i, DiscMap 𝓡 univ {v | ‖v‖ ≤ R} (f i) A)
    (x : I → X) (v : X)
    (h : ∀ t : 𝓡, S.fit (fun i => f i (x i + t • v)) w) :
    S.fit (fun i => dirDerivWithin univ v (f i) (x i)) w := by
  have small : ∀ᶠ s : 𝓡 in 𝓝[≠] 0, ‖s • v‖ < R :=
    nhdsWithin_le_nhds ((isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simpa))
  obtain ⟨s, hs, hn⟩ := (small.and self_mem_nhdsWithin).exists
  change s ≠ 0 at hn
  have hg := S.fit_dcoeff (fun i => hf i (mem_univ (x i)) hs.le)
    (fun t _ => by simpa only [← mul_smul] using h (t * s)) 1
  refine S.congr (S.const_mul s⁻¹ hg) fun i => ?_
  rw [dcoeff_one, ← dirDerivWithin_deriv hR (hf i), dirDerivWithin_smul_dir]
  exact inv_mul_cancel_left₀ hn _

end Calculus

variable {b : Bundle I} {c d C : ℝ} {f : (I × 𝓡 × 𝓡) × AsymptoticVector3 → 𝓡}

abbrev Joint := 𝓡 × 𝓡 × AsymptoticVector3

/-- Untwisted field. -/
def joint (b : Bundle I) (f : (I × 𝓡 × 𝓡) × AsymptoticVector3 → 𝓡) (i : I) (x : Joint) : 𝓡 :=
  f (b.label i x.1 x.2.1 x.2.2)

private lemma small (C d : ℝ) : ∀ᶠ r in 𝓝[>] (0 : ℝ),
    ∀ ⦃x y : 𝓡⦄, ‖x‖ ≤ r → ‖y‖ ≤ C * r → ‖x - y‖ * d ≤ 1 := by
  have h : ∀ᶠ r in 𝓝[>] (0 : ℝ), |d| * (r + C * r) < 1 :=
    nhdsWithin_le_nhds ((isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simp))
  filter_upwards [h] with r h x y hx hy
  rw [mul_comm]
  exact (mul_le_mul (le_abs_self _) ((norm_sub_le ..).trans (add_le_add hx hy))
    (norm_nonneg _) (abs_nonneg _)).trans h.le

private lemma ray {i : I} (θ φ : 𝓡) (p : AsymptoticVector3)
    (a u : 𝓡) (v : AsymptoticVector3) (t : 𝓡) :
    joint b f i ((θ, φ, p) + t • (a, u, v)) =
    f ((i, θ - p 2 + t * (a - v 2), φ - b.D i * p 2 + t * (u - b.D i * v 2)), p + t • v) := by
  simp only [joint, Bundle.label, Prod.smul_mk, Prod.mk_add_mk, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, mul_sub, mul_add]
  rw [add_sub_add_comm, add_sub_add_comm φ, mul_left_comm t (b.D i)]

/-- A small enough joint radius meets both twist debts along each line.
Analyticity follows by moving twists and space separately. -/
lemma joint_disc
    (hb : ∀ i, ‖b.D i‖ ≤ C)
    (hR : 0 < R)
    (hf : ∀ i, DiscMap 𝓡 univ {v | ‖v‖ ≤ R} (fun p => f (i, p)) A)
    (hd : ∀ p, Debt c d fun i => f (i, p)) :
    ∃ r, 0 < r ∧ ∀ i, DiscMap 𝓡 univ {v | ‖v‖ ≤ r} (joint b f i) A := by
  have near : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r ∧ r < R := Ioo_mem_nhdsGT hR
  obtain ⟨r, ⟨pr, hr⟩, hu, hd'⟩ :=
    (near.and ((small 1 c).and (small C d))).exists
  refine ⟨r, pr, ?_⟩
  rintro i ⟨θ, φ, p⟩ - ⟨a, u, v⟩ (h : ‖(a, u, v)‖ ≤ _)
  simp only [Prod.norm_def, max_le_iff] at h
  have z := (norm_le_pi_norm v 2).trans h.2.2
  let twist (t : 𝓡) :=
    (i, θ - p 2 + t * (a - v 2), φ - b.D i * p 2 + t * (u - b.D i * v 2))
  simp only [ray]
  refine BDisc.diag (g := fun t s => f (twist t, p + s • v)) (fun _ _ => ?_)
    (fun _ _ => hf _ trivial (h.2.2.trans hr.le))
  exact ⟨(hd _).line _ _ _ _ _ (hu h.1 (by simpa using z))
    (hd' h.2.1 (norm_mul_le_of_le (hb i) z)) _,
    fun _ => (hf _).norm_le (DiscRegion.univ_norm hR) trivial⟩

section Slice
variable {i : I} {r : ℝ}

lemma space_disc (hj : DiscMap 𝓡 univ {v | ‖v‖ ≤ r} (joint b f i) A) (θ φ : 𝓡) :
    DiscMap 𝓡 univ {v | ‖v‖ ≤ r} (fun p => f (b.label i θ φ p)) A := by
  intro p _ v hv
  change ‖v‖ ≤ r at hv
  have h : ‖((0, 0, v) : Joint)‖ ≤ r := by simpa using hv
  simpa [joint] using hj (mem_univ (θ, φ, p)) h

lemma space_width (hni : NearlyInternal f)
    (hj : DiscMap 𝓡 univ {v | ‖v‖ ≤ r} (joint b f i) A) (θ φ : 𝓡) :
    HasWidth (fun p => f (b.label i θ φ p)) r :=
  ⟨hni.comp (b.ni_label_space i θ φ) (fun _ _ => trivial), _, space_disc hj θ φ⟩

private lemma thread_dirDerivWithin (h : b.Flat f w) (hni : NearlyInternal f) (hr : 0 < r)
    (hj : DiscMap 𝓡 univ {v | ‖v‖ ≤ r} (joint b f i) A) (θ φ a u : 𝓡) (v : AsymptoticVector3) :
    b.thread.has (fun p => dirDerivWithin univ (a, u, v) (joint b f i) (θ, φ, p)) := by
  let S := b.thread.shade
  have twist : S.fit (fun p => dirDerivWithin univ (a, u, 0) (joint b f i) (θ, φ, p)) 0 := by
    refine fit_dirDerivWithin S hr (fun _ => hj) (fun p => (θ, φ, p)) _ fun t => ?_
    simpa [joint] using h.thread i (θ + t * a) (φ + t * u)
  have space := b.thread.derivative hr (space_width hni hj θ φ) (h.thread i θ φ) v
  have e : ((a, u, v) : Joint) = (a, u, 0) + (0, 0, v) := by simp
  rw [e]
  refine S.congr (S.add twist space) fun p => ?_
  rw [dirDerivWithin_add_dir]
  congr 1
  rw [dirDerivWithin_deriv hr (space_disc hj θ φ), dirDerivWithin_deriv hr hj]
  simp [joint]

end Slice

variable (b) in
/-- Differentiation preserves sharp flatness, paying the deep winding cost
+2 for longitudinal differentiation (unless `d = 0`, for shallow events). -/
theorem sharp_dirDerivWithin {cost : Weight}
    (hD : b.shade.fit b.D 2) (hb : ∀ i, ‖b.D i‖ ≤ C)
    (h : (b.sharp c d).fit f w) (hR : 0 < R) (hni : NearlyInternal f)
    (hf : ∀ i, DiscMap 𝓡 univ {v | ‖v‖ ≤ R} (fun p => f (i, p)) A)
    (v : AsymptoticVector3) (hc : 0 ≤ cost) (hc' : v 2 ≠ 0 → d ≠ 0 → 2 ≤ cost) :
    (b.sharp c d).fit (fun q => dirDerivWithin univ v (fun x => f (q.1, x)) q.2) (w + cost) := by
  set g := fun q : (I × 𝓡 × 𝓡) × AsymptoticVector3 => dirDerivWithin univ v (fun x => f (q.1, x)) q.2
  have hflat : b.Flat f w := h.1
  have hd : ∀ p, Debt c d fun i => f (i, p) := h.2
  obtain ⟨r, hr, hj⟩ := joint_disc hb hR hf hd
  let S := b.shade
  obtain ⟨u, hu, eq⟩ : ∃ u, S.fit u cost ∧ ∀ i, d ≠ 0 → u i = v 2 * b.D i := by
    by_cases le : 2 ≤ cost
    · exact ⟨_, S.mono (S.const_mul _ hD) le, fun _ _ => rfl⟩
    refine ⟨_, S.zero cost, fun i hne => ?_⟩
    rw [show v 2 = 0 from not_ne_iff.mp (fun hv => le (hc' hv hne)), zero_mul]
  -- Read the physical derivative in untwisted coordinates.
  have eqn (i θ φ p) : g (b.label i θ φ p) =
      dirDerivWithin univ (v 2, u i, v) (joint b f i) (θ, φ, p) := by
    unfold g
    rw [dirDerivWithin_deriv hR (hf _), dirDerivWithin_deriv hr (hj i)]
    congr 1
    funext t
    rw [ray, sub_self, mul_zero, add_zero]
    by_cases h : d = 0
    · exact (hd _).free h ..
    rw [eq i h, mul_comm (v 2), sub_self, mul_zero, add_zero]
    rfl
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro θ φ p
    let x : Joint := (θ, φ, p)
    have basic (y : Joint) : S.fit (fun i => dirDerivWithin univ y (joint b f i) x) w :=
      fit_dirDerivWithin S hr hj _ _ (fun _ => hflat.spec ..)
    have fst := S.mono (basic (v 2, 0, v)) (show w ≤ w + cost from le_add_of_nonneg_right hc)
    refine S.congr (S.add fst (S.mul (basic (0, 1, 0)) hu)) fun i => ?_
    have dir : (v 2, u i, v) = ((v 2, 0, v) : Joint) + u i • ((0, 1, 0) : Joint) := by simp
    rw [eqn, dir, dirDerivWithin_add_dir, dirDerivWithin_smul_dir, smul_eq_mul, mul_comm]
  · intro i θ φ
    rw [funext (eqn i θ φ)]
    exact thread_dirDerivWithin hflat hni hr (hj _) ..
  · intro p
    exact fit_dirDerivWithin (w := w + cost) (debt I c d) hR hf (fun _ => p) v (fun _ => hd _)

end Polar

end VorticityPreparation.LaunchDepth

end

end OAI.MathematicalPhysics.NavierStokes
