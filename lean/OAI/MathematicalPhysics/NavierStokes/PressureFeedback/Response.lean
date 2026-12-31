module

public import OAI.Analysis.VectorCalculus.RayIntegrals
public import OAI.Analysis.AsymptoticField.RibbonAlgebra
public import OAI.Analysis.AsymptoticField.AnalyticDisc.RigBall
public import OAI.Analysis.AsymptoticField.AnalyticDisc.Quad
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.IndexSetSummation
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.LinearCombination
import OAI.Analysis.AsymptoticField.AnalyticDisc.Joint
import Mathlib.Analysis.Normed.Group.FunctionSeries


open OAI.Analysis.AsymptoticField AnalyticDisc
open GaugeSpace OAI.Analysis.NormEstimates
open OAI.Analysis.VectorCalculus
open scoped RibbonResponse

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.ShearTransfer
open Analysis.AsymptoticField Set
open scoped FastCol

variable [Scale]

/-!
## A bracket in a Rota–Baxter algebra

The vector fields for synthesis of shear profiles, in flag coordinates.
A state is (Q,η), as in eq:RL1 of Paper III. These are histories, and
here they may even have variations bundled in. We treat the histories
entirely abstractly: we can take primitives (pump) with the usual integration
by parts identity.

We calculate the Lie bracket by two transverse derivatives; we don't
need to differentiate the histories themselves in time.
-/

section
variable [RibbonResponse.Blade]

/-- State (Q,η), keeping axial length D fixed. -/
abbrev Phase := RibbonResponse.Ribbon × RibbonResponse.Ribbon

fast_space 𝓡 Phase
scoped instance (priority := high) : IsUltrametricDist Phase := inferInstance
scoped instance (priority := high) : CompleteSpace Phase := inferInstance

/-- The bracket at x has value u, witnessed by directional derivatives. -/
def HasBracket (V W : Phase → Phase) (x u : Phase) : Prop :=
  ∃ v w, HasLineDerivAt 𝓡 V v x (W x) ∧ HasLineDerivAt 𝓡 W w x (V x) ∧ w - v = u

/-- Integration by parts with a particular factor.
Interpretation: z is a primitive of q. -/
def Clock (z q : RibbonResponse.Ribbon) : Prop := ∀ a, z * RibbonResponse.pump a =
    RibbonResponse.pump (z * a) + RibbonResponse.pump (q * RibbonResponse.pump a)

/-- First moment with respect to z. -/
def m₁ (z a : RibbonResponse.Ribbon) := z * RibbonResponse.pump a - RibbonResponse.pump (z * a)

/-- Second moment with respect to z. -/
def m₂ (z a : RibbonResponse.Ribbon) := z * m₁ z a - m₁ z (z * a)

variable {z q : RibbonResponse.Ribbon}

theorem pump_clock (q) : Clock
    (RibbonResponse.pump q) q := by intro a; rw [RibbonResponse.pump_rb, mul_comm q]

theorem Clock.shift (h : Clock z q) (o : 𝓡) :
    Clock (z - RibbonResponse.note o) q := by
  intro a
  unfold RibbonResponse.note
  simp only [sub_mul, ← Algebra.smul_def, h a, map_sub, map_smul]
  abel

theorem Clock.scale (h : Clock z q) (m : 𝓡) :
    Clock (m • z) (m • q) := by intro a; simp [h a, smul_add]

theorem Clock.first (h : Clock z q) (a : RibbonResponse.Ribbon) :
    m₁ z a = RibbonResponse.pump (q * RibbonResponse.pump a) := by rw [m₁, h, add_sub_cancel_left]

theorem Clock.second (h : Clock z q) (a : RibbonResponse.Ribbon) :
    m₂ z a = 2 * RibbonResponse.pump (q * RibbonResponse.pump (q * RibbonResponse.pump a)) := by
  rw [m₂, h.first, h.first, h, add_sub_right_comm,
    ← map_sub, mul_left_comm z q, ← mul_sub, ← m₁, h.first, two_mul]

theorem Clock.square (h : Clock z q) (a : RibbonResponse.Ribbon) :
    z^2 * RibbonResponse.pump a = RibbonResponse.pump (z^2 * a) +
      RibbonResponse.pump (2 * q * (z * RibbonResponse.pump a)) := by
  have e y : z * RibbonResponse.pump y = RibbonResponse.pump
    (z * y + q * RibbonResponse.pump y) := (h y).trans (map_add ..).symm
  rw [sq, mul_assoc, e, e, ← e a, ← map_add]
  congr 1; ring

/-- Infinitesimal slide by the log stretch `pump a`. -/
def slide (x : Phase) (a : RibbonResponse.Ribbon) : Phase :=
  (x.1 * RibbonResponse.pump a, x.2 * RibbonResponse.pump a - RibbonResponse.pump (x.2 * a))

@[simp] theorem slide_sub (x : Phase) (a b : RibbonResponse.Ribbon) :
    slide x (a - b) = slide x a - slide x b := by
  unfold slide
  apply Prod.ext
  · simp [mul_sub]
  · simp [mul_sub]; abel

/-- Key cancellation: the constant-rate slide operators commute. -/
theorem slide_comm (x : Phase) (a b : RibbonResponse.Ribbon) :
    slide (slide x a) b = slide (slide x b) a := by
  apply Prod.ext <;> simp only [slide]
  · ring
  · have core :
        RibbonResponse.pump ((x.2 * RibbonResponse.pump a - RibbonResponse.pump (x.2 * a)) * b)
          - RibbonResponse.pump ((x.2 * RibbonResponse.pump b - RibbonResponse.pump (x.2 * b)) * a)
          = RibbonResponse.pump (x.2 * b) * RibbonResponse.pump a -
            RibbonResponse.pump (x.2 * a) * RibbonResponse.pump b := by
      rw [RibbonResponse.pump_rb, RibbonResponse.pump_rb, ← map_add, ← map_add, ← map_sub, ← map_sub]
      congr 1
      ring
    linear_combination -core

/-- The infinitesimal shift driven by a clock acceleration profile. -/
def flow (x : Phase) (u : RibbonResponse.Ribbon) : Phase :=
  slide x (x.1 * RibbonResponse.pump u)

/-- Put `x=(Q,η)`, where `Q=q⁻²`, `T=pump Q`, with `Q` as in (RL1).
In this normalization, `flow x u` produces a log change `pump(Q * pump u)` of Q. -/
theorem flow_fst (x : Phase) (u : RibbonResponse.Ribbon) :
    (flow x u).1 = x.1 * RibbonResponse.pump (x.1 * RibbonResponse.pump u) := rfl

theorem flow_sub (x : Phase) (u v : RibbonResponse.Ribbon) :
    flow x (u - v) = flow x u - flow x v := by simp [flow, mul_sub]

private theorem derivP {f : 𝓡 → RibbonResponse.Ribbon} {v} (h : HasDerivAt f v 0) :
    HasDerivAt (fun t => RibbonResponse.pump (f t)) (RibbonResponse.pump v) 0 :=
  RibbonResponse.pump.hasFDerivAt.comp_hasDerivAt 0 h

private theorem deriv_slide {x : 𝓡 → Phase} {f : 𝓡 → RibbonResponse.Ribbon} {v u}
    (h : HasDerivAt x v 0) (k : HasDerivAt f u 0) :
    HasDerivAt (fun t => slide (x t) (f t)) (slide v (f 0) + slide (x 0) u) 0 := by
  have p := derivP k
  have a : HasDerivAt (fun t => (x t).1) v.1 0 := h.fst
  have b : HasDerivAt (fun t => (x t).2) v.2 0 := h.snd
  refine ((a.mul p).prodMk ((b.mul p).sub (derivP (b.mul k)))).congr_deriv ?_
  simp [slide]
  abel

private theorem deriv_flow {x v : Phase} {f : Phase → RibbonResponse.Ribbon} {u}
    (h : HasLineDerivAt 𝓡 f u x v) :
    HasLineDerivAt 𝓡 (fun y => flow y (f y))
      (slide v (x.1 * RibbonResponse.pump (f x)) + slide x
        (v.1 * RibbonResponse.pump (f x) + x.1 * RibbonResponse.pump u)) x v := by
  have l := hasDerivAt_add_smul (0 : 𝓡) x v
  exact (deriv_slide l ((hasDerivAt_add_smul (0 : 𝓡) x.1 v.1).mul (derivP h))).congr_deriv (by simp)

theorem flow_bracket {x : Phase} {f g : Phase → RibbonResponse.Ribbon} {df dg : RibbonResponse.Ribbon}
    (hf : HasLineDerivAt 𝓡 f df x (flow x (g x)))
    (hg : HasLineDerivAt 𝓡 g dg x (flow x (f x))) :
    HasBracket (fun y => flow y (f y)) (fun y => flow y (g y)) x
      (flow x (dg + RibbonResponse.pump (x.1 * RibbonResponse.pump (f x)) * g x -
        (df + RibbonResponse.pump (x.1 * RibbonResponse.pump (g x)) * f x))) := by
  refine ⟨_, _, deriv_flow hf, deriv_flow hg, ?_⟩
  rw [flow_fst, flow_fst]
  unfold flow
  rw [slide_comm, add_sub_add_left_eq_sub, ← slide_sub]
  have hx : RibbonResponse.pump (x.1 * RibbonResponse.pump (f x)) * RibbonResponse.pump
    (g x) - RibbonResponse.pump (x.1 * RibbonResponse.pump (g x)) * RibbonResponse.pump (f x)
      = RibbonResponse.pump (RibbonResponse.pump (x.1 * RibbonResponse.pump (f x)) * g x) -
        RibbonResponse.pump (RibbonResponse.pump (x.1 * RibbonResponse.pump (g x)) * f x) := by
    rw [RibbonResponse.pump_rb, RibbonResponse.pump_rb]
    ring_nf
  congr 1
  rw [map_sub, map_add, map_add]
  linear_combination x.1 * hx

variable (D : RibbonResponse.Ribbon)

/-- The vector field of a program (opposite sign to eq:RL2). -/
def X (F : RibbonResponse.Ribbon → RibbonResponse.Ribbon) (x : Phase) : Phase :=
  flow x (2 * D * F (RibbonResponse.pump x.1))

/-- Under X the clock moves by a second moment. -/
theorem Clock.motion (x : Phase) (h : Clock z x.1)
    (F : RibbonResponse.Ribbon → RibbonResponse.Ribbon) :
    RibbonResponse.pump (X D F x).1 = m₂ z (D * F (RibbonResponse.pump x.1)) := by
  rw [h.second, X, flow_fst]
  simp [add_mul, two_mul, mul_add]

/-- Cross term appearing in the bracket of program fields. -/
def induce (z f g g' : RibbonResponse.Ribbon) : RibbonResponse.Ribbon :=
  g' * m₂ z (D * f) + g * (2 * m₁ z (D * f))

variable {F G : RibbonResponse.Ribbon → RibbonResponse.Ribbon}
  {x : Phase} {f' g' : RibbonResponse.Ribbon}

private theorem drive (h : Clock z x.1)
    (hf : ∀ v, HasLineDerivAt 𝓡 F (f' * v) (RibbonResponse.pump x.1) v)
      (G : RibbonResponse.Ribbon → RibbonResponse.Ribbon) :
    HasLineDerivAt 𝓡 (fun y : Phase => 2 * D * F (RibbonResponse.pump y.1))
      (2 * D * (f' * m₂ z (D * G (RibbonResponse.pump x.1)))) x (X D G x) := by
  rw [← h.motion D x]
  unfold HasLineDerivAt at *
  simp only [Prod.fst_add, Prod.smul_fst, map_add, map_smul]
  exact (hf _).const_mul _

/-- Bracket of programmed fields (assuming multiplicative differentials). -/
theorem X_bracket (h : Clock z x.1)
    (hf : ∀ v, HasLineDerivAt 𝓡 F (f' * v) (RibbonResponse.pump x.1) v)
    (hg : ∀ v, HasLineDerivAt 𝓡 G (g' * v) (RibbonResponse.pump x.1) v) :
    let t := RibbonResponse.pump x.1
    HasBracket (X D F) (X D G) x (flow x
      (2 * D * (induce D z (F t) (G t) g' - induce D z (G t) (F t) f'))) := by
  dsimp only
  unfold X
  convert flow_bracket (g := fun y => 2 * D * G (RibbonResponse.pump y.1))
    (drive D h hf G) (drive D h hg F) using 2
  have n a : 2 * m₁ z (D * a) = RibbonResponse.pump (x.1 * RibbonResponse.pump (2 * D * a)) := by
    simp [h.first, two_mul, add_mul, mul_add]
  unfold induce
  rw [n, n]
  ring

section
open Filter Topology

variable {V W : Phase → Phase} {f g h : Phase → 𝓡} {x u : Phase}

/-- Action of differential on a bracket expressed as commutator, via two further
directional derivatives. -/
theorem HasBracket.comm (b : HasBracket V W x u)
    (d : DifferentiableAt 𝓡 (fderiv 𝓡 f) x ∧ IsSymmSndFDerivAt 𝓡 f x)
    (hg : g =ᶠ[𝓝 x] fun y => fderiv 𝓡 f y (V y))
    (hh : h =ᶠ[𝓝 x] fun y => fderiv 𝓡 f y (W y)) :
    lineDeriv 𝓡 h x (V x) - lineDeriv 𝓡 g x (W x) = fderiv 𝓡 f x u := by
  obtain ⟨v, w, hv, hw, rfl⟩ := b
  have second {F : Phase → Phase} {a r : Phase} (ha : HasLineDerivAt 𝓡 F a x r) :
      HasLineDerivAt 𝓡 (fun y => fderiv 𝓡 f y (F y))
        (fderiv 𝓡 (fderiv 𝓡 f) x r (F x) + fderiv 𝓡 f x a) x r :=
    (HasDerivAt.clm_apply (d.1.hasFDerivAt.hasLineDerivAt r) ha).congr_deriv (by simp)
  rw [((second hw).congr_of_eventuallyEq hh).lineDeriv,
    ((second hv).congr_of_eventuallyEq hg).lineDeriv, d.2 (V x),
    add_sub_add_left_eq_sub, map_sub]

end

end

/-!
## Responses in phase space

With axial length frozen, a state is a pair of ribbons (Q,η).
We work with analytic responses: scalar functions on an open set
in this space, nearly internal and preserving discs.

This is qualitative: we don't need to keep track of sizes.
Local boundedness is automatic. In particular we have first
and second derivatives.
-/

section
open FirstVariation Filter
variable [RibbonResponse.Blade]

section

variable {A : Type} {A₀ : ℕ → Type} [Model A A₀] {S : Set A}

private theorem ni_ribbon_limit {F : ℕ → A → RibbonResponse.Ribbon}
    (hF : ∀ n, NearlyInternalOn (F n) S)
    {f : A → RibbonResponse.Ribbon} (h : TendstoUniformlyOn F f atTop S) : NearlyInternalOn f S := by
  refine RibbonResponse.ribbon_ni fun s =>
    niOn_of_tendstoUniformlyOn (fun n => (hF n).ribbon_ev s)
      (Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_)
  exact (Metric.tendstoUniformlyOn_iff.mp h ε hε).mono fun n hn p hp => by
    rw [dist_eq_norm, ← RibbonResponse.ev_sub]
    exact (RibbonResponse.norm_ev_le ..).trans_lt ((dist_eq_norm ..).symm.trans_lt (hn _ hp.1))

private theorem ni_phase_limit {F : ℕ → A → Phase} (hF : ∀ n, NearlyInternalOn (F n) S)
    {f : A → Phase} (h : TendstoUniformlyOn F f atTop S) : NearlyInternalOn f S :=
  (ni_ribbon_limit (fun n => (hF n).fst) (uniformContinuous_fst.comp_tendstoUniformlyOn h)).prod
    (ni_ribbon_limit (fun n => (hF n).snd) (uniformContinuous_snd.comp_tendstoUniformlyOn h))

variable {f g : A → Phase}

theorem _root_.OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Asymptotic.NIOn.phase_add
    (hf : NearlyInternalOn f S) (hg : NearlyInternalOn g S) :
    NearlyInternalOn (fun a => f a + g a) S :=
  (hf.fst.hadd hg.fst).prod (hf.snd.hadd hg.snd)

theorem _root_.OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Asymptotic.NIOn.phase_smul
    {c : A → 𝓡} (hc : NearlyInternalOn c S) (hf : NearlyInternalOn f S) :
    NearlyInternalOn (fun a => c a • f a) S :=
  (hc.hsmul hf.fst).prod (hc.hsmul hf.snd)

theorem phase_bounded (hS : KSet S) (hf : NearlyInternalOn f S) : ∃ B, ∀ a ∈ S, ‖f a‖ ≤ B := by
  obtain ⟨B, hB⟩ := RibbonResponse.ribbon_bounded hS hf.fst
  obtain ⟨C, hC⟩ := RibbonResponse.ribbon_bounded hS hf.snd
  exact ⟨max B C, fun a ha => max_le_max (hB a ha) (hC a ha)⟩

end

open scoped Topology

/-- Automatic local boundedness: if a sequence witnesses failure,
we can make it part of a nearly internal list and get a contradiction. -/
theorem phase_locally_bounded {S : Set Phase} {f : Phase → 𝓡} (hf : NearlyInternalOn f S)
    {x : Phase} (hx : x ∈ S) :
    ∃ r > 0, ∃ B, ∀ y ∈ S, dist y x < r → ‖f y‖ ≤ B := by
  by_contra! bad
  choose y hy hd hb using fun n : ℕ => bad ((1 / 2)^n) (by positivity) n
  obtain ⟨b, hb'⟩ := NormedField.exists_lt_norm 𝓡 1
  let I := irange 0 |b|
  have mem (n : ℕ) : (n : 𝓡) ∈ I :=
    ⟨natCast_mem cInt _, Nat.cast_nonneg _, le_of_not_gt fun h =>
      hb'.not_ge ((norm_le_norm_of_abs_le_abs (h.le.trans (le_abs_self _))).trans
        (IsUltrametricDist.norm_natCast_le_one _ n))⟩

  -- Extend by the limit (at all nonstandard indices), by uniform summation.
  let w (n : ℕ) (i : 𝓡) := (if i = n then 1 else 0 : 𝓡) • (y n - x)
  let u i := x + ∑' n, w n i
  have e (n : ℕ) : u n = y n := by
    unfold u
    rw [tsum_eq_single n]
    · simp [w]
    · intro m h; simp [w, h.symm]
  have maps : MapsTo u I S := by
    intro i _
    by_cases h : ∃ n : ℕ, i = n
    · obtain ⟨n, rfl⟩ := h; rw [e]; exact hy _
    · push Not at h
      simpa [u, w, h] using hx
  have hu : NearlyInternalOn u I := by
    refine Asymptotic.NIOn.phase_add (NearlyInternalOn.const _) (ni_phase_limit ?_
      (tendstoUniformlyOn_tsum_nat summable_geometric_two ?_))
    · intro N
      induction N with
      | zero =>
        simp only [Finset.range_zero, Finset.sum_empty]
        exact NearlyInternalOn.const _
      | succ N ih =>
        simp only [Finset.sum_range_succ]
        exact Asymptotic.NIOn.phase_add ih (Asymptotic.NIOn.phase_smul
          (NearlyInternalOn.id.ite_int_eq (NearlyInternalOn.const _) (fun _ h => h.1)
          (fun _ _ => (mem N).1) (NearlyInternalOn.const _) (NearlyInternalOn.const _))
            (NearlyInternalOn.const _))
    · intro n i _
      unfold w
      split
      · rw [one_smul, ← dist_eq_norm]; exact (hd _).le
      · rw [zero_smul, norm_zero]; positivity
  obtain ⟨B, -, h⟩ := kSet_irange.exists_bound (hf.comp hu maps)
  obtain ⟨n, hn⟩ := exists_nat_gt B
  exact (hn.trans (hb n)).not_ge (e n ▸ h _ (mem n))

theorem ribbon_bdisc_ni {p : 𝓡 → RibbonResponse.Ribbon} {A : ℝ} (h : BDisc p A) :
    NearlyInternalOn p {z | ‖z‖ < 1} :=
  RibbonResponse.ribbon_ni fun s => BDisc.ni_joint
    (fun t _ => (Disc.ribbon_ev h.disc s t).bdisc fun _
      hz => (RibbonResponse.norm_ev_le ..).trans (h.norm_le hz))
    (fun _ _ => RibbonResponse.ni_ev ..)

/-- For testing rigidity it suffices to test NI families.
Even through a set in the closed disc.
Proved by rescaling twice. -/
theorem rig_phase {Y : Type*} [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
    {S : Set Phase} {f : Phase → Y}
    {B : Set 𝓡} (b : ∀ z ∈ B, ‖z‖ ≤ 1)
    (h : ∀ p : 𝓡 → Phase, Disc p → NearlyInternalOn p B → MapsTo p B S → Disc (f ∘ p)) :
    RigOn f S := by
  intro p d m
  refine Disc.of_radius fun r hr => Disc.of_radius fun s hs => ?_
  obtain ⟨A, hd⟩ := d.local_bound hr
  have n := (ribbon_bdisc_ni hd.fst).prod (ribbon_bdisc_ni hd.snd)
  have l z hz := BDisc.norm_rescale hs (b z hz)
  exact h _ (hd.disc.scale_any hs.le) (n.comp ((NearlyInternalOn.const _).mul .id) (fun _ => l _))
    (fun _ hz => m _ (BDisc.norm_rescale hr (l _ hz).le))

open Metric

/-- An analytic response. -/
structure Responds (U : Set Phase) (f : Phase → 𝓡) : Prop where
  rig : RigOn f U
  ni : NearlyInternalOn f U

namespace Responds

variable {U : Set Phase} {f g : Phase → 𝓡} {x : Phase}

theorem mul (hf : Responds U f) (hg : Responds U g) :
    Responds U (fun x => f x * g x) :=
  ⟨hf.rig.mul hg.rig, hf.ni.mul hg.ni⟩

theorem discMap (h : Responds U f) (hx : U ∈ 𝓝 x) :
    ∃ r > 0, ball x r ⊆ U ∧ ∃ A, DiscMap 𝓡 (ball x r) {v | ‖v‖ ≤ r} f A := by
  obtain ⟨s, hs, A, b⟩ := phase_locally_bounded h.ni (mem_of_mem_nhds hx)
  obtain ⟨r, hr, sub⟩ := Metric.mem_nhds_iff.mp (inter_mem hx (ball_mem_nhds x hs))
  have i := sub.trans inter_subset_left
  exact ⟨r, hr, i, A, (h.rig.mono i).discMap
    (fun _ hy => b _ (i hy) (sub hy).2) (discRegion_ball hr le_rfl)⟩

theorem diff (h : Responds U f) (hx : U ∈ 𝓝 x) : DifferentiableAt 𝓡 f x := by
  obtain ⟨_, hr, -, _, d⟩ := h.discMap hx
  exact d.differentiableAt (discRegion_ball hr le_rfl) (mem_ball_self hr)

theorem second (h : Responds U f) (hx : U ∈ 𝓝 x) :
    DifferentiableAt 𝓡 (fderiv 𝓡 f) x ∧ IsSymmSndFDerivAt 𝓡 f x := by
  obtain ⟨_, hr, -, _, d⟩ := h.discMap hx
  exact ⟨d.differentiableAt_fderiv (discRegion_ball hr le_rfl) (mem_ball_self hr),
    d.isSymmSndFDerivAt (discRegion_ball hr le_rfl) (mem_ball_self hr)⟩

/-- Differential takes NI families on KSets to NI families.
Use a fixed rescaling to obtain a bounded disc family; then
differentiation at zero preserves near internality. -/
theorem ni_fderiv (h : Responds U f) (hx : U ∈ 𝓝 x)
    {Z : Type} {Z₀ : ℕ → Type} [Model Z Z₀]
    {S : Set Z} (hS : KSet S) {v : Z → Phase} (hv : NearlyInternalOn v S) :
    NearlyInternalOn (fun a => fderiv 𝓡 f x (v a)) S := by
  obtain ⟨r, hr, sub, _, d⟩ := h.discMap hx
  obtain ⟨B, hB⟩ := phase_bounded hS hv
  have pos : 0 < max B 1 := lt_max_of_lt_right one_pos
  obtain ⟨c, hc, hc'⟩ := NormedField.exists_norm_lt 𝓡 (div_pos hr pos)
  have small a (ha : a ∈ S) : ‖c • v a‖ ≤ r :=
    (norm_smul_le_of_le le_rfl ((hB a ha).trans (le_max_left ..))).trans
      ((lt_div_iff₀ pos).mp hc').le
  have mem := mem_ball_self (x := x) hr
  have w : NearlyInternalOn (fun a => lineDeriv 𝓡 f x (c • v a)) S :=
    BDisc.ni_deriv_zero (fun a ha => d mem (small a ha)) fun t ht =>
      h.ni.comp (Asymptotic.NIOn.phase_add (NearlyInternalOn.const _)
        (Asymptotic.NIOn.phase_smul (NearlyInternalOn.const _)
        (Asymptotic.NIOn.phase_smul (NearlyInternalOn.const _) hv))) fun a ha =>
          sub ((discRegion_ball hr le_rfl).add_smul mem (small a ha) ht)
  refine ((NearlyInternalOn.const c⁻¹).mul w).congr fun _ _ => ?_
  dsimp only
  rw [(h.diff hx).lineDeriv_eq_fderiv, map_smul, smul_eq_mul,
    inv_mul_cancel_left₀ (norm_pos_iff.mp hc)]

end Responds

end

/-! ## Weighted scalar sums -/

open PressureLaw Index
variable {ι κ : Type} [Index ι] [Index κ]

def pair (w f : ι → 𝓡) := total fun i => w i * f i

def tensor (v : ι → 𝓡) (w : κ → 𝓡) (i : ι × κ) := v i.1 * w i.2

theorem pair_scale {w f : ι → 𝓡} (hw : Varies w) (hf : Varies f) (c : 𝓡) :
    pair (fun i => c * w i) f = c * pair w f := by
  simp only [pair, mul_assoc]
  exact total_smul (hw.mul hf) c

section

variable {v : ι → 𝓡} {w : κ → 𝓡}

theorem _root_.OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.Varies.tensor
    (hv : Varies v) (hw : Varies w) :
    Varies (tensor v w) :=
  (hv.pull Change.id.fst).mul (hw.pull Change.id.snd)

theorem pair_tensor {f : ι × κ → 𝓡} (hv : Varies v) (hw : Varies w) (hf : Varies f) :
    pair (tensor v w) f = pair v (fun i => pair w (fun j => f (i, j))) := by
  rw [pair, total_prod ((hv.tensor hw).mul hf)]
  simp only [tensor, mul_assoc]
  exact congrArg total (funext fun i =>
    total_smul (hw.mul (hf.pull ((Change.const i).prod .id))) _)

end

theorem total_range (c : StepCount) (f : 𝓡 → 𝓡) :
    total (fun i : Range c => f (encode i)) = c.sum f :=
  isum_congr fun _ hi => congrArg f (encode_decode _ hi)

/-!
## Script calculus

A script is a hyperfinite list of moves. Pulling back responses by
each move, then taking a linear combination, gives an operator on
responses.

We realize a vector field if we can synthesize Lie differentiation
along that field as a script operator. Crucially, this can be
iterated, and thus we can also realize Lie brackets.
-/

open scoped Topology
variable [RibbonResponse.Blade]

/-- First script A then script B. -/
def chain (A : ι → Phase → Phase) (B : κ → Phase → Phase) (p : ι × κ) :=
  B p.2 ∘ A p.1

/-- Pullback by a script with weights. -/
def pull (A : ι → Phase → Phase) (w : ι → 𝓡) (f : Phase → 𝓡) (x : Phase) :=
  pair w (fun i => f (A i x))

/-- Validity and analyticity of a script (state space U to V). -/
structure Acts (U V : Set Phase) (A : ι → Phase → Phase) : Prop where
  mem (i : ι) : MapsTo (A i) U V
  rig (i : ι) : RigOn (A i) U
  ni {E : Type} {E₀ : ℕ → Type} [Model E E₀] {S : Set E} {i : E → ι} {x : E → Phase} :
    NearlyInternalOn (fun p => encode (i p)) S → NearlyInternalOn x S → MapsTo x S U →
    NearlyInternalOn (fun p => A (i p) (x p)) S

variable {U : Set Phase} {A : ι → Phase → Phase} {B : κ → Phase → Phase}
  {v w : ι → 𝓡} {f : Phase → 𝓡} {x : Phase}

namespace Acts
variable {V W : Set Phase}

theorem chain (a : Acts U V A) (b : Acts V W B) : Acts U W (chain A B) where
  mem i := (b.mem i.2).comp (a.mem i.1)
  rig i := (b.rig i.2).comp (a.rig i.1) (a.mem i.1)
  ni hi hx mx := b.ni (Change.id.snd.varies.joint hi)
    (a.ni (Change.id.fst.varies.joint hi) hx mx) (fun _ hp => a.mem _ (mx hp))

theorem values (a : Acts U V A) (hf : Responds V f) (hx : x ∈ U) :
    Varies (fun i => f (A i x)) :=
  hf.ni.comp (a.ni Varies.encode.ni (.const _) (fun _ _ => hx)) (fun _ _ => a.mem _ hx)

theorem pull_responds (a : Acts U V A) (hw : Varies w) (hf : Responds V f) :
    Responds U (pull A w f) where
  rig p hp mp := Disc.isum (f := fun z i => w (decode i) * f (A (decode i) (p z)))
    (fun _ _ => (Disc.const _).mul ((hf.rig.comp (a.rig _) (a.mem _)) hp mp))
    (fun z hz => (hw.mul (a.values hf (mp z hz))).ni)
  ni := NearlyInternalOn.isum (hw.ni.liftRight.mul (hf.ni.comp
    (a.ni Varies.encode.ni.liftRight NearlyInternalOn.id.fst (fun _ hp => hp.1))
    (fun _ hp => a.mem _ hp.1)))

theorem pull_tensor {w : κ → 𝓡} (a : Acts U V A) (b : Acts V W B)
    (hv : Varies v) (hw : Varies w) (hf : Responds W f) (hx : x ∈ U) :
    pull (ShearTransfer.chain A B) (tensor v w) f x = pull A v (pull B w f) x :=
  pair_tensor hv hw ((a.chain b).values hf hx)

theorem pull_sub (a : Acts U V A) (hv : Varies v) (hw : Varies w)
    (hf : Responds V f) (hx : x ∈ U) :
    pull A (v - w) f x = pull A v f x - pull A w f x := by
  simp only [pull, pair, Pi.sub_apply, sub_mul]
  exact total_sub (hv.mul (a.values hf hx)) (hw.mul (a.values hf hx))

end Acts

/-- Weights realizing the identity operator. -/
structure Holds (U : Set Phase) (A : ι → Phase → Phase) (w : ι → 𝓡) : Prop where
  varies : Varies w
  eq {f : Phase → 𝓡} : Responds U f → ∀ {x}, x ∈ U → pull A w f x = f x

theorem Holds.twice (hw : Holds U A w) (ha : Acts U U A) :
    Holds U (chain A A) (tensor w w) where
  varies := Varies.tensor hw.varies hw.varies
  eq hf _ hx := by
    rw [ha.pull_tensor ha hw.varies hw.varies hf hx,
      hw.eq (ha.pull_responds hw.varies hf) hx, hw.eq hf hx]

/-- Weights realizing a Lie derivative. -/
structure Realizes (U : Set Phase) (A : ι → Phase → Phase) (w : ι → 𝓡)
    (W : Phase → Phase) : Prop where
  varies : Varies w
  eq {f : Phase → 𝓡} : Responds U f → ∀ {x}, x ∈ U →
    pull A w f x = fderiv 𝓡 f x (W x)

namespace Realizes

variable {V W : Phase → Phase}

theorem congr (hv : Realizes U A v V) (h : EqOn V W U) : Realizes U A v W where
  varies := hv.varies
  eq hf _ hx := by rw [hv.eq hf hx, h hx]

theorem sub (hv : Realizes U A v V) (hw : Realizes U A w W)
    (ha : Acts U U A) : Realizes U A (v - w) (fun x => V x - W x) where
  varies := hv.varies.sub hw.varies
  eq hf _ hx := by rw [ha.pull_sub hv.varies hw.varies hf hx, hv.eq hf hx, hw.eq hf hx, map_sub]

theorem pad (hw : Realizes U A w W) (hv : Holds U A v) (ha : Acts U U A) :
    Realizes U (chain A A) (tensor v w) W where
  varies := Varies.tensor hv.varies hw.varies
  eq hf _ hx := by
    rw [ha.pull_tensor ha hv.varies hw.varies hf hx,
      hv.eq (ha.pull_responds hw.varies hf) hx, hw.eq hf hx]

/-- Weights realizing the commutator by running twice with different weights
and subtracting the result of running with weights swapped. -/
theorem comm (hv : Realizes U A v V) (hw : Realizes U A w W)
    (ha : Acts U U A) (ho : IsOpen U)
    {F : Phase → Phase} (b : ∀ x ∈ U, HasBracket V W x (F x)) :
    Realizes U (chain A A) (tensor v w - tensor w v) F := by
  have v1 := Varies.tensor hv.varies hw.varies
  have v2 := Varies.tensor hw.varies hv.varies
  refine ⟨v1.sub v2, ?_⟩
  intro f hf x hx
  rw [(ha.chain ha).pull_sub v1 v2 hf hx, ha.pull_tensor ha hv.varies hw.varies hf hx,
    ha.pull_tensor ha hw.varies hv.varies hf hx, hv.eq (ha.pull_responds hw.varies hf) hx,
    hw.eq (ha.pull_responds hv.varies hf) hx]
  have nh := ho.mem_nhds hx
  rw [← ((ha.pull_responds hv.varies hf).diff nh).lineDeriv_eq_fderiv,
    ← ((ha.pull_responds hw.varies hf).diff nh).lineDeriv_eq_fderiv]
  exact (b x hx).comm (hf.second nh)
    (Filter.eventually_of_mem nh (fun _ hy => hv.eq hf hy))
    (Filter.eventually_of_mem nh (fun _ hy => hw.eq hf hy))

end Realizes

end PressureFeedback.ShearTransfer

/-! ## Quadratures in this notation -/

namespace PressureFeedback.Asymptotic.Quad
open PressureLaw Index ShearTransfer

variable [Scale] (q : Quad)

abbrev Node := Range q.count
def val (i : (Node q)) := q.node (encode i)
def wt (i : (Node q)) := q.weight (encode i)

theorem varVal : Varies (val q) := Varies.encode.comp q.nodeNI mem
theorem varWt : Varies (wt q) := Varies.encode.comp q.weightNI mem

theorem val_mem (i : (Node q)) :
    (val q) i ∈ Quad.sample := q.node_mem _ (mem i)
theorem norm_val (i : (Node q)) :
    ‖(val q) i‖ ≤ 1 := q.norm_node _ (mem i)
theorem norm_wt (i : (Node q)) :
    ‖(wt q) i‖ ≤ 1 := q.norm_weight _ (mem i)

theorem apply_pair (f : 𝓡 → 𝓡) :
    pair (wt q) (fun i => f (val q i)) = q.apply f :=
  total_range q.count (fun i => q.weight i * f (q.node i))

end PressureFeedback.Asymptotic.Quad

end

end OAI.MathematicalPhysics.NavierStokes
