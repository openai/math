module

public import OAI.Analysis.IncompressibleFlow.Vorticity.Chamber.FamilyDefs
public import OAI.Analysis.IncompressibleFlow.Vorticity.Chamber.Viscous
public import OAI.Analysis.IncompressibleFlow.Vorticity.Equations
import OAI.Analysis.VectorCalculus.LieDerivative
import OAI.Analysis.Fourier.RectangularTorus.Integral
import Mathlib.Tactic.Module


open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.RightDerivative
open OAI.Analysis.Fourier.RectangularTorus OAI.Analysis.NormEstimates
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus

namespace OAI.Analysis.IncompressibleFlow

@[expose] public noncomputable section

namespace Vorticity.Chamber
open Set
open scoped ContDiff FastNormed FastVector FastVorticity

local notation "Flow" => ℝ → R3 → R3

/-- Derivatives of a pair with the second derivative specified as 2 times
a coefficient. In the BUC version we use `toBUC`; our theorem ensures the
values *on S* really are in these spaces. -/
structure Derivatives (u v : ℝ → R3 → R3) (c : R3 → R3) (S : Set ℝ) (s : ℝ) : Prop where
  first (x : R3) : HasDerivWithinAt (u · x) (v s x) S s
  second (x : R3) : HasDerivWithinAt (v · x) ((2 : ℝ) • c x) S s
  first_buc (k : ℕ) : HasDerivWithinAt (fun z => toBUC k (u z)) (toBUC k (v s)) S s
  second_buc (k : ℕ) :
    HasDerivWithinAt (fun z => toBUC k (v z)) ((2 : ℝ) • toBUC k c) S s

/-- Existence, uniqueness and meaning of both variations. -/
class SpeedJetTheory : Prop where
  linearized_exists {a b L : ℝ} {A A₁ : Load} {w : Flow} {f₁ : R3 → R3}
    (hab : a ≤ b) (h : Sol L A w (Icc a b))
    (h₁ : A₁.Reg L (Icc a b)) (hf : SpatiallyPeriodic ∞ L f₁) :
    ∃ w₁ : Flow, Linearized L A w A₁ w₁ (Icc a b) ∧ w₁ a = f₁

  quadratic_exists {a b L : ℝ} {A A₁ A₂ : Load} {w w₁ : Flow} {f₂ : R3 → R3}
    (hab : a ≤ b) (h : Linearized L A w A₁ w₁ (Icc a b))
    (h₂ : A₂.Reg L (Icc a b)) (hf : SpatiallyPeriodic ∞ L f₂) :
    ∃ w₂ : Flow, Quadratic L A w A₁ w₁ A₂ w₂ (Icc a b) ∧ w₂ a = f₂

  linearized_unique {a b L : ℝ} {A A₁ : Load} {w w₁ w₁' : Flow}
    (hab : a ≤ b)
    (h : Linearized L A w A₁ w₁ (Icc a b))
    (h' : Linearized L A w A₁ w₁' (Icc a b)) (hi : w₁ a = w₁' a) :
    EqOn w₁ w₁' (Icc a b)

  quadratic_unique {a b L : ℝ} {A A₁ A₂ : Load} {w w₁ w₂ w₂' : Flow}
    (hab : a ≤ b)
    (h : Quadratic L A w A₁ w₁ A₂ w₂ (Icc a b))
    (h' : Quadratic L A w A₁ w₁ A₂ w₂' (Icc a b)) (hi : w₂ a = w₂' a) :
    EqOn w₂ w₂' (Icc a b)

  linearized_add {L : ℝ} {A A₁ A₁' : Load} {w w₁ w₁' : Flow} {I : Set ℝ}
    (h : Linearized L A w A₁ w₁ I) (h' : Linearized L A w A₁' w₁' I) :
    Linearized L A w (A₁ + A₁') (w₁ + w₁') I

  /-- Identify actual derivatives along chords (even if no interior).
  Assume the input and its direction follow exactly a quadratic and its slope.
  No regularity or boundedness of the solution *family* needed separately. -/
  quadratic_derivatives {a b L s : ℝ} {S : Set ℝ} {A A₁ : ℝ → Load} {A₂ : Load}
    {w w₁ : ℝ → Flow} {w₂ : Flow} (hab : a ≤ b) (hs : s ∈ S)
    (h : ∀ z ∈ S, Linearized L (A z) (w z) (A₁ z) (w₁ z) (Icc a b))
    (hq : Quadratic L (A s) (w s) (A₁ s) (w₁ s) A₂ w₂ (Icc a b))
    (hA : ∀ z ∈ S, A z = A s + (z-s) • A₁ s + (z-s)^2 • A₂)
    (hA₁ : ∀ z ∈ S, A₁ z = A₁ s + (2*(z-s)) • A₂)
    (hf : ∀ z ∈ S, w z a = w s a + (z-s) • w₁ s a + (z-s)^2 • w₂ a)
    (hf₁ : ∀ z ∈ S, w₁ z a = w₁ s a + (2*(z-s)) • w₂ a) :
    ∀ t ∈ Icc a b, Derivatives (w · t) (w₁ · t) (w₂ t) S s

export SpeedJetTheory (linearized_exists quadratic_exists linearized_unique quadratic_unique
  linearized_add quadratic_derivatives)

/-!
## Differences for the right-hand sides of chamber equations

`rhs₀`, `rhs₁`, `rhs₂`: decompose into the elementary diffusion-minus-drag
operator `rhs`, an expression bilinear (for smooth fields!) in
the coefficient pair (viscosity, velocity) and vorticity.

We also record how changing a single (last) vorticity coefficient
affects these right-hand sides. This always yields some
`linear`, of the form "drift-diffusion on increment, minus drag on
a known vorticity by the induced velocity of the increment".
-/

section

namespace RHS

/-! Flux formula in a single slice, in the solenoidal case. -/

def flux (ν : ℝ) (v w : R3 → R3) : R3 → R3 := (fun x => cross (v x) (w x)) - ν • curl w

lemma curl_flux {v w : R3 → R3} (hv : Differentiable ℝ v) (hw : ContDiff ℝ 2 w)
    (hd : coordDivergence w = 0) (ν : ℝ) :
    curl (flux ν v w) = ν • coordLaplacian w - lieTwo v w := by
  funext x
  have d := hw.differentiable (by decide) x
  have c : DifferentiableAt ℝ (ν • curl w) x :=
    ((contDiff_curl hw (k := 1) (by decide)).differentiable one_ne_zero x).const_smul ν
  rw [flux, curl_op.sub_pi (differentiableAt_cross (hv x) d) c, curl_op.const_smul_pi,
    ← neg_lieTwo_of_coordDivergence_zero (hv x) d (congrFun hd x),
    Pi.smul_apply, curl_curl hw.contDiffAt, hd, grad_op.zero,
    Pi.zero_apply, zero_sub, smul_neg, Pi.sub_apply, Pi.smul_apply]
  abel

/-! ## Components -/

variable {L : ℝ} {I : Set ℝ}
variable {A B C : Load} {u v w z y : Flow}

def drag (v w : Flow) : Flow := fun t => lieTwo (v t) (w t)
def diffuse (A : Load) (w : Flow) : Flow := A.ν • (fun t => coordLaplacian (w t) : Flow)

/-- Right side of the vorticity equation with a prescribed drift. -/
def rhs (A : Load) (v w : Flow) := diffuse A w - drag v w

def rhs₀ (L : ℝ) (A : Load) (w : Flow) : Flow :=
  rhs A (vel L A w) w

def rhs₁ (L : ℝ) (A : Load) (w : Flow) (B : Load) (z : Flow) : Flow :=
  rhs A (vel L A w) z + rhs B (vel₁ L A w B z) w

def rhs₂ (L : ℝ) (A : Load) (w : Flow) (B : Load) (z : Flow)
    (C : Load) (y : Flow) : Flow :=
  rhs A (vel L A w) y + (rhs B (vel₁ L A w B z) z + rhs C (vel₂ L A w B z C y) w)

/-- Right side of linear equation with base velocity based on `w` and
a (possibly different) vorticity `r` for the feedback term. -/
def linear (L : ℝ) (A : Load) (w r u : Flow) : Flow :=
  rhs A (vel L A w) u - drag (A.σ • selfField L u) r

/-! ## Local identities -/
variable {t : ℝ}

abbrev Smooth₂ (u : Flow) (t : ℝ) := ContDiff ℝ 2 (u t)

lemma drag_sub_left (hu : Smooth₂ u t) (hv : Smooth₂ v t) (r) :
    drag (u - v) r t = drag u r t - drag v r t :=
  funext fun _ => lieTwo_op.sub_left_pi
    (hu.differentiable (by decide) _) (hv.differentiable (by decide) _) _

lemma drag_sub_right (hu : Smooth₂ u t) (hv : Smooth₂ v t) (r) :
    drag r (u - v) t = drag r u t - drag r v t :=
  funext fun _ => lieTwo_op.sub_right_pi _
    (hu.differentiable (by decide) _) (hv.differentiable (by decide) _)

lemma coordLaplacian_sub_slice (hu : Smooth₂ u t) (hv : Smooth₂ v t) :
    coordLaplacian ((u - v) t) = coordLaplacian (u t) - coordLaplacian (v t) :=
  funext fun _ => coordLaplacian_sub hu.contDiffAt hv.contDiffAt

lemma rhs_sub_right (hu : Smooth₂ u t) (hv : Smooth₂ v t) (A r) :
    rhs A r (u - v) t = rhs A r u t - rhs A r v t := by
  simp only [rhs, Pi.sub_apply, drag_sub_right hu hv]
  simp only [diffuse, Pi.smul_apply', coordLaplacian_sub_slice hu hv, smul_sub]
  exact sub_sub_sub_comm ..

lemma selfField_sub [KernelTheory] (hL : 0 < L) (hu : Smooth₂ u t) (hv : Smooth₂ v t) :
    selfField L (u - v) t = selfField L u t - selfField L v t :=
  biotSavart_sub hu.continuous hv.continuous (.inl hL)

lemma vorts_iff :
    VorticityEquation A.ν (vel L A w) 0 w I ↔ HasDtR w (rhs₀ L A w) I := by
  rw [← add_zero (rhs₀ L A w)]
  rfl

lemma dt₀ (h : Sol L A w I) : HasDtR w (rhs₀ L A w) I :=
  vorts_iff.mp h.eqn

lemma dt₁ (h : Linearized L A w B z I) : HasDtR z (rhs₁ L A w B z) I := h.eqn₁

lemma dt₂ (h : Quadratic L A w B z C y I) : HasDtR y (rhs₂ L A w B z C y) I :=
  h.eqn₂

/-! ## Difference identities -/

variable [KernelTheory]
variable (hL : 0 < L)
include hL

private lemma linear_expr {p q : Flow} (hp : Smooth₂ p t) (hq : Smooth₂ q t)
    (hu : Smooth₂ u t) (hv : Smooth₂ v t) (B : Load)
    {r : Flow}
    (he : u t - v t = A.σ t • biotSavart L (p t) - A.σ t • biotSavart L (q t)) :
    linear L A w r (p - q) t =
      rhs A (vel L A w) p t - rhs A (vel L A w) q t + (rhs B u r t - rhs B v r t) := by
  rw [linear, Pi.sub_apply, rhs_sub_right hp hq, sub_eq_add_neg]
  congr 1
  have ed : drag (A.σ • selfField L (p - q)) r t = drag (u - v) r t := by
    rw [drag, drag, Pi.smul_apply', selfField_sub hL hp hq, smul_sub, Pi.sub_apply, he]
    rfl
  simp only [ed, drag_sub_left hu hv, rhs, Pi.sub_apply]
  abel

lemma rhs₀_sub (hw : Smooth₂ w t) (hz : Smooth₂ z t)
    (hu : Smooth₂ (vel L A w) t) (hv : Smooth₂ (vel L A z) t) :
    rhs₀ L A w t - rhs₀ L A z t = linear L A w z (w - z) t := by
  rw [linear_expr hL hw hz hu hv A (add_sub_add_left_eq_sub ..)]
  unfold rhs₀
  abel

lemma rhs₁_sub (hz : Smooth₂ z t) (hy : Smooth₂ y t)
    (hu : Smooth₂ (vel₁ L A w B z) t) (hv : Smooth₂ (vel₁ L A w B y) t) :
    rhs₁ L A w B z t - rhs₁ L A w B y t = linear L A w w (z - y) t := by
  rw [linear_expr hL hz hy hu hv B (add_sub_add_left_eq_sub ..)]
  simp only [rhs₁, Pi.add_apply]
  abel

lemma rhs₂_sub {y' : Flow} (hy : Smooth₂ y t) (hy' : Smooth₂ y' t)
    (hu : Smooth₂ (vel₂ L A w B z C y) t) (hv : Smooth₂ (vel₂ L A w B z C y') t) :
    rhs₂ L A w B z C y t - rhs₂ L A w B z C y' t = linear L A w w (y - y') t := by
  rw [linear_expr hL hy hy' hu hv C
    ((add_sub_add_right_eq_sub ..).trans (add_sub_add_left_eq_sub ..))]
  simp only [rhs₂, Pi.add_apply]
  abel

end RHS

/-! ## Regularity in the right-continuous setting -/

open RHS

variable {L : ℝ} {I : Set ℝ} {A B C : Load} {v w z y : Flow}

lemma Load.Reg.rhs (ha : A.Reg L I) (hv : CxRPer ∞ L v I) (hw : CxRPer ∞ L w I) (hL : 0 < L) :
    CxRPer ∞ L (rhs A v w) I :=
  ((hw.lin hL (.coordLaplacian ℝ) (show (∞ : ℕ∞ω) + _ ≤ ∞ by decide)).smul_time ha.nu hL).sub
    (hv.bil hw hL .lieTwo (by decide) (by decide)) hL

lemma vel₁_smul (L A w B z) (r : ℝ) :
    vel₁ L A w (r • B) (r • z) = r • vel₁ L A w B z := by
  funext t
  simp only [vel₁, vel, inducedSpeed, Load.H_smul, Load.σ_smul, Pi.smul_apply,
    biotSavart_smul, smul_add, smul_assoc]
  rw [smul_comm (A.σ t)]

section
variable [KernelTheory]

theorem Load.Reg.vel (ha : A.Reg L I) (hw : CxRPer ∞ L w I) (hL : 0 < L) :
    CxRPer ∞ L (vel L A w) I :=
  ha.ambient.inducedSpeed hw hL ha.speed

theorem Load.Reg.vel₁ (ha : A.Reg L I) (hw : CxRPer ∞ L w I)
    (hb : B.Reg L I) (hz : CxRPer ∞ L z I) (hL : 0 < L) :
    CxRPer ∞ L (vel₁ L A w B z) I :=
  (hb.vel hw hL).add ((hz.biotSavart hL).smul_time ha.speed hL) hL

theorem Load.Reg.vel₂ (ha : A.Reg L I) (hw : CxRPer ∞ L w I)
    (hb : B.Reg L I) (hz : CxRPer ∞ L z I)
    (hc : C.Reg L I) (hy : CxRPer ∞ L y I) (hL : 0 < L) :
    CxRPer ∞ L (vel₂ L A w B z C y) I :=
  (ha.vel₁ hw hc hy hL).add ((hz.biotSavart hL).smul_time hb.speed hL) hL

end

/-! ## Congruence in the motion -/

variable {w' z' y' : Flow}

theorem velocity_congr (L) (A) (he : EqOn w w' I) :
    EqOn (vel L A w) (vel L A w') I :=
  inducedSpeed_congr _ (eqOn_refl ..) (eqOn_refl ..) he

theorem vel₁_congr (L) (A B) (e : EqOn w w' I) (e₁ : EqOn z z' I) :
    EqOn (vel₁ L A w B z) (vel₁ L A w' B z') I := by
  intro t ht; rw [vel₁, vel₁, velocity_congr _ _ e ht, e₁ ht]

theorem vel₂_congr (L) (A B C) (e : EqOn w w' I) (e₁ : EqOn z z' I) (e₂ : EqOn y y' I) :
    EqOn (vel₂ L A w B z C y) (vel₂ L A w' B z' C y') I := by
  intro t ht; rw [vel₂, vel₂, vel₁_congr _ _ _ e e₂ ht, e₁ ht]

namespace RHS

theorem rhs_congr (A) {v' : Flow} (ev : EqOn v v' I) (e : EqOn w w' I) :
    EqOn (rhs A v w) (rhs A v' w') I := by
  intro t ht
  dsimp only [rhs, diffuse, drag, Pi.sub_apply, Pi.smul_apply']
  rw [ev ht, e ht]

theorem rhs₀_congr (L) (A) (e : EqOn w w' I) :
    EqOn (rhs₀ L A w) (rhs₀ L A w') I :=
  rhs_congr _ (velocity_congr _ _ e) e

theorem rhs₁_congr (L) (A B) (e : EqOn w w' I) (e₁ : EqOn z z' I) :
    EqOn (rhs₁ L A w B z) (rhs₁ L A w' B z') I :=
  fun _ ht => congrArg₂ (· + ·) (rhs_congr _ (velocity_congr _ _ e) e₁ ht)
    (rhs_congr _ (vel₁_congr _ _ _ e e₁) e ht)

theorem rhs₂_congr (L) (A B C) (e : EqOn w w' I) (e₁ : EqOn z z' I) (e₂ : EqOn y y' I) :
    EqOn (rhs₂ L A w B z C y) (rhs₂ L A w' B z' C y') I :=
  fun _ ht => congrArg₂ (· + ·) (rhs_congr _ (velocity_congr _ _ e) e₂ ht)
    (congrArg₂ (· + ·) (rhs_congr _ (vel₁_congr _ _ _ e e₁) e₁ ht)
      (rhs_congr _ (vel₂_congr _ _ _ _ e e₁ e₂) e ht))

end RHS
end

/-! ## Solution API -/

section

variable {a b L : ℝ} {I : Set ℝ}
  {A A₁ A₂ : Load} {w w' w₁ w₁' w₂ w₂' : Flow}

namespace Load.Reg

theorem zero : Load.Reg 0 L I := ⟨.const 0, .const 0, .zero⟩

theorem add (h : A.Reg L I) (g : A₁.Reg L I) (hL : 0 < L) :
    (A + A₁).Reg L I :=
  ⟨h.nu.add g.nu, h.speed.add g.speed, h.ambient.add g.ambient hL⟩

theorem smul (h : A.Reg L I) (c : ℝ) (hL : 0 < L) :
    (c • A).Reg L I :=
  ⟨h.nu.map (c • (.id ℝ ℝ)), h.speed.map (c • (.id ℝ ℝ)),
    h.ambient.smul_time (.const c) hL⟩

end Load.Reg

open RHS

theorem Sol.congr (h : Sol L A w I) (he : EqOn w' w I) : Sol L A w' I :=
  ⟨h.pos, h.reg, h.visc, h.cx.congr he,
    vorts_iff.mpr ((dt₀ h).congr he (rhs₀_congr _ _ he))⟩

theorem Linearized.congr (h : Linearized L A w A₁ w₁ I)
    (he : EqOn w' w I) (he₁ : EqOn w₁' w₁ I) :
    Linearized L A w' A₁ w₁' I :=
  ⟨h.toSol.congr he, h.reg₁, h.cx₁.congr he₁, (dt₁ h).congr he₁ (rhs₁_congr _ _ _ he he₁)⟩

theorem Quadratic.congr (h : Quadratic L A w A₁ w₁ A₂ w₂ I)
    (he : EqOn w' w I) (he₁ : EqOn w₁' w₁ I) (he₂ : EqOn w₂' w₂ I) :
    Quadratic L A w' A₁ w₁' A₂ w₂' I :=
  ⟨h.toLinearized.congr he he₁, h.reg₂, h.cx₂.congr he₂,
    (dt₂ h).congr he₂ (rhs₂_congr _ _ _ _ he he₁ he₂)⟩

lemma linearized_smul (h : Linearized L A w A₁ w₁ I) (c : ℝ) :
    Linearized L A w (c • A₁) (c • w₁) I := by
  refine ⟨h.toSol, h.reg₁.smul c h.pos, h.cx₁.smul_time (c := fun _ => c) continuousOn_const,
    (h.eqn₁.const_smul c).congr_F (fun t _ => ?_)⟩
  change _ = c • force₁ L A w A₁ w₁ t
  simp only [force₁, vel₁_smul, Load.ν_smul, Pi.smul_apply, smul_assoc,
    lieTwo_op.const_smul_left_pi, smul_sub]

namespace Sol

section
variable [SpeedTheory]

theorem canonical (h : Sol L A w (Icc a b)) (hab : a ≤ b)
    {f} (hi : w a = f) :
    EqOn w (A.run L a f) (Icc a b) :=
  eq_chamber_speed h.pos hab h.visc h.reg.speed
    (h.reg.ambient.of_le (by per_order)) .zero
    (h.cx.of_le (by per_order)) h.eqn hi

theorem unique (h : Sol L A w (Icc a b)) (h' : Sol L A w' (Icc a b))
    (hab : a ≤ b) (hi : w a = w' a) :
    EqOn w w' (Icc a b) :=
  (h.canonical hab hi).trans (h'.canonical hab rfl).symm

/-- Upgrade a chamber solution in a loading of all orders. -/
theorem upgrade (hL : 0 < L) (hab : a ≤ b)
    (ha : A.Reg L (Icc a b)) (hn : Visc A.ν (Icc a b)) (hi : SpatiallyPeriodic ∞ L (w a))
    (hw : CxPer 2 L w (Icc a b))
    (he : VorticityEquation A.ν (vel L A w) 0 w (Icc a b)) :
    Sol L A w (Icc a b) := by
  refine ⟨hL, ha, hn, ?_, he⟩
  have eq := eq_chamber_speed hL hab hn ha.speed (ha.ambient.of_le (by per_order))
    .zero hw he rfl
  obtain ⟨B, hB⟩ := CxRPer.exists_jetOn (k := 2) (hw.cxRPer hL isCompact_Icc) hL
  refine (regular_of_bound_speed (by per_order) le_rfl hL hab hn ha.speed
    ha.ambient .zero hi B ?_).cx.congr eq
  intro t ht _ x
  replace ht := Ico_subset_Icc_self ht
  rw [← eq ht]
  exact (hB t ht x trivial).norm_le

end

theorem zero_linearized [SpeedJetTheory] (h : Sol L A w (Icc a b)) (hab : a ≤ b) :
    Linearized L A w 0 0 (Icc a b) := by
  obtain ⟨w₁, hw₁, _⟩ := linearized_exists hab h .zero .zero
  simpa only [zero_smul] using linearized_smul hw₁ 0

end Sol

/-! ## Pasting -/

variable {c : ℝ}

theorem Quadratic.join (h : Quadratic L A w A₁ w₁ A₂ w₂ (Icc a c))
    (g : Quadratic L A w A₁ w₁ A₂ w₂ (Icc c b))
    (hv : Visc A.ν (Icc a b))
    (hA : A.Reg L (Icc a b)) (hA₁ : A₁.Reg L (Icc a b)) (hA₂ : A₂.Reg L (Icc a b)) :
    Quadratic L A w A₁ w₁ A₂ w₂ (Icc a b) where
  pos := h.pos
  reg := hA
  visc := hv
  cx := h.cx.join g.cx
  eqn := HasDtR.join h.eqn g.eqn
  reg₁ := hA₁
  cx₁ := h.cx₁.join g.cx₁
  eqn₁ := HasDtR.join h.eqn₁ g.eqn₁
  reg₂ := hA₂
  cx₂ := h.cx₂.join g.cx₂
  eqn₂ := HasDtR.join h.eqn₂ g.eqn₂

end

variable {a b L : ℝ} {I : Set ℝ} {A A₁ A₂ : Load} {w w₁ w₂ v : Flow}

/-! ## Closed two-forms inside right-continuous data -/

structure ClosedTwo (L : ℝ) (w : Flow) (I : Set ℝ) : Prop where
  reg : CxRPer ∞ L w I
  div (t) : t ∈ I → coordDivergence (w t) = 0

namespace ClosedTwo

theorem mono (h : ClosedTwo L w I) {J} (hs : J ⊆ I) : ClosedTwo L w J :=
  ⟨h.reg.mono hs, fun _ ht => h.div _ (hs ht)⟩

theorem congr (h : ClosedTwo L w I) (he : EqOn v w I) : ClosedTwo L v I :=
  ⟨h.reg.congr he, fun _ ht => by rw [he ht, h.div _ ht]⟩

theorem zero : ClosedTwo L 0 I := ⟨.zero, fun _ _ => coordDivergence_op.zero⟩

theorem add (h : ClosedTwo L w I) (g : ClosedTwo L v I) (hL : 0 < L) :
    ClosedTwo L (w + v) I where
  reg := h.reg.add g.reg hL
  div t ht := by
    funext x
    rw [Pi.add_apply, coordDivergence_op.add_pi
      ((h.reg.slice _ ht).smooth.differentiable (by simp) _)
      ((g.reg.slice _ ht).smooth.differentiable (by simp) _),
      h.div t ht, g.div t ht]
    exact add_zero 0

theorem neg (h : ClosedTwo L w I) (hL : 0 < L) : ClosedTwo L (-w) I :=
  ⟨h.reg.neg hL, fun _ ht => by rw [Pi.neg_apply, coordDivergence_op.neg_pi, h.div _ ht, neg_zero]⟩

theorem sub (h : ClosedTwo L w I) (g : ClosedTwo L v I) (hL : 0 < L) :
    ClosedTwo L (w - v) I :=
  sub_eq_add_neg w v ▸ h.add (g.neg hL) hL

theorem smul_time (h : ClosedTwo L w I) {c : ℝ → ℝ}
    (hc : BRCOn c I) (hL : 0 < L) :
    ClosedTwo L (fun t => c t • w t) I :=
  ⟨h.reg.smul_time hc hL,
    fun _ ht => by rw [coordDivergence_op.const_smul_pi, h.div _ ht, smul_zero]⟩

theorem smul (h : ClosedTwo L w I) (c : ℝ) (hL : 0 < L) :
    ClosedTwo L (c • w) I :=
  h.smul_time (.const c) hL

end ClosedTwo

/-- Closed vorticity with mean conserved. -/
structure Conserved (L a : ℝ) (w : Flow) (I : Set ℝ) : Prop extends ClosedTwo L w I where
  avg (t) : t ∈ I → perAvg L (w t) = perAvg L (w a)

open RHS

-- For the sources we check exactness.
private def ExactTwo (L : ℝ) (f : Flow) (I : Set ℝ) : Prop :=
  CxRPer ∞ L f I ∧ ∀ t ∈ I, ∃ g, SpatiallyPeriodic ∞ L g ∧ curl g = f t

private theorem ClosedTwo.rhs (h : ClosedTwo L w I) (ha : A.Reg L I)
    (hv : CxRPer ∞ L v I) (hL : 0 < L) :
    ExactTwo L (rhs A v w) I := by
  refine ⟨ha.rhs hv h.reg hL, fun t ht => ?_⟩
  have sv := hv.slice t ht
  have sw := h.reg.slice t ht
  exact ⟨_, (sv.bil0 sw hL .cross).sub
    ((sw.lin hL .curl (by decide)).smul (A.ν t)),
    curl_flux (sv.smooth.differentiable (by decide)) (sw.smooth.of_le (by decide))
      (h.div t ht) (A.ν t)⟩

private theorem ExactTwo.add (h : ExactTwo L w I) (g : ExactTwo L v I) (hL : 0 < L) :
    ExactTwo L (w + v) I := by
  refine ⟨h.1.add g.1 hL, fun t ht => ?_⟩
  obtain ⟨_, hp, he⟩ := h.2 t ht
  obtain ⟨_, hq, he'⟩ := g.2 t ht
  rw [Pi.add_apply, ← he, ← he']
  exact ⟨_, hp.add hq, funext fun _ => curl_op.add_pi
    (hp.smooth.differentiable (by decide) _) (hq.smooth.differentiable (by decide) _)⟩

/-! ## Velocity regularity -/

variable [KernelTheory]

theorem Sol.vel (h : Sol L A w (Icc a b)) :
    CxRPer ∞ L (Chamber.vel L A w) (Icc a b) :=
  h.reg.vel (h.cx.cxRPer h.pos isCompact_Icc) h.pos

theorem Linearized.vel₁ (h : Linearized L A w A₁ w₁ (Icc a b)) :
    CxRPer ∞ L (Chamber.vel₁ L A w A₁ w₁) (Icc a b) :=
  h.reg.vel₁ (h.cx.cxRPer h.pos isCompact_Icc) h.reg₁
    (h.cx₁.cxRPer h.pos isCompact_Icc) h.pos

theorem Quadratic.vel₂ (h : Quadratic L A w A₁ w₁ A₂ w₂ (Icc a b)) :
    CxRPer ∞ L (Chamber.vel₂ L A w A₁ w₁ A₂ w₂) (Icc a b) :=
  h.reg.vel₂ (h.cx.cxRPer h.pos isCompact_Icc) h.reg₁
    (h.cx₁.cxRPer h.pos isCompact_Icc) h.reg₂ (h.cx₂.cxRPer h.pos isCompact_Icc) h.pos

/-! ## Preservation along the equations -/

variable [PreserveCore]

private theorem Sol.passive (h : Sol L A w (Icc a b)) (hab : a ≤ b) {f u : Flow}
    (hf : ExactTwo L f (Icc a b))
    (hu : CxPer ∞ L u (Icc a b)) (he : VorticityEquation A.ν (Chamber.vel L A w) f u (Icc a b))
    (hi : coordDivergence (u a) = 0) :
    Conserved L a u (Icc a b) := by
  have hd t (ht : t ∈ Icc a b) : coordDivergence (f t) = 0 := by
    obtain ⟨_, hg, he⟩ := hf.2 t ht
    rw [← he]
    exact funext fun _ => coordDivergence_curl (hg.smooth.of_le (by decide)).contDiffAt
  obtain ⟨hd, ha⟩ := preserve h.pos hab h.visc (h.vel.of_le (by decide))
    (hf.1.of_le (by decide)) (hu.of_le (by decide)) he hi hd
  refine ⟨⟨hu.cxRPer h.pos isCompact_Icc, hd⟩, ha fun t ht => ?_⟩
  obtain ⟨_, hg, he⟩ := hf.2 t ht
  rw [← he, perAvg, IsDiffOp.integral_perBox curl_op h.pos
    (hg.smooth.of_le (by decide)) hg.per, smul_zero]

theorem Sol.closed (h : Sol L A w (Icc a b)) (hab : a ≤ b) (hi : coordDivergence (w a) = 0) :
    Conserved L a w (Icc a b) :=
  h.passive hab ⟨.zero, fun _ _ => ⟨_, .zero, curl_op.zero⟩⟩ h.cx h.eqn hi

theorem Linearized.closed₁ (h : Linearized L A w A₁ w₁ (Icc a b)) (hab : a ≤ b)
    (hi : coordDivergence (w a) = 0) (hi₁ : coordDivergence (w₁ a) = 0) :
    Conserved L a w₁ (Icc a b) := by
  have hw := h.closed hab hi
  refine h.passive hab ?_ h.cx₁ h.eqn₁ hi₁
  exact hw.rhs h.reg₁ h.vel₁ h.pos

theorem Quadratic.closed₂ (h : Quadratic L A w A₁ w₁ A₂ w₂ (Icc a b)) (hab : a ≤ b)
    (hi : coordDivergence (w a) = 0) (hi₁ : coordDivergence (w₁ a) = 0)
      (hi₂ : coordDivergence (w₂ a) = 0) :
    Conserved L a w₂ (Icc a b) := by
  have hw := h.closed hab hi
  have hw₁ := h.closed₁ hab hi hi₁
  refine h.passive hab ?_ h.cx₂ h.eqn₂ hi₂
  exact (hw₁.rhs h.reg₁ h.vel₁ h.pos).add (hw.rhs h.reg₂ h.vel₂ h.pos) h.pos

end Vorticity.Chamber

/-! ## Identifying coefficients -/

namespace Vorticity.Chamber.Load

open Set Filter
open scoped ContDiff Topology FastVector FastVorticity

/-- Loading curve with the quadratic chamber convention (the last coefficient
will be half a second derivative). -/
def path (A B D : Load) (s : ℝ) := A + s • B + s^2 • D

@[simp] lemma path_zero (A B D) : path A B D 0 = A := by simp [path]

local notation "Flow" => ℝ → R3 → R3

/-- Identify pointwise parameter derivatives of a chamber solution.
In particular, smooth spatial regularity holds through both coefficients. -/
lemma coefficients [SpeedJetTheory] {a b L : ℝ} (hab : a ≤ b)
    {A B D} {w : ℝ → Flow} {f g} {S : Set ℝ} (hS : S ∈ 𝓝 0)
    (h : ∀ s ∈ S, Chamber.Sol L (path A B D s) (w s) (Icc a b))
    (hi : ∀ s ∈ S, w s a = f + s • g)
    (hg : SpatiallyPeriodic ∞ L g) (hB : B.Reg L (Icc a b)) (hD : D.Reg L (Icc a b))
    {u v : Flow} (hu : ∀ t x, u t x = deriv (fun s => w s t x) 0)
    (hv : ∀ t x, v t x = (2:ℝ)⁻¹ • iteratedDeriv 2 (fun s => w s t x) 0) :
    Quadratic L A (w 0) B u D v (Icc a b) ∧
      w 0 a = f ∧ u a = g ∧ v a = 0 := by
  have hs := mem_of_mem_nhds hS
  have hL := (h 0 hs).pos
  -- First-order solution and extension through second order on the whole chord.
  let d (s : ℝ) := B + (2*s) • D
  have hlin s (hs : s ∈ S) :=
    linearized_exists hab (h s hs) (A₁ := d s) (hB.add (hD.smul _ hL) hL) hg
  choose! p hp hpi using hlin
  choose! q hq hqi using fun s (hs : s ∈ S) =>
    quadratic_exists hab (hp s hs) hD (f₂ := 0) .zero
  have diff s (hs : s ∈ S) := quadratic_derivatives hab hs hp (hq s hs)
    (fun z _ => by unfold path d; module)
    (fun z _ => by unfold d; module)
    (fun z hz => by rw [hi z hz, hi s hs, hpi s hs, hqi s hs]; module)
    (fun z hz => by rw [hpi z hz, hpi s hs, hqi s hs, smul_zero, add_zero])
  have eu : EqOn u (p 0) (Icc a b) := fun t ht => funext fun x =>
    (hu t x).trans (((diff 0 hs t ht).first x).hasDerivAt hS).deriv
  -- Recover the second derivative by the first-derivative law near zero.
  have ev : EqOn v (q 0) (Icc a b) := by
    intro t ht
    funext x
    have hp : deriv (fun s => w s t x) =ᶠ[𝓝 0] fun s => p s t x := by
      filter_upwards [eventually_eventually_nhds.mpr hS] with s hs
      exact (((diff s (mem_of_mem_nhds hs) t ht).first x).hasDerivAt hs).deriv
    rw [hv, iteratedDeriv_succ, iteratedDeriv_one, hp.deriv_eq,
      (((diff 0 hs t ht).second x).hasDerivAt hS).deriv, inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)]
  have ha := left_mem_Icc.mpr hab
  refine ⟨?_, by rw [hi 0 hs, zero_smul, add_zero],
    (eu ha).trans (hpi 0 hs), (ev ha).trans (hqi 0 hs)⟩
  simpa only [path_zero, d, mul_zero, zero_smul, add_zero] using
    (hq 0 hs).congr (eqOn_refl ..) eu ev

end Vorticity.Chamber.Load

end

end OAI.Analysis.IncompressibleFlow
