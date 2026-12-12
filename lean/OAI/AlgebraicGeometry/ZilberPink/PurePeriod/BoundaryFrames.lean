module

public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.SNCChart
public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.ChartDerivative
public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.Radius
public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.MatrixHol

/-!
# Good frames near a boundary point

Given in the marking on D. We use polynomial growth
(measured by domain radius)
to recognize the good frames (`BoundaryFrame`).
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.PurePeriod

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MumfordTate Analytic
open Matrix Set Filter Topology
open scoped Matrix.Norms.Operator

open Spec AG
namespace SNCModel
variable {s : PureDomain} {V : PeriodQuotient s} {C : SNCModel V} {I : Type} [Fintype I]
    {z : C.T → I → ℂ} {b : Finset I} {x : C.T}

/-- Good frame at x, in marking. -/
structure BoundaryFrame (C : SNCModel V) (e : s.D → Mat s.n) (x : C.T) : Prop where
  hol : ∀ᶠ d in C.above x, HolAt e d
  unit : ∀ᶠ d in C.above x, IsUnit (e d)
  eqvt : ∀ᶠ d in C.above x, ∀ g ∈ V.Γ, e (g • d) = s.r g * e d
  soft : Soft (C.above x) s.radius e
  soft_inv : Soft (C.above x) s.radius (fun d => (e d)⁻¹)

/-- Also adapted to the Hodge filtration. -/
structure AdaptedBoundaryFrame (C : SNCModel V) (e : s.D → Mat s.n) (x : C.T) : Prop extends
    C.BoundaryFrame e x where
  lit : ∀ᶠ d in C.above x, push (e d) (s.F s.o) = s.F d

/-- Deligne-frame criterion for the connection. -/
structure ConstantLog [DecidableEq I] (C : SNCModel V) (z : C.T → I → ℂ) (b : Finset I)
    (e : s.D → Mat s.n) (N : I → Mat s.n) (x : C.T) : Prop where
  nil (i) : IsNilpotent (N i)
  comm (i j) : Commute (N i) (N j)
  zero (i) : i ∉ b → N i = 0
  wheel_eq : ∀ᶠ d in C.above x, ∀ i, wheel (z ∘ C.p) b i e d = e d * N i

variable {e f : s.D → Mat s.n}

lemma above_eventually {P : s.D → Prop} (h : ∀ᶠ d in C.above x, P d) :
    ∀ᶠ d in C.above x, ∀ᶠ d' in 𝓝 d, P d' :=
  ((C.tendsto_above x).eventually (C.eventually_eventually h)).mono fun d hd =>
    hd.filter_mono (C.nhds_le d)

lemma eq_above_fiber {E : Type*} {v w : s.D → E} (h : v =ᶠ[C.above x] w) :
    ∀ᶠ d in C.above x, ∀ d', C.p d' = C.p d → v d' = w d' :=
  (C.tendsto_above _).eventually (C.eventually_above.mp h)

namespace BoundaryFrame

lemma eventually (h : C.BoundaryFrame e x) : ∀ᶠ y in 𝓝 x, C.BoundaryFrame e y := by
  filter_upwards [C.eventually_eventually h.hol, C.eventually_eventually h.unit,
    C.eventually_eventually h.eqvt, h.soft.eventually_above, h.soft_inv.eventually_above]
  exact fun _ => BoundaryFrame.mk

lemma congr (h : C.BoundaryFrame e x) (eq : e =ᶠ[C.above x] f) : C.BoundaryFrame f x where
  hol := (h.hol.and (above_eventually eq)).mono fun _ hd => hd.1.congr hd.2
  unit := (h.unit.and eq).mono fun _ hd => hd.2 ▸ hd.1
  eqvt := (h.eqvt.and (eq_above_fiber eq)).mono fun d hd g hg => by
    rw [← hd.2 _ (C.p_smul hg d), hd.1 g hg, hd.2 d rfl]
  soft := h.soft.congr eq
  soft_inv := h.soft_inv.congr (eq.fun_comp _)

lemma mul (h : C.BoundaryFrame e x) {u : C.T → Mat s.n} (hu : HolAt u x) (hn : IsUnit (u x)) :
    C.BoundaryFrame (fun d => e d * u (C.p d)) x where
  hol := (h.hol.and ((C.tendsto_above x).eventually hu.eventually)).mono fun _ hd =>
    hd.1.lit_matmul (hd.2.comp (C.holIsoAt _).holAt)
  unit := (h.unit.and ((hu.continuousAt.tendsto.comp (C.tendsto_above x)).eventually
    (Units.isOpen.mem_nhds hn))).mono fun _ hd => hd.1.mul hd.2
  eqvt := h.eqvt.mono fun d hd g hg => by rw [hd g hg, C.p_smul hg, mul_assoc]
  soft := h.soft.mul (.of_tendsto (hu.continuousAt.tendsto.comp (C.tendsto_above x)))
  soft_inv := by
    simp only [Matrix.mul_inv_rev]
    exact (Soft.of_tendsto
      ((hu.lit_matInv hn).continuousAt.tendsto.comp (C.tendsto_above x))).mul h.soft_inv

end BoundaryFrame

lemma AdaptedBoundaryFrame.eventually (h : C.AdaptedBoundaryFrame e x) : ∀ᶠ y in 𝓝 x, C.AdaptedBoundaryFrame e y :=
  (h.toBoundaryFrame.eventually.and (C.eventually_eventually h.lit)).mono fun _ hy => ⟨hy.1, hy.2⟩

end SNCModel
end OAI.AlgebraicGeometry.ZilberPink.PurePeriod
