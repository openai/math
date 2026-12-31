module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Est.CalcEst
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EO
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Automatic partial differentiation

`est` rules for `CAt` proofs and local partial derivative identities.
`pdiff` rewrites with identities synthesized by these rules.
The rules are mostly routine wrappers: it's the syntactic form
of the arguments and conclusions that's important for the
automation. We usually provide `CAt.Rules` and corresponding
`PD` rules; in the latter the derivative (last argument)
is synthesized.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

@[expose] public section
open scoped EO Est
noncomputable section

set_option autoImplicit false

open Filter Topology

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {ι κ : Type}
  {k : ℕ∞} {n : ℕ} {x : E} {f g : E → F}

attribute [estimate f +k] CAt

attribute [est_weaken] CAt.lower

/-- Certificate synthesized by `est` for partial differentiation: `d` represents
`pd i f` locally near `x`. The local equality, rather than just at `x`, lets us
differentiate again. -/
@[estimate f -d]
structure PD [Axes E ι] (i : ι) (f : E → F) (x : E) (d : E → F) : Prop where
  reg : CAt 1 f x
  ev : pd i f =ᶠ[𝓝 x] d

namespace PD

variable [Axes E ι] {i : ι} {d : E → F}

theorem eq (h : PD i f x d) : pd i f x = d x :=
  h.ev.eq_of_nhds

@[est 1]
theorem leaf (h : CAt 1 f x) : PD i f x (pd i f) := ⟨h, .rfl⟩

theorem congr (h : PD i f x d) (he : g =ᶠ[𝓝 x] f) : PD i g x d :=
  ⟨h.reg.congr he, (pd_congr_ev i he).trans h.ev⟩

theorem eventually (h : PD i f x d) : ∀ᶠ y in 𝓝 x, PD i f y d := by
  filter_upwards [h.reg.ev (by simp), h.ev.eventually_nhds] with y hy hey
  exact ⟨hy, hey⟩

theorem diff (h : PD i f x d) : DifferentiableAt ℝ f x :=
  h.reg.diff1

@[est]
theorem iter {j : ι} {e : E → F} (h : PD j f x d) (h' : PD i d x e) :
    PD i (pd j f) x e := h'.congr h.ev

end PD

/-! ### Basic and composition rules -/

namespace CAt.Rules

attribute [est 5000] CAt.const
attribute [est 20] CAt.chain

@[est 4000]
theorem id : CAt k (fun y => y) x := contDiffAt_id

@[est]
theorem fd (h : CAt (k+1) f x) : CAt k (fderiv ℝ f) x := h.fderiv_c le_rfl

@[est]
theorem pd_rule [Axes E ι] {i : ι} (h : CAt (k+1) f x) :
    CAt k (StableAttractors.pd i f) x := h.pd i le_rfl

@[est]
theorem pds_rule [Axes E ι] {w : List ι} (h : CAt (k+w.length) f x) :
    CAt k (StableAttractors.pds w f) x := h.pds w le_rfl

@[est]
theorem comp {g : F → G} (hg : CAt k g (f x)) (hf : CAt k f x) :
    CAt k (g ∘ f) x := hg.chain hf

end CAt.Rules

namespace PD

variable [Axes E ι] {i : ι} {d : E → F}

@[est 5000]
theorem const (c : F) : PD i (fun _ => c) x (fun _ => 0) :=
  ⟨.const _, .of_forall (fun _ => pd_const ..)⟩

@[est 4000]
theorem id : PD i (fun y => y) x (fun _ => axis E i) :=
  ⟨CAt.Rules.id, .of_forall (fun _ => pd_id ..)⟩

@[est 20]
theorem chain {g : F → G} (hg : CAt 1 g (f x)) (hf : PD i f x d) :
    PD i (fun y => g (f y)) x (fun y => fderiv ℝ g (f y) (d y)) := by
  refine ⟨hg.chain hf.reg, ?_⟩
  filter_upwards [hf.reg.continuousAt.eventually (hg.ev (by simp)), hf.eventually]
    with y hy h
  rw [pd_chain i hy.diff1 h.diff, h.eq]

omit [Axes E ι] in
private theorem emptyReg [Axes F κ] [IsEmpty κ] (g : F → G) (z : F) :
    CAt 1 g z :=
  (CAt.const (g z)).congr (.of_forall fun _ => congrArg g (Axes.ext isEmptyElim))

@[est 30]
theorem comp [Fintype κ] [Axes F κ] {g : F → G} {e : κ → F → G}
    (hg : ∀ j, PD j g (f x) (e j)) (hf : PD i f x d) :
    PD i (fun y => g (f y)) x (fun y => ∑ j, Axes.coord j (d y) • e j (f y)) := by
  have hreg : CAt 1 g (f x) := by
    cases isEmpty_or_nonempty κ with
    | inl => exact emptyReg g (f x)
    | inr h => exact (hg h.some).reg
  have h := chain hreg hf
  refine ⟨h.reg, h.ev.trans ?_⟩
  have he := eventually_all.mpr (fun j => (hg j).ev)
  filter_upwards [hf.reg.continuousAt.eventually he] with y hy
  rw [fderiv_eq_sum]
  exact Finset.sum_congr rfl fun j _ => congrArg (_ • ·) (hy j)

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
@[est]
theorem comp_rule {g : F → G} {e : E → G}
    (h : PD i (fun y => g (f y)) x e) : PD i (g ∘ f) x e := h

end PD

/-! ### Arithmetic -/

namespace CAt.Rules

@[est]
theorem add (hf : CAt k f x) (hg : CAt k g x) :
    CAt k (fun y => f y + g y) x := hf.add hg

@[est]
theorem sub (hf : CAt k f x) (hg : CAt k g x) :
    CAt k (fun y => f y - g y) x := hf.sub hg

@[est]
theorem neg (hf : CAt k f x) :
    CAt k (fun y => - f y) x := hf.neg

variable {A : Type} [NormedRing A] [NormedAlgebra ℝ A]

@[est]
theorem mul {f g : E → A} (hf : CAt k f x) (hg : CAt k g x) :
    CAt k (fun y => f y * g y) x := hf.mul hg

@[est]
theorem smul [Module A F] [IsBoundedSMul A F] [IsScalarTower ℝ A F] {f : E → A}
    (hf : CAt k f x) (hg : CAt k g x) :
    CAt k (fun y => f y • g y) x := hf.smul hg

@[est]
theorem prod {g : E → G} (hf : CAt k f x) (hg : CAt k g x) :
    CAt k (fun y => (f y, g y)) x := hf.prodMk hg

@[est]
theorem eval {f : E → F →L[ℝ] G} (hf : CAt k f x) (hg : CAt k g x) :
    CAt k (fun y => f y (g y)) x := hf.clm_apply hg

end CAt.Rules

namespace PD

variable [Axes E ι] {i : ι} {d e : E → F}

@[est]
theorem add (hf : PD i f x d) (hg : PD i g x e) :
    PD i (fun y => f y + g y) x (fun y => d y + e y) := by
  refine ⟨CAt.Rules.add hf.reg hg.reg, ?_⟩
  filter_upwards [hf.eventually, hg.eventually] with y a b
  rw [pd_add i a.diff b.diff, a.eq, b.eq]

@[est]
theorem sub (hf : PD i f x d) (hg : PD i g x e) :
    PD i (fun y => f y - g y) x (fun y => d y - e y) := by
  refine ⟨CAt.Rules.sub hf.reg hg.reg, ?_⟩
  filter_upwards [hf.eventually, hg.eventually] with y a b
  rw [pd_sub i a.diff b.diff, a.eq, b.eq]

@[est]
theorem neg (hf : PD i f x d) :
    PD i (fun y => - f y) x (fun y => - d y) := by
  refine ⟨CAt.Rules.neg hf.reg, ?_⟩
  filter_upwards [hf.eventually] with y a
  rw [pd_neg, a.eq]

variable {A : Type} [NormedRing A] [NormedAlgebra ℝ A]

@[est]
theorem mul {f d g e : E → A} (hf : PD i f x d) (hg : PD i g x e) :
    PD i (fun y => f y * g y) x (fun y => d y * g y + f y * e y) := by
  refine ⟨CAt.Rules.mul hf.reg hg.reg, ?_⟩
  filter_upwards [hf.eventually, hg.eventually] with y a b
  rw [pd_mul i a.diff b.diff, a.eq, b.eq]

@[est]
theorem smul [Module A F] [IsBoundedSMul A F] [IsScalarTower ℝ A F] {f d : E → A}
    (hf : PD i f x d) (hg : PD i g x e) :
    PD i (fun y => f y • g y) x (fun y => d y • g y + f y • e y) := by
  refine ⟨CAt.Rules.smul hf.reg hg.reg, ?_⟩
  filter_upwards [hf.eventually, hg.eventually] with y a b
  rw [pd_smul i a.diff b.diff, a.eq, b.eq]

@[est]
theorem prod {g e : E → G} (hf : PD i f x d) (hg : PD i g x e) :
    PD i (fun y => (f y, g y)) x (fun y => (d y, e y)) := by
  refine ⟨CAt.Rules.prod hf.reg hg.reg, ?_⟩
  filter_upwards [hf.eventually, hg.eventually] with y a b
  rw [pd_prod i a.diff b.diff, a.eq, b.eq]

@[est]
theorem eval {f d : E → F →L[ℝ] G} (hf : PD i f x d) (hg : PD i g x e) :
    PD i (fun y => f y (g y)) x (fun y => d y (g y) + f y (e y)) := by
  refine ⟨CAt.Rules.eval hf.reg hg.reg, ?_⟩
  filter_upwards [hf.eventually, hg.eventually] with y a b
  rw [pd_eval i a.diff b.diff, a.eq, b.eq]

end PD

/-! ### Linear operations -/

attribute [est 1200] CAt.clm

namespace PD
variable [Axes E ι] {i : ι} {d : E → F}

@[est 1200]
theorem clm (hf : PD i f x d) (L : F →L[ℝ] G) :
    PD i (fun y => L (f y)) x (fun y => L (d y)) := by
  refine ⟨hf.reg.clm L, ?_⟩
  filter_upwards [hf.eventually] with y a
  rw [pd_clm i L a.diff, a.eq]

end PD

namespace CAt.Rules

@[est]
theorem fst {f : E → F × G} (hf : CAt k f x) :
    CAt k (fun y => (f y).1) x :=
  hf.clm (.fst ℝ F G)

@[est]
theorem snd {f : E → F × G} (hf : CAt k f x) :
    CAt k (fun y => (f y).2) x :=
  hf.clm (.snd ℝ F G)

@[est 40]
theorem apply [Fintype κ] {j : κ} {f : E → κ → F} (hf : CAt k f x) :
    CAt k (fun y => f y j) x :=
  hf.clm (.proj j)

@[est]
theorem cle {L : F ≃L[ℝ] G} (hf : CAt k f x) :
    CAt k (fun y => L (f y)) x :=
  hf.clm L.toContinuousLinearMap

@[est]
theorem li {L : F →ₗᵢ[ℝ] G} (hf : CAt k f x) :
    CAt k (fun y => L (f y)) x :=
  hf.clm L.toContinuousLinearMap

@[est]
theorem lie {L : F ≃ₗᵢ[ℝ] G} (hf : CAt k f x) :
    CAt k (fun y => L (f y)) x :=
  hf.clm L.toContinuousLinearEquiv.toContinuousLinearMap

end CAt.Rules

namespace PD

variable [Axes E ι] {i : ι} {d : E → F}

@[est]
theorem fst {f d : E → F × G} (hf : PD i f x d) :
    PD i (fun y => (f y).1) x (fun y => (d y).1) :=
  hf.clm (.fst ℝ F G)

@[est]
theorem snd {f d : E → F × G} (hf : PD i f x d) :
    PD i (fun y => (f y).2) x (fun y => (d y).2) :=
  hf.clm (.snd ℝ F G)

@[est 40]
theorem apply [Fintype κ] {j : κ} {f d : E → κ → F} (hf : PD i f x d) :
    PD i (fun y => f y j) x (fun y => d y j) :=
  hf.clm (.proj j)

@[est]
theorem cle {L : F ≃L[ℝ] G} (hf : PD i f x d) :
    PD i (fun y => L (f y)) x (fun y => L (d y)) :=
  hf.clm L.toContinuousLinearMap

@[est]
theorem li {L : F →ₗᵢ[ℝ] G} (hf : PD i f x d) :
    PD i (fun y => L (f y)) x (fun y => L (d y)) :=
  hf.clm L.toContinuousLinearMap

@[est]
theorem lie {L : F ≃ₗᵢ[ℝ] G} (hf : PD i f x d) :
    PD i (fun y => L (f y)) x (fun y => L (d y)) :=
  hf.clm L.toContinuousLinearEquiv.toContinuousLinearMap

end PD

/-! ### Functions and sums -/

namespace CAt.Rules

@[est 900]
theorem pi [Fintype κ] {f : κ → E → F} (hf : ∀ j, CAt k (f j) x) :
    CAt k (fun y j => f j y) x := pi_iff.mpr hf

@[est]
theorem sum {s : Finset κ} {f : κ → E → F} (hf : ∀ j ∈ s, CAt k (f j) x) :
    CAt k (fun y => ∑ j ∈ s, f j y) x := ContDiffAt.sum hf

end CAt.Rules

namespace PD
variable [Axes E ι] {i : ι}

@[est 900]
theorem pi [Fintype κ] {f d : κ → E → F} (hf : ∀ j, PD i (f j) x (d j)) :
    PD i (fun y j => f j y) x (fun y j => d j y) := by
  refine ⟨CAt.Rules.pi (fun j => (hf j).reg), ?_⟩
  filter_upwards [eventually_all.mpr (fun j => (hf j).eventually)] with y h
  rw [pd_pi i (fun j => (h j).diff)]
  exact funext fun j => (h j).eq

@[est]
theorem sum {s : Finset κ} {f d : κ → E → F} (hf : ∀ j ∈ s, PD i (f j) x (d j)) :
    PD i (fun y => ∑ j ∈ s, f j y) x (fun y => ∑ j ∈ s, d j y) := by
  refine ⟨CAt.Rules.sum (fun j hj => (hf j hj).reg), ?_⟩
  filter_upwards [(eventually_all_finset s).mpr (fun j hj => (hf j hj).eventually)] with y h
  rw [pd_sum i (fun j hj => (h j hj).diff)]
  exact Finset.sum_congr rfl fun j hj => (h j hj).eq

end PD

/-! ### Scalar functions -/

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]

theorem PD.scalar [Axes E ι] {i : ι} {f d : E → 𝕜} {g g' : 𝕜 → 𝕜}
    (hf : PD i f x d)
    (hr : CAt 1 (fun y => g (f y)) x)
    (h : ∀ᶠ z in 𝓝 (f x), HasDerivAt g (g' z) z) :
    PD i (fun y => g (f y)) x (fun y => g' (f y) * d y) := by
  refine ⟨hr, ?_⟩
  filter_upwards [hf.eventually, hf.reg.continuousAt.eventually h] with y hy h'
  rw [pd_scalar i h' hy.diff, hy.eq]

namespace CAt.Rules

@[est]
theorem pow {f : E → 𝕜} (hf : CAt k f x) :
    CAt k (fun y => f y ^ n) x := hf.pow n

@[est]
theorem inv {f : E → 𝕜} (hf : CAt k f x) (h : f x ≠ 0) :
    CAt k (fun y => (f y)⁻¹) x := hf.inv h

@[est]
theorem sqrt {f : E → ℝ} (hf : CAt k f x) (h : f x ≠ 0) :
    CAt k (fun y => √(f y)) x := hf.sqrt h

@[est]
theorem log {f : E → ℝ} (hf : CAt k f x) (h : f x ≠ 0) :
    CAt k (fun y => Real.log (f y)) x := hf.log h

@[est]
theorem exp {f : E → ℝ} (hf : CAt k f x) :
    CAt k (fun y => Real.exp (f y)) x := hf.exp

@[est]
theorem sin {f : E → ℝ} (hf : CAt k f x) :
    CAt k (fun y => Real.sin (f y)) x := hf.sin

@[est]
theorem cos {f : E → ℝ} (hf : CAt k f x) :
    CAt k (fun y => Real.cos (f y)) x := hf.cos

@[est]
theorem cexp {f : E → ℂ} (hf : CAt k f x) :
    CAt k (fun y => Complex.exp (f y)) x := hf.cexp

variable {p : ℝ}

@[est]
theorem rpow {f : E → ℝ} (hf : CAt k f x) (h : f x ≠ 0) :
    CAt k (fun y => f y ^ p) x := hf.rpow_const_of_ne h

end CAt.Rules

namespace PD

variable [Axes E ι] {i : ι}

@[est]
theorem pow {f d : E → 𝕜} (hf : PD i f x d) :
    PD i (fun y => f y ^ n) x (fun y => n * f y ^ (n - 1) * d y) :=
  hf.scalar (g := fun z => z ^ n) (g' := fun z => (n : 𝕜) * z ^ (n - 1))
    (CAt.Rules.pow hf.reg) (.of_forall fun z => hasDerivAt_pow n z)

@[est]
theorem inv {f d : E → 𝕜} (hf : PD i f x d) (h : f x ≠ 0) :
    PD i (fun y => (f y)⁻¹) x (fun y => -(f y ^ 2)⁻¹ * d y) :=
  hf.scalar (g := fun z => z⁻¹) (g' := fun z => -(z ^ 2)⁻¹)
    (CAt.Rules.inv hf.reg h) ((eventually_ne_nhds h).mono fun _ hz => hasDerivAt_inv hz)

@[est]
theorem sqrt {f d : E → ℝ} (hf : PD i f x d) (h : f x ≠ 0) :
    PD i (fun y => √(f y)) x (fun y => 1 / (2 * √(f y)) * d y) :=
  hf.scalar (g := fun z => √z) (g' := fun z => 1 / (2 * √z))
    (CAt.Rules.sqrt hf.reg h) ((eventually_ne_nhds h).mono fun _ hz => Real.hasDerivAt_sqrt hz)

@[est]
theorem log {f d : E → ℝ} (hf : PD i f x d) (h : f x ≠ 0) :
    PD i (fun y => Real.log (f y)) x (fun y => (f y)⁻¹ * d y) :=
  hf.scalar (g := fun z => Real.log z) (g' := fun z => z⁻¹)
    (CAt.Rules.log hf.reg h) ((eventually_ne_nhds h).mono fun _ hz => Real.hasDerivAt_log hz)

@[est]
theorem exp {f d : E → ℝ} (hf : PD i f x d) :
    PD i (fun y => Real.exp (f y)) x (fun y => Real.exp (f y) * d y) :=
  hf.scalar (g := fun z => Real.exp z) (g' := fun z => Real.exp z)
    (CAt.Rules.exp hf.reg) (.of_forall fun z => Real.hasDerivAt_exp z)

@[est]
theorem sin {f d : E → ℝ} (hf : PD i f x d) :
    PD i (fun y => Real.sin (f y)) x (fun y => Real.cos (f y) * d y) :=
  hf.scalar (g := fun z => Real.sin z) (g' := fun z => Real.cos z)
    (CAt.Rules.sin hf.reg) (.of_forall fun z => Real.hasDerivAt_sin z)

@[est]
theorem cos {f d : E → ℝ} (hf : PD i f x d) :
    PD i (fun y => Real.cos (f y)) x (fun y => -Real.sin (f y) * d y) :=
  hf.scalar (g := fun z => Real.cos z) (g' := fun z => -Real.sin z)
    (CAt.Rules.cos hf.reg) (.of_forall fun z => Real.hasDerivAt_cos z)

@[est]
theorem cexp {f d : E → ℂ} (hf : PD i f x d) :
    PD i (fun y => Complex.exp (f y)) x (fun y => Complex.exp (f y) * d y) :=
  hf.scalar (g := fun z => Complex.exp z) (g' := fun z => Complex.exp z)
    (CAt.Rules.cexp hf.reg) (.of_forall fun z => Complex.hasDerivAt_exp z)

variable {p : ℝ}

@[est]
theorem rpow {f d : E → ℝ} (hf : PD i f x d) (h : f x ≠ 0) :
    PD i (fun y => f y ^ p) x (fun y => p * f y ^ (p - 1) * d y) :=
  hf.scalar (g := fun z => z ^ p) (g' := fun z => p * z ^ (p - 1))
    (CAt.Rules.rpow hf.reg h)
    ((eventually_ne_nhds h).mono fun _ hz => Real.hasDerivAt_rpow_const (.inl hz))

end PD

@[est]
theorem CAt.Rules.div {f g : E → 𝕜} (h : CAt k (fun y => f y * (g y)⁻¹) x) :
    CAt k (fun y => f y / g y) x := by simpa only [div_eq_mul_inv] using h

@[est]
theorem PD.div_rule [Axes E ι] {i : ι} {f g d : E → 𝕜}
    (h : PD i (fun y => f y * (g y)⁻¹) x d) :
    PD i (fun y => f y / g y) x d := by simpa only [div_eq_mul_inv] using h

/-! ### More operations -/

namespace CAt.Rules

@[est]
theorem xtail {f : E → X (n+1)} (hf : CAt k f x) :
    CAt k (fun y => X.tail (f y)) x :=
  hf.clm (X.tailL n)

@[est]
theorem ofReal {f : E → ℝ} (hf : CAt k f x) :
    CAt k (fun y => ((f y : ℝ) : ℂ)) x :=
  hf.clm Complex.ofRealCLM

@[est]
theorem re {f : E → ℂ} (hf : CAt k f x) :
    CAt k (fun y => (f y).re) x :=
  hf.clm Complex.reCLM

@[est]
theorem im {f : E → ℂ} (hf : CAt k f x) :
    CAt k (fun y => (f y).im) x :=
  hf.clm Complex.imCLM

end CAt.Rules

namespace PD

variable [Axes E ι] {i : ι}

@[est]
theorem xtail {f d : E → X (n+1)} (hf : PD i f x d) :
    PD i (fun y => X.tail (f y)) x (fun y => X.tail (d y)) :=
  hf.clm (X.tailL n)

@[est]
theorem ofReal {f d : E → ℝ} (hf : PD i f x d) :
    PD i (fun y => ((f y : ℝ) : ℂ)) x (fun y => ((d y : ℝ) : ℂ)) :=
  hf.clm Complex.ofRealCLM

@[est]
theorem re {f d : E → ℂ} (hf : PD i f x d) :
    PD i (fun y => (f y).re) x (fun y => (d y).re) :=
  hf.clm Complex.reCLM

@[est]
theorem im {f d : E → ℂ} (hf : PD i f x d) :
    PD i (fun y => (f y).im) x (fun y => (d y).im) :=
  hf.clm Complex.imCLM

end PD

namespace CAt.Rules

@[est]
theorem xcons {f : E → ℝ} {g : E → X n} (hf : CAt k f x) (hg : CAt k g x) :
    CAt k (fun y => X.cons (f y) (g y)) x :=
  lie (L := X.consEquiv n) (prod hf hg)

variable [Fintype κ] {f g : E → κ → ℝ}

@[est]
theorem dot (hf : CAt k f x) (hg : CAt k g x) :
    CAt k (fun y => f y ⬝ᵥ g y) x :=
  contDiff_dot.contDiffAt.comp x (prod hf hg)

@[est 1200]
theorem len_sq (hf : CAt k f x) :
    CAt k (fun y => len (f y)^2) x :=
  contDiff_len_sq.contDiffAt.comp x hf

@[est]
theorem lenAt (hf : CAt k f x) (h : f x ≠ 0) :
    CAt k (fun y => len (f y)) x :=
  (contDiffAt_len h).comp x hf

end CAt.Rules

namespace PD

variable [Axes E ι] {i : ι}

@[est]
theorem xcons {f d : E → ℝ} {g e : E → X n} (hf : PD i f x d) (hg : PD i g x e) :
    PD i (fun y => X.cons (f y) (g y)) x (fun y => X.cons (d y) (e y)) :=
  lie (L := X.consEquiv n) (prod hf hg)

variable [Fintype κ] {f d g e : E → κ → ℝ}

@[est]
theorem dot (hf : PD i f x d) (hg : PD i g x e) :
    PD i (fun y => f y ⬝ᵥ g y) x (fun y => d y ⬝ᵥ g y + f y ⬝ᵥ e y) := by
  refine ⟨CAt.Rules.dot hf.reg hg.reg, ?_⟩
  filter_upwards [hf.eventually, hg.eventually] with y a b
  rw [← a.eq, ← b.eq, add_comm]
  exact fderiv_dot a.diff b.diff _

@[est 1200]
theorem len_sq (hf : PD i f x d) :
    PD i (fun y => len (f y)^2) x (fun y => 2 * (f y ⬝ᵥ d y)) := by
  refine ⟨CAt.Rules.len_sq hf.reg, ?_⟩
  filter_upwards [hf.eventually] with y a
  rw [← a.eq]
  exact fderiv_len_sq_comp a.diff _

@[est]
theorem lenAt (hf : PD i f x d) (h : f x ≠ 0) :
    PD i (fun y => len (f y)) x (fun y => (f y ⬝ᵥ d y) / len (f y)) := by
  refine ⟨CAt.Rules.lenAt hf.reg h, ?_⟩
  filter_upwards [hf.eventually, hf.reg.continuousAt.eventually_ne h] with y a hy
  rw [← a.eq]
  exact fderiv_len_comp a.diff hy _

end PD

section
variable {p : Prop} [Decidable p]

@[est]
theorem CAt.Rules.ite (hf : p → CAt k f x) (hg : ¬p → CAt k g x) :
    CAt k (fun y => if p then f y else g y) x := by
  by_cases h : p
  · simpa only [ite_eq_left h] using hf h
  · simpa only [ite_eq_right h] using hg h

@[est]
theorem PD.ite [Axes E ι] {i : ι} {d e : E → F} (hf : p → PD i f x d) (hg : ¬p → PD i g x e) :
    PD i (fun y => if p then f y else g y) x (fun y => if p then d y else e y) := by
  by_cases h : p
  · simpa only [ite_eq_left h] using hf h
  · simpa only [ite_eq_right h] using hg h

end

namespace PD
variable [Axes E ι] {i : ι}
variable {A : Type} [NormedRing A] [NormedAlgebra ℝ A]

@[est 1200]
theorem const_mul {f d : E → A} {a : A} (hf : PD i f x d) :
    PD i (fun y => a * f y) x (fun y => a * d y) := by
  simpa only [zero_mul, zero_add] using (const a).mul hf

@[est 1200]
theorem mul_const {f d : E → A} {a : A} (hf : PD i f x d) :
    PD i (fun y => f y * a) x (fun y => d y * a) := by
  simpa only [mul_zero, add_zero] using hf.mul (const a)

variable [Module A F] [IsBoundedSMul A F] [IsScalarTower ℝ A F]

@[est 1200]
theorem const_smul {d : E → F} {a : A} (hf : PD i f x d) :
    PD i (fun y => a • f y) x (fun y => a • d y) := by
  simpa only [zero_smul, zero_add] using (const a).smul hf

@[est 1200]
theorem smul_const {f d : E → A} {a : F} (hf : PD i f x d) :
    PD i (fun y => f y • a) x (fun y => d y • a) := by
  simpa only [smul_zero, add_zero] using hf.smul (const a)

end PD

@[est]
theorem CAt.Rules.id_apply (hf : CAt k f x) : CAt k (fun y => _root_.id (f y)) x := hf

@[est]
theorem PD.id_apply [Axes E ι] {i : ι} {d : E → F} (hf : PD i f x d) :
    PD i (fun y => _root_.id (f y)) x d := hf

end

/-! ### Tactic -/

meta section
namespace PDiff
open Lean Meta Elab Tactic

/-- Expand a saturated partial derivative once. -/
def expand? (e : Expr) : MetaM (Option Simp.Result) := do
  let #[E, F, idx, ge, se, gf, sf, axes, i, f, x] := e.getAppArgs | return none
  let d ← mkFreshExprMVar (← mkArrow E F)
  let h ← mkFreshExprSyntheticOpaqueMVar (mkAppN (mkConst ``PD)
    #[E, F, ge, se, gf, sf, idx, axes, i, f, x, d])
  let _ ← Est.run h.mvarId!
  let d ← instantiateMVars d
  if d.hasExprMVar then
    throwError "pdiff: derivative not fully determined: {d}"
  let r := (mkApp d x).headBeta
  -- A leaf doesn't count as progress; discard its smoothness obligations.
  if ← withImplicit <| isDefEq e r then return none
  let proof := mkAppN (mkConst ``PD.eq) #[E, F, ge, se, gf, sf, idx, x, f, axes, i, d, h]
  return some { expr := r, proof? := proof }

-- Top-down. Match `pd i f x` (11 args); can have more args for function-valued fields.

def visit : Simp.Simproc := fun e => do
  unless e.isAppOf ``pd || e.isAppOf ``pds do return .continue
  let args := e.getAppArgs
  if args.size < 11 then return .done { expr := e }
  if e.isAppOf ``pd then
    if let some r ← expand? (mkAppN e.getAppFn (args.take 11)) then
      return .visit (← r.addExtraArgs (args.extract 11))
  -- Leaf: do not descend under the differentiated function.
  return .done (← Simp.congrArgs { expr := mkAppN e.getAppFn (args.take 10) } (args.extract 10))

def expand (e : Expr) : MetaM Simp.Result := do
  let ctx ← Simp.mkContext { contextual := true }
  let (r, _) ← Simp.main e ctx (methods := {
    pre := visit
    wellBehavedDischarge := false
  })
  -- Only report progress if we have an actual rewrite.
  if r.proof?.isNone then return { expr := e }
  return { r with expr := ← Core.betaReduce r.expr }

-- Try to merge identical obligations (common subexpressions, regularity, etc.).

def dedup (goals : Array MVarId) : MetaM (Array MVarId) := do
  let mut out := #[]
  let mut seen : Std.HashMap Expr MVarId := {}
  for g in goals do
    let type ← instantiateMVars (← g.getType)
    if let some g' := seen[type]? then
      if (← g'.getDecl).lctx.isSubPrefixOf (← g.getDecl).lctx then
        if ← g.withContext (g.checkedAssign (mkMVar g')) then continue
    seen := seen.insert type g
    out := out.push g
  return out

def run (side : TacticM Unit) (loc : Location) : TacticM Unit := focus do
  let g ← getMainGoal
  let old ← getMCtx
  Mathlib.Tactic.transformAtLocation (fun e _ => expand e) "pdiff" loc
  let gs ← getGoals
  -- We may have done work e.g. at leaves that was subsequently discarded;
  -- just offer goals we see used in the proof term. As usual assumes rules
  -- resolve data args rather than leaving dependent goals.
  let extra := (← getMVarsNoDelayed (mkMVar g)).filter fun id =>
    !gs.contains id && !old.decls.contains id
  setGoals (← dedup extra).toList
  side
  setGoals (gs ++ (← getGoals))

end PDiff
end

attribute [est_unfold] StableAttractors.COn

macro_rules
  | `(tactic| est_side) => `(tactic| enat_omega)

namespace PD

open Lean Elab Tactic in
/-- Expand `pd` expressions, using `est` to check smoothness.
Leaves side goals. Intended for goals without metavariables. -/
scoped elab "pdiff" loc:(Lean.Parser.Tactic.location)? : tactic => do
  let side ← `(tactic| all_goals try first | est_basic | enat_omega)
  StableAttractors.PDiff.run (evalTactic side) ((loc.map expandLocation).getD (.targets #[] true))

end PD

open scoped PD

example {d : ℕ} {f : X d → X d} {g : X d → ℝ} {x : X d}
    (hf : CAt 2 f x) (hg : CAt 2 g (f x)) (i : Fin d) :
    CAt 1 (pd i (fun y => g (f y))) x := by est

example {d : ℕ} {f : X d → X d} {x : X d}
    (hf : CAt 2 f x) (i j : Fin d) :
    pd i (fun y => ∑ k, pd j (fun z => f z k) y) x =
      ∑ k, pd i (pd j f) x k := by
  pdiff
  rfl

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
