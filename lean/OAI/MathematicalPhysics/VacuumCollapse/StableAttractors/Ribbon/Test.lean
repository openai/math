module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSym
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.TubeSpan
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.ThirdWedgeTime

/-!
# Testing ribbon bounds

Coordinates `x : X 4` on the tube are ordered u, transverse, t. All functions total.
Sharp carrier, edge and slow estimates use squarefree parameter derivatives with
a time envelope for each parameter. Parameters denoted `p : ℋ E` with `[Axes E ι]`;
`Test ι` bundles the tube span, cap under consideration, terminal time,
scale and time envelopes used in such estimates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon

set_option autoImplicit false

@[expose] public noncomputable section

namespace Span
variable (s : Span)

/-- The two transverse scales of ERibbon.2. -/
def cap (R W : ℝ) (x : X 4) : X 4 :=
  ixt R (fun i => min s.ℓ⁻¹ (W / s.ti (x 3) i)) R

/-- Edge transverse rate. -/
def W (R : ℝ) (x : X 4) : ℝ :=
  max R (s.B / (s.B * s.ℓ + ‖xx x‖))

abbrev slow (R : ℝ) (x : X 4) := s.cap R R x
abbrev edge (R : ℝ) (x : X 4) := s.cap R (s.W R x) x

/-- Carrier cap. Transverse cost ℓ⁻¹. -/
def core (R : ℝ) : X 4 := ixt R (fun _ => s.ℓ⁻¹) R

/-- Localization to label shutter and a coarse transverse neighborhood. -/
def rc (x : X 4) : ℝ :=
  (1 + s.R0 ^ (0.25 : ℝ) * (max (|x 0| - s.r) 0 + ‖xx x‖))⁻¹

/-- Transverse localization to the carrier core; use together with rc. -/
def rh (x : X 4) : ℝ :=
  (1 + ‖xx x‖ / (s.B * s.ℓ))⁻¹

end Span

/-- Testing regime for all plots in a given parameter space. -/
structure Test (ι : Type) where
  K : Scale
  s : ℋ Span
  /-- Working cap ≥ R0. -/
  R : ℋ ℝ
  hi : ℋ ℝ
  /-- Optional amplitude taper in label (often constant one). -/
  taper : ℋ (ℝ → ℝ)
  /-- Cost of parameter derivatives at time t. -/
  w : ℋ (ℝ → ι → ℝ)

namespace Test

variable {ι : Type} (T : Test ι)

structure Valid : Prop where
  good : GoodSpan T.K T.s T.R
  hi_lo : Ev (T.s.lo + 1 ≤ T.hi)
  hi_d : T.K.Bd 0 (T.s.d T.hi)
  taper_mag : Ev (∀ u, T.s.ℓ ^ 1000 ≤ T.taper u ∧ T.taper u ≤ 1)
  taper_near (u v : ℋ ℝ) (h : Ev (|u - v| ≤ T.s.R0 ^ (-0.5 : ℝ))) :
    T.K.g.Dom (T.taper u) (T.taper v)
  env (i : ι) : T.K.g.StepEnv (fun t => T.w t i)

/-- Times under consideration; allow a shrinking future buffer. -/
abbrev At (t : ℋ ℝ) : Prop := InTime T.s T.hi t

abbrev In (x : ℋ (X 4)) : Prop := InTube T.s T.hi x

variable {E F Y κ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Axes Y κ]

/-- Jet bound for plots (families in a parameter space) at `p`, with parameter costs at time t. -/
abbrev J (p : ℋ E) (f : ℋ (E → Y → F)) (x : ℋ Y) (t : ℋ ℝ) (c : ℋ (κ → ℝ))
    (size : ℋ ℝ) : Prop :=
  T.K.g.Sym ⊤ (fun z : E × Y => f z.1 z.2) (p, x) (Sum.elim (T.w t) c) size Mask.simple.left

/-- Extra phase axis last, of cost one. -/
abbrev ang {κ : Type} (c : κ → ℝ) : κ ⊕ Unit → ℝ :=
  Sum.elim c (fun _ => 1)

/-- Carrier field estimate, on the circle. Periodicity required separately. -/
def H (p : ℋ E) (f : ℋ (E → X 4 × ℝ → F)) (size : ℋ (X 4 → ℝ)) : Prop :=
  ∀ x : ℋ (X 4), T.In x → ∀ (ψ : ℋ ℝ) (j : ℕ),
    T.J p f (x, ψ) (x 3) (ang (T.s.core T.R)) (size x * (T.s.rc x * T.s.rh x) ^ j)

/-- Carrier field estimate (e.g. a single mode). -/
def Mode (p : ℋ E) (f : ℋ (E → X 4 → F)) (size : ℋ (X 4 → ℝ)) : Prop :=
  ∀ x : ℋ (X 4), T.In x → ∀ j : ℕ,
    T.J p f x (x 3) (T.s.core T.R) (size x * (T.s.rc x * T.s.rh x) ^ j)

/-- Edge field estimate. -/
def Edg (p : ℋ E) (f : ℋ (E → X 4 → F)) (size : ℋ (X 4 → ℝ)) : Prop :=
  ∀ x : ℋ (X 4), T.In x → ∀ j : ℕ,
    T.J p f x (x 3) (T.s.edge T.R x) (size x * T.s.rc x ^ j)

/-- Slow field estimate with coarse localization. -/
def Slow (p : ℋ E) (f : ℋ (E → X 4 → F)) (size : ℋ (X 4 → ℝ)) : Prop :=
  ∀ x : ℋ (X 4), T.In x → ∀ j : ℕ,
    T.J p f x (x 3) (T.s.slow T.R x) (size x * T.s.rc x ^ j)

-- Boundary carrier profiles. `Fin.init` drops time; `Fin.snoc` appends it.

/-- Carrier estimate on a time slice (e.g. a single mode). -/
def Bdry (p : ℋ E) (f : ℋ (E → X 3 → F)) (t : ℋ ℝ) (size : ℋ (X 4 → ℝ)) : Prop :=
  ∀ y : ℋ (X 3), Ev (T.s.Cross (Fin.snoc y t)) → ∀ j : ℕ,
    T.J p f y t (Fin.init (T.s.core T.R))
      (let x := Fin.snoc y t; size x * (T.s.rc x * T.s.rh x) ^ j)

/-- Carrier estimate on a time slice, with phase variable. -/
def BdryAng (p : ℋ E) (f : ℋ (E → X 3 × ℝ → F)) (t : ℋ ℝ) (size : ℋ (X 4 → ℝ)) : Prop :=
  ∀ y : ℋ (X 3), Ev (T.s.Cross (Fin.snoc y t)) → ∀ (ψ : ℋ ℝ) (j : ℕ),
    T.J p f (y, ψ) t (ang (Fin.init (T.s.core T.R)))
      (let x := Fin.snoc y t; size x * (T.s.rc x * T.s.rh x) ^ j)

end Test

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon
