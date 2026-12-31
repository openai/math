module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.Data
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Phase

/-!
# Calibrated Hamiltonians (§§CF.4–CG–CH.2)

While computing successive polynomial Hamiltonians, we estimate them
and keep track of their response to exterior tides. This file gives
definitions, in particular the classes `Unitless` (for dimensionless
coefficients) and `Pure` (for base Hamiltonians), and linear calibration
conditions on top of these classes.

Rather than expanding in λ (with bounds on each harmonic through some
order and then also a bound on the full function), here we directly use
an **exact** representation, for each m:
`comparison + extreme term for m + tail avoiding that extreme`.
The tail itself is decomposed by charges with analytic estimates.
Thus everything is in the one algebra with its actual Poisson bracket.
The content is much the same: in particular a coefficient at positive
extreme charge in a product still comes from just **one** nonsymmetric
factor.

All powers are relative to `X = L ^ A`. Towards the end we give a
single weight criterion on polynomial Hamiltonians with excellent
closure properties; weight also controls the field size.
-/

open scoped OAI.MathematicalPhysics.NewtonianGravity.FastNormed
    OAI.MathematicalPhysics.NewtonianGravity.Three.FastCore

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three
open Filter Asymptotics

/-- Offset-polynomial Hamiltonians over the normalized base. -/
abbrev NHam (D : Dim) {ι : Type} (l : Filter ι) := PolyHam D.d (NGerm D l ℝ)

abbrev Dim.phaseDom (D : Dim) : Set D.NPhase := ph D.nbDom D.d

namespace AGerm

variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {R : Type} [NormedCommRing R] [NormedAlgebra ℝ R] {d : ADom ι E}

open Classical in
/-- Promote to unit (with default 1). -/
@[no_expose] def unit (a : AGerm d R) : (AGerm d R)ˣ :=
  if h : IsUnit a then h.unit else 1

theorem val_unit_of_isUnit {a : AGerm d R} (ha : IsUnit a) : (a.unit : AGerm d R) = a := by
  rw [unit, dite_eq_left ha]
  rfl

end AGerm

namespace Cal

variable {ι κ : Type} {l : Filter ι} {u : Filter κ} {ρ : κ → ι}

/-- Small discrepancy on target scale `w`. Analytic O and little-o at
each center. -/
structure Close {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (w : ι → ℝ) (a : LGerm l S F) : Prop where
  bound : GEst w a
  little : ∀ x ∈ S, (fun i => a.rep i x) =o[l] w

/-- Calibration reference data at fixed hierarchy exponents. Common to the ticks.
The Alpha variables are the *normalized* offsets for spin and the two masses. -/
structure Model (D : Dim) (l : Filter ι) extends Scale l where
  nb : ι → NBScale D
  /-- Reference offset radius, comparable to the offset scale s. -/
  rad : ι → ℝ
  /-- Offset action unit in units s_c. -/
  action : ι → Alpha → ℝ
  /-- Target comparison propagation from the long excursion. -/
  omega : ι → ℝ
  /-- Target positive extreme amplitude (not the exterior moment). -/
  moment : ℕ → ι → ℂ
  /-- Normalized translation response; compare (CH2). -/
  V : ι → Alpha →L[ℝ] D.Z
  t : ι → ℝ
  valid : NBScale.Valid nb l
  dq_upper : (fun i => (nb i).dq) =O[l] toScale.w (-10)
  dq_lower : toScale.w (-10) =O[l] (fun i => (nb i).dq)
  ell_upper : (fun i => (nb i).ell) =O[l] toScale.w (-1.001)
  ell_lower : toScale.w (-1.001) =O[l] (fun i => (nb i).ell)
  rad_pos : ∀ᶠ i in l, 0 < rad i
  rad_upper : rad =O[l] toScale.w (-0.99995)
  rad_lower : toScale.w (-1.00005) =O[l] rad
  action_est (x : Alpha) : AEst l (fun _ => x) 1 action (rad ^ 2)
  action_pos (x : Alpha) : ∀ᶠ i in l, 0 < action i x
  action_lower (x : Alpha) : (rad ^ 2) =O[l] (fun i => action i x)
  omega_upper : omega =O[l] toScale.w 0.0001
  omega_lower : (1 : ι → ℝ) =O[l] omega
  moment_upper : ∀ {m}, D.Required m → moment m =O[l] toScale.w 0.0001
  moment_lower : ∀ {m}, D.Required m → (1 : ι → ℝ) =O[l] moment m
  V_upper : V =O[l] toScale.w (-0.001)
  V_lower : ∀ᶠ i in l, ∀ x, ‖x‖ ≤ toScale.w 0.00102 i * ‖V i x‖
  V_column : ∀ᶠ i in l, V i (1, 0) = Pi.single D.firstAxis (t i)
  t_lower : toScale.w (-0.001) =O[l] t

namespace Model

variable {D : Dim} (M : Model D l)

abbrev scale := M.toScale

abbrev tensor := M.valid.tensor

/-- Target yaw size. -/
def sigma : ι → ℝ := M.w (-0.99)

/-- Comparison propagation. -/
def duration (g : AlphaGerm l ℝ) : AlphaGerm l ℝ :=
  M.valid.j * M.valid.delta g - g

/-- Reference data is pointwise; reindexing composes definitionally. -/
def reindex (h : Tendsto ρ u l) : Model D u where
  toScale := M.scale.reindex h
  nb := M.nb ∘ ρ
  rad := M.rad ∘ ρ
  action := M.action ∘ ρ
  omega := M.omega ∘ ρ
  moment m := M.moment m ∘ ρ
  V := M.V ∘ ρ
  t := M.t ∘ ρ
  valid := M.valid.reindex h
  dq_upper := M.dq_upper.comp_tendsto h
  dq_lower := M.dq_lower.comp_tendsto h
  ell_upper := M.ell_upper.comp_tendsto h
  ell_lower := M.ell_lower.comp_tendsto h
  rad_upper := M.rad_upper.comp_tendsto h
  rad_lower := M.rad_lower.comp_tendsto h
  omega_upper := M.omega_upper.comp_tendsto h
  omega_lower := M.omega_lower.comp_tendsto h
  V_upper := M.V_upper.comp_tendsto h
  t_lower := M.t_lower.comp_tendsto h
  rad_pos := h.eventually M.rad_pos
  action_est x := by
    obtain ⟨hp, d, hd, C, hC, h'⟩ := M.action_est x
    exact ⟨h.eventually hp, d, hd, C, hC, h.eventually h'⟩
  action_pos x := h.eventually (M.action_pos x)
  action_lower x := (M.action_lower x).comp_tendsto h
  moment_upper hm := (M.moment_upper hm).comp_tendsto h
  moment_lower hm := (M.moment_lower hm).comp_tendsto h
  V_lower := h.eventually M.V_lower
  V_column := h.eventually M.V_column

theorem reindex_id : M.reindex tendsto_id = M := rfl

theorem reindex_comp {ν : Type} {v : Filter ν} {σ : ν → κ} (h : Tendsto ρ u l)
    (k : Tendsto σ v u) :
    (M.reindex h).reindex k = M.reindex (h.comp k) := rfl

/-- Common data widened over varying fibers J. -/
def wide (J : ι → Type) : Model D (widen l J) :=
  M.reindex tendsto_widen_fst

def sFun (i : ι) (x : D.NB) : ℝ :=
  Real.sqrt ((M.nb i).sc x * M.action i x.alpha)

/-- Offset scale unit. -/
def s : (NGerm D l ℝ)ˣ :=
  (AGerm.safe M.sFun).unit

/-- Offset action unit `s²`, divided by `s_c`. -/
def actionGerm : (AlphaGerm l ℝ)ˣ :=
  (AGerm.safe M.action).unit

/-- Linear translation target in one component. -/
def probe (a : Axis D.d) : AlphaGerm l ℝ :=
  AGerm.safe fun i x => M.V i x a

/-! ## Charged tails -/

open AGerm (ofReal)

/-- Tail at the m-th harmonic. Charges bounded by k−1 at power k, and no
term at the positive extreme charge m for k=m+1. Powers at and beyond the
cutoff are unrestricted. Also used with m=0 to express the charge bound alone.

Pieces aren't necessarily Taylor monomials: the coefficients can depend
on q, which is yaw invariant.

When `sharp`, also exclude charge zero at power 3. This will pay off
when filtering for a high moment using a limited number of Lie derivatives
(§CI). -/
inductive Tail (sharp : Prop) (p : ℝ) (m : ℕ) : NGerm D l ℂ → Prop
  | zero : Tail sharp p m 0
  | add {f g} : Tail sharp p m f → Tail sharp p m g → Tail sharp p m (f + g)
  | low {k : ℕ} {j : ℤ} {t} :
      3 ≤ k → k < D.maxMoment + 3 →
      |j| < (k : ℤ) → (k = m + 1 → j ≠ (m : ℤ)) →
      (sharp → k = 3 → j ≠ 0) →
      NB.Charge j t → Est M.scale p t →
      Tail sharp p m (ofReal NB.q ^ k * t)
  | high {t} : Est M.scale p t →
      Tail sharp p m (ofReal NB.q ^ (D.maxMoment + 3) * t)

/-- Extreme term of positive charge. -/
def edge (m : ℕ) (b : AlphaGerm l ℂ) : NGerm D l ℂ :=
  ofReal M.valid.lam ^ (m + 1) * (NB.moment m * NB.lift D b)

/-- Controlled dimensionless expansion. Three powers control respectively:
* the comparison scalar;
* its j-derivative;
* extreme amplitude (the tail gets an additional −22 in q units).

This stratified estimate is set up in particular for taking Poisson brackets:
a comparison Hamiltonian differentiates via its j-derivative (and, in
the pure base case, a slower propagation term). -/
structure Info (p d a : ℝ) (f : NGerm D l ℝ)
    (g : AlphaGerm l ℝ) (b : ℕ → AlphaGerm l ℂ) : Prop where
  invariant : NB.Invariant 0 f
  cmp : Est M.scale p g
  delta : Est M.scale d (M.valid.delta g)
  amp : ∀ {m}, D.Required m → Est M.scale a (b m)
  tail : ∀ {m}, D.Required m →
    M.Tail False (a - 22) m (ofReal (f - NB.lift D g) - M.edge m (b m))

/-- Expansion for a dimensionless coefficient of size p. -/
abbrev CoeffInfo (p : ℝ) :=
  M.Info p (p + 1.001) (p + 1.975)

/-- Class of dimensionless coefficients. -/
def Unitless (p : ℝ) (f : NGerm D l ℝ) : Prop :=
  ∃ g b, M.CoeffInfo p f g b

/-- Expansion for a base Hamiltonian H after removal of `s_c`. Requires
the stronger estimate on j-derivative as well as on amplitude. -/
abbrev BaseInfo (p : ℝ) (H : NGerm D l ℝ) :=
  M.Info p (p - 0.99) p (M.valid.scInv * H)

/-- Pure base Hamiltonian class. -/
def Pure (p : ℝ) (H : NGerm D l ℝ) : Prop :=
  ∃ g b, M.BaseInfo p H g b

/-- Leading calibrated amplitudes. Separate counts for the comparison and
the tide, so we can add terms originating in different parts of a trail. -/
structure Fits (c d : ι → ℝ) (g : AlphaGerm l ℝ) (b : ℕ → AlphaGerm l ℂ) : Prop where
  yaw : Close M.sigma
    (M.valid.delta g - AGerm.const (c * M.sigma))
  clock : Close M.omega
    (M.duration g - AGerm.const (c * M.omega))
  moment : ∀ {m}, D.Required m →
    Close (fun i => ‖M.moment m i‖)
      (b m - AGerm.const (d • M.moment m))

def Aligned (c d : ι → ℝ) (H : NGerm D l ℝ) : Prop :=
  ∃ g b, M.BaseInfo 0.0001 H g b ∧ M.Fits c d g b

/-- Calibrated base Hamiltonian to relative count c. In particular at c=1
the yaw, duration and positive extreme coefficients are asymptotically
their nonvanishing reference values. -/
abbrev Calibrated (c : ι → ℝ) := M.Aligned c c

/-- Translation marker `ω(a,z)` at normalized offset z. -/
def marker (z : D.Z) : NGerm D l ℝ :=
  AGerm.safe (fun i (x : D.NB) => Pairs.bracket (M.V i x.alpha) z)

/-- Calibration quality. Counts c and d are for comparison calibration
(yaw, duration and translation marker) and positive extreme moment
respectively.

This can be applied after multiplying by the number of slots, with counts
also multiplied. This stronger condition allows adding the estimates for
the whole trail without losses. -/
structure Quality (c d : ι → ℝ) (u : D.Z → NGerm D l ℝ) : Prop where
  base : M.Aligned c d (u 0)
  offset (z : D.Z) : M.Unitless (-0.0013)
    ((M.s⁻¹.val ^ 2) * (u z - u 0) - AGerm.const c * marker M z)

/-! ## Offset polynomial Hamiltonians -/

open PolyHam

/-- The vector field of a polynomial Hamiltonian. -/
abbrev field : NHam D l →ₗ[ℝ] LGerm l D.phaseDom D.NPhase :=
  PolyHam.fieldPh M.tensor M.s

/-- Positive-degree normalized coefficients. -/
def Offsets (p : ℝ) (H : NHam D l) : Prop :=
  ∀ m : Index D.d, m ≠ 0 → M.Unitless p (ncoeff M.s m H)

/-- Weight criterion at exponent p. In particular implies that the
normalized field has size at most p. The criterion is closed under
brackets, adding exponents. -/
structure Weight (p : ℝ) (H : NHam D l) : Prop where
  base : M.Pure (p + 0.0011) (H.coeff 0)
  offsets : M.Offsets p H

/-- Calibrated tick log at relative count c; implies weight −0.001.
Used in particular at c=1 with Hamiltonians normalized by the number
of bottom ticks. -/
structure Tick (c : ι → ℝ) (H : NHam D l) : Prop where
  cal : M.Calibrated c (H.coeff 0)
  offsets : M.Offsets (-0.001) H

/-- Translation component encoded by the linear coefficient on
the conjugate axis. -/
def component (a : Axis D.d) (H : NHam D l) : NGerm D l ℝ :=
  (Axis.sign a.swap : ℝ) • ncoeff M.s (Finsupp.single a.swap 1) H

/-- Additional precision for the blanks. -/
def Mark (c : ι → ℝ) (H : NHam D l) : Prop :=
  ∀ a, M.Unitless (-0.0013) (M.component a H - AGerm.const c * NB.lift D (M.probe a))

end Model
end Cal
end OAI.MathematicalPhysics.NewtonianGravity.Three
