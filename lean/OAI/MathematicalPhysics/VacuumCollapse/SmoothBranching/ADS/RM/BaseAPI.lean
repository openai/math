module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.BaseDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsErgoAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyRotation
public import OAI.MathematicalPhysics.VacuumCollapse.Extensions.Matrix

/-!
# Cylinder estimates: base API

Public interface (contract `BaseAPI`) for Fourier analysis, representation,
Sobolev norms, and basic operators on ℝ × S³ with periodic time. This is
background for the cylinder calculus of ADS chapters X,Y. Here we give
classical formulations with estimates uniform in the period (≥ 2π).

Conventions are in Base.Frequencies and Base.Defs. There is a spatial-only
version of much of the theory, with parallel lemma names.

Highlights:
* `CRep u f`: the periodic function `f` represents the array `u` (L² sense).
  Available for `toFn u` when `Fits 1 u`. `CRep.toFn_at` identifies
  `toFn u` even pointwise at points of continuity of the representative.
* Exact one-step energy identities (`Energy`, `energy_full`,
  `energy_frameOp`) with arbitrary shell-constant weights.
* `coeff_Ederiv`, `Ederiv_toFn`, `ball_full_coeff`, `cm_toFn`,
  `norm_toFn_scaled`: physical-space equivalence with L² derivative bounds,
  synthesis at high regularity, scaled embedding.
* `matrixOp_coeff` and `CRep.mat`: physical action; likewise for
  `scalarOp`, `barOp`, `mirrorOp`, `oppositeOp`, `shiftOp`.
* `mbd_matrixOp_full`: Sobolev bounds at real exponents.
  `TempJet` handles rough multipliers on temporal Sobolev spaces.
* `fiberOp`, `fiberBlock`: operator algebra in temporal frequency.
* Signed involutions and criteria to conjugate matrices/products.
* Band structure of coordinates and polynomials.

Use assumptions `[BaseAPI]` (not the component classes). Matrix norms in this
file are entrywise sup; see also `sb_fix_matrix`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open Micro MeasureTheory Set Filter
open scoped ContDiff Real ComplexConjugate
open scoped Matrix Matrix.Norms.Elementwise
sb_fix_matrix

open S3 (psi deg)

/-! ## Periodicity and one-cell integrals -/

/-- Cylinder volume over the cell starting at time `s`. -/
def cellVol [Period] (s : ℝ) : Measure ESU :=
  volESU.restrict (Ioc s (s + Period.len) ×ˢ univ)

theorem cylVol_eq [Period] :
    cylVol = volESU.restrict (Ioc 0 Period.len ×ˢ univ) := by
  rw [volESU, ← Measure.prod_restrict, Measure.restrict_univ]
  rfl

@[simp] theorem cellVol_zero [Period] : cellVol 0 = cylVol := by
  rw [cellVol, zero_add, cylVol_eq]

theorem cylVol_le [Period] : cylVol ≤ volESU := by
  rw [cylVol_eq]
  exact Measure.restrict_le_self

class Base.Periodic : Prop where
  memLp_cylVol {E : Type} [Period] [NormedAddCommGroup E] {f : ESU → E}
    (hc : Continuous f) {p : ENNReal} : MemLp f p cylVol
  exists_bound {E : Type} [Period] [NormedAddCommGroup E] {f : ESU → E}
    (hf : Per f) (hc : Continuous f) : ∃ C, ∀ x, ‖f x‖ ≤ C
  measurable_ae {E : Type} [Period] [NormedAddCommGroup E] {f : ESU → E}
    (hf : Per f) (h : AEStronglyMeasurable f cylVol) :
      AEStronglyMeasurable f volESU
  memLp_cell {E : Type} [Period] [NormedAddCommGroup E] {f : ESU → E}
    (hf : Per f) {p} (h : MemLp f p cylVol) (s : ℝ) :
      MemLp f p (cellVol s)
  memLp_shift {E : Type} [Period] [NormedAddCommGroup E] {f : ESU → E}
    (hf : Per f) {p} (h : MemLp f p cylVol) (s : ℝ) :
      MemLp (fun x => f (ESU.shift s x)) p cylVol
  memLp_compact {E : Type} [Period] [NormedAddCommGroup E] {f : ESU → E}
    (hf : Per f) {p} (h : MemLp f p cylVol) {K} (hc : IsCompact K) :
      MemLp f p (volESU.restrict K)
  integral_cell {E : Type} [Period] [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ESU → E}
    (hf : Per f) (h : Integrable f cylVol) (s : ℝ) :
      (∫ x, f x ∂(cellVol s)) = ∫ x, f x ∂cylVol
  integral_shift {E : Type} [Period] [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ESU → E}
    (hf : Per f) (h : Integrable f cylVol) (s : ℝ) :
      (∫ x, f (ESU.shift s x) ∂cylVol) = ∫ x, f x ∂cylVol
  ederiv {E : Type} [Period] [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ESU → E}
    (hf : Per f) (hc : Cm ESU 1 f) (i) :
      Per (Ederiv i f)
  ederivs {E : Type} [Period] [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ESU → E}
    (hf : Per f) (l : List (Fin 4)) (hc : Cm ESU l.length f) :
      Per (Ederivs l f)

  shift [Period] {E : Type} {f : ESU → E} (hf : Per f) (s : ℝ) : Per (fun x => f (ESU.shift s x))
  wrap [Period] {E : Type} {f : ESU → E} (hf : Per f) (x) : f (cylWrap x) = f x
  ae [Period] {P : ESU → Prop} (hp : Per P) (h : ∀ᵐ x ∂cylVol, P x) :
      ∀ᵐ x ∂volESU, P x
  mp_cylWrap [Period] (s) : MeasurePreserving cylWrap (cellVol s) cylVol
  mp_shift_cell [Period] (s) : MeasurePreserving (ESU.shift s) cylVol (cellVol s)
  cylWrap_ae [Period] : cylWrap =ᵐ[cylVol] id

export Base.Periodic (memLp_cylVol mp_cylWrap mp_shift_cell cylWrap_ae)

namespace Per
export Base.Periodic (exists_bound measurable_ae memLp_cell memLp_shift memLp_compact integral_cell
  integral_shift ederiv ederivs shift wrap ae)
end Per

/-! ## Fourier analysis and L² representatives -/

/-- One Fourier mode with one fiber component. -/
def cWave {I : Type} [Period] (p : CIdx × I) (x : ESU) : Arr I :=
  cmode p.1 x • unit p.2

class Base.CAnalysis : Prop where
  cm_cmode [Period] (k) : Cm ESU ∞ (cmode k)

  coeff_congr {I : Type} [Period] {f g : ESU → Arr I} (h : f =ᵐ[cylVol] g) :
      coeff f = coeff g

  cm_cWave {I : Type} [Period] [Fintype I] (p : CIdx × I) : Cm ESU ∞ (cWave p)
  wave {I : Type} [Period] [Fintype I] (p : CIdx × I) : CRep (unit p) (cWave p)
  coeff_cWave {I : Type} [Period] [Fintype I] (p : CIdx × I) : coeff (cWave p) = unit p
  toFn_unit {I : Type} [Period] [Fintype I] (p : CIdx × I) : toFn (unit p) = cWave p
  of_continuous {I : Type} [Period] [Fintype I] {f : ESU → Arr I} (hp : Per f) (hc : Continuous f) :
      CRep (coeff f) f
  zero {I : Type} [Period] [Fintype I] : CRep (0 : CField I) 0
  to_fn {I : Type} [Period] [Fintype I] {u : CField I} (hu : Fits 1 u) : CRep u (toFn u)
  coeff_toFn {I : Type} [Period] [Fintype I] {u : CField I} (hu : Fits 1 u) : coeff (toFn u) = u

  coeff_apply {I : Type} [Period] [Fintype I] {f : ESU → Arr I} (hf : Integrable f cylVol) (p) :
      coeff f p = ∫ x, conj (cmode p.1 x) * f x p.2 ∂cylVol
  fits_coeff {I : Type} [Period] [Fintype I] {f : ESU → Arr I}
    (hf : MemLp f 2 cylVol) : Fits 1 (coeff f)
  pair_coeff {I : Type} [Period] [Fintype I] {f : ESU → Arr I}
    {g} (hf : MemLp f 2 cylVol) (hg : MemLp g 2 cylVol) :
      pair (coeff f) (coeff g) = ∫ x, star (f x) ⬝ᵥ g x ∂cylVol
  wnorm_coeff_sq {I : Type} [Period] [Fintype I] {f : ESU → Arr I} (hf : MemLp f 2 cylVol) :
      wnorm 1 (coeff f) ^ 2 = ∫ x, ∑ i, ‖f x i‖ ^ 2 ∂cylVol
  lpNorm_le_wnorm_coeff {I : Type} [Period] [Fintype I] {f : ESU → Arr I} (hf : MemLp f 2 cylVol) :
      lpNorm f 2 cylVol ≤ wnorm 1 (coeff f)
  wnorm_coeff_le {I : Type} [Period] [Fintype I] {f : ESU → Arr I} (hf : MemLp f 2 cylVol) :
      wnorm 1 (coeff f) ≤ √(Fintype.card I) * lpNorm f 2 cylVol
  toFn_coeff_ae {I : Type} [Period] [Fintype I] {f : ESU → Arr I}
    (hf : MemLp f 2 cylVol) : toFn (coeff f) =ᵐ[cylVol] f
  toFn_coeff {I : Type} [Period] [Fintype I] {f : ESU → Arr I}
    (hp : Per f) (hc : Continuous f) : toFn (coeff f) = f

  congr {I : Type} [Period] [Fintype I] {u : CField I} {f} (hf : CRep u f)
    {g} (hp : Per g) (h : f =ᵐ[cylVol] g) :
      CRep u g
  add {I : Type} [Period] [Fintype I] {u : CField I} {f} (hf : CRep u f) {v g} (hg : CRep v g) :
      CRep (u + v) (f + g)
  neg {I : Type} [Period] [Fintype I] {u : CField I} {f} (hf : CRep u f) : CRep (-u) (-f)
  sub {I : Type} [Period] [Fintype I] {u : CField I} {f} (hf : CRep u f) {v g} (hg : CRep v g) :
      CRep (u - v) (f - g)
  smul {I : Type} [Period] [Fintype I] {u : CField I} {f} (hf : CRep u f) (c : ℂ) :
      CRep (c • u) (c • f)

  fits {I : Type} [Period] [Fintype I] {u : CField I} {f} (hf : CRep u f) : Fits 1 u
  pair_eq {I : Type} [Period] [Fintype I] {u : CField I} {f} (hf : CRep u f) {v g} (hg : CRep v g) :
      pair u v = ∫ x, star (f x) ⬝ᵥ g x ∂cylVol
  ball_iff {I : Type} [Period] [Fintype I] {u : CField I} {f} (hf : CRep u f) (A) :
      Ball 1 u A ↔ 0 ≤ A ∧ (∫ x, ∑ i, ‖f x i‖ ^ 2 ∂cylVol) ≤ A ^ 2
  ae_eq {I : Type} [Period] [Fintype I] {u : CField I} {f} (hf : CRep u f) {g} (hg : CRep u g) :
      f =ᵐ[volESU] g
  toFn_ae {I : Type} [Period] [Fintype I] {u : CField I} {f} (hf : CRep u f) : toFn u =ᵐ[volESU] f
  toFn_eq {I : Type} [Period] [Fintype I] {u : CField I} {f} (hf : CRep u f) (hc : Continuous f) :
      toFn u = f
  toFn_at {I : Type} [Period] [Fintype I] {u : CField I} {f} (hf : CRep u f)
    {x} (hc : ContinuousAt f x) :
      toFn u x = f x
  toFn_bound {I : Type} [Period] [Fintype I] {u : CField I} {f} (hf : CRep u f)
    {U : Set ESU} (ho : IsOpen U) {B : ℝ} (h : ∀ᵐ y ∂volESU, y ∈ U → ‖f y‖ ≤ B)
    {x} (hx : x ∈ U) : ‖toFn u x‖ ≤ B
  toFn_local {I : Type} [Period] [Fintype I] {u : CField I} {f} (hf : CRep u f)
    {U : Set ESU} (ho : IsOpen U) {g : ESU → Arr I} {x} (hx : x ∈ U)
    (h : ∀ᵐ y ∂volESU, y ∈ U → f y = g y) (hc : ContinuousAt g x) :
      toFn u x = g x

export Base.CAnalysis (cm_cmode coeff_congr cm_cWave coeff_cWave toFn_unit coeff_toFn coeff_apply
  fits_coeff pair_coeff wnorm_coeff_sq lpNorm_le_wnorm_coeff wnorm_coeff_le toFn_coeff_ae
  toFn_coeff)

namespace CRep
export Base.CAnalysis (wave of_continuous zero to_fn congr add neg sub smul fits pair_eq ball_iff
  ae_eq toFn_ae toFn_eq toFn_at toFn_bound toFn_local)
end CRep

/-- One Fourier mode with one fiber component. -/
def sWave {I : Type} (p : S3.Freq × I) (x : S3) : Arr I :=
  psi p.1 x • unit p.2

class Base.SAnalysis : Prop where
  memLp_area3 {E : Type} [NormedAddCommGroup E] {f : S3 → E}
    (hc : Continuous f) {p : ENNReal} : MemLp f p area3

  scoeff_congr {I : Type} {f g : S3 → Arr I} (h : f =ᵐ[area3] g) :
      scoeff f = scoeff g

  cm_sWave {I : Type} [Fintype I] (p : S3.Freq × I) : Cm S3 ∞ (sWave p)
  wave {I : Type} [Fintype I] (p : S3.Freq × I) : SRep (unit p) (sWave p)
  scoeff_sWave {I : Type} [Fintype I] (p : S3.Freq × I) : scoeff (sWave p) = unit p
  stoFn_unit {I : Type} [Fintype I] (p : S3.Freq × I) : stoFn (unit p) = sWave p
  of_continuous {I : Type} [Fintype I] {f : S3 → Arr I} (hc : Continuous f) :
      SRep (scoeff f) f
  zero {I : Type} [Fintype I] : SRep (0 : SField I) 0
  to_fn {I : Type} [Fintype I] {u : SField I} (hu : Fits 1 u) : SRep u (stoFn u)
  scoeff_stoFn {I : Type} [Fintype I] {u : SField I} (hu : Fits 1 u) : scoeff (stoFn u) = u

  scoeff_apply {I : Type} [Fintype I] {f : S3 → Arr I} (hf : Integrable f area3) (p) :
      scoeff f p = ∫ x, conj (psi p.1 x) * f x p.2 ∂area3
  fits_scoeff {I : Type} [Fintype I] {f : S3 → Arr I} (hf : MemLp f 2 area3) : Fits 1 (scoeff f)
  pair_scoeff {I : Type} [Fintype I] {f : S3 → Arr I}
    {g} (hf : MemLp f 2 area3) (hg : MemLp g 2 area3) :
      pair (scoeff f) (scoeff g) = ∫ x, star (f x) ⬝ᵥ g x ∂area3
  wnorm_scoeff_sq {I : Type} [Fintype I] {f : S3 → Arr I} (hf : MemLp f 2 area3) :
      wnorm 1 (scoeff f) ^ 2 = ∫ x, ∑ i, ‖f x i‖ ^ 2 ∂area3
  lpNorm_le_wnorm_scoeff {I : Type} [Fintype I] {f : S3 → Arr I} (hf : MemLp f 2 area3) :
      lpNorm f 2 area3 ≤ wnorm 1 (scoeff f)
  wnorm_scoeff_le {I : Type} [Fintype I] {f : S3 → Arr I} (hf : MemLp f 2 area3) :
      wnorm 1 (scoeff f) ≤ √(Fintype.card I) * lpNorm f 2 area3
  stoFn_scoeff_ae {I : Type} [Fintype I] {f : S3 → Arr I}
    (hf : MemLp f 2 area3) : stoFn (scoeff f) =ᵐ[area3] f
  stoFn_scoeff {I : Type} [Fintype I] {f : S3 → Arr I} (hc : Continuous f) : stoFn (scoeff f) = f

  congr {I : Type} [Fintype I] {u : SField I} {f} (hf : SRep u f) {g} (h : f =ᵐ[area3] g) :
      SRep u g
  add {I : Type} [Fintype I] {u : SField I} {f} (hf : SRep u f) {v g} (hg : SRep v g) :
      SRep (u + v) (f + g)
  neg {I : Type} [Fintype I] {u : SField I} {f} (hf : SRep u f) : SRep (-u) (-f)
  sub {I : Type} [Fintype I] {u : SField I} {f} (hf : SRep u f) {v g} (hg : SRep v g) :
      SRep (u - v) (f - g)
  smul {I : Type} [Fintype I] {u : SField I} {f} (hf : SRep u f) (c : ℂ) :
      SRep (c • u) (c • f)

  fits {I : Type} [Fintype I] {u : SField I} {f} (hf : SRep u f) : Fits 1 u
  pair_eq {I : Type} [Fintype I] {u : SField I} {f} (hf : SRep u f) {v g} (hg : SRep v g) :
      pair u v = ∫ x, star (f x) ⬝ᵥ g x ∂area3
  ball_iff {I : Type} [Fintype I] {u : SField I} {f} (hf : SRep u f) (A) :
      Ball 1 u A ↔ 0 ≤ A ∧ (∫ x, ∑ i, ‖f x i‖ ^ 2 ∂area3) ≤ A ^ 2
  ae_eq {I : Type} [Fintype I] {u : SField I} {f} (hf : SRep u f) {g} (hg : SRep u g) :
      f =ᵐ[area3] g
  stoFn_ae {I : Type} [Fintype I] {u : SField I} {f} (hf : SRep u f) : stoFn u =ᵐ[area3] f
  stoFn_eq {I : Type} [Fintype I] {u : SField I} {f} (hf : SRep u f) (hc : Continuous f) :
      stoFn u = f
  stoFn_at {I : Type} [Fintype I] {u : SField I} {f} (hf : SRep u f) {x} (hc : ContinuousAt f x) :
      stoFn u x = f x
  stoFn_bound {I : Type} [Fintype I] {u : SField I} {f} (hf : SRep u f)
    {U : Set S3} (ho : IsOpen U) {B : ℝ} (h : ∀ᵐ y ∂area3, y ∈ U → ‖f y‖ ≤ B)
    {x} (hx : x ∈ U) : ‖stoFn u x‖ ≤ B
  stoFn_local {I : Type} [Fintype I] {u : SField I} {f} (hf : SRep u f)
    {U : Set S3} (ho : IsOpen U) {g : S3 → Arr I} {x} (hx : x ∈ U)
    (h : ∀ᵐ y ∂area3, y ∈ U → f y = g y) (hc : ContinuousAt g x) :
      stoFn u x = g x

export Base.SAnalysis (memLp_area3 scoeff_congr cm_sWave scoeff_sWave stoFn_unit scoeff_stoFn
  scoeff_apply fits_scoeff pair_scoeff wnorm_scoeff_sq lpNorm_le_wnorm_scoeff wnorm_scoeff_le
  stoFn_scoeff_ae stoFn_scoeff)

namespace SRep
export Base.SAnalysis (wave of_continuous zero to_fn congr add neg sub smul fits pair_eq ball_iff
  ae_eq stoFn_ae stoFn_eq stoFn_at stoFn_bound stoFn_local)
end SRep

/-! ## Frame energies -/

/-- `Energy z w D`: the squared norm at `z` is exactly the squared norm at
`w` plus those at `w` of the derivatives `D`, with equivalence of domains. -/
structure Energy {I K : Type} [Fintype K] (z w : Wt I) (D : K → MatOp I I) : Prop where
  fits (u) : Fits z u ↔ Fits w u ∧ ∀ i, Fits w (D i u)
  wnorm_sq {u} (hu : Fits z u) :
    wnorm z u ^ 2 = wnorm w u ^ 2 + ∑ i, wnorm w (D i u) ^ 2

class Base.EnergyLemmas : Prop where
  ball {I K : Type} [Fintype K] {z w : Wt I} {D : K → MatOp I I} (h : Energy z w D)
    {u a} {b : K → ℝ} (hu : Ball w u a) (hd : ∀ i, Ball w (D i u) (b i)) :
      Ball z u (√(a ^ 2 + ∑ i, b i ^ 2))
  weaken {I K : Type} [Fintype K] {z w : Wt I} {D : K → MatOp I I} (h : Energy z w D)
    {u a} (hu : Ball z u a) :
      Ball w u a
  ap {I K : Type} [Fintype K] {z w : Wt I} {D : K → MatOp I I} (h : Energy z w D)
    (i) {u a} (hu : Ball z u a) :
      Ball w (D i u) a
  mbd {I K : Type} [Fintype K] {z w : Wt I} {D : K → MatOp I I} (h : Energy z w D)
    (i) : MBd z w (D i) 1

  /-- Commutator estimate by energy shift. -/
  mbd_energy_step {I J K : Type} [Fintype K] {D : K → MatOp I I} {E : K → MatOp J J}
    {z w z' w'} (hd : Energy z w D) (he : Energy z' w' E)
    {T : MatOp I J} {A} (h : MBd w w' T A)
    (hc : ∀ i, MBd z w' (E i ⊚ T - T ⊚ D i) A) :
      MBd z z' T ((1 + 2 * √(Fintype.card K)) * A)

  /-- Iterated L² commutator bounds give Sobolev boundedness. -/
  mbd_energy_iter {I J K : Type} [Fintype K] {D : K → MatOp I I} {E : K → MatOp J J}
    {w : SobWt I} {z : SobWt J}
    (hd : ∀ s, Energy (w (s+1)) (w s) D) (he : ∀ s, Energy (z (s+1)) (z s) E)
    (hdd : ∀ i, (D i)† = -D i) (hee : ∀ i, (E i)† = -E i)
    {n : ℕ} {s : ℝ} (hs : |s| ≤ n) (T : List K → MatOp I J)
    (hc : ∀ i l, l.length < n → E i ⊚ T l - T l ⊚ D i = T (i :: l))
    {A} (h : ∀ l : List K, l.length ≤ n → MBd 1 1 (T l) A) :
      MBd (w s) (z s) (T []) ((1 + 2 * √(Fintype.card K)) ^ n * A)

namespace Energy
export Base.EnergyLemmas (ball weaken ap mbd)
end Energy

export Base.EnergyLemmas (mbd_energy_step mbd_energy_iter)

/-- Component and signed-frequency block. -/
def cBlock {I : Type} (p : CIdx × I) : ℤ × ℕ × I :=
  (p.1.1, deg p.1.2, p.2)

theorem cShell_of_cBlock {I : Type} {p q : CIdx × I} (h : cBlock p = cBlock q) :
    cShell p = cShell q := congrArg (fun x => (|x.1|, x.2)) h

class Base.CFrame : Prop where
  frameOp_support {I : Type} [Period] (i) {p q : CIdx × I} (h : (frameOp i).get q p ≠ 0) :
      cBlock q = cBlock p
  colFin_frameOp {I : Type} [Period] (i) : (frameOp (I := I) i).ColFin
  rowFin_frameOp {I : Type} [Period] (i) : (frameOp (I := I) i).RowFin
  dag_frameOp {I : Type} [Period] (i) : (frameOp (I := I) i)† = - frameOp i
  barMat_frameOp {I : Type} [Period] (i) : barMat (frameOp (I := I) i) = frameOp i
  barOp_frameOp {I : Type} [Period] (i) (u : CField I) : barOp (frameOp i u) = frameOp i (barOp u)

  frameOp_lap {I : Type} [Period] :
      1 - (∑ i, frameOp (I := I) i ⊚ frameOp i) = MatOp.weight (full 2)
  comm_frameOp {I : Type} [Period] (i j) :
      frameOp (I := I) i ⊚ frameOp j - frameOp j ⊚ frameOp i =
        ∑ k, (bracketE i j k : ℂ) • frameOp k

  energy_frameOp {I : Type} [Period] {w} (hw : CRadial (I := I) w) :
      Energy (w * full 1) w frameOp
  energy_full {I : Type} [Period] (s : ℝ) :
      Energy (full (s+1)) (full s) (frameOp (I := I))
  mbd_frameOp {I : Type} [Period] (i) (s : ℝ) :
      MBd (full (s+1)) (full s) (frameOp (I := I) i) 1

  framesOp_support {I : Type} [Period] (l) {p q : CIdx × I} (h : (framesOp l).get q p ≠ 0) :
      cBlock q = cBlock p
  colFin_framesOp {I : Type} [Period] (l) : (framesOp (I := I) l).ColFin
  rowFin_framesOp {I : Type} [Period] (l) : (framesOp (I := I) l).RowFin
  dag_framesOp {I : Type} [Period] (l) :
      (framesOp (I := I) l)† = ((-1 : ℂ) ^ l.length) • framesOp l.reverse
  barMat_framesOp {I : Type} [Period] (l) : barMat (framesOp (I := I) l) = framesOp l
  barOp_framesOp {I : Type} [Period]
    (l) (u : CField I) : barOp (framesOp l u) = framesOp l (barOp u)
  framesOp_append {I : Type} [Period] (l r) : framesOp (I := I) (l ++ r) = framesOp l ⊚ framesOp r
  framesOp_cons_ap {I : Type} [Period] (i l) (u : CField I) :
      framesOp (i :: l) u = frameOp i (framesOp l u)

  mbd_framesOp {I : Type} [Period] (l : List (Fin 4)) (s : ℝ) :
      MBd (full (s+l.length)) (full s) (framesOp (I := I) l) 1
  mbd_framesOp_radial {I : Type} [Period] (l : List (Fin 4)) {w} (hw : CRadial (I := I) w) :
      MBd (w * full l.length) w (framesOp l) 1

  frameOp_diag {I : Type} [Period]
    (i) (d : Arr (CIdx × I)) (h : ∀ p q, cBlock p = cBlock q → d p = d q) :
      frameOp i ⊚ MatOp.diag d = MatOp.diag d ⊚ frameOp i
  framesOp_diag {I : Type} [Period]
    (l) (d : Arr (CIdx × I)) (h : ∀ p q, cBlock p = cBlock q → d p = d q) :
      framesOp l ⊚ MatOp.diag d = MatOp.diag d ⊚ framesOp l
  frameOp_mmul {I : Type} [Period] {J : Type} (i) (F : CIdx → Matrix J I ℂ)
    (h : ∀ l m, l.1 = m.1 → deg l.2 = deg m.2 → F l = F m) :
      frameOp i ⊚ MatOp.mmul F = MatOp.mmul F ⊚ frameOp i

export Base.CFrame (frameOp_support colFin_frameOp rowFin_frameOp dag_frameOp barMat_frameOp
  barOp_frameOp frameOp_lap comm_frameOp energy_frameOp energy_full mbd_frameOp framesOp_support
  colFin_framesOp rowFin_framesOp dag_framesOp barMat_framesOp barOp_framesOp framesOp_append
  framesOp_cons_ap mbd_framesOp mbd_framesOp_radial frameOp_diag framesOp_diag frameOp_mmul)

class Base.SFrame : Prop where
  sframeOp_support {I : Type} (i) {p q : S3.Freq × I} (h : (sframeOp i).get q p ≠ 0) :
      sShell q = sShell p
  colFin_sframeOp {I : Type} (i) : (sframeOp (I := I) i).ColFin
  rowFin_sframeOp {I : Type} (i) : (sframeOp (I := I) i).RowFin
  dag_sframeOp {I : Type} (i) : (sframeOp (I := I) i)† = - sframeOp i
  sbarMat_sframeOp {I : Type} (i) : sbarMat (sframeOp (I := I) i) = sframeOp i
  sbarOp_sframeOp {I : Type} (i) (u : SField I) : sbarOp (sframeOp i u) = sframeOp i (sbarOp u)

  sframeOp_lap {I : Type} :
      1 - (∑ i, sframeOp (I := I) i ⊚ sframeOp i) = MatOp.weight (spat 2)
  comm_sframeOp {I : Type} (i j) :
      sframeOp (I := I) i ⊚ sframeOp j - sframeOp j ⊚ sframeOp i =
        ∑ k, ((-2 * eps3 i j k : ℝ) : ℂ) • sframeOp k

  energy_sframeOp {I : Type} {w} (hw : SRadial (I := I) w) :
      Energy (w * spat 1) w sframeOp
  energy_spat {I : Type} (s : ℝ) :
      Energy (spat (s+1)) (spat s) (sframeOp (I := I))
  mbd_sframeOp {I : Type} (i) (s : ℝ) :
      MBd (spat (s+1)) (spat s) (sframeOp (I := I) i) 1

  sframesOp_support {I : Type} (l) {p q : S3.Freq × I} (h : (sframesOp l).get q p ≠ 0) :
      sShell q = sShell p
  colFin_sframesOp {I : Type} (l) : (sframesOp (I := I) l).ColFin
  rowFin_sframesOp {I : Type} (l) : (sframesOp (I := I) l).RowFin
  dag_sframesOp {I : Type} (l) :
      (sframesOp (I := I) l)† = ((-1 : ℂ) ^ l.length) • sframesOp l.reverse
  sbarMat_sframesOp {I : Type} (l) : sbarMat (sframesOp (I := I) l) = sframesOp l
  sbarOp_sframesOp {I : Type} (l) (u : SField I) : sbarOp (sframesOp l u) = sframesOp l (sbarOp u)
  sframesOp_append {I : Type} (l r) : sframesOp (I := I) (l ++ r) = sframesOp l ⊚ sframesOp r
  sframesOp_cons_ap {I : Type} (i l) (u : SField I) :
      sframesOp (i :: l) u = sframeOp i (sframesOp l u)

  mbd_sframesOp {I : Type} (l : List (Fin 3)) (s : ℝ) :
      MBd (spat (s+l.length)) (spat s) (sframesOp (I := I) l) 1
  mbd_sframesOp_radial {I : Type} (l : List (Fin 3)) {w} (hw : SRadial (I := I) w) :
      MBd (w * spat l.length) w (sframesOp l) 1

  sframeOp_diag {I : Type}
    (i) (d : Arr (S3.Freq × I)) (h : ∀ p q, sShell p = sShell q → d p = d q) :
      sframeOp i ⊚ MatOp.diag d = MatOp.diag d ⊚ sframeOp i
  sframesOp_diag {I : Type}
    (l) (d : Arr (S3.Freq × I)) (h : ∀ p q, sShell p = sShell q → d p = d q) :
      sframesOp l ⊚ MatOp.diag d = MatOp.diag d ⊚ sframesOp l
  sframeOp_mmul {I : Type} {J : Type} (i) (F : S3.Freq → Matrix J I ℂ)
    (h : ∀ l m, deg l = deg m → F l = F m) :
      sframeOp i ⊚ MatOp.mmul F = MatOp.mmul F ⊚ sframeOp i

export Base.SFrame (sframeOp_support colFin_sframeOp rowFin_sframeOp dag_sframeOp sbarMat_sframeOp
  sbarOp_sframeOp sframeOp_lap comm_sframeOp energy_sframeOp energy_spat mbd_sframeOp
  sframesOp_support colFin_sframesOp rowFin_sframesOp dag_sframesOp sbarMat_sframesOp
  sbarOp_sframesOp sframesOp_append sframesOp_cons_ap mbd_sframesOp mbd_sframesOp_radial
  sframeOp_diag sframesOp_diag sframeOp_mmul)

class Base.SliceFrame : Prop where
  colFin_sliceFrame {I : Type} (t i) : (sliceFrame (I := I) t i).ColFin
  rowFin_sliceFrame {I : Type} (t i) : (sliceFrame (I := I) t i).RowFin
  dag_sliceFrame {I : Type} (t i) : (sliceFrame (I := I) t i)† = -sliceFrame t i
  sbarMat_sliceFrame {I : Type} (t i) : sbarMat (sliceFrame (I := I) t i) = sliceFrame (-t) i
  sliceFrame_lap {I : Type} (t) :
      1 - (∑ i, sliceFrame (I := I) t i ⊚ sliceFrame t i) =
        MatOp.weight (slice t 2)
  comm_sliceFrame {I : Type} (t i j) :
      sliceFrame (I := I) t i ⊚ sliceFrame t j - sliceFrame t j ⊚ sliceFrame t i =
        ∑ k, (bracketE i j k : ℂ) • sliceFrame t k
  energy_sliceFrame {I : Type} (t) {w} (hw : SRadial (I := I) w) :
      Energy (w * slice t 1) w (sliceFrame t)
  energy_slice {I : Type} (t s) :
      Energy (slice t (s+1)) (slice t s) (sliceFrame (I := I) t)
  mbd_sliceFrame {I : Type} (t i s) :
      MBd (slice t (s+1)) (slice t s) (sliceFrame (I := I) t i) 1

  fiber_frameOp {I : Type} [Period] (k i) (u : CField I) :
      fiber k (frameOp i u) = sliceFrame (tau k) i (fiber k u)

  energy_frameOp_succ {I : Type} [Period] {w} (hw : CRadial (I := I) w) :
      Energy (w * cspat 1) w (fun i : Fin 3 => frameOp i.succ)
  energy_cspat {I : Type} [Period] (s) :
      Energy (cspat (s+1)) (cspat s) (fun i : Fin 3 => frameOp (I := I) i.succ)
  energy_frameOp_time {I : Type} [Period] (w : Wt (CIdx × I)) :
      Energy (w * temp 1) w (fun _ : Unit => frameOp 0)
  energy_temp {I : Type} [Period] (s) :
      Energy (temp (s+1)) (temp s) (fun _ : Unit => frameOp (I := I) 0)
  mbd_frameOp_time {I : Type} [Period] (s) :
      MBd (temp (s+1)) (temp s) (frameOp (I := I) 0) 1

export Base.SliceFrame (colFin_sliceFrame rowFin_sliceFrame dag_sliceFrame sbarMat_sliceFrame
  sliceFrame_lap comm_sliceFrame energy_sliceFrame energy_slice mbd_sliceFrame fiber_frameOp
  energy_frameOp_succ energy_cspat energy_frameOp_time energy_temp mbd_frameOp_time)

class Base.Finiteness : Prop where
  finite_deg_le (n : ℕ) : {l | deg l ≤ n}.Finite
  finite_slam_le (R : ℝ) : {l | slam l ≤ R}.Finite
  finite_sShell {I : Type} (w) : {p : S3.Freq × I | sShell p = w}.Finite
  finite_cShell {I : Type} (w) : {p : CIdx × I | cShell p = w}.Finite
  finite_cBlock {I : Type} (w) : {p : CIdx × I | cBlock p = w}.Finite
  exists_tau (t : ℝ) : ∃ r : Period, ∃ k, @tau r k = t

  tau_injective [Period] : Function.Injective tau
  finite_tau [Period] (R : ℝ) : {k | |tau k| ≤ R}.Finite
  finite_tlam_le [Period] (R : ℝ) : {k | tlam k ≤ R}.Finite
  finite_lam_le [Period] (R : ℝ) : {l | lam l ≤ R}.Finite
  compactWt_tFreq [Period] {s t} (h : t < s) : CompactWt (tFreq s) (tFreq t)

  finite_spat_le {I : Type} [Finite I] (R : ℝ) : {p : S3.Freq × I | slam p.1 ≤ R}.Finite
  finite_full_le {I : Type} [Finite I] [Period] (R : ℝ) : {p : CIdx × I | lam p.1 ≤ R}.Finite
  compactWt_spat {I : Type} [Finite I] {s t} (h : t < s) : CompactWt (spat (I := I) s) (spat t)
  compactWt_slice {I : Type} [Finite I]
    (r) {s t} (h : t < s) : CompactWt (slice (I := I) r s) (slice r t)
  compactWt_full {I : Type} [Finite I]
    [Period] {s t} (h : t < s) : CompactWt (full (I := I) s) (full t)

export Base.Finiteness (finite_deg_le finite_slam_le finite_sShell finite_cShell finite_cBlock
  exists_tau tau_injective finite_tau finite_tlam_le finite_lam_le compactWt_tFreq finite_spat_le
  finite_full_le compactWt_spat compactWt_slice compactWt_full)

/-! ## Differential analysis and synthesis -/

class Base.CDifferential : Prop where
  coeff_Ederiv {I : Type} [Period] [Fintype I] {f : ESU → Arr I}
    (hp : Per f) (hc : Cm ESU 1 f) (i) :
      coeff (Ederiv i f) = frameOp i (coeff f)
  coeff_Ederivs {I : Type} [Period] [Fintype I] {f : ESU → Arr I}
    (hp : Per f) (l : List (Fin 4)) (hc : Cm ESU l.length f) :
      coeff (Ederivs l f) = framesOp l (coeff f)
  fits_full_coeff {I : Type} [Period] [Fintype I] {f : ESU → Arr I}
    (hp : Per f) {n : ℕ} (hc : Cm ESU n f) :
      Fits (full n) (coeff f)
  fits_full_coeff_infty {I : Type} [Period] [Fintype I] {f : ESU → Arr I}
    (hp : Per f) (hc : Cm ESU ∞ f) (s : ℝ) :
      Fits (full s) (coeff f)

  /-- Component of distributional derivative. -/
  frameOp_coeff_apply {I : Type} [Period] [Fintype I] {f : ESU → Arr I}
    (hf : MemLp f 2 cylVol) (i) (p) :
      frameOp i (coeff f) p = -(∫ x, conj (Ederiv i (cmode p.1) x) * f x p.2 ∂cylVol)
  frameOp_coeff_iff {I : Type} [Period] [Fintype I] {f : ESU → Arr I}
    (hf : MemLp f 2 cylVol) {g} (hg : MemLp g 2 cylVol) (i) :
      frameOp i (coeff f) = coeff g ↔
      ∀ h : ESU → Arr I, Per h → Cm ESU ∞ h →
        (∫ x, star (h x) ⬝ᵥ g x ∂cylVol) =
          -(∫ x, star (Ederiv i h x) ⬝ᵥ f x ∂cylVol)

  lpNorm_Ederivs_le {I : Type} [Period] [Fintype I] {f : ESU → Arr I}
    (hp : Per f) {n : ℕ} (hc : Cm ESU n f)
    {l : List (Fin 4)} (hl : l.length ≤ n) :
      lpNorm (Ederivs l f) 2 cylVol ≤ wnorm (full n) (coeff f)
  ball_full_coeff {I : Type} [Period] [Fintype I] {f : ESU → Arr I}
    (hp : Per f) {n : ℕ} (hc : Cm ESU n f) {A : ℝ}
    (h : ∀ l : List (Fin 4), l.length ≤ n → lpNorm (Ederivs l f) 2 cylVol ≤ A) :
      Ball (full n) (coeff f) (3 ^ n * √(Fintype.card I) * A)

  frame {I : Type} [Period] [Fintype I] {u : CField I} {f} (hf : CRep u f) (hc : Cm ESU 1 f) (i) :
      CRep (frameOp i u) (Ederiv i f)
  frames {I : Type} [Period] [Fintype I] {u : CField I} {f} (hf : CRep u f)
    (l : List (Fin 4)) (hc : Cm ESU l.length f) :
      CRep (framesOp l u) (Ederivs l f)

export Base.CDifferential (coeff_Ederiv coeff_Ederivs fits_full_coeff fits_full_coeff_infty
  frameOp_coeff_apply frameOp_coeff_iff lpNorm_Ederivs_le ball_full_coeff)

namespace CRep
export Base.CDifferential (frame frames)
end CRep

class Base.CSynthesis : Prop where
  continuous_toFn {I : Type} [Period] [Fintype I] {u : CField I} (hu : Fits (full 3) u) :
      Continuous (toFn u)
  cm_toFn {I : Type} [Period] [Fintype I] {u : CField I} {n : ℕ} (hu : Fits (full (n+3)) u) :
      Cm ESU n (toFn u)
  Ederiv_toFn {I : Type} [Period] [Fintype I] {u : CField I} (hu : Fits (full 4) u) (i) :
      Ederiv i (toFn u) = toFn (frameOp i u)
  Ederivs_toFn {I : Type} [Period] [Fintype I] {u : CField I}
    (l : List (Fin 4)) (hu : Fits (full (l.length+3)) u) :
      Ederivs l (toFn u) = toFn (framesOp l u)

  cm_toFn_infty {I : Type} [Period] [Fintype I] {u : CField I}
    (hu : ∀ s, Fits (full s) u) : Cm ESU ∞ (toFn u)
  cm_toFn_fin {I : Type} [Period] [Fintype I] {u : CField I} (hu : FinSupp u) : Cm ESU ∞ (toFn u)
  hasSum_toFn {I : Type} [Period] [Fintype I] {u : CField I} (hu : Fits (full 3) u) (x) :
      HasSum (fun p => u p • cWave p x) (toFn u x)
  hasSum_toFn_apply {I : Type} [Period] [Fintype I] {u : CField I} (hu : Fits (full 3) u) (x) (i) :
      HasSum (fun k => cmode k x * u (k,i)) (toFn u x i)

  norm_toFn_le {I : Type} [Period] [Fintype I] {u : CField I} (hu : Fits (full 3) u) (x) :
      ‖toFn u x‖ ≤ 16 * wnorm (full 3) u
  norm_Ederivs_toFn_le {I : Type} [Period] [Fintype I] {u : CField I}
    (l : List (Fin 4)) (hu : Fits (full (l.length+3)) u) (x) :
      ‖Ederivs l (toFn u) x‖ ≤ 16 * wnorm (full (l.length+3)) u
  norm_toFn_scaled {I : Type} [Period] [Fintype I] {u : CField I} {P A : ℝ} (hp : 1 ≤ P)
    (hu : Ball 1 u A) (hv : Ball (full 3) u (P ^ 3 * A)) (x) :
      ‖toFn u x‖ ≤ 16 * P ^ 2 * A
  norm_Ederivs_toFn_scaled {I : Type} [Period] [Fintype I] {u : CField I}
    {P A : ℝ} (hp : 1 ≤ P) (l : List (Fin 4))
    (hu : Ball 1 u A)
    (hv : Ball (full (l.length+3)) u (P ^ (l.length+3) * A)) (x) :
      ‖Ederivs l (toFn u) x‖ ≤ 16 * P ^ 2 * P ^ l.length * A

export Base.CSynthesis (continuous_toFn cm_toFn Ederiv_toFn Ederivs_toFn cm_toFn_infty cm_toFn_fin
  hasSum_toFn hasSum_toFn_apply norm_toFn_le norm_Ederivs_toFn_le norm_toFn_scaled
  norm_Ederivs_toFn_scaled)

class Base.SDifferential : Prop where
  scoeff_Qderiv {I : Type} [Fintype I] {f : S3 → Arr I} (hc : Cm S3 1 f) (i) :
      scoeff (Qderiv i f) = sframeOp i (scoeff f)
  scoeff_Qderivs {I : Type} [Fintype I] {f : S3 → Arr I}
    (l : List (Fin 3)) (hc : Cm S3 l.length f) :
      scoeff (Qderivs l f) = sframesOp l (scoeff f)
  fits_spat_scoeff {I : Type} [Fintype I] {f : S3 → Arr I} {n : ℕ} (hc : Cm S3 n f) :
      Fits (spat n) (scoeff f)
  fits_spat_scoeff_infty {I : Type} [Fintype I] {f : S3 → Arr I} (hc : Cm S3 ∞ f) (s : ℝ) :
      Fits (spat s) (scoeff f)

  /-- Component of distributional derivative. -/
  sframeOp_scoeff_apply {I : Type} [Fintype I] {f : S3 → Arr I} (hf : MemLp f 2 area3) (i) (p) :
      sframeOp i (scoeff f) p = -(∫ x, conj (Qderiv i (psi p.1) x) * f x p.2 ∂area3)
  sframeOp_scoeff_iff {I : Type} [Fintype I] {f : S3 → Arr I}
    (hf : MemLp f 2 area3) {g} (hg : MemLp g 2 area3) (i) :
      sframeOp i (scoeff f) = scoeff g ↔
      ∀ h : S3 → Arr I, Cm S3 ∞ h →
        (∫ x, star (h x) ⬝ᵥ g x ∂area3) =
          -(∫ x, star (Qderiv i h x) ⬝ᵥ f x ∂area3)

  lpNorm_Qderivs_le {I : Type} [Fintype I] {f : S3 → Arr I} {n : ℕ} (hc : Cm S3 n f)
    {l : List (Fin 3)} (hl : l.length ≤ n) :
      lpNorm (Qderivs l f) 2 area3 ≤ wnorm (spat n) (scoeff f)
  ball_spat_scoeff {I : Type} [Fintype I] {f : S3 → Arr I} {n : ℕ} (hc : Cm S3 n f) {A : ℝ}
    (h : ∀ l : List (Fin 3), l.length ≤ n → lpNorm (Qderivs l f) 2 area3 ≤ A) :
      Ball (spat n) (scoeff f) (3 ^ n * √(Fintype.card I) * A)

  frame {I : Type} [Fintype I] {u : SField I} {f} (hf : SRep u f) (hc : Cm S3 1 f) (i) :
      SRep (sframeOp i u) (Qderiv i f)
  frames {I : Type} [Fintype I] {u : SField I} {f} (hf : SRep u f)
    (l : List (Fin 3)) (hc : Cm S3 l.length f) :
      SRep (sframesOp l u) (Qderivs l f)

export Base.SDifferential (scoeff_Qderiv scoeff_Qderivs fits_spat_scoeff fits_spat_scoeff_infty
  sframeOp_scoeff_apply sframeOp_scoeff_iff lpNorm_Qderivs_le ball_spat_scoeff)

namespace SRep
export Base.SDifferential (frame frames)
end SRep

class Base.SSynthesis : Prop where
  continuous_stoFn {I : Type} [Fintype I] {u : SField I} (hu : Fits (spat 2) u) :
      Continuous (stoFn u)
  cm_stoFn {I : Type} [Fintype I] {u : SField I} {n : ℕ} (hu : Fits (spat (n+2)) u) :
      Cm S3 n (stoFn u)
  Qderiv_stoFn {I : Type} [Fintype I] {u : SField I} (hu : Fits (spat 3) u) (i) :
      Qderiv i (stoFn u) = stoFn (sframeOp i u)
  Qderivs_stoFn {I : Type} [Fintype I] {u : SField I}
    (l : List (Fin 3)) (hu : Fits (spat (l.length+2)) u) :
      Qderivs l (stoFn u) = stoFn (sframesOp l u)

  cm_stoFn_infty {I : Type} [Fintype I] {u : SField I}
    (hu : ∀ s, Fits (spat s) u) : Cm S3 ∞ (stoFn u)
  cm_stoFn_fin {I : Type} [Fintype I] {u : SField I} (hu : FinSupp u) : Cm S3 ∞ (stoFn u)
  hasSum_stoFn {I : Type} [Fintype I] {u : SField I} (hu : Fits (spat 2) u) (x) :
      HasSum (fun p => u p • sWave p x) (stoFn u x)
  hasSum_stoFn_apply {I : Type} [Fintype I] {u : SField I} (hu : Fits (spat 2) u) (x) (i) :
      HasSum (fun k => psi k x * u (k,i)) (stoFn u x i)

  norm_stoFn_le {I : Type} [Fintype I] {u : SField I} (hu : Fits (spat 2) u) (x) :
      ‖stoFn u x‖ ≤ 16 * wnorm (spat 2) u
  norm_Qderivs_stoFn_le {I : Type} [Fintype I] {u : SField I}
    (l : List (Fin 3)) (hu : Fits (spat (l.length+2)) u) (x) :
      ‖Qderivs l (stoFn u) x‖ ≤ 16 * wnorm (spat (l.length+2)) u
  norm_stoFn_scaled {I : Type} [Fintype I] {u : SField I} {P A : ℝ} (hp : 1 ≤ P)
    (hu : Ball 1 u A) (hv : Ball (spat 2) u (P ^ 2 * A)) (x) :
      ‖stoFn u x‖ ≤ 16 * (P * √P) * A
  norm_Qderivs_stoFn_scaled {I : Type} [Fintype I] {u : SField I}
    {P A : ℝ} (hp : 1 ≤ P) (l : List (Fin 3))
    (hu : Ball 1 u A)
    (hv : Ball (spat (l.length+2)) u (P ^ (l.length+2) * A)) (x) :
      ‖Qderivs l (stoFn u) x‖ ≤ 16 * (P * √P) * P ^ l.length * A

export Base.SSynthesis (continuous_stoFn cm_stoFn Qderiv_stoFn Qderivs_stoFn cm_stoFn_infty
  cm_stoFn_fin hasSum_stoFn hasSum_stoFn_apply norm_stoFn_le norm_Qderivs_stoFn_le
  norm_stoFn_scaled norm_Qderivs_stoFn_scaled)

/-! ## Multiplication -/

/-- Dimension cost of passing from an entrywise to an ℓ² operator norm bound. -/
def dimCost (I J : Type) [Fintype I] [Fintype J] : ℝ :=
  √(Fintype.card I) * √(Fintype.card J)

theorem dimCost_nonneg (I J : Type) [Fintype I] [Fintype J] : 0 ≤ dimCost I J := by
  unfold dimCost; positivity

class Base.CMatrix : Prop where
  matrixOp_congr {I J : Type} [Period] {F G : ESU → Matrix J I ℂ} (h : F =ᵐ[cylVol] G) :
      matrixOp F = matrixOp G
  matrixOp_const {I J : Type} [Period] (M : Matrix J I ℂ) :
      matrixOp (fun _ => M) = MatOp.mmul (fun _ => M)

  matrixOp_one {I : Type} [Period] [DecidableEq I] :
      matrixOp (fun _ => (1 : Matrix I I ℂ)) = 1
  matrixOp_col {I : Type} [Period] {J : Type} (F : ESU → Matrix J I ℂ) (p) :
      (matrixOp F).col p = coeff (fun x j => F x j p.2 * cmode p.1 x)

  matrixOp_col_wave {I J : Type} [Period] [Fintype I] [Fintype J] (F : ESU → Matrix J I ℂ) (p) :
      (matrixOp F).col p = coeff (fun x => F x *ᵥ cWave p x)
  matrixOp_mul_matrixOp {I J : Type} [Period] [Fintype I] [Fintype J] {K : Type} [Fintype K]
    {F : ESU → Matrix K J ℂ} {G : ESU → Matrix J I ℂ}
    (hF : MemLp F 2 cylVol) (hG : MemLp G 2 cylVol) :
      matrixOp F ⊚ matrixOp G = matrixOp (fun x => F x * G x)

  matrixOp_get {I J : Type} [Period] [Fintype I] [Fintype J] {F : ESU → Matrix J I ℂ}
    (hF : Integrable F cylVol) (q p) :
      (matrixOp F).get q p =
        ∫ x, conj (cmode q.1 x) * (F x q.2 p.2 * cmode p.1 x) ∂cylVol
  matrixOp_coeff {I J : Type} [Period] [Fintype I] [Fintype J] {F : ESU → Matrix J I ℂ}
    (hF : MemLp F 2 cylVol) {g} (hg : MemLp g 2 cylVol) :
      matrixOp F (coeff g) = coeff (fun x => F x *ᵥ g x)
  fits_matrixOp_col {I J : Type} [Period] [Fintype I] [Fintype J] {F : ESU → Matrix J I ℂ}
    (hF : MemLp F 2 cylVol) (p) :
      Fits 1 ((matrixOp F).col p)
  mat {I J : Type} [Period] [Fintype I] [Fintype J] {F : ESU → Matrix J I ℂ}
    {u g} (hg : CRep u g) (hp : Per F) (hF : MemLp F ⊤ cylVol) :
      CRep (matrixOp F u) (fun x => F x *ᵥ g x)

  mbd_matrixOp_exact {I J : Type} [Period] [Fintype I] [Fintype J] {F : ESU → Matrix J I ℂ}
    (hF : AEStronglyMeasurable F cylVol) {A} (hA : 0 ≤ A)
    (hb : ∀ᵐ x ∂cylVol, ∀ v : Arr I, ∑ j, ‖(F x *ᵥ v) j‖ ^ 2 ≤ A ^ 2 * ∑ i, ‖v i‖ ^ 2) :
      MBd 1 1 (matrixOp F) A
  mbd_matrixOp {I J : Type} [Period] [Fintype I] [Fintype J] {F : ESU → Matrix J I ℂ}
    (hF : AEStronglyMeasurable F cylVol) {A} (hb : ∀ᵐ x ∂cylVol, ‖F x‖ ≤ A) :
      MBd 1 1 (matrixOp F) (dimCost I J * A)
  mmaps_matrixOp {I J : Type} [Period] [Fintype I] [Fintype J] {F : ESU → Matrix J I ℂ}
    (hF : MemLp F ⊤ cylVol) :
      MMaps 1 1 (matrixOp F)

export Base.CMatrix (matrixOp_congr matrixOp_const matrixOp_one matrixOp_col matrixOp_col_wave
  matrixOp_mul_matrixOp matrixOp_get matrixOp_coeff fits_matrixOp_col mbd_matrixOp_exact
  mbd_matrixOp mmaps_matrixOp)

namespace CRep
export Base.CMatrix (mat)
end CRep

class Base.CScalar : Prop where
  scalarOp_congr {I : Type} [Period] {f g : ESU → ℂ} (h : f =ᵐ[cylVol] g) :
      scalarOp (I := I) f = scalarOp g
  scalarOp_const {I : Type} [Period] (c : ℂ) :
      scalarOp (I := I) (fun _ => c) = c • 1
  scalarOp_one {I : Type} [Period] :
      scalarOp (I := I) 1 = 1
  scalarOp_col {I : Type} [Period] (f : ESU → ℂ) (p : CIdx × I) :
      (scalarOp f).col p = coeff (fun x => f x • cWave p x)
  scalarOp_get {I : Type} [Period] {f : ESU → ℂ} (hf : Integrable f cylVol) (q p : CIdx × I) :
      (scalarOp f).get q p =
        (∫ x, conj (cmode q.1 x) * (f x * cmode p.1 x) ∂cylVol) * unit p.2 q.2

  scalarOp_mul_scalarOp {I : Type} [Period] [Fintype I] {f : ESU → ℂ}
    (hf : MemLp f 2 cylVol) {g} (hg : MemLp g 2 cylVol) :
      scalarOp (I := I) f ⊚ scalarOp g = scalarOp (fun x => f x * g x)
  scalarOp_coeff {I : Type} [Period] [Fintype I] {f : ESU → ℂ}
    (hf : MemLp f 2 cylVol) {g : ESU → Arr I} (hg : MemLp g 2 cylVol) :
      scalarOp f (coeff g) = coeff (fun x => f x • g x)
  fits_scalarOp_col {I : Type} [Period] [Fintype I] {f : ESU → ℂ}
    (hf : MemLp f 2 cylVol) (p : CIdx × I) :
      Fits 1 ((scalarOp f).col p)
  scalar {I : Type} [Period] [Fintype I] {f : ESU → ℂ}
    {u : CField I} {g} (hg : CRep u g) (hp : Per f) (hf : MemLp f ⊤ cylVol) :
      CRep (scalarOp f u) (fun x => f x • g x)
  mbd_scalarOp {I : Type} [Period] [Fintype I] {f : ESU → ℂ}
    (hf : AEStronglyMeasurable f cylVol) {A} (hb : ∀ᵐ x ∂cylVol, ‖f x‖ ≤ A) :
      MBd 1 1 (scalarOp (I := I) f) A
  mmaps_scalarOp {I : Type} [Period] [Fintype I] {f : ESU → ℂ} (hf : MemLp f ⊤ cylVol) :
      MMaps 1 1 (scalarOp (I := I) f)

  matrixOp_mul_scalarOp {I J : Type} [Period] [Fintype I] [Fintype J] {F : ESU → Matrix J I ℂ} {f : ESU → ℂ}
    (hF : MemLp F 2 cylVol) (hf : MemLp f 2 cylVol) :
      matrixOp F ⊚ scalarOp f = matrixOp (fun x => f x • F x)
  scalarOp_mul_matrixOp {I J : Type} [Period] [Fintype I] [Fintype J] {F : ESU → Matrix J I ℂ} {f : ESU → ℂ}
    (hf : MemLp f 2 cylVol) (hF : MemLp F 2 cylVol) :
      scalarOp f ⊚ matrixOp F = matrixOp (fun x => f x • F x)

export Base.CScalar (scalarOp_congr scalarOp_const scalarOp_one scalarOp_col scalarOp_get
  scalarOp_mul_scalarOp scalarOp_coeff fits_scalarOp_col mbd_scalarOp mmaps_scalarOp
  matrixOp_mul_scalarOp scalarOp_mul_matrixOp)

namespace CRep
export Base.CScalar (scalar)
end CRep

class Base.SMatrix : Prop where
  smatrixOp_congr {I J : Type} {F G : S3 → Matrix J I ℂ} (h : F =ᵐ[area3] G) :
      smatrixOp F = smatrixOp G
  smatrixOp_const {I J : Type} (M : Matrix J I ℂ) :
      smatrixOp (fun _ => M) = MatOp.mmul (fun _ => M)

  smatrixOp_one {I : Type} [DecidableEq I] :
      smatrixOp (fun _ => (1 : Matrix I I ℂ)) = 1
  smatrixOp_col {I : Type} {J : Type} (F : S3 → Matrix J I ℂ) (p) :
      (smatrixOp F).col p = scoeff (fun x j => F x j p.2 * psi p.1 x)

  smatrixOp_col_wave {I J : Type} [Fintype I] [Fintype J] (F : S3 → Matrix J I ℂ) (p) :
      (smatrixOp F).col p = scoeff (fun x => F x *ᵥ sWave p x)
  smatrixOp_mul_smatrixOp {I J : Type} [Fintype I] [Fintype J] {K : Type} [Fintype K]
    {F : S3 → Matrix K J ℂ} {G : S3 → Matrix J I ℂ}
    (hF : MemLp F 2 area3) (hG : MemLp G 2 area3) :
      smatrixOp F ⊚ smatrixOp G = smatrixOp (fun x => F x * G x)

  smatrixOp_get {I J : Type} [Fintype I] [Fintype J] {F : S3 → Matrix J I ℂ}
    (hF : Integrable F area3) (q p) :
      (smatrixOp F).get q p =
        ∫ x, conj (psi q.1 x) * (F x q.2 p.2 * psi p.1 x) ∂area3
  smatrixOp_scoeff {I J : Type} [Fintype I] [Fintype J] {F : S3 → Matrix J I ℂ}
    (hF : MemLp F 2 area3) {g} (hg : MemLp g 2 area3) :
      smatrixOp F (scoeff g) = scoeff (fun x => F x *ᵥ g x)
  fits_smatrixOp_col {I J : Type} [Fintype I] [Fintype J] {F : S3 → Matrix J I ℂ}
    (hF : MemLp F 2 area3) (p) :
      Fits 1 ((smatrixOp F).col p)
  mat {I J : Type} [Fintype I] [Fintype J] {F : S3 → Matrix J I ℂ}
    {u g} (hg : SRep u g) (hF : MemLp F ⊤ area3) :
      SRep (smatrixOp F u) (fun x => F x *ᵥ g x)

  mbd_smatrixOp_exact {I J : Type} [Fintype I] [Fintype J] {F : S3 → Matrix J I ℂ}
    (hF : AEStronglyMeasurable F area3) {A} (hA : 0 ≤ A)
    (hb : ∀ᵐ x ∂area3, ∀ v : Arr I, ∑ j, ‖(F x *ᵥ v) j‖ ^ 2 ≤ A ^ 2 * ∑ i, ‖v i‖ ^ 2) :
      MBd 1 1 (smatrixOp F) A
  mbd_smatrixOp {I J : Type} [Fintype I] [Fintype J] {F : S3 → Matrix J I ℂ}
    (hF : AEStronglyMeasurable F area3) {A} (hb : ∀ᵐ x ∂area3, ‖F x‖ ≤ A) :
      MBd 1 1 (smatrixOp F) (dimCost I J * A)
  mmaps_smatrixOp {I J : Type} [Fintype I] [Fintype J] {F : S3 → Matrix J I ℂ}
    (hF : MemLp F ⊤ area3) :
      MMaps 1 1 (smatrixOp F)

export Base.SMatrix (smatrixOp_congr smatrixOp_const smatrixOp_one smatrixOp_col smatrixOp_col_wave
  smatrixOp_mul_smatrixOp smatrixOp_get smatrixOp_scoeff fits_smatrixOp_col mbd_smatrixOp_exact
  mbd_smatrixOp mmaps_smatrixOp)

namespace SRep
export Base.SMatrix (mat)
end SRep

class Base.SScalar : Prop where
  sscalarOp_congr {I : Type} {f g : S3 → ℂ} (h : f =ᵐ[area3] g) :
      sscalarOp (I := I) f = sscalarOp g
  sscalarOp_const {I : Type} (c : ℂ) :
      sscalarOp (I := I) (fun _ => c) = c • 1
  sscalarOp_one {I : Type} :
      sscalarOp (I := I) 1 = 1
  sscalarOp_col {I : Type} (f : S3 → ℂ) (p : S3.Freq × I) :
      (sscalarOp f).col p = scoeff (fun x => f x • sWave p x)
  sscalarOp_get {I : Type} {f : S3 → ℂ} (hf : Integrable f area3) (q p : S3.Freq × I) :
      (sscalarOp f).get q p =
        (∫ x, conj (psi q.1 x) * (f x * psi p.1 x) ∂area3) * unit p.2 q.2

  sscalarOp_mul_sscalarOp {I : Type} [Fintype I] {f : S3 → ℂ}
    (hf : MemLp f 2 area3) {g} (hg : MemLp g 2 area3) :
      sscalarOp (I := I) f ⊚ sscalarOp g = sscalarOp (fun x => f x * g x)
  sscalarOp_scoeff {I : Type} [Fintype I] {f : S3 → ℂ}
    (hf : MemLp f 2 area3) {g : S3 → Arr I} (hg : MemLp g 2 area3) :
      sscalarOp f (scoeff g) = scoeff (fun x => f x • g x)
  fits_sscalarOp_col {I : Type} [Fintype I] {f : S3 → ℂ} (hf : MemLp f 2 area3) (p : S3.Freq × I) :
      Fits 1 ((sscalarOp f).col p)
  scalar {I : Type} [Fintype I] {f : S3 → ℂ}
    {u : SField I} {g} (hg : SRep u g) (hf : MemLp f ⊤ area3) :
      SRep (sscalarOp f u) (fun x => f x • g x)
  mbd_sscalarOp {I : Type} [Fintype I] {f : S3 → ℂ}
    (hf : AEStronglyMeasurable f area3) {A} (hb : ∀ᵐ x ∂area3, ‖f x‖ ≤ A) :
      MBd 1 1 (sscalarOp (I := I) f) A
  mmaps_sscalarOp {I : Type} [Fintype I] {f : S3 → ℂ} (hf : MemLp f ⊤ area3) :
      MMaps 1 1 (sscalarOp (I := I) f)

  smatrixOp_mul_sscalarOp {I J : Type} [Fintype I] [Fintype J] {F : S3 → Matrix J I ℂ} {f : S3 → ℂ}
    (hF : MemLp F 2 area3) (hf : MemLp f 2 area3) :
      smatrixOp F ⊚ sscalarOp f = smatrixOp (fun x => f x • F x)
  sscalarOp_mul_smatrixOp {I J : Type} [Fintype I] [Fintype J] {F : S3 → Matrix J I ℂ} {f : S3 → ℂ}
    (hf : MemLp f 2 area3) (hF : MemLp F 2 area3) :
      sscalarOp f ⊚ smatrixOp F = smatrixOp (fun x => f x • F x)

export Base.SScalar (sscalarOp_congr sscalarOp_const sscalarOp_one sscalarOp_col sscalarOp_get
  sscalarOp_mul_sscalarOp sscalarOp_scoeff fits_sscalarOp_col mbd_sscalarOp mmaps_sscalarOp
  smatrixOp_mul_sscalarOp sscalarOp_mul_smatrixOp)

namespace SRep
export Base.SScalar (scalar)
end SRep

/-! ## Regularity of multipliers -/

class Base.CRegular : Prop where
  comm_frameOp_matrixOp {I J : Type} [Period] [Fintype I] [Fintype J] {F : ESU → Matrix J I ℂ}
    (hp : Per F) (hc : Cm ESU 1 F) (i) :
      frameOp i ⊚ matrixOp F - matrixOp F ⊚ frameOp i =
        matrixOp (Ederiv i F)
  mbd_matrixOp_full {I J : Type} [Period] [Fintype I] [Fintype J] {F : ESU → Matrix J I ℂ}
    (hp : Per F) {n : ℕ} (hc : Cm ESU n F) {A : ℝ}
    (hb : ∀ l : List (Fin 4), l.length ≤ n → ∀ x, ‖Ederivs l F x‖ ≤ A)
    {s : ℝ} (hs : |s| ≤ n) :
      MBd (full s) (full s) (matrixOp F) (5 ^ n * (dimCost I J * A))
  mmaps_matrixOp_full {I J : Type} [Period] [Fintype I] [Fintype J] {F : ESU → Matrix J I ℂ}
    (hp : Per F) {n : ℕ} (hc : Cm ESU n F) {s : ℝ} (hs : |s| ≤ n) :
      MMaps (full s) (full s) (matrixOp F)

  comm_frameOp_scalarOp {I : Type} [Period] [Fintype I] {f : ESU → ℂ}
    (hp : Per f) (hc : Cm ESU 1 f) (i) :
      frameOp (I := I) i ⊚ scalarOp f - scalarOp f ⊚ frameOp i =
        scalarOp (Ederiv i f)
  mbd_scalarOp_full {I : Type} [Period] [Fintype I] {f : ESU → ℂ}
    (hp : Per f) {n : ℕ} (hc : Cm ESU n f) {A : ℝ}
    (hb : ∀ l : List (Fin 4), l.length ≤ n → ∀ x, ‖Ederivs l f x‖ ≤ A)
    {s : ℝ} (hs : |s| ≤ n) :
      MBd (full s) (full s) (scalarOp (I := I) f) (5 ^ n * A)
  mmaps_scalarOp_full {I : Type} [Period] [Fintype I] {f : ESU → ℂ}
    (hp : Per f) {n : ℕ} (hc : Cm ESU n f) {s : ℝ} (hs : |s| ≤ n) :
      MMaps (full s) (full s) (scalarOp (I := I) f)

export Base.CRegular (comm_frameOp_matrixOp mbd_matrixOp_full mmaps_matrixOp_full
  comm_frameOp_scalarOp mbd_scalarOp_full mmaps_scalarOp_full)

class Base.SRegular : Prop where
  comm_sframeOp_smatrixOp {I J : Type} [Fintype I] [Fintype J] {F : S3 → Matrix J I ℂ}
    (hc : Cm S3 1 F) (i) :
      sframeOp i ⊚ smatrixOp F - smatrixOp F ⊚ sframeOp i =
        smatrixOp (Qderiv i F)
  mbd_smatrixOp_spat {I J : Type} [Fintype I] [Fintype J] {F : S3 → Matrix J I ℂ}
    {n : ℕ} (hc : Cm S3 n F) {A : ℝ}
    (hb : ∀ l : List (Fin 3), l.length ≤ n → ∀ x, ‖Qderivs l F x‖ ≤ A)
    {s : ℝ} (hs : |s| ≤ n) :
      MBd (spat s) (spat s) (smatrixOp F) (5 ^ n * (dimCost I J * A))
  mmaps_smatrixOp_spat {I J : Type} [Fintype I] [Fintype J] {F : S3 → Matrix J I ℂ}
    {n : ℕ} (hc : Cm S3 n F) {s : ℝ} (hs : |s| ≤ n) :
      MMaps (spat s) (spat s) (smatrixOp F)

  comm_sframeOp_sscalarOp {I : Type} [Fintype I] {f : S3 → ℂ} (hc : Cm S3 1 f) (i) :
      sframeOp (I := I) i ⊚ sscalarOp f - sscalarOp f ⊚ sframeOp i =
        sscalarOp (Qderiv i f)
  mbd_sscalarOp_spat {I : Type} [Fintype I] {f : S3 → ℂ} {n : ℕ} (hc : Cm S3 n f) {A : ℝ}
    (hb : ∀ l : List (Fin 3), l.length ≤ n → ∀ x, ‖Qderivs l f x‖ ≤ A)
    {s : ℝ} (hs : |s| ≤ n) :
      MBd (spat s) (spat s) (sscalarOp (I := I) f) (5 ^ n * A)
  mmaps_sscalarOp_spat {I : Type} [Fintype I] {f : S3 → ℂ}
    {n : ℕ} (hc : Cm S3 n f) {s : ℝ} (hs : |s| ≤ n) :
      MMaps (spat s) (spat s) (sscalarOp (I := I) f)

export Base.SRegular (comm_sframeOp_smatrixOp mbd_smatrixOp_spat mmaps_smatrixOp_spat
  comm_sframeOp_sscalarOp mbd_sscalarOp_spat mmaps_sscalarOp_spat)

class Base.SliceRegular : Prop where
  mbd_smatrixOp_slice {I J : Type} [Fintype I] [Fintype J] {F : S3 → Matrix J I ℂ}
    {n : ℕ} (hc : Cm S3 n F) {A : ℝ}
    (hb : ∀ l : List (Fin 3), l.length ≤ n → ∀ x, ‖Qderivs l F x‖ ≤ A)
    (t : ℝ) {s : ℝ} (hs : |s| ≤ n) :
      MBd (slice t s) (slice t s) (smatrixOp F) (5 ^ n * (dimCost I J * A))
  mbd_sscalarOp_slice {I : Type} [Fintype I] {f : S3 → ℂ}
    {n : ℕ} (hc : Cm S3 n f) {A : ℝ}
    (hb : ∀ l : List (Fin 3), l.length ≤ n → ∀ x, ‖Qderivs l f x‖ ≤ A)
    (t : ℝ) {s : ℝ} (hs : |s| ≤ n) :
      MBd (slice t s) (slice t s) (sscalarOp (I := I) f) (5 ^ n * A)

  mbd_matrixOp_cspat {I J : Type} [Period] [Fintype I] [Fintype J] {F : ESU → Matrix J I ℂ}
    (hp : Per F) {n : ℕ} (hc : Cm ESU n F) {A : ℝ}
    (hb : ∀ l : List (Fin 4), l.length ≤ n → ∀ x, ‖Ederivs l F x‖ ≤ A)
    {s : ℝ} (hs : |s| ≤ n) :
      MBd (cspat s) (cspat s) (matrixOp F) (5 ^ n * (dimCost I J * A))
  mbd_scalarOp_cspat {I : Type} [Period] [Fintype I] {f : ESU → ℂ}
    (hp : Per f) {n : ℕ} (hc : Cm ESU n f) {A : ℝ}
    (hb : ∀ l : List (Fin 4), l.length ≤ n → ∀ x, ‖Ederivs l f x‖ ≤ A)
    {s : ℝ} (hs : |s| ≤ n) :
      MBd (cspat s) (cspat s) (scalarOp (I := I) f) (5 ^ n * A)

export Base.SliceRegular (mbd_smatrixOp_slice mbd_sscalarOp_slice mbd_matrixOp_cspat
  mbd_scalarOp_cspat)

/-- Bounded periodic temporal jet (e.g. piecewise smooth across a fixed spatial seam). -/
structure TempJet [Period] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) (F : ℕ → ESU → E) (A : ℝ) : Prop where
  per (j : ℕ) (hj : j ≤ n) : Per (F j)
  meas (j : ℕ) (hj : j ≤ n) : AEStronglyMeasurable (F j) cylVol
  bound (j : ℕ) (hj : j ≤ n) : ∀ᵐ x ∂cylVol, ‖F j x‖ ≤ A
  deriv (j : ℕ) (hj : j < n) :
    ∀ᵐ q ∂area3, ∀ t, HasDerivAt (fun s => F j (s,q)) (F (j+1) (t,q)) t

class Base.TemporalRegular : Prop where
  tempJet_cm [Period] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ESU → E}
    (hp : Per f) {n : ℕ} (hc : Cm ESU n f) {A : ℝ}
    (hb : ∀ j ≤ n, ∀ x, ‖Ederivs (List.replicate j 0) f x‖ ≤ A) :
      TempJet n (fun j => Ederivs (List.replicate j 0) f) A

  comm_frameOp_zero_matrixOp {I J : Type} [Period] [Fintype I] [Fintype J]
    {F G : ESU → Matrix J I ℂ}
    (hp : Per F) (hf : Integrable F cylVol) (hg : Integrable G cylVol)
    (hd : ∀ᵐ q ∂area3, ∀ t, HasDerivAt (fun s => F (s,q)) (G (t,q)) t) :
      frameOp 0 ⊚ matrixOp F - matrixOp F ⊚ frameOp 0 = matrixOp G
  mbd_matrix {I J : Type} [Period] [Fintype I] [Fintype J] {F : ℕ → ESU → Matrix J I ℂ} {n A}
    (h : TempJet n F A) {s : ℝ} (hs : |s| ≤ n) :
      MBd (temp s) (temp s) (matrixOp (F 0)) (3 ^ n * (dimCost I J * A))
  mbd_matrixOp_temp {I J : Type} [Period] [Fintype I] [Fintype J] {F : ESU → Matrix J I ℂ}
    (hp : Per F) {n : ℕ} (hc : Cm ESU n F) {A : ℝ}
    (hb : ∀ l : List (Fin 4), l.length ≤ n → ∀ x, ‖Ederivs l F x‖ ≤ A)
    {s : ℝ} (hs : |s| ≤ n) :
      MBd (temp s) (temp s) (matrixOp F) (5 ^ n * (dimCost I J * A))

  comm_frameOp_zero_scalarOp {I : Type} [Period] [Fintype I] {f g : ESU → ℂ}
    (hp : Per f) (hf : Integrable f cylVol) (hg : Integrable g cylVol)
    (hd : ∀ᵐ q ∂area3, ∀ t, HasDerivAt (fun s => f (s,q)) (g (t,q)) t) :
      frameOp (I := I) 0 ⊚ scalarOp f - scalarOp f ⊚ frameOp 0 = scalarOp g
  mbd_scalar {I : Type} [Period] [Fintype I] {f : ℕ → ESU → ℂ} {n A}
    (h : TempJet n f A) {s : ℝ} (hs : |s| ≤ n) :
      MBd (temp s) (temp s) (scalarOp (I := I) (f 0)) (3 ^ n * A)
  mbd_scalarOp_temp {I : Type} [Period] [Fintype I] {f : ESU → ℂ}
    (hp : Per f) {n : ℕ} (hc : Cm ESU n f) {A : ℝ}
    (hb : ∀ l : List (Fin 4), l.length ≤ n → ∀ x, ‖Ederivs l f x‖ ≤ A)
    {s : ℝ} (hs : |s| ≤ n) :
      MBd (temp s) (temp s) (scalarOp (I := I) f) (5 ^ n * A)

  frameOp_zero_coeff {I : Type} [Period] [Fintype I] {f g : ESU → Arr I}
    (hp : Per f) (hf : Integrable f cylVol) (hg : Integrable g cylVol)
    (hd : ∀ᵐ q ∂area3, ∀ t, HasDerivAt (fun s => f (s,q)) (g (t,q)) t) :
      frameOp 0 (coeff f) = coeff g

export Base.TemporalRegular (tempJet_cm comm_frameOp_zero_matrixOp mbd_matrixOp_temp
  comm_frameOp_zero_scalarOp mbd_scalarOp_temp frameOp_zero_coeff)

namespace TempJet
export Base.TemporalRegular (mbd_matrix mbd_scalar)
end TempJet

/-! ## Physical symmetries -/

class Base.CSymmetry : Prop where
  barOp_coeff {I : Type} [Period] (f : ESU → Arr I) :
      barOp (coeff f) = coeff (fun x => star (f x))
  barMat_matrixOp {I : Type} [Period] {J : Type} (F : ESU → Matrix J I ℂ) :
      barMat (matrixOp F) = matrixOp (fun x => (F x).map conj)
  barMat_scalarOp {I : Type} [Period] (f : ESU → ℂ) :
      barMat (scalarOp (I := I) f) = scalarOp (fun x => conj (f x))

  mirrorOp_coeff {I : Type} [Period] [Fintype I] {f : ESU → Arr I} (hf : Integrable f cylVol) :
      mirrorOp (coeff f) = coeff (fun x => f (ESU.mirror x))
  oppositeOp_coeff {I : Type} [Period] [Fintype I] {f : ESU → Arr I} (hf : Integrable f cylVol) :
      oppositeOp (coeff f) = coeff (fun x => f (ESU.opposite x))
  mirrorOp_scalarOp {I : Type} [Period] [Fintype I] {f} (hf : Integrable f cylVol) :
      mirrorOp (I := I) ⊚ scalarOp f =
        scalarOp (fun x => f (ESU.mirror x)) ⊚ mirrorOp
  oppositeOp_scalarOp {I : Type} [Period] [Fintype I] {f} (hf : Integrable f cylVol) :
      oppositeOp (I := I) ⊚ scalarOp f =
        scalarOp (fun x => f (ESU.opposite x)) ⊚ oppositeOp

  mirrorOp_matrixOp {I J : Type} [Period] [Fintype I] [Fintype J] {F : ESU → Matrix J I ℂ}
    (hF : Integrable F cylVol) :
      mirrorOp ⊚ matrixOp F =
        matrixOp (fun x => F (ESU.mirror x)) ⊚ mirrorOp
  oppositeOp_matrixOp {I J : Type} [Period] [Fintype I] [Fintype J] {F : ESU → Matrix J I ℂ}
    (hF : Integrable F cylVol) :
      oppositeOp ⊚ matrixOp F =
        matrixOp (fun x => F (ESU.opposite x)) ⊚ oppositeOp

  bar {I : Type} [Period] [Fintype I] {u : CField I} {f} (hf : CRep u f) :
      CRep (barOp u) (fun x => star (f x))
  mirror {I : Type} [Period] [Fintype I] {u : CField I} {f} (hf : CRep u f) :
      CRep (mirrorOp u) (fun x => f (ESU.mirror x))
  opposite {I : Type} [Period] [Fintype I] {u : CField I} {f} (hf : CRep u f) :
      CRep (oppositeOp u) (fun x => f (ESU.opposite x))
  toFn_barOp {I : Type} [Period] [Fintype I] {u : CField I} (hu : Fits 1 u) (x) :
      toFn (barOp u) x = star (toFn u x)
  toFn_mirrorOp {I : Type} [Period] [Fintype I] {u : CField I} (hu : Fits 1 u) (x) :
      toFn (mirrorOp u) x = toFn u (ESU.mirror x)
  toFn_oppositeOp {I : Type} [Period] [Fintype I] {u : CField I} (hu : Fits 1 u) (x) :
      toFn (oppositeOp u) x = toFn u (ESU.opposite x)

  colFin_mirrorOp {I : Type} : (mirrorOp (I := I)).ColFin
  rowFin_mirrorOp {I : Type} : (mirrorOp (I := I)).RowFin
  barMat_mirrorOp {I : Type} : barMat (mirrorOp (I := I)) = mirrorOp
  barMat_oppositeOp {I : Type} : barMat (oppositeOp (I := I)) = oppositeOp
  mirrorOp_oppositeOp {I : Type} :
      mirrorOp (I := I) ⊚ oppositeOp = oppositeOp ⊚ mirrorOp

export Base.CSymmetry (barOp_coeff barMat_matrixOp barMat_scalarOp mirrorOp_coeff oppositeOp_coeff
  mirrorOp_scalarOp oppositeOp_scalarOp mirrorOp_matrixOp oppositeOp_matrixOp toFn_barOp
  toFn_mirrorOp toFn_oppositeOp colFin_mirrorOp rowFin_mirrorOp barMat_mirrorOp barMat_oppositeOp
  mirrorOp_oppositeOp)

namespace CRep
export Base.CSymmetry (bar mirror opposite)
end CRep

class Base.SSymmetry : Prop where
  sbarOp_scoeff {I : Type} (f : S3 → Arr I) :
      sbarOp (scoeff f) = scoeff (fun x => star (f x))
  sbarMat_smatrixOp {I : Type} {J : Type} (F : S3 → Matrix J I ℂ) :
      sbarMat (smatrixOp F) = smatrixOp (fun x => (F x).map conj)
  sbarMat_sscalarOp {I : Type} (f : S3 → ℂ) :
      sbarMat (sscalarOp (I := I) f) = sscalarOp (fun x => conj (f x))

  smirrorOp_scoeff {I : Type} [Fintype I] {f : S3 → Arr I} (hf : Integrable f area3) :
      smirrorOp (scoeff f) = scoeff (fun x => f (S3.mirror x))
  soppositeOp_scoeff {I : Type} [Fintype I] {f : S3 → Arr I} (hf : Integrable f area3) :
      soppositeOp (scoeff f) = scoeff (fun x => f (-x))
  smirrorOp_sscalarOp {I : Type} [Fintype I] {f} (hf : Integrable f area3) :
      smirrorOp (I := I) ⊚ sscalarOp f =
        sscalarOp (fun x => f (S3.mirror x)) ⊚ smirrorOp
  soppositeOp_sscalarOp {I : Type} [Fintype I] {f} (hf : Integrable f area3) :
      soppositeOp (I := I) ⊚ sscalarOp f =
        sscalarOp (fun x => f (-x)) ⊚ soppositeOp

  smirrorOp_smatrixOp {I J : Type} [Fintype I] [Fintype J] {F : S3 → Matrix J I ℂ}
    (hF : Integrable F area3) :
      smirrorOp ⊚ smatrixOp F =
        smatrixOp (fun x => F (S3.mirror x)) ⊚ smirrorOp
  soppositeOp_smatrixOp {I J : Type} [Fintype I] [Fintype J] {F : S3 → Matrix J I ℂ}
    (hF : Integrable F area3) :
      soppositeOp ⊚ smatrixOp F =
        smatrixOp (fun x => F (-x)) ⊚ soppositeOp

  bar {I : Type} [Fintype I] {u : SField I} {f} (hf : SRep u f) :
      SRep (sbarOp u) (fun x => star (f x))
  mirror {I : Type} [Fintype I] {u : SField I} {f} (hf : SRep u f) :
      SRep (smirrorOp u) (fun x => f (S3.mirror x))
  opposite {I : Type} [Fintype I] {u : SField I} {f} (hf : SRep u f) :
      SRep (soppositeOp u) (fun x => f (-x))
  stoFn_sbarOp {I : Type} [Fintype I] {u : SField I} (hu : Fits 1 u) (x) :
      stoFn (sbarOp u) x = star (stoFn u x)
  stoFn_smirrorOp {I : Type} [Fintype I] {u : SField I} (hu : Fits 1 u) (x) :
      stoFn (smirrorOp u) x = stoFn u (S3.mirror x)
  stoFn_soppositeOp {I : Type} [Fintype I] {u : SField I} (hu : Fits 1 u) (x) :
      stoFn (soppositeOp u) x = stoFn u (-x)

  colFin_smirrorOp {I : Type} : (smirrorOp (I := I)).ColFin
  rowFin_smirrorOp {I : Type} : (smirrorOp (I := I)).RowFin
  sbarMat_smirrorOp {I : Type} : sbarMat (smirrorOp (I := I)) = smirrorOp
  sbarMat_soppositeOp {I : Type} : sbarMat (soppositeOp (I := I)) = soppositeOp
  smirrorOp_soppositeOp {I : Type} :
      smirrorOp (I := I) ⊚ soppositeOp = soppositeOp ⊚ smirrorOp

export Base.SSymmetry (sbarOp_scoeff sbarMat_smatrixOp sbarMat_sscalarOp smirrorOp_scoeff
  soppositeOp_scoeff smirrorOp_sscalarOp soppositeOp_sscalarOp smirrorOp_smatrixOp
  soppositeOp_smatrixOp stoFn_sbarOp stoFn_smirrorOp stoFn_soppositeOp colFin_smirrorOp
  rowFin_smirrorOp sbarMat_smirrorOp sbarMat_soppositeOp smirrorOp_soppositeOp)

namespace SRep
export Base.SSymmetry (bar mirror opposite)
end SRep

class Base.ShiftTheory : Prop where
  barMat_shiftOp {I : Type} [Period] (s) : barMat (shiftOp (I := I) s) = shiftOp s

  shiftOp_coeff {I : Type} [Period] [Fintype I]
    {f : ESU → Arr I} (hp : Per f) (hf : Integrable f cylVol) (s) :
      shiftOp s (coeff f) = coeff (fun x => f (ESU.shift s x))
  shift {I : Type} [Period] [Fintype I] {u : CField I} {f} (hf : CRep u f) (s) :
      CRep (shiftOp s u) (fun x => f (ESU.shift s x))
  shiftOp_scalarOp {I : Type} [Period] [Fintype I] {f} (hp : Per f) (hf : Integrable f cylVol) (s) :
      shiftOp (I := I) s ⊚ scalarOp f =
        scalarOp (fun x => f (ESU.shift s x)) ⊚ shiftOp s
  shiftOp_matrixOp {I : Type} [Period] [Fintype I] {J : Type} [Fintype J] {F : ESU → Matrix J I ℂ}
    (hp : Per F) (hF : Integrable F cylVol) (s) :
      shiftOp s ⊚ matrixOp F = matrixOp (fun x => F (ESU.shift s x)) ⊚ shiftOp s

export Base.ShiftTheory (barMat_shiftOp shiftOp_coeff shiftOp_scalarOp shiftOp_matrixOp)

namespace CRep
export Base.ShiftTheory (shift)
end CRep

/-! ## Absolute convergence -/

namespace MatOp
variable {I J K : Type}

/-- Absolute convergence of matrix application. -/
def AppOK (T : MatOp I J) (u : Arr I) : Prop :=
  ∀ j, Summable (fun i => T.get j i * u i)

/-- Absolute convergence of matrix multiplication (entrywise).
Not an associativity criterion. -/
def CompOK (T : MatOp J K) (S : MatOp I J) : Prop :=
  ∀ i, T.AppOK (S.col i)

end MatOp

class Base.AbsoluteApp : Prop where
  hasSum {I J : Type} {T : MatOp I J} {u : Arr I} (h : T.AppOK u) (j) :
      HasSum (fun i => T.get j i * u i) (T u j)
  of_finSupp {I J : Type} {T : MatOp I J} {u : Arr I} (hu : FinSupp u) : T.AppOK u
  of_rowFin {I J : Type} {T : MatOp I J} {u : Arr I} (hT : T.RowFin) : T.AppOK u
  of_fits {I J : Type} {T : MatOp I J} {u : Arr I}
    {w} (hT : ∀ j, Fits w⁻¹ (T†.col j)) (hu : Fits w u) : T.AppOK u
  of_one {I J : Type} {T : MatOp I J} {u : Arr I}
    (hT : ∀ j, Fits 1 (T†.col j)) (hu : Fits 1 u) : T.AppOK u
  of_mmaps {I J : Type} {T : MatOp I J} {u : Arr I}
    {w z} (hT : MMaps w z T) (hu : Fits w u) : T.AppOK u

namespace MatOp.AppOK
export Base.AbsoluteApp (hasSum of_finSupp of_rowFin of_fits of_one of_mmaps)
end MatOp.AppOK

class Base.AbsoluteComp : Prop where
  hasSum {I J K : Type} {T : MatOp J K} {S : MatOp I J} (h : T.CompOK S) (k i) :
      HasSum (fun j => T.get k j * S.get j i) ((T ⊚ S).get k i)
  dag {I J K : Type} {T : MatOp J K} {S : MatOp I J} (h : T.CompOK S) : S†.CompOK T†
  of_colFin {I J K : Type} {T : MatOp J K} {S : MatOp I J} (hS : S.ColFin) : T.CompOK S
  of_rowFin {I J K : Type} {T : MatOp J K} {S : MatOp I J} (hT : T.RowFin) : T.CompOK S
  of_fits {I J K : Type} {T : MatOp J K} {S : MatOp I J}
    {w} (hT : ∀ k, Fits w⁻¹ (T†.col k)) (hS : ∀ i, Fits w (S.col i)) :
      T.CompOK S
  of_one {I J K : Type} {T : MatOp J K} {S : MatOp I J}
    (hT : ∀ k, Fits 1 (T†.col k)) (hS : ∀ i, Fits 1 (S.col i)) :
      T.CompOK S
  of_mmaps {I J K : Type} {T : MatOp J K} {S : MatOp I J}
    {v w z} (hT : MMaps w z T) (hS : MMaps v w S) : T.CompOK S

namespace MatOp.CompOK
export Base.AbsoluteComp (hasSum dag of_colFin of_rowFin of_fits of_one of_mmaps)
end MatOp.CompOK

/-! ## Signed conjugation -/

class Base.SignedTheory : Prop where
  colFin_op {I : Type} (s : Signed I) : s.op.ColFin
  rowFin_op {I : Type} (s : Signed I) : s.op.RowFin
  pair_bar {I : Type} (s : Signed I) {u v} (h : Summable (fun i => conj (u i) * v i)) :
      pair (s.bar u) (s.bar v) = conj (pair u v)
  pair_bar_of_fits {I : Type} (s : Signed I) {w} {u v} (hu : Fits w u) (hv : Fits w⁻¹ v) :
      pair (s.bar u) (s.bar v) = conj (pair u v)
  pair_bar_of_one {I : Type} (s : Signed I) {u v} (hu : Fits 1 u) (hv : Fits 1 v) :
      pair (s.bar u) (s.bar v) = conj (pair u v)
  bars_diag {I : Type} (s : Signed I) (d : Arr I) :
      s.bars s (MatOp.diag d) = MatOp.diag (fun i => conj (d (s.idx i)))

  bars_ap_bar {I J : Type} (s : Signed I) (t : Signed J) {T : MatOp I J} {u} (h : T.AppOK u) :
      s.bars t T (s.bar u) = t.bar (T u)
  bar_appOK {I J : Type} (s : Signed I) (t : Signed J) {T : MatOp I J}
    {u} (h : T.AppOK u) : (s.bars t T).AppOK (s.bar u)
  bars_colFin {I J : Type} (s : Signed I) (t : Signed J) {T : MatOp I J}
    (h : T.ColFin) : (s.bars t T).ColFin
  bars_rowFin {I J : Type} (s : Signed I) (t : Signed J) {T : MatOp I J}
    (h : T.RowFin) : (s.bars t T).RowFin
  mbd_bars {I J : Type} (s : Signed I) (t : Signed J) {T : MatOp I J} {w z A} (h : MBd w z T A)
    (hs : ∀ i, w (s.idx i) = w i) (ht : ∀ j, z (t.idx j) = z j) :
      MBd w z (s.bars t T) A

  bars_mul {I J K : Type} (s : Signed I) (r : Signed J) (t : Signed K)
    {T : MatOp J K} {S : MatOp I J} (h : T.CompOK S) :
      s.bars t (T ⊚ S) = r.bars t T ⊚ s.bars r S
  bars_compOK {I J K : Type} (s : Signed I) (r : Signed J) (t : Signed K)
    {T : MatOp J K} {S : MatOp I J} (h : T.CompOK S) :
      (r.bars t T).CompOK (s.bars r S)

namespace Signed
export Base.SignedTheory (colFin_op rowFin_op pair_bar pair_bar_of_fits pair_bar_of_one bars_diag
  bars_ap_bar bar_appOK bars_colFin bars_rowFin mbd_bars bars_mul bars_compOK)
end Signed

class Base.CBar : Prop where
  barMat_ap_barOp {I J : Type} {T : COp I J} {u} (h : T.AppOK u) :
      barMat T (barOp u) = barOp (T u)
  mbd_barMat {I J : Type} {T : COp I J}
    {w z A} (h : MBd w z T A) (hw : CRadial w) (hz : CRadial z) :
      MBd w z (barMat T) A
  barMat_mul {I J : Type} {T : COp I J} {K : Type} {S : COp K I} (h : T.CompOK S) :
      barMat (T ⊚ S) = barMat T ⊚ barMat S

export Base.CBar (barMat_ap_barOp mbd_barMat barMat_mul)

class Base.SBar : Prop where
  sbarMat_ap_sbarOp {I J : Type} {T : SOp I J} {u} (h : T.AppOK u) :
      sbarMat T (sbarOp u) = sbarOp (T u)
  mbd_sbarMat {I J : Type} {T : SOp I J}
    {w z A} (h : MBd w z T A) (hw : SRadial w) (hz : SRadial z) :
      MBd w z (sbarMat T) A
  sbarMat_mul {I J : Type} {T : SOp I J} {K : Type} {S : SOp K I} (h : T.CompOK S) :
      sbarMat (T ⊚ S) = sbarMat T ⊚ sbarMat S

export Base.SBar (sbarMat_ap_sbarOp mbd_sbarMat sbarMat_mul)

/-! ## Fibers at fixed time frequency -/

class Base.FiberSpace : Prop where
  ball_fiber {I : Type} {w : Wt (CIdx × I)} {u A} (hu : Ball w u A) (k) :
      Ball (wfiber k w) (fiber k u) A
  fits_fiber {I : Type} {w : Wt (CIdx × I)} {u} (hu : Fits w u) (k) :
      Fits (wfiber k w) (fiber k u)
  ball_inject {I : Type} {w : Wt (CIdx × I)} {k v A} :
      Ball w (inject k v) A ↔ Ball (wfiber k w) v A
  fits_inject {I : Type} {w : Wt (CIdx × I)} {k v} :
      Fits w (inject k v) ↔ Fits (wfiber k w) v

  ball_of_fiber {I : Type} {w : Wt (CIdx × I)}
    {u} (a : ℤ → ℝ) (h : ∀ k, Ball (wfiber k w) (fiber k u) (a k))
    {A : ℝ} (hA : 0 ≤ A) (ha : ∀ S : Finset ℤ, ∑ k ∈ S, a k ^ 2 ≤ A ^ 2) :
      Ball w u A
  hasSum_wnorm_fiber {I : Type} {w : Wt (CIdx × I)} {u} (hu : Fits w u) :
      HasSum (fun k => wnorm (wfiber k w) (fiber k u) ^ 2) (wnorm w u ^ 2)
  hasSum_pair_fiber {I : Type} {w : Wt (CIdx × I)} {u v} (hu : Fits w u) (hv : Fits w⁻¹ v) :
      HasSum (fun k => pair (fiber k u) (fiber k v)) (pair u v)
  pair_inject {I : Type} {w : Wt (CIdx × I)}
    {u} (hu : Fits w u) {k v} (hv : Fits (wfiber k w)⁻¹ v) :
      pair (inject k v) u = pair v (fiber k u)

export Base.FiberSpace (ball_fiber fits_fiber ball_inject fits_inject ball_of_fiber
  hasSum_wnorm_fiber hasSum_pair_fiber pair_inject)

section
variable {I J : Type}

/-- Time-frequency block (output frequency, input frequency). -/
def fiberBlock (k l : ℤ) : COp I J →ₗ[ℂ] SOp I J where
  toFun T := ⟨fun q p => T.get ((k, q.1), q.2) ((l, p.1), p.2)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem fiberBlock_get (k l) (T : COp I J) (q p) :
    (fiberBlock k l T).get q p = T.get ((k, q.1), q.2) ((l, p.1), p.2) := rfl

attribute [irreducible] fiberBlock

theorem dag_fiberBlock (k l) (T : COp I J) :
    (fiberBlock k l T)† = fiberBlock l k T† := by
  ext
  rw [MatOp.dag_get, fiberBlock_get, fiberBlock_get, MatOp.dag_get]

theorem fiberBlock_fiberOp (k l) (T : ℤ → SOp I J) :
    fiberBlock k l (fiberOp T) = if k = l then T k else 0 := by
  ext
  rw [fiberBlock_get, fiberOp_get]
  by_cases h : k = l
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h]
    rfl

theorem fiberOp_injective :
    Function.Injective (fiberOp (I := I) (J := J)) := by
  intro T S h
  funext k
  simpa only [fiberBlock_fiberOp, ↓reduceIte] using congrArg (fiberBlock k k) h

theorem fiberBlock_ext {T S : COp I J} (h : ∀ k l, fiberBlock k l T = fiberBlock k l S) :
    T = S := by
  apply MatOp.ext
  rintro ⟨⟨k, q⟩, i⟩ ⟨⟨l, p⟩, j⟩
  rw [← fiberBlock_get k l T (q,i) (p,j), h, fiberBlock_get]

theorem fiberOp_fiberBlock {T : COp I J} (h : ∀ k l, k ≠ l → fiberBlock k l T = 0) :
    fiberOp (fun k => fiberBlock k k T) = T := by
  apply fiberBlock_ext
  intro k l
  rw [fiberBlock_fiberOp]
  split
  · subst l; rfl
  · exact (h _ _ ‹_›).symm

end

class Base.FiberAlgebra : Prop where
  fiber_fiberOp {I J : Type} {T : ℤ → SOp I J} {k u} (h : (T k).AppOK (fiber k u)) :
      fiber k (fiberOp T u) = T k (fiber k u)
  fiberOp_inject {I J : Type} {T : ℤ → SOp I J} {k v} (h : (T k).AppOK v) :
      fiberOp T (inject k v) = inject k (T k v)
  appOK_fiberOp {I J : Type} {T : ℤ → SOp I J} {u} :
      (fiberOp T).AppOK u ↔ ∀ k, (T k).AppOK (fiber k u)
  colFin_fiberOp {I J : Type} {T : ℤ → SOp I J} : (fiberOp T).ColFin ↔ ∀ k, (T k).ColFin
  rowFin_fiberOp {I J : Type} {T : ℤ → SOp I J} : (fiberOp T).RowFin ↔ ∀ k, (T k).RowFin

  mbd_fiberOp_iff {I J : Type} {T : ℤ → SOp I J} {w z A} :
      MBd w z (fiberOp T) A ↔ ∀ k, MBd (wfiber k w) (wfiber k z) (T k) A
  mbd_full_fiberOp_iff {I J : Type} {T : ℤ → SOp I J} [Period] {s t A} :
      MBd (full s) (full t) (fiberOp T) A ↔
        ∀ k, MBd (slice (tau k) s) (slice (tau k) t) (T k) A
  mbd_temp_fiberOp_iff {I J : Type} {T : ℤ → SOp I J} [Period] {s t A} :
      MBd (temp s) (temp t) (fiberOp T) A ↔
        ∀ k, MBd 1 1 (T k) (A * tlam k ^ (s-t))

  fiberOp_mul_fiberOp {I J K : Type} {T : ℤ → SOp J K} {S : ℤ → SOp I J}
    (h : ∀ k, (T k).CompOK (S k)) :
      fiberOp T ⊚ fiberOp S = fiberOp (fun k => T k ⊚ S k)
  compOK_fiberOp_iff {I J K : Type} {T : ℤ → SOp J K} {S : ℤ → SOp I J} :
      (fiberOp T).CompOK (fiberOp S) ↔ ∀ k, (T k).CompOK (S k)

  barMat_fiberOp {I J : Type} (T : ℤ → SOp I J) :
      barMat (fiberOp T) = fiberOp (fun k => sbarMat (T (-k)))
  sbarMat_fiberBlock {I J : Type} (k l) (T : COp I J) :
      sbarMat (fiberBlock k l T) = fiberBlock (-k) (-l) (barMat T)
  mbd_fiberBlock {I J : Type} (k l) {T : COp I J} {w z A} (h : MBd w z T A) :
      MBd (wfiber l w) (wfiber k z) (fiberBlock k l T) A
  fiber_ap_inject {I J : Type} {T : COp I J} {k l v} (h : (fiberBlock k l T).AppOK v) :
      fiber k (T (inject l v)) = fiberBlock k l T v

  fiberBlock_fiberOp_mul {I J K : Type} {k l} {T : ℤ → SOp J K} {S : COp I J}
    (h : (T k).CompOK (fiberBlock k l S)) :
      fiberBlock k l (fiberOp T ⊚ S) = T k ⊚ fiberBlock k l S
  fiberBlock_mul_fiberOp {I J K : Type} {k l} {T : COp J K} {S : ℤ → SOp I J}
    (h : (fiberBlock k l T).CompOK (S l)) :
      fiberBlock k l (T ⊚ fiberOp S) = fiberBlock k l T ⊚ S l

export Base.FiberAlgebra (fiber_fiberOp fiberOp_inject appOK_fiberOp colFin_fiberOp rowFin_fiberOp
  mbd_fiberOp_iff mbd_full_fiberOp_iff mbd_temp_fiberOp_iff fiberOp_mul_fiberOp compOK_fiberOp_iff
  barMat_fiberOp sbarMat_fiberBlock mbd_fiberBlock fiber_ap_inject fiberBlock_fiberOp_mul
  fiberBlock_mul_fiberOp)

class Base.FiberStationary : Prop where
  frameOp_zero_fiberOp {I J : Type} [Period] (T : ℤ → SOp I J) :
      frameOp 0 ⊚ fiberOp T = fiberOp T ⊚ frameOp 0
  shiftOp_fiberOp {I J : Type} [Period] (T : ℤ → SOp I J) (s) :
      shiftOp s ⊚ fiberOp T = fiberOp T ⊚ shiftOp s
  fiberOp_of_comm_zero {I J : Type} [Period] {T : COp I J} (h : frameOp 0 ⊚ T = T ⊚ frameOp 0) :
      fiberOp (fun k => fiberBlock k k T) = T
  fiberOp_of_comm_shift {I J : Type} [Period]
    {T : COp I J} (h : ∀ s, shiftOp s ⊚ T = T ⊚ shiftOp s) :
      fiberOp (fun k => fiberBlock k k T) = T

export Base.FiberStationary (frameOp_zero_fiberOp shiftOp_fiberOp fiberOp_of_comm_zero
  fiberOp_of_comm_shift)

/-! ## Frequency structure of multiplication -/

/-- Mean temporal Fourier coefficient, with normalization appropriate
to multiplication (hence a factor `(√len)⁻¹` compared to `tcoeff`). -/
def tmean [Period] {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : ℝ → E) (k : ℤ) : E :=
  (Period.len : ℂ)⁻¹ • ∫ t, tchar (-k) t • f t ∂timeVol

class Base.FiberMultiplication : Prop where
  fiberBlock_matrixOp {I J : Type} [Period] [Fintype I] [Fintype J]
    {F : ESU → Matrix J I ℂ} (hF : Integrable F cylVol) (k l) :
      fiberBlock k l (matrixOp F) =
        smatrixOp (fun q => tmean (fun t => F (t,q)) (k-l))
  matrixOp_space {I J : Type} [Period] [Fintype I] [Fintype J]
    {F : S3 → Matrix J I ℂ} (hF : Integrable F area3) :
      matrixOp (fun x => F x.2) = fiberOp (fun _ => smatrixOp F)
  fiberBlock_matrixOp_time {I J : Type} [Period] [Fintype I] [Fintype J]
    {F : ℝ → Matrix J I ℂ} (hF : Integrable F timeVol) (k l) :
      fiberBlock k l (matrixOp (fun x => F x.1)) = MatOp.mmul (fun _ => tmean F (k-l))

  fiberBlock_scalarOp {I : Type} [Period] [Fintype I]
    {f : ESU → ℂ} (hf : Integrable f cylVol) (k l) :
      fiberBlock k l (scalarOp (I := I) f) =
        sscalarOp (fun q => tmean (fun t => f (t,q)) (k-l))
  scalarOp_space {I : Type} [Period] [Fintype I] {f : S3 → ℂ} (hf : Integrable f area3) :
      scalarOp (I := I) (fun x => f x.2) = fiberOp (fun _ => sscalarOp f)
  fiberBlock_scalarOp_time {I : Type} [Period] [Fintype I]
    {f : ℝ → ℂ} (hf : Integrable f timeVol) (k l) :
      fiberBlock k l (scalarOp (I := I) (fun x => f x.1)) = tmean f (k-l) • 1

  tmean_eq [Period] {f : ℝ → ℂ} (hf : Integrable f timeVol) (k) :
      tmean f k = tcoeff f k / (√Period.len : ℝ)
  tmean_tchar [Period] (k) : tmean (tchar k) = unit k

  scalarOp_tchar {I : Type} [Period] (k : ℤ) :
      scalarOp (I := I) (fun x => tchar k x.1) =
        MatOp.reindex (fun p => ((p.1.1 - k, p.1.2), p.2))
  fiber_scalarOp_tchar {I : Type} [Period] (k l : ℤ) (u : CField I) :
      fiber k (scalarOp (fun x => tchar l x.1) u) = fiber (k-l) u
  rowFin_scalarOp_tchar {I : Type} [Period] (k : ℤ) :
      (scalarOp (I := I) (fun x => tchar k x.1)).RowFin
  colFin_scalarOp_tchar {I : Type} [Period] (k : ℤ) :
      (scalarOp (I := I) (fun x => tchar k x.1)).ColFin
  scalarOp_tchar_fiberOp {I : Type} [Period] {J : Type} (l : ℤ) (T : ℤ → SOp I J) :
      scalarOp (fun x => tchar l x.1) ⊚ fiberOp T =
        fiberOp (fun k => T (k-l)) ⊚ scalarOp (fun x => tchar l x.1)

export Base.FiberMultiplication (fiberBlock_matrixOp matrixOp_space fiberBlock_matrixOp_time
  fiberBlock_scalarOp scalarOp_space fiberBlock_scalarOp_time tmean_eq tmean_tchar scalarOp_tchar
  fiber_scalarOp_tchar rowFin_scalarOp_tchar colFin_scalarOp_tchar scalarOp_tchar_fiberOp)

/-- Polynomial of degree at most n in the ambient quaternion coordinates. -/
inductive SPoly : ℕ → (S3 → ℂ) → Prop
  | const {n} (c : ℂ) : SPoly n (fun _ => c)
  | coord (a : Fin 4) : SPoly 1 (fun q => q.1 a)
  | add {n f g} : SPoly n f → SPoly n g → SPoly n (fun q => f q + g q)
  | mul {n m f g} : SPoly n f → SPoly m g → SPoly (n+m) (fun q => f q * g q)
  | mono {n m f} : SPoly n f → n ≤ m → SPoly m f

namespace SPoly
variable {n : ℕ} {f g : S3 → ℂ}

theorem zero : SPoly n 0 := const 0

theorem smul (hf : SPoly n f) (c : ℂ) : SPoly n (fun q => c * f q) := by
  simpa only [zero_add] using mul (const (n := 0) c) hf

theorem mul_const (hf : SPoly n f) (c : ℂ) : SPoly n (fun q => f q * c) :=
  mul hf (const (n := 0) c)

theorem neg (hf : SPoly n f) : SPoly n (fun q => -f q) := by
  simpa only [neg_one_mul] using hf.smul (-1)

theorem sub (hf : SPoly n f) (hg : SPoly n g) : SPoly n (fun q => f q - g q) :=
  by simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem sum {I : Type*} (s : Finset I) {f : I → S3 → ℂ}
    (h : ∀ i ∈ s, SPoly n (f i)) : SPoly n (fun q => ∑ i ∈ s, f i q) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact const 0
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem «conj» (hf : SPoly n f) : SPoly n (fun q => conj (f q)) := by
  induction hf with
  | const => exact const _
  | coord a => simp only [Complex.conj_ofReal]; exact coord a
  | add _ _ h g => simp only [map_add]; exact h.add g
  | mul _ _ h g => simp only [map_mul]; exact h.mul g
  | mono _ le h => exact h.mono le

end SPoly

class Base.Polynomial : Prop where
  cm {n f} (hf : SPoly n f) : Cm S3 ∞ f
  spoly_psi (l) : SPoly (deg l) (psi l)
  diff {n f} (hf : SPoly n f) (i) : SPoly n (Qderiv i f)

  sscalarOp_coord {I : Type} (a : Fin 4) {p q : S3.Freq × I}
    (h : (sscalarOp (fun x => x.1 a)).get q p ≠ 0) :
      (deg q.1 = deg p.1 + 1 ∨ deg p.1 = deg q.1 + 1) ∧ q.2 = p.2
  scalarOp_coord {I : Type} [Period] (a : Fin 4) {p q : CIdx × I}
    (h : (scalarOp (fun x => x.2.1 a)).get q p ≠ 0) :
      q.1.1 = p.1.1 ∧ (deg q.1.2 = deg p.1.2 + 1 ∨ deg p.1.2 = deg q.1.2 + 1) ∧ q.2 = p.2

  sband {I : Type} {n f} (hf : SPoly n f) {p q : S3.Freq × I} (h : (sscalarOp f).get q p ≠ 0) :
      deg q.1 ≤ deg p.1 + n ∧ deg p.1 ≤ deg q.1 + n ∧ q.2 = p.2
  srowFin {I : Type} {n f} (hf : SPoly n f) : (sscalarOp (I := I) f).RowFin
  scolFin {I : Type} {n f} (hf : SPoly n f) : (sscalarOp (I := I) f).ColFin
  band {I : Type} {n f} (hf : SPoly n f)
    [Period] {p q : CIdx × I} (h : (scalarOp (fun x => f x.2)).get q p ≠ 0) :
      q.1.1 = p.1.1 ∧ deg q.1.2 ≤ deg p.1.2 + n ∧ deg p.1.2 ≤ deg q.1.2 + n ∧ q.2 = p.2
  rowFin {I : Type} {n f} (hf : SPoly n f) [Period] : (scalarOp (I := I) (fun x => f x.2)).RowFin
  colFin {I : Type} {n f} (hf : SPoly n f) [Period] : (scalarOp (I := I) (fun x => f x.2)).ColFin

  smatrixOp_band {I J : Type} {n} {F : S3 → Matrix J I ℂ} (hf : ∀ j i, SPoly n (fun x => F x j i))
    {q p} (h : (smatrixOp F).get q p ≠ 0) :
      deg q.1 ≤ deg p.1 + n ∧ deg p.1 ≤ deg q.1 + n
  matrixOp_band {I J : Type} {n} {F : S3 → Matrix J I ℂ}
    [Period] (hf : ∀ j i, SPoly n (fun x => F x j i))
    {q p} (h : (matrixOp (fun x => F x.2)).get q p ≠ 0) :
      q.1.1 = p.1.1 ∧ deg q.1.2 ≤ deg p.1.2 + n ∧ deg p.1.2 ≤ deg q.1.2 + n

  spoly_iff {I : Type} [Fintype I] (n) (f : S3 → Arr I) :
      (∀ i, SPoly n (fun x => f x i)) ↔ Continuous f ∧ ∀ p, scoeff f p ≠ 0 → deg p.1 ≤ n
  spoly_stoFn {I : Type} [Fintype I] {n} {u : SField I} (h : ∀ p, u p ≠ 0 → deg p.1 ≤ n) (i) :
      SPoly n (fun x => stoFn u x i)

namespace SPoly
export Base.Polynomial (cm diff sband srowFin scolFin band rowFin colFin)
end SPoly

export Base.Polynomial (spoly_psi sscalarOp_coord scalarOp_coord smatrixOp_band matrixOp_band
  spoly_iff spoly_stoFn)

/-! ## Contract -/

class BaseAPI : Prop where
  periodic : Base.Periodic
  cAnalysis : Base.CAnalysis
  sAnalysis : Base.SAnalysis
  energyLemmas : Base.EnergyLemmas
  cFrame : Base.CFrame
  sFrame : Base.SFrame
  sliceFrame : Base.SliceFrame
  finiteness : Base.Finiteness
  cDifferential : Base.CDifferential
  cSynthesis : Base.CSynthesis
  sDifferential : Base.SDifferential
  sSynthesis : Base.SSynthesis
  cMatrix : Base.CMatrix
  cScalar : Base.CScalar
  sMatrix : Base.SMatrix
  sScalar : Base.SScalar
  cRegular : Base.CRegular
  sRegular : Base.SRegular
  sliceRegular : Base.SliceRegular
  temporalRegular : Base.TemporalRegular
  cSymmetry : Base.CSymmetry
  sSymmetry : Base.SSymmetry
  shiftTheory : Base.ShiftTheory
  absoluteApp : Base.AbsoluteApp
  absoluteComp : Base.AbsoluteComp
  signedTheory : Base.SignedTheory
  cBar : Base.CBar
  sBar : Base.SBar
  fiberSpace : Base.FiberSpace
  fiberAlgebra : Base.FiberAlgebra
  fiberStationary : Base.FiberStationary
  fiberMultiplication : Base.FiberMultiplication
  polynomial : Base.Polynomial

attribute [instance] BaseAPI.periodic BaseAPI.cAnalysis BaseAPI.sAnalysis BaseAPI.energyLemmas
  BaseAPI.cFrame BaseAPI.sFrame BaseAPI.sliceFrame BaseAPI.finiteness BaseAPI.cDifferential
  BaseAPI.cSynthesis BaseAPI.sDifferential BaseAPI.sSynthesis BaseAPI.cMatrix BaseAPI.cScalar
  BaseAPI.sMatrix BaseAPI.sScalar BaseAPI.cRegular BaseAPI.sRegular BaseAPI.sliceRegular
  BaseAPI.temporalRegular BaseAPI.cSymmetry BaseAPI.sSymmetry BaseAPI.shiftTheory
  BaseAPI.absoluteApp BaseAPI.absoluteComp BaseAPI.signedTheory BaseAPI.cBar BaseAPI.sBar
  BaseAPI.fiberSpace BaseAPI.fiberAlgebra BaseAPI.fiberStationary BaseAPI.fiberMultiplication
  BaseAPI.polynomial

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM
