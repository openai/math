module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.InteriorSeam.Flow
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.EndpointDefinition
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Goal
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CalculusInCylindricalCoordinates
public import OAI.Analysis.AsymptoticField.Matrix
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.DuoBasic
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PhysicalExtension.Statement

/-!
# The cylinder before descent

An intermediate interface in the physical verification for standalone
emission (Paper II A16.6). The layer chart is unwrapped, and we have
a vacuum extension on each side. Also some shared polar-coordinate
calculations (for label charts as well as the position chart).
-/

open OAI.Combinatorics.Fin
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.PacketReadout
open Analysis.AsymptoticField InteriorSeam Set
open PhysicalExtension (Potential breeze)

set_option autoImplicit false
section
variable [Scale]

/-- Once unrolled all cylinder estimates needed to get to `Verify.Valid`
may be very crude; we still want a fixed exponent for all harmonic jet
degrees and all truncation radii. -/
def meter : ℝ := 1e114

/-- Exponent for the final `Valid` conclusion. -/
def budget : ℝ := 1e125

/-- Verification window. -/
def watch : Window where
  I := Ioo (Time.start - 1) Time.stop
  open_I := isOpen_Ioo
  ord := ordConnected_Ioo
  start := Time.start
  start_mem := ⟨sub_one_lt _, Time.start_lt_stop⟩
  rad := Real.exp (-1 - meter)
  pos := Real.exp_pos _

lemma time_dom : watch.I ⊆ timeTile.dom :=
  Ioo_subset_Icc_self.trans <| Time.ordConnected.out
    (Time.shift Time.start_mem (by
      rw [sub_right_comm, sub_self, zero_sub, norm_neg, norm_one]
      exact Real.one_le_exp (by norm_num))) Time.stop_mem

lemma time_span (t) (ht : t ∈ watch.I) : ‖t - watch.start‖ ≤ Real.exp meter := by
  apply le_trans _ (show ‖emissionTimescale‖ ≤ Real.exp meter by
    rw [emissionTimescale, norm_cpowN, Real.exp_le_exp]; norm_num [Ex.T, meter])
  exact um_sub (Time.norm_le (time_dom ht)) Time.norm_start.le

lemma final_times : Endpoint.times emissionTimescale ⊆ watch.I ∩ Ici watch.start := by
  have hn : 1 ≤ emissionTimescale :=
    (col_lt (cpowN_pos _).le (by
      rw [norm_one, norm_cpowN, Real.one_lt_exp_iff]
      norm_num [Ex.T])).le
  intro t ht
  have h := (early_start.lt_neg.trans_le (neg_le_neg hn)).trans ht.1
  exact ⟨⟨(sub_one_lt _).trans h, ht.2.trans_le
    ((add_le_add le_rfl hn).trans Time.stop_bound)⟩, h.le⟩

/-- Unwrapped coordinate domain of the layer. -/
abbrev stage := watch.strip wide.dom

/-- Wide-label collars and taper, where we ask for initial potential identity
and momentum equation all along. -/
def halo (s : Spot) : Prop :=
  s.2 2 ∈ wide.rims ∨ Real.exp meter < ‖s.2 0‖

/-- The position chart: axial, angle, area. -/
def cyl : Graph where
  region := {x | 0 < x.2}
  point x := polar (x.1.2 0) (x.1.2 1) x.2
  rate _ := 1

/-- Wide-coordinate levels at the walls. -/
def level : Side → 𝓡
  | .inner => 0
  | .outer => wide.hi

/-- Deck translation by `n` turns. -/
def turn (n : 𝓡) : AsymptoticVector3 := (2 * cpi * n) • asymptoticUnitVec 1

/-- Conditions at one interface point, including the kinematic
condition in tangency form and the gauge condition at startup. -/
structure BoundaryAt (f : Film) (φ : Potential) (s : Spot) : Prop where
  width : ‖f.height s - 1 / 2‖ ≤ PhysicalExtension.depth
  trace : s.1.1 = watch.start → f.init s = φ s.1.1 (f.place cyl s)
  dynamic : PhysicalExtension.Bernoulli φ s.1.1 (f.place cyl s) (f.pressure s)
  tangent : ∃ h : AsymptoticVector3, h 2 = 0 ∧
    f.D (f.place cyl) s - φ.vel s.1.1 (f.place cyl s) =
      dirDerivWithin univ (0, h) (f.place cyl) s

/-- Momentum relative to background prescribed by a potential at launch. -/
def Launch (f : Film) (s : Spot) : Prop :=
  ∀ i, dirDerivWithin univ (axis i) f.init s =
    dotProduct (f.D (f.place cyl) s - breeze) (dirDerivWithin univ (axis i) (f.place cyl) s)

/-- Unrolled film and vacuum extensions. Auxiliary parameter from
`InteriorSeam` not needed here; can just keep it constant. -/
structure Screen [ExRad] where
  f : Film
  φ : Side → Potential

  /-- Material chart in unwrapped coordinates: the map since launch. -/
  F : Spot → AsymptoticVector3
  flow : IsChart watch wide f meter F
  surface : ∀ s ∈ stage, SurfaceAt f cyl s
  place : RegularOn (f.place cyl) stage
  narrow : ∀ s ∈ stage, f.height s ∈ Icc (1/4) 2
  increasing : ∀ s : Spot, s.1 ∈ watch.base →
    StrictMonoOn (fun q => f.height (setQ s q)) wide.dom
  periodic : ∀ s ∈ stage, ∀ n ∈ cInt, f (s.1, s.2 + turn n) = f s
  motion : ∀ s ∈ stage, s.1.1 ∈ Endpoint.times emissionTimescale ∨ halo s → MotionAt f cyl s 0
  launch : ∀ s ∈ stage, s.1.1 = watch.start → halo s → Launch f s
  vac (i) : PhysicalExtension.HarmonicOnSide i (φ i)
  boundary : ∀ s ∈ stage, ∀ i, s.2 2 = level i → BoundaryAt f (φ i) s

abbrev Screen.P [ExRad] (d : Screen) := d.f.place cyl

end

open Endpoint in
/-- The goal: given artificial boundary,
make a screen and hit the intended harmonic velocity jet. -/
class Cylinder [Scale] [Capacity] [Intent] [ExRad] : Prop where
  screen : ∃ d : Screen, Reads emissionTimescale (d.φ .inner).vel ObsKey.i ObsKey.word Intent.target

class Solver : Prop where
  solve : WStep (Intent NarrowOnly ExRad) (: Cylinder)

/-! ## Common polar calculations -/

variable [Scale]
lemma norm_quarter : ‖(1/4 : 𝓡)‖ = 1 := by
  rw [norm_div, norm_one, norm_ofNat_col, div_one]

lemma height_mem {h : 𝓡} (lo : -(1/2) ≤ 2 * h - 1) (hi : 2 * h - 1 ≤ 3) :
    h ∈ Icc (1/4) 2 :=
  have mono : StrictMono (fun x : 𝓡 => 2 * x - 1) :=
    fun _ _ hx => sub_lt_sub_right (mul_lt_mul_of_pos_left hx two_pos) _
  ⟨mono.le_iff_le.mp (le_trans (by norm_num) lo),
   mono.le_iff_le.mp (le_trans hi (by norm_num))⟩

lemma unit_of_height {h : 𝓡} (hh : h ∈ Icc (1/4) 2) : ‖h‖ = 1 :=
  le_antisymm ((norm_mono ((show 0 ≤ (1/4 : 𝓡) by norm_num).trans hh.1) hh.2).trans
    (norm_ofNat_col _).le) (norm_quarter.symm.le.trans (norm_mono (by norm_num) hh.1))

@[simp] lemma turn_zero (n : 𝓡) : turn n 0 = 0 := by simp [turn, asymptoticUnitVec]
@[simp] lemma turn_one (n : 𝓡) : turn n 1 = 2 * cpi * n := by simp [turn, asymptoticUnitVec]
@[simp] lemma turn_two (n : 𝓡) : turn n 2 = 0 := by simp [turn, asymptoticUnitVec]

lemma turn_wave (x : 𝓡) {n : 𝓡} (h : n ∈ cInt) : wave (x + turn n 1) = wave x := by
  rw [turn_one, wave_add, wave_two_pi_mul h, mul_one]

lemma turn_eq {x y : 𝓡} (h : wave x = wave y) :
    ∃ n ∈ cInt, y = x + turn n 1 :=
  ⟨_, wave_eq_wave.mp h.symm, by
    rw [turn_one, mul_div_cancel₀ _ (mul_ne_zero two_ne_zero cpi_ne_zero), add_sub_cancel]⟩

/-- Volume change through graph coordinates (third coordinate replaced by
height and the whole triple converted to Cartesian). -/
lemma det_graph {h : AsymptoticVector3 → 𝓡}
    {x : AsymptoticVector3} (rh : RegularAt h x) (hp : 0 < h x) :
    (jacobianWithin univ (fun u => polar (u 0) (u 1) (h u)) x).det =
      -dirDerivWithin univ (asymptoticUnitVec 2) h x := by
  let g : AsymptoticVector3 → AsymptoticVector3 := fun u => ![u 0, u 1, h u]
  have d (i) : HasRegularDerivAlongAt x (asymptoticUnitVec i) g ![asymptoticUnitVec i 0,
    asymptoticUnitVec i 1, dirDerivWithin univ (asymptoticUnitVec i) h x] := by
    refine HasRegularDerivAlongAt.pi (f := fun j u => g u j) ?_
    exact cases_fin_three (HasRegularDerivAlongAt.id.apply 0)
      (HasRegularDerivAlongAt.id.apply 1) (rh.cdat _)
  have pos : 0 < g x 2 := hp
  change (jacobianWithin univ (polarize ∘ g) x).det = _
  rw [jacobianWithin_comp (Asymptotic.RegAt.polarize RegularAt.id pos).diff
    (d 0).reg.diff, Matrix.det_mul,
    Polar.det_jacobianWithin_polarize pos, Matrix.det_fin_three]
  simp only [jacobianWithin_apply, (d _).eqn]
  simp [asymptoticUnitVec]

lemma level_rim (i) : level i ∈ wide.rims := by
  cases i
  · exact wide.lo_rim
  · exact wide.hi_rim

end HarmonicTransfer.PacketReadout

end

end OAI.MathematicalPhysics.NavierStokes
