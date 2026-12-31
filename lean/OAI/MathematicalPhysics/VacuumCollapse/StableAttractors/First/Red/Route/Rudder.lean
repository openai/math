module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Tide.Deck
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Route.Projector
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Velocity.VelocityDef
public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.Integrals
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphere
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCutoff
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Hamel
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.X.GeoAtlasAppendEquiv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FirstReductionGasIntegral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.GasLocal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Infinitesimal

/-!
# Coefficients of packed transport and stress

[V] C1 gas estimates.
Write `y = (x,w) : Y` (dimension 7), `η = w/|x|`, `ρ = |η|`.
The packing `pack b` reads `b x η` times the window on `ρ`.

**Rail**: the pair of coefficients for
`pack b ↦ (pack (tr g b), mom g b)`. Specifically:

* `steer g`: velocity and zeroth-order coefficient in the packed transport
  operator from `Projector`. Extend beyond the packing shell so we can use
  ordinary dyadic norms on Y.
* `scopeFn g`: matrix weight in the stress moment integral.

Both come from **profiles**: smooth functions of the direction of y (off the
origin) and a spacetime field (here, metric first jet or just metric) at x, for
admissible arguments. We show how to apply the `Deck` composition estimates
(lift the field; use nested masks in ρ).

We verify these coefficients reproduce the desired physical operators and their
linearizations (`Turn.pair_rail`, `Turn.pair_drail`), set up the stress observable
for more general fields on Y (not necessarily a packed gas), and derive
Lipschitz and secant estimates (last section). Key order bookkeeping at level s:

* metric order s+1
* transport coefficient and source order s
* moment coefficient order s+1.

See `Voyage` for the solver and `Glow` for application to brightness and stress.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Route

set_option autoImplicit false

open scoped Accelerate FastAdditive

open Extensions

open _root_.Filter Topology MeasureTheory
open _root_.Function
open Gear hiding norm C

open Sheath hiding strip mom
local notation "η" => Sheath.mom

open Tide hiding Band
open scoped FastGear

abbrev Span := Tide.Band 7

/-! ## Masks (functions of ρ, also for launch dimension) -/

section mask

/-- Smooth annular mask. -/
structure Inset (a c d b : ℝ) : Type where
  mask : ℝ → ℝ
  reg : COn ⊤ mask Set.univ
  positive : 0 < a
  support {r} : mask r ≠ 0 → r ∈ Set.Icc a b
  one {r} : r ∈ Set.Icc c d → mask r = 1
  value (r) : mask r ∈ Set.Icc 0 1

def inset (a c d b : ℝ) (ha : 0 < a) (hc : a < c) (hd : d < b) : Inset a c d b := by
  refine Classical.choice ?_
  have h : Set.Icc c d ⊆ Set.Ioo a b := fun _ hx => ⟨hc.trans_le hx.1, lt_of_le_of_lt hx.2 hd⟩
  obtain ⟨m, reg, s, u, r⟩ := cutoff_closed isClosed_Icc isOpen_Ioo h
  exact ⟨m, fun _ _ => reg.contDiffAt, ha,
    fun h => Set.Ioo_subset_Icc_self (s (subset_tsupport _ h)), fun hx => (u _ hx).self_of_nhds, r⟩

namespace Inset

variable {a b c d : ℝ} {n : ℕ} (f : Inset a c d b)
def m (y : X (n+3)) : ℝ := f.mask (rad y)

theorem adaptor : Adaptor f.mask := ⟨f.reg, a, b, f.positive, fun _ => f.support⟩

theorem hit {y : X (n+3)} (h : f.m y ≠ 0) : y ∈ neck a b ∧ y ≠ 0 :=
  neck_of_rad f.positive (f.support h)

theorem cone : DSS.ConeMask n 3 f.m :=
  ⟨f.adaptor.rad_reg, by intro s p y; rw [m, rad_smul _ _ p]; rfl, b, fun _ h => (f.hit h).1.2⟩

theorem fine (k) : Fine k (f.m (n := n)) :=
  ⟨by_contra fun h => (f.hit h).2 rfl, f.cone.smooth, f.cone.css _ (by positivity)⟩

theorem off {y : X (n+3)} (h : y ∉ neck a b) : f.m y = 0 :=
  by_contra fun z => h (f.hit z).1

theorem pace_smul {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {k : ℋ ℕ} {s : ℝ} {T B : Bool} {r : ℋ ℝ} {u : ℋ (X (n+3) → E)}
    (h : Pace T B k s u r) : Pace T B k s (fun y => f.m y • u y) r := by
  have t : Tide.Band (n+3) (n+3+|s|) s :=
    ⟨by push_cast; linarith [abs_nonneg s], by linarith [neg_le_abs s], by linarith [le_abs_self s]⟩
  exact times (ContinuousLinearMap.lsmul ℝ ℝ).flip t h
    (bounded_of_all_periods (fun i => (f.fine i).per) (f.fine 1).reg (f.fine 1).zero)

end Inset

def visor := inset (1/16) (1/8) 8 16 (by norm_num) (by norm_num) (by norm_num)

def filterMask := inset (1/8) (1/4) 4 8 (by norm_num) (by norm_num) (by norm_num)

end mask

/-! ## Profiles

Here we discuss nonzero y. `flyer P f` evaluates profile P on spacetime field f:

    P (y, f x)

We assume P smooth on the conic dome (ρ between 1/8 and 8), for
arguments in some set D; P simply constant off the dome. Thus P is smooth
on the sector where the second argument is constrained only on the dome.
As P has weight zero, we can write the evaluation as postcomposition of

    board f y = (ang y, visor(ρ) • f x)

where the visor equals 1 on the dome and is supported in a larger cone.

* `stir`: linear part of board. `tilt`: derivative of flyer in f.
* `plot`: render the pair of inputs to P by applying the visor to
  the second argument. The board lands in the plot of the unit shell times
  the values of f on punctured spacetime. Thus **arraying** (`array`):
  board maps fields arrayed in D into fields arrayed in the sector.
  The visor is crucial; it lets us lift the Sobolev bound from 4 dimensions.
-/

section profile

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

abbrev dome : Set Y := neck (1/8) 8
def board (f : X 4 → E) (y : Y) := (ang y, DSS.lift visor.m f y)

def sector (D : Set E) : Set (Y × E) := {z | z.1 ≠ 0 ∧ (z.1 ∈ dome → z.2 ∈ D)}

structure Profile (D : Set E) (P : Y × E → F) : Prop where
  smooth {y : Y} : y ≠ 0 → y ∈ dome → ∀ {j}, j ∈ D → CAt ⊤ P (y, j)
  css (s : ℝ) : 0 < s → ∀ y j, P (s•y, j) = P (y, j)
  off : ∃ c, ∀ y, y ∉ dome → ∀ j, P (y, j) = c

def flyer (P : Y × E → F) (f : X 4 → E) := Tide.post P (board f)
def stir (f : X 4 → E) (y : Y) : Y × E := (0, DSS.lift visor.m f y)
def tilt (P : Y × E → F) (f h : X 4 → E) := dpost P (board f) (stir h)

theorem tilt_lin (P : Y × E → F) (f h h' : X 4 → E) (a b : ℝ) :
    tilt P f (a•h+b•h') = a • tilt P f h + b • tilt P f h' := by
  funext y
  simp only [tilt, dpost, Pi.add_apply, Pi.smul_apply, ← map_smul, ← map_add]
  congr 1
  simp [stir, DSS.lift, smul_add, smul_comm (visor.m y)]

variable {P : Y × E → F} {D : Set E} {y : Y}

theorem stir_sub (f g : X 4 → E) : stir (f-g) = board f - board g := by
  ext y <;> simp [stir, board, DSS.lift, smul_sub]

theorem stir_line (f h : X 4 → E) (t : ℝ) (y) :
    board (f+t•h) y = board f y + t • stir h y := by
  ext <;> simp [board, stir, DSS.lift, smul_add, smul_comm (visor.m y) t]

def plot (z : Y × E) := (z.1, visor.m z.1 • z.2)

theorem plot_mem (hy : y ≠ 0) {j} (hj : j ∈ D) : plot (y, j) ∈ sector D := by
  refine ⟨hy, fun d => ?_⟩
  change visor.mask (rad y) • j ∈ D
  change y ∈ dome at d
  rwa [visor.one (rad_of_neck d hy), one_smul]

theorem board_plot (f : X 4 → E) (hy : y ≠ 0) :
    ∃ x, x ≠ 0 ∧ board f y = plot (ang y, f x) := by
  simp only [board, plot, DSS.lift, Prod.mk.injEq, true_and, ang,
    visor.cone.css _ (inv_pos.mpr (len_pos.mpr hy))]
  by_cases h : visor.m y = 0
  · obtain ⟨x, hx⟩ := exists_ne (0 : X 4)
    exact ⟨x, hx, by simp [h]⟩
  · exact ⟨spac y, spac_of_neck (visor.hit h).1 hy, rfl⟩

theorem board_mem {f : X 4 → E} (hf : ∀ x, x ≠ 0 → f x ∈ D) (hy : y ≠ 0) :
    board f y ∈ sector D := by
  obtain ⟨x, hx, e⟩ := board_plot f hy
  exact e ▸ plot_mem (ne_zero_of_mem_shell (ang_mem hy)) (hf x hx)

namespace Profile

variable (p : Profile D P)
include p

theorem pull {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {y : A → Y} {f : A → E} {x : A}
    (hy : CAt ⊤ y x) (hx : y x ≠ 0)
    (h : y x ∈ dome → f x ∈ D ∧ CAt ⊤ f x) :
    CAt ⊤ (fun z => P (y z, f z)) x := by
  by_cases m : y x ∈ dome
  · exact (p.smooth hx m (h m).1).comp (f := fun z => (y z, f z)) x (hy.prodMk (h m).2)
  obtain ⟨c, e⟩ := p.off
  refine (contDiffAt_const (c := c)).congr_of_eventuallyEq ?_
  filter_upwards [hy.continuousAt ((neck_closed ..).isOpen_compl.mem_nhds m)] with _ hz using e _ hz _

theorem reg : COn ⊤ P (sector D) :=
  fun _ hz => p.pull (y := Prod.fst) (f := Prod.snd) contDiffAt_fst hz.1 fun h =>
    ⟨hz.2 h, contDiffAt_snd⟩

theorem value (f : X 4 → E) (hy : y ≠ 0) :
    flyer P f y = P (y, f (spac y)) := by
  rw [flyer, post_eq hy, board, ang, p.css _ (inv_pos.mpr (len_pos.mpr hy))]
  by_cases h : y ∈ dome
  · rw [DSS.lift, Inset.m, visor.one (rad_of_neck h hy), one_smul]; rfl
  · obtain ⟨_, e⟩ := p.off
    rw [e _ h, e _ h]

theorem line {f : X 4 → E} (hf : ∀ x, x ≠ 0 → f x ∈ D) (hy : y ≠ 0) (h : X 4 → E) :
    HasDerivAt (fun t : ℝ => P (y, f (spac y) + t • h (spac y))) (tilt P f h y) 0 := by
  have e (t : ℝ) : P (y, f (spac y) + t • h (spac y)) = P (board f y + t • stir h y) := by
    rw [← stir_line]
    simpa only [flyer, post_eq hy, Pi.add_apply, Pi.smul_apply] using (p.value (f+t•h) hy).symm
  rw [tilt, dpost, post_eq hy]
  simp_rw [e]
  exact ((p.reg _ (board_mem hf hy)).diff le_top).along_line _

theorem fine {f : X 4 → E} {k} (hf : ∀ x, x ≠ 0 → f x ∈ D) (h : Fine k f) :
    Fine k (flyer P f) := by
  refine ⟨post_zero .., fun y hy => ?_, fun y => ?_⟩
  · have c : CAt ⊤ (fun z => P (z, f (spac z))) y := by
      refine p.pull (y := id) (f := f ∘ spac) contDiffAt_id hy fun m => ?_
      have n := spac_of_neck m hy
      exact ⟨hf _ n, (h.reg _ n).comp y (by unfold spac; fun_prop)⟩
    exact c.congr_of_eventuallyEq ((eventually_ne_nhds hy).mono fun _ hz => p.value f hz)
  · by_cases hy : y = 0
    · rw [hy, smul_zero]
    have s : 0 < dil k := by positivity
    rw [p.value _ (smul_ne_zero s.ne' hy), p.css _ s, p.value _ hy]
    exact congrArg (fun j => P (y, j)) (h.per _)

end Profile

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  {k : ℋ ℕ} {s t : ℝ} {T b : Bool} {r r' : ℋ ℝ} {f f' f₀ : ℋ (X 4 → E)}

theorem climb (h : Pace T b k s f r) : Pace T b k s (DSS.lift visor.m f) r := by
  cases T
  · obtain ⟨C, c, w⟩ := (visor.cone (n := 4)).ub_lift E s
    refine h.transfer c fun _ _ H => H.mono fun h => ?_
    rw [mul_assoc]
    refine Level.of_uniform ?_ ?_ (w h.uniform)
    · rw [DSS.lift, (visor.fine k).zero, zero_smul]
    · exact ((visor.cone (n := 4)).has_lift h.has.2).per
  · obtain ⟨C, c, w⟩ := (visor.cone (n := 4)).bd_lift E s
    refine h.transfer c fun _ _ H => H.mono fun h => ?_
    rw [mul_assoc]
    refine Level.of_dyadic ?_ (w h.dyadic)
    rw [DSS.lift, (visor.fine k).zero, zero_smul]

theorem pace_stir (h : Pace T b k s f r) : Pace T b k s (stir f) r :=
  (pace_zero h.nn).pair (climb h)

theorem pace_board (h : Pace T b k s (f-f') r) : Pace T b k s (board f-board f') r := by
  simpa only [stir_sub] using pace_stir h

theorem array (ht : ((7:ℕ):ℝ)/2 < t) (hf : Arrayed k t f D) : Arrayed k t (board f) (sector D) := by
  have sky : Bounded k t (ang (n := 7)) :=
    bounded_of_all_periods (fun _ => ang_smul (by positivity))
      (fun _ hx => contDiffAt_ang hx) ang_zero
  refine ⟨ht, sky.pair (climb hf.bd), ?_⟩
  obtain ⟨K, c, l, a⟩ := hf.deck
  refine ⟨_, ((isCompact_shell 7).prod c).image_of_continuousOn (f := plot) ?_, ?_, ?_⟩
  · intro z hz
    have v := (visor.cone.smooth _ (ne_zero_of_mem_shell hz.1)).continuousAt
    exact (continuousAt_fst.prodMk
      ((v.comp continuousAt_fst).smul continuousAt_snd)).continuousWithinAt
  · rintro _ ⟨⟨y, j⟩, ⟨hy, hj⟩, rfl⟩; exact plot_mem (ne_zero_of_mem_shell hy) (l hj)
  · refine a.mono fun h y hy => ?_
    obtain ⟨x, hx, e⟩ := board_plot f hy
    exact ⟨(ang y, f x), ⟨ang_mem hy, h x hx⟩, e.symm⟩

namespace Profile

variable (p : Profile D P)
include p

theorem bd (ht : ((7:ℕ):ℝ)/2 < t) (hf : Arrayed k t f D) :
    Bounded k t (flyer P f) :=
  (array ht hf).bounded p.reg

theorem diff (bs : Span t s) (hf : Arrayed k t f D) (hf' : Arrayed k t f' D)
    (h : Pace T b k s (f-f') r) : Pace T b k s (flyer P f-flyer P f') r :=
  Arrayed.lipschitz bs p.reg (array bs.high hf) (array bs.high hf') (pace_board h)

theorem slope (bs : Span t s) (hf : Arrayed k t f D)
    (h : Pace T b k s f' r) : Pace T b k s (tilt P f f') r :=
  Arrayed.slope bs p.reg (array bs.high hf) (pace_stir h)

theorem remainder (bs : Span t s) (hf : Arrayed k t f D) (hf' : Arrayed k t f' D)
    (hf₀ : Arrayed k t f₀ D) (hu : UO k t (f-f₀) r') (hv : UO k t (f'-f₀) r')
    (h : Pace T b k s (f-f') r) :
    Pace T b k s (flyer P f-flyer P f'-tilt P f₀ (f-f')) (r*r') := by
  simp only [tilt, stir_sub]
  exact Arrayed.remainder bs p.reg (array bs.high hf) (array bs.high hf') (array bs.high hf₀)
    (pace_board hu) (pace_board hv) (pace_board h)

end Profile
end profile

/-! ## Steering

The pilot profile (`rudder`) eats a scaled metric first jet. Express the ray vector
in terms of the scaled jet (`skewG`); push forward as in `Projector`; taper to a
constant pilot outside the zone of interest. `salt` converts a raw jet to a scaled one.
`Turn` is first-order temporal regularity.

Checks: identities for packed transport and variation (`Turn.pack_tr` etc);
time component strictly positive for y ≠ 0; the precise horizontal component needed for
velocity averaging; and the resulting physical `Rig` (`ship`) obeys the smooth laws
at a fine metric under `Wild`.
-/

section steering

open RaySizes

def skewG (y : Y) (j : JA) := resize (len (spac y)) 1 (gust j (η y))

def forward : Pilot := (fun _ => 1, 0)

def rudder (w : Y × JA) : Pilot :=
  forward + filterMask.m w.1 • (push w.1 (skewG w.1 w.2) - forward)

def steer (g : Met) := flyer rudder (jet g)
def dsteer (g h : Met) := tilt rudder (jet g) (jet h)

variable {y : Y} {j : JA}

theorem rudder_off (hy : y ∉ dome) (j : JA) : rudder (y, j) = forward := by
  simp [rudder, filterMask.off hy]

theorem dome_live (hy : y ∈ dome) (h : y ≠ 0) : Live y :=
  living (lt_of_lt_of_le (by norm_num) (rad_of_neck hy h).1)

theorem local_response {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {z : E} {P : E → X 3 → F} (hy : Live y) (hp : CAt ⊤ (uncurry P) (z, η y)) :
    CAt ⊤ (fun w : Y × E => P w.2 (η w.1)) (y, z) :=
  hp.comp (y, z) (f := fun w : Y × E => (w.2, η w.1))
    (contDiffAt_snd.prodMk ((mom_reg hy.x).comp (y, z) (f := Prod.fst) contDiffAt_fst))

theorem skew_reg (hy : Live y) (hj : Temporal j.1) : CAt ⊤ (uncurry skewG) (y, j) := by
  unfold uncurry skewG
  simp only [resize_eq, one_smul]
  have h := local_response hy (gust_reg j hj hy.p)
  have r : CAt ⊤ (fun z : Y × JA => len (spac z.1)) (y, j) := by
    unfold CAt spac; fun_prop (disch := exact hy.x)
  exact (r.smul h.fst).prodMk h.snd

theorem skew_css (y : Y) (j) {s : ℝ} (hs : 0 < s) : skewG (s•y) j = resize s 1 (skewG y j) := by
  simp only [skewG, Sheath.mom_smul _ _ hs, resize_eq, show spac (s•y) = s•spac y from rfl,
    len_smul, abs_of_pos hs, one_smul, mul_smul]

theorem rudder_ok : Profile ja rudder where
  off := ⟨forward, fun _ => rudder_off⟩
  smooth := by
    intro y hy h j hj
    have l := dome_live h hy
    have g := ((push_reg l).comp (y, j) (f := Prod.fst) contDiffAt_fst).clm_apply
      (skew_reg l (j := j) hj.1)
    exact contDiffAt_const.add (((filterMask.cone.smooth _ hy).comp _ contDiffAt_fst).smul
      (g.sub contDiffAt_const))
  css s hs y j := by
    rw [rudder, rudder, skew_css _ _ hs, push_resize hs, filterMask.cone.css _ hs]

def salt (y : Y) (j : JA) : JA := (j.1, len (spac y) • j.2)

theorem salt_line (y) (j k : JA) (t : ℝ) : salt y (j+t•k) = salt y j + t • salt y k := by
  simp only [salt, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_add, smul_comm _ t]; rfl

theorem jet_air (g : Met) (y : Y) : jet g (spac y) = salt y (air g (spac y)) := rfl

theorem filter_one (hy : y ∈ Ω) : filterMask.m y = 1 :=
  filterMask.one (Set.Ioo_subset_Icc_self hy)

theorem rudder_on (hy : y ∈ Ω) (j : JA) :
    rudder (y, salt y j) = push y (len (spac y) • gust j (η y)) := by
  simp only [rudder, filter_one hy, one_smul, add_sub_cancel]
  congr 1
  apply Prod.ext
  · rfl
  · funext i; simp [skewG, resize_eq, gust, salt]

abbrev Turn (g : Met) : Prop := ∀ x, x ≠ 0 → TemporalAt 1 g x

variable {g h : Met}

theorem Turn.temp (p : Turn g) : Temp g :=
  fun _ hx => (p _ hx).eventually_temporal.self_of_nhds

theorem Turn.drives (p : Turn g) : Drives g (steer g) := by
  intro y hy
  have hy' := alive hy
  rw [steer, rudder_ok.value _ hy'.ne, jet_air, rudder_on hy, rayField, unfurl]
  simp only []
  rw [wind_eq (p _ hy'.x) hy'.p]

theorem jet_mem (p : Temp g) (x) (hx : x ≠ 0) : jet g x ∈ ja := ⟨p x hx, trivial⟩

theorem dsteer_on (p : Temp g) (hy : y ∈ Ω) (h : Met) : dsteer g h y = push y
    (len (spac y) • fderiv ℝ (fun j => gust j (η y)) (air g (spac y)) (air h (spac y))) := by
  have hy' := alive hy
  have line := rudder_ok.line (jet_mem p) hy'.ne (jet h)
  simp_rw [jet_air, ← salt_line, rudder_on hy] at line
  have d := gust_reg (air g (spac y)) (p _ hy'.x) hy'.p
  have s := (d.left.diff le_top).along_line (air h (spac y))
  exact line.unique ((push y).hasFDerivAt.comp_hasDerivAt _ (s.const_smul (len (spac y))))

theorem Turn.pack_dtr (p : Turn g) (hh : COn 1 h {0}ᶜ) {b} (hb : Beam b) :
    pack (dtr g h b) = adv (dsteer g h) (pack b) := by
  refine adv_pack hb.rep hb.pack_diff _ (fun y hy => ?_)
  have l := alive hy
  exact ⟨_, dsteer_on p.temp hy _, breeze_dtr l.ray (p _ l.x) (hh _ l.x) _⟩

theorem Turn.pack_tr (p : Turn g) {b} (hb : Beam b) :
    pack (tr g b) = adv (steer g) (pack b) := p.drives.tr hb.rep hb.pack_diff

theorem skew_zero (hy : Live y) (j) :
    (push y (skewG y j)).1 0 = (Real.sqrt (1+(rad y)^2))⁻¹ := by
  have h : len y * (push y (skewG y j)).1 0 = len (spac y) := by
    have p := congrFun (push_horizontal hy (skewG y j)) 0
    simpa [skewG, resize_eq, gust] using! p
  apply mul_left_cancel₀ (len_pos.mpr hy.ne).ne'
  rw [h]
  have e := Transfer.lift_len hy.ray (rad y)
  rw [hy.lift] at e
  rw [e, mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
  rfl

theorem steer_zero (g : Met) (y : Y) (hy : y ≠ 0) : (steer g y).1 0 ∈ Set.Icc 0.01 2 := by
  rw [steer, rudder_ok.value _ hy]
  have base : (1 : ℝ) ∈ Set.Icc 0.01 2 := by norm_num
  by_cases h : y ∈ dome
  · obtain ⟨a, b⟩ := rad_of_neck h hy
    change 1 + filterMask.m y • ((push _ (skewG y _)).1 0 - 1) ∈ _
    refine (convex_Icc ..).add_smul_sub_mem base ?_ (filterMask.value (rad y))
    rw [skew_zero (dome_live h hy)]
    constructor
    · rw [le_inv_comm₀ (by norm_num) (by positivity), Real.sqrt_le_iff]
      exact ⟨by positivity, by nlinarith only [a, b]⟩
    · rw [inv_le_comm₀ (by positivity) (by norm_num)]
      exact Real.le_sqrt_of_sq_le (by linarith only [sq_nonneg (rad y)])
  · rw [rudder_off h]; exact base

theorem gust_vel (hj : Temporal j.1) {p : X 3} (hp : p ≠ 0) :
    (gust j p).1 = (Ray.vel j.1 0 p 0)⁻¹ • Ray.vel j.1 0 p := by
  have hr := (Ray.radicand_zero_pos hj).mpr hp
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [gust, (Ray.vel_pos hj hr).ne']
  · simp only [gust, X.cons_succ, pd]
    rw [Ray.speed_is_gradient hj hr, show axis (X 3) i = Pi.single i 1 from rfl,
        dotProduct_single, mul_one, Ray.speed, Ray.clock_eq hj]
    rfl

theorem shell_eq : Velocity.shell = neck 1 2 := by
  ext y
  simp only [Velocity.shell, neck, Set.mem_ofPred, Set.mem_inter_iff, one_mul]
  rfl

theorem here_shell (hy : y ≠ 0) (h : y ∈ Velocity.shell) : y ∈ Ω :=
  here hy (neck_mono (by norm_num) (by norm_num) (shell_eq ▸ h))

theorem helm_velocity (p : Temp g) : Velocity.Horizontal g (fun y => (steer g y).1) := by
  intro y h hy
  have m := here_shell hy h
  have l := alive m
  have e := Ray.vel_dil (g (spac y)) 0 (inv_nonneg.mpr (len_nonneg (spac y))) (last y)
  rw [mul_zero] at e
  change Ray.vel _ _ (η y) = _ at e
  change len y • spac (steer g y).1 = (len (spac y) / Ray.vel (g (spac y)) 0 (last y) 0) • _
  rw [steer, rudder_ok.value _ hy, jet_air, rudder_on m, push_horizontal l, Prod.smul_fst,
    gust_vel (j := air g (spac y)) (p _ l.x) l.p]
  simp only [air, e, Pi.smul_apply, smul_eq_mul, smul_smul]
  rw [mul_inv_rev, inv_inv, mul_assoc _ (len (spac y)),
    mul_inv_cancel₀ (len_pos.mpr l.x).ne', mul_one, ← div_eq_mul_inv]
  rfl

abbrev ship (g : Met) := pilotRig g (steer g)

theorem ship_op (g : Met) : (ship g).P = adv (steer g) := pilot_op _ _

theorem Fine.jet {k} (p : Fine k g) : Fine k (jet g) := by
  change Fine k (fun x => (g x, fun i => Route.grad g x (axis (X 4) i)))
  constructor
  · simp [p.zero]; rfl
  · intro x hx
    exact (p.reg _ hx).prodMk (contDiffAt_pi.mpr fun _ => (p.grad.reg _ hx).clm_apply contDiffAt_const)
  · intro x
    simp only [p.per x, p.grad.per x]

theorem wild_turn (p : Wild g) : Turn g := fun x hx =>
  ⟨(p.good _ hx).smooth.of_le (by norm_num), (p.good _ hx).eventually_temporal⟩

theorem ship_law {k} (p : Wild g) (q : Fine k g) : Law k (ship g) := by
  have t := wild_turn p
  exact pilot_law _ p t.drives q (rudder_ok.fine (jet_mem t.temp) q.jet) (steer_zero _)

end steering

/-! ## Telescope: the lens (moment weight profile) -/

section telescope

def lens (w : Y × Mat 4) := window (rad w.1) • kernel w.2 (η w.1)
def scopeFn (g : Met) := flyer lens g
def dscope (g h : Met) := tilt lens g h

variable {y : Y}

theorem hit_shell (h : window (rad y) ≠ 0) : y ∈ Velocity.shell := by
  rw [shell_eq]
  exact (neck_of_rad one_pos (Set.Ioo_subset_Icc_self (window_spec.2.1 _ h))).1

theorem hit_live (h : window (rad y) ≠ 0) : Live y :=
  living (one_pos.trans (window_spec.2.1 _ h).1)

theorem lens_ok : Profile tempus lens where
  off := by
    use 0
    intro y hy j
    have e : window (rad y) = 0 := by_contra fun h =>
      hy (neck_mono (by norm_num) (by norm_num) (shell_eq ▸ hit_shell h))
    simp [lens, e]
  smooth := by
    intro y hy h j hj
    have l := dome_live h hy
    exact ((window_adaptor.rad_reg y hy).comp (y, j) (f := Prod.fst) contDiffAt_fst).smul
      (local_response l (smoothKernel hj l.p))
  css s hs y j := by simp [lens, rad_smul _ _ hs, Sheath.mom_smul _ _ hs]

theorem scope_val (g : Met) (hy : y ≠ 0) :
    scopeFn g y = window (rad y) • kernel (g (spac y)) (η y) :=
  lens_ok.value g hy

theorem scope_off (g : Met) (hy : y ∉ Velocity.shell) : scopeFn g y = 0 := by
  have z : window (rad y) = 0 := by_contra fun z => hy (hit_shell z)
  by_cases h : y = 0
  · rw [h]; exact post_zero ..
  rw [scope_val _ h, z, zero_smul]

theorem dscope_val {g : Met} (hg : Temp g) (h : Met) (hy : y ≠ 0) :
    dscope g h y = window (rad y) • fderiv ℝ (fun m => kernel m (η y)) (g (spac y)) (h (spac y)) := by
  apply (lens_ok.line hg hy h).unique
  simp only [lens]
  by_cases z : window (rad y) = 0
  · simp only [z, zero_smul]; exact hasDerivAt_const ..
  have q := hit_live z
  exact (((smoothKernel (hg _ q.x) q.p).left.diff le_top).along_line (h (spac y))).const_smul
    (window (rad y))

end telescope

/-! ## Moments

On fields continuous away from zero, `pool` integrates over η after applying
filterMask. By change of variables (`pool_moment`), equivalently integrate over
w with spatial prefactor; so the DSS moment estimates harvest both total and
uniform-local bounds at unchanged order. For the product of a packed gas with
`scopeFn` this recovers the stress (similarly for linearization).
-/

section moments

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def cover (f : Y → E) (y : Y) := filterMask.m y • f y
def scan (f : Y → E) (x : X 4) (p : X 3) := cover f (furl (x, p))

def pool : (Y → E) →ₗ[ℝ] (X 4 → E) where
  toFun f x := Hamel.integral volume (scan f x)
  map_add' := by
    intro f g; funext x
    rw [Pi.add_apply, ← map_add]
    congr 1; funext; exact smul_add ..
  map_smul' := by
    intro c f; funext x
    rw [RingHom.id_apply, Pi.smul_apply, ← map_smul]
    congr 1; funext; exact smul_comm ..

variable {x : X 4} {p : X 3} {f : Y → E}

lemma cover_mask {y} (h : cover f y ≠ 0) : filterMask.m y ≠ 0 :=
  fun e => h (by rw [cover, e, zero_smul])

lemma cover_cone (f : Y → E) (x p) (h : cover f (X.append x p) ≠ 0) : len p ≤ 8 * len x := by
  have q : len (X.snd (X.append x p)) ≤ 8 * len (X.fst (X.append x p)) :=
    (filterMask.hit (cover_mask h)).1.2
  simpa using q

lemma scan_support (h : scan f x p ≠ 0) : x ≠ 0 ∧ ‖p‖ ≤ 8 := by
  have z : filterMask.m (furl (x, p)) ≠ 0 := cover_mask h
  obtain ⟨m, n⟩ := filterMask.hit z
  have hx : x ≠ 0 := by simpa only [spac_furl] using spac_of_neck m n
  have q := (filterMask.support z).2
  rw [rad, mom_furl hx] at q
  exact ⟨hx, (norm_le_len p).trans q⟩

lemma scan_zero (f : Y → E) : scan f 0 = 0 := by
  exact funext fun _ => by_contra fun h => (scan_support h).1 rfl

lemma pool_zero (f : Y → E) : pool f 0 = 0 := by
  change Hamel.integral volume (scan f 0) = _
  rw [scan_zero, map_zero]

abbrev See (f : Y → E) := ∀ y, y ≠ 0 → ContinuousAt f y

lemma scan_int (c : Continuous (scan f x)) : Integrable (scan f x) :=
  c.integrable_of_hasCompactSupport (.of_support_subset_isCompact (isCompact_closedBall 0 8)
    (fun _ h => mem_closedBall_zero_iff.mpr (scan_support h).2))

lemma scan_cont (c : See f) (x) : Continuous (scan f x) := by
  by_cases hx : x = 0
  · rw [hx, scan_zero]; exact continuous_const
  refine continuous_iff_continuousAt.mpr fun p => ?_
  have h : furl (x, p) ≠ 0 := furl_ne hx
  exact ((filterMask.cone.smooth _ h).continuousAt.smul (c _ h)).comp
    (f := fun p => furl (x, p)) (furl_reg (n := ⊤) hx).right.continuousAt

lemma pool_eq (c : Continuous (scan f x)) : pool f x = ∫ p, scan f x p :=
  Hamel.integral_eq (scan_int c)

lemma pool_moment (c : See f) : pool f = DSS.moment 3 (cover f) := by
  ext x
  rw [pool_eq (scan_cont c x)]
  have h := volume.integral_comp_smul_of_nonneg
    (fun p => cover f (X.append x p)) _ (hR := len_nonneg x)
  rw [show Module.finrank ℝ (X 3) = 3 by simp [X]] at h
  exact h

theorem pool_clm {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace E] [CompleteSpace F]
    (A : E →L[ℝ] F) (c : See f) (x) : pool (fun y => A (f y)) x = A (pool f x) := by
  have e : scan (fun y => A (f y)) x = A ∘ scan f x := by ext; simp [scan, cover]
  rw [pool_eq (e ▸ A.continuous.comp (scan_cont c x)), pool_eq (scan_cont c x), e]
  exact A.integral_comp_comm (scan_int (scan_cont c x))

theorem pool_velocity {u : Y → ℝ} (c : See u) (z : u 0 = 0) (off : ∀ y, y ∉ Velocity.shell → u y = 0) :
    pool u = Velocity.moment u := by
  have e : cover u = u := by
    ext y
    rw [cover]
    by_cases h : y ∈ Velocity.shell
    · by_cases hy : y = 0
      · simp [hy, z]
      rw [filter_one (here_shell hy h), one_smul]
    · rw [off y h, smul_zero]
  rw [pool_moment c, e]
  ext x
  simp [Velocity.moment, DSS.moment]

variable [FiniteDimensional ℝ E] {k : ℋ ℕ} {s : ℝ} {T b : Bool} {r : ℋ ℝ} {u : ℋ (Y → E)}

theorem pace_cover (h : Pace T b k s u r) : Pace T b k s (cover u) r :=
  filterMask.pace_smul h

theorem pace_pool (h : Pace T b k s u r) : Pace T b k s (pool u) r := by
  cases T
  · obtain ⟨C, c, p⟩ := DSS.ub_moment 4 E 3 s 8
    refine (pace_cover h).transfer c fun M _ H => (H.and h.has).mono ?_
    rintro _ ⟨w, q⟩
    refine Level.of_uniform (pool_zero u) ?_ ?_
    · rw [pool_moment q.2.cont]
      exact (w.has.2.moment 8 (cover_cone u)).per
    · rw [pool_moment q.2.cont, mul_assoc]
      exact p w.uniform (cover_cone u)
  · obtain ⟨C, c, p⟩ := DSS.bd_moment 4 E 3 s 8
    refine (pace_cover h).transfer c fun M _ H => (H.and h.has).mono ?_
    rintro _ ⟨w, q⟩
    refine Level.of_dyadic (pool_zero u) ?_
    rw [pool_moment q.2.cont, mul_assoc]
    exact p w.dyadic (cover_cone u)

end moments

abbrev Glass := Y → Mat 4
abbrev Pack := Y → ℝ

/-- Moment with weight. -/
def view : Glass →ₗ[ℝ] Pack →ₗ[ℝ] Met := by
  refine LinearMap.mk₂ ℝ (fun l u => pool (fun y => u y • l y)) ?_ ?_ ?_ ?_
  all_goals intros; simp only [← map_add, ← map_smul]; congr 1; funext y
  all_goals simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  · exact smul_add ..
  · exact smul_comm ..
  · exact add_smul ..
  · exact mul_smul ..

section

variable {b : Br} {x : X 4} {g : Met}

theorem beam_cont (hb : Beam b) (hx : x ≠ 0) (p) (hp : p ≠ 0) : ContinuousAt (b x) p :=
  (hb.reg _ _ hx hp).right.continuousAt

lemma optic {l : Glass} {K : X 3 → Mat 4} (c : ∀ p, p ≠ 0 → ContinuousAt K p)
    (hx : x ≠ 0) (e : ∀ p, l (furl (x, p)) = window (len p) • K p) (hb : Beam b) :
    view l (pack b) x = ∫ p, (shell p * b x p) • K p := by
  have q : scan (fun y => pack b y • l y) x = fun p => (shell p * b x p) • K p := by
    funext p
    rw [scan, cover, e, pack_eq, mom_furl hx, spac_furl, shell]
    by_cases z : window (len p) = 0
    · simp [z]
    have m := hit_shell (y := furl (x, p)) (by rwa [rad, mom_furl hx])
    rw [filter_one (here_shell (furl_ne hx) m), one_smul, smul_smul]
    congr 1; ring
  change pool (fun y => pack b y • l y) x = _
  rw [pool_eq, q]
  rw [q]
  refine continuous_iff_continuousAt.mpr fun p => ?_
  by_cases h : p ∈ Angular.belt
  · have hp := Angular.ne_zero h
    exact (Angular.shell_cont.continuousAt.mul (beam_cont hb hx p hp)).smul (c _ hp)
  · refine (continuousAt_const (y := 0)).congr ?_
    filter_upwards [Angular.compact.isClosed.isOpen_compl.mem_nhds h] with _ hr
    rw [Angular.shell_zero hr, zero_mul, zero_smul]

theorem mom_eq_view (p : Temp g) (hb : Beam b) : mom g b = view (scopeFn g) (pack b) := by
  funext x
  by_cases hx : x = 0
  · rw [hx, hb.rep.mom_zero]; exact (pool_zero _).symm
  refine (optic ?_ hx ?_ hb).symm
  · exact fun _ hu => (smoothKernel (p x hx) hu).right.continuousAt
  intro; rw [scope_val _ (furl_ne hx), rad, mom_furl hx, spac_furl]

theorem dmom_eq_view (p : Temp g) (hb : Beam b) (h : Met) :
    dmom g h b = view (dscope g h) (pack b) := by
  funext x
  by_cases hx : x = 0
  · rw [hx, hb.rep.dmom_zero]; exact (pool_zero _).symm
  rw [dmom_eq (p x hx) (beam_cont hb hx)]
  refine (optic ?_ hx ?_ hb).symm
  · intro u hu
    exact (((smoothKernel (p x hx) hu).fderiv_fst (l := ⊤) le_top).right.clm_apply
      (CAt.const (h x))).continuousAt
  intro; rw [dscope_val p _ (furl_ne hx), rad, mom_furl hx, spac_furl]

end

/-! ## Coupled multiplier estimates

For difference estimates we bundle the transport operator and stress operator;
each change of metric produces a source correction and a stress correction.

At order s (`RailFee` and `Fee`), transport coefficient and transport source in s,
moment coefficient and stress correction in s+1. Bilinear estimates for pairing:
for instance, `RailFee.left_product` uses rail at order s as the estimand (e.g.
total norm), packed field as a multiplier at possibly higher order t+1. Continuing,
we derive regularity of the rail in the metric — metric variations at s+1 pay for rail
variations at order s.
-/

abbrev Rail := (Y → Pilot) × Glass
abbrev EchoPair := Pack × Met

def rail (g : Met) : Rail := (steer g, scopeFn g)
def drail (g h : Met) : Rail := (dsteer g h, dscope g h)

theorem drail_lin (g : Met) {h h' : Met} (p : COn 1 h {0}ᶜ) (p' : COn 1 h' {0}ᶜ) (a b : ℝ) :
    drail g (a•h+b•h') = a • drail g h + b • drail g h' := by
  have e : jet (a•h) = a•jet h := by
    simpa [sub_smul] using jet_line p p (a-1)
  have q : COn 1 (a•h) {0}ᶜ := fun _ hx => contDiffAt_const.smul (p _ hx)
  rw [drail, dsteer, dscope, jet_line q p', e, tilt_lin, tilt_lin]; rfl

abbrev Fair (u : Pack) := COn 1 u {0}ᶜ

theorem Beam.fair {b : Br} (hb : Beam b) : Fair (pack b) := (hb.rep.glaze.mp hb.reg).2

abbrev Panel := ℝ × (Y →L[ℝ] ℝ)

/-- Read field and scaled derivative (on Fair fields). -/
def pulse : Pack →ₗ[ℝ] (Y → Panel) where
  toFun u y := (u y, len y • Hamel.fderiv ℝ u y)
  map_add' _ _ := by funext; simp [smul_add]
  map_smul' c _ := by funext y; simp [smul_comm _ c]

theorem pulse_eq {u} (hu : Fair u) : pulse u = fun y => (u y, grad u y) := by
  funext y
  change (u y, len y • Hamel.fderiv ℝ u y) = _
  by_cases h : y = 0
  · simp [h]
  · rw [Hamel.fderiv_eq ℝ (hu _ h).diff1]; rfl

def helmB : Pilot →L[ℝ] Panel →L[ℝ] ℝ := by
  refine LinearMap.toContinuousBilinearMap (LinearMap.mk₂ ℝ
    (fun v j => j.2 v.1 - v.2 * j.1) ?_ ?_ ?_ ?_)
  all_goals intros; simp; ring

/-- Pair a rail with a packed field: transport applied to field; observable. This
is bilinear on the nose (`pulse` and `pool` are total linear maps), so we can
manipulate variations algebraically. -/
def pair : Rail →ₗ[ℝ] Pack →ₗ[ℝ] EchoPair := by
  refine LinearMap.mk₂ ℝ (fun r u => (fun y => helmB (r.1 y) (pulse u y), view r.2 u)) ?_ ?_ ?_ ?_
  all_goals intros; simp [funext_iff]

theorem pair_fst {u : Pack} (hu : Fair u) (r) : (pair r u).1 = adv r.1 u := by
  funext y
  change helmB _ (pulse u y) = _
  rw [pulse_eq hu]; rfl

theorem pair_snd (r) (u) : (pair r u).2 = view r.2 u := rfl

section

variable {g h : Met} {b : Br}

theorem Turn.pair_rail (p : Turn g) (hb : Beam b) :
    pair (rail g) (pack b) = (pack (tr g b), mom g b) := by
  rw [p.pack_tr hb, mom_eq_view p.temp hb]
  exact Prod.ext (pair_fst hb.fair _) rfl

theorem Turn.pair_drail (p : Turn g) (hh : COn 1 h {0}ᶜ) (hb : Beam b) :
    pair (drail g h) (pack b) = (pack (dtr g h b), dmom g h b) := by
  rw [p.pack_dtr hh hb, dmom_eq_view p.temp hb]
  exact Prod.ext (pair_fst hb.fair _) rfl

end

section costs

variable {k : ℋ ℕ} {s t : ℝ} {r r' : ℋ ℝ} {T b : Bool} {R : ℋ Rail} {u : ℋ Pack}

def RailFee (T b : Bool) (k : ℋ ℕ) (s : ℝ) (R : ℋ Rail) (r : ℋ ℝ) :=
  Pace T b k s R.1 r ∧ Pace T b k (s+1) R.2 r

def Fee (T b : Bool) (k : ℋ ℕ) (s : ℝ) (z : ℋ EchoPair) (r : ℋ ℝ) :=
  Pace T b k s z.1 r ∧ Pace T b k (s+1) z.2 r

theorem Fee.add {z z' : ℋ EchoPair} (h : Fee T b k s z r) (h' : Fee T b k s z' r) :
    Fee T b k s (z+z') r := ⟨h.1.add h'.1, h.2.add h'.2⟩

theorem Fee.lower {z : ℋ EchoPair} (h : Fee T b k t z r) (l : s ≤ t) :
    Fee T b k s z r := ⟨h.1.lower l, h.2.lower (by linarith)⟩

theorem pulse_fee (h : Pace T b k (s+1) u r) (c : Ev (Fair u)) : Pace T b k s (pulse u) r := by
  have q := grad_bound h c
  rw [add_sub_cancel_right] at q
  exact ((h.lower (by linarith)).pair q).congr (c.mono fun hc => (pulse_eq hc).symm)

theorem Span.up (w : Span t s) : Span (t+1) (s+1) := by
  obtain ⟨a, b, c⟩ := w; constructor <;> linarith

namespace RailFee

theorem left_product (w : Span t s) (h : RailFee T b k s R r) (c : Ev (Fair u))
    (p : UO k (t+1) u r') : Fee T b k s (pair R u) (r*r') :=
  ⟨bilin helmB w h.1 (pulse_fee p c),
   pace_pool (bilin (ContinuousLinearMap.lsmul ℝ ℝ).flip w.up h.2 p)⟩

theorem left (w : Span t s) (h : RailFee T b k s R r) (c : Ev (Fair u))
    (p : Bounded k (t+1) u) : Fee T b k s (pair R u) r := by
  simpa only [mul_one] using left_product w h c p

theorem right_product (w : Span t s) (h : RailFee false true k t R r') (c : Ev (Fair u))
    (p : Pace T b k (s+1) u r) : Fee T b k s (pair R u) (r*r') :=
  ⟨bilin helmB.flip w (pulse_fee p c) h.1,
   pace_pool (bilin (ContinuousLinearMap.lsmul ℝ ℝ) w.up p h.2)⟩

theorem right (w : Span t s) (h : RailFee false true k t R 1) (c : Ev (Fair u))
    (p : Pace T b k (s+1) u r) : Fee T b k s (pair R u) r := by
  simpa only [mul_one] using right_product w h c p

end RailFee

/-- Metric controlled in uniform-local norms with temporal range control (see
`Hold`); namespace for the rail calculus. -/
abbrev Captain := Tide.Hold

namespace Captain

variable {g g' g₀ h : ℋ Met}
variable (p : Captain k t g)
include p

theorem high7 : ((7:ℕ):ℝ)/2 < t := by linarith only [p.high]
theorem span : Span t t := Tide.band p.high7

theorem reach (hs : 0 ≤ s) (hs' : s ≤ t) : Span t s :=
  ⟨p.high7, by linarith, hs'⟩

theorem metric : Arrayed k (t+1) g tempus := ⟨by linarith only [p.high], p.bd, p.deck⟩

theorem fee : RailFee false true k t (rail g) 1 :=
  ⟨rudder_ok.bd p.high7 p.array, lens_ok.bd p.span.up.high p.metric⟩

theorem diff (p' : Captain k t g') (w : Span t s) (d : Pace T b k (s+1) (g-g') r) :
    RailFee T b k s (rail g-rail g') r :=
  ⟨rudder_ok.diff w p.array p'.array (p.jet_diff p' d), lens_ok.diff w.up p.metric p'.metric d⟩

theorem slant (w : Span t s) (c : Ev (COn 1 h {0}ᶜ)) (d : Pace T b k (s+1) h r) :
    RailFee T b k s (drail g h) r :=
  ⟨rudder_ok.slope w p.array (pace_jet c d), lens_ok.slope w.up p.metric d⟩

/-- Three points. Nearness of each endpoint to the base in uniform-local order
t+1 gives the extra rate in the secant estimate. -/
theorem rail_remainder (p' : Captain k t g') (p₀ : Captain k t g₀) (w : Span t s)
    (a : UO k (t+1) (g-g₀) r') (a' : UO k (t+1) (g'-g₀) r') (d : Pace T b k (s+1) (g-g') r) :
    RailFee T b k s (rail g-rail g'-drail g₀ (g-g')) (r*r') := by
  refine ⟨?_, lens_ok.remainder w.up p.metric p'.metric p₀.metric a a' d⟩
  refine (rudder_ok.remainder w p.array p'.array p₀.array (p.jet_diff p₀ a) (p'.jet_diff p₀ a')
    (p.jet_diff p' d)).congr ((p.reg.and p'.reg).mono fun h => ?_)
  rw [← jet_sub h.1 h.2]; rfl

end Captain
end costs

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Route
