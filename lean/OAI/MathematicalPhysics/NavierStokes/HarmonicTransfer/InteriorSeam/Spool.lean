module

public import OAI.Analysis.AsymptoticField.Vector
public import OAI.Analysis.AsymptoticField.NearlyInternalFunctions
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ContinuousStripCoordinate
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Duct

/-!
# Verification data on ordered fibers

Paper II, "Recovering velocity and pressure in physical space". We work
on the unwrapped horizontal plane. Only on passage to physical positions
and labels do we need the periodic identifications.

These are data *after* solving the reduced equations and restricting back
to the true fibers. In particular, the vertical coordinate is the wide label:
the same coordinate across all strip and cell boundaries, affine in the
local strip coordinate. On an overlap we can ask whether the two sets of
data just agree identically.

Verification may also be done with an extra parameter. None of the particle
evolution equations differentiate in that parameter.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.InteriorSeam
open Analysis.AsymptoticField Set

variable [Scale]

/-- `((time, parameter), axial-angle-vertical point)`. -/
abbrev Spot := (𝓡 × 𝓡) × AsymptoticVector3

/-- Time-parameter window, with a time at which to check initial conditions. -/
structure Window where
  I : Set 𝓡
  open_I : IsOpen I
  ord : I.OrdConnected
  start : 𝓡
  start_mem : start ∈ I
  rad : ℝ
  pos : 0 < rad

namespace Window
variable (W : Window)

def base : Set (𝓡 × 𝓡) :=
  W.I ×ˢ {l | ‖l‖ < W.rad}

def strip (Q : Set 𝓡) : Set Spot :=
  W.base ×ˢ {x | x 2 ∈ Q}

def initial (s : Spot) : Spot := ((W.start, s.1.2), s.2)

lemma open_base : IsOpen W.base :=
  W.open_I.prod (isOpen_lt continuous_norm continuous_const)

lemma open_strip {Q : Set 𝓡} (h : IsOpen Q) : IsOpen (W.strip Q) :=
  W.open_base.prod (h.preimage (continuous_apply 2))

lemma initial_mem {Q : Set 𝓡} {s : Spot} (h : s ∈ W.strip Q) :
    W.initial s ∈ W.strip Q := ⟨⟨W.start_mem, h.1.2⟩, h.2⟩

end Window

/-- Value bundle: velocity, volume density, height, pressure and initial potential. -/
abbrev Values := AsymptoticVector3 × (𝓡 × 𝓡) × (𝓡 × 𝓡)

/-- Verification data (on one strip, or after unrolling). -/
abbrev Film := Spot → Values

namespace Film
variable (f : Film)

/-- Rates of the three coordinates on a particle path. -/
def v (s : Spot) := (f s).1
/-- Density per unit wide label (so it's also the volume derivative of the height). -/
def m (s : Spot) := (f s).2.1.1
def height (s : Spot) := (f s).2.1.2
def pressure (s : Spot) := (f s).2.2.1
/-- A frozen initial potential; useful for prescribing initial momentum. -/
def init (s : Spot) := (f s).2.2.2

def D {E : Type} [NormedAddCommGroup E] [NormedSpace 𝓡 E]
    (g : Spot → E) (s : Spot) := dirDerivWithin univ ((1, 0), f.v s) g s

end Film

/-- Spatial axis. -/
def axis (i : Fin 3) : Spot := (0, asymptoticUnitVec i)

def ContinuityAt (f : Film) (s : Spot) : Prop :=
  f.D f.m s + (∑ i, dirDerivWithin univ (axis i) f.v s i) * f.m s = 0

/-- Regularity, caps and density. -/
structure Traffic (W : Window) (Q : Set 𝓡) (f : Film) (C : ℝ) : Prop where
  reg : RegularOn f (W.strip Q)
  jet : ∀ s ∈ W.strip Q, JetBound {d | ‖d‖ ≤ Real.exp (-C)} f s (Real.exp C)
  positive : ∀ s ∈ W.strip Q, 0 < f.m s
  lower : ∀ s ∈ W.strip Q, Real.exp (-C) ≤ ‖f.m s‖
  continuity : ∀ s ∈ W.strip Q, ContinuityAt f s

/-- A graph prescription. The last argument is a height, for instance
an area coordinate or a normal displacement. -/
structure Graph where
  /-- Domain where the graph is regular. -/
  region : Set (Spot × 𝓡)
  point : Spot × 𝓡 → AsymptoticVector3
  /-- Rate of height increase per unit volume. -/
  rate : Spot × 𝓡 → 𝓡

structure Graph.Regular (g : Graph) : Prop where
  region : IsOpen g.region
  point : RegularOn g.point g.region
  rate : RegularOn g.rate g.region
  positive : ∀ x ∈ g.region, 0 < g.rate x

def Film.place (f : Film) (g : Graph) (s : Spot) := g.point (s, f.height s)

/-- The position chart and its volume element. -/
structure SurfaceAt (f : Film) (g : Graph) (s : Spot) : Prop where
  mem : (s, f.height s) ∈ g.region
  height : dirDerivWithin univ (axis 2) f.height s = g.rate (s, f.height s) * f.m s
  det : (jacobianWithin univ (fun x => f.place g (s.1, x)) s.2).det = -(f.m s)

/-- The momentum equation evaluated pointwise. -/
def MotionAt (f : Film) (g : Graph) (s : Spot) (force : AsymptoticVector3) : Prop :=
  ∀ i, dotProduct (f.D (f.D (f.place g)) s - force)
      (dirDerivWithin univ (axis i) (f.place g) s) +
    dirDerivWithin univ (axis i) f.pressure s = 0

def Film.momentum (f : Film) (g : Graph) (i : Fin 3) (s : Spot) :=
  dotProduct (f.D (f.place g) s) (dirDerivWithin univ (axis i) (f.place g) s)

/-- Prescribing the two horizontal momentum components initially. Optionally
(`e = 1`) this uses a potential, itself prescribed vertically via momentum. -/
structure LaunchAt (W : Window) (f : Film) (g : Graph)
    (e : 𝓡) (b : Spot → 𝓡) (s : Spot) : Prop where
  axial : f.momentum g 0 (W.initial s) = dirDerivWithin univ (axis 0) f.init s + b s
  angular : f.momentum g 1 (W.initial s) = dirDerivWithin univ (axis 1) f.init s
  vertical : dirDerivWithin univ (axis 2) f.init s = e * f.momentum g 2 (W.initial s)

/-- Cap directions for seam agreement: include enough width in the parameter
that vanishing jets on the seam at parameter zero give agreement on a full
collar across the parameter disk of radius `ρ`, not just as germs. -/
def seamBox (ρ C : ℝ) : Set Spot :=
  {d | ‖d.1.1‖ ≤ Real.exp (-C) ∧
    ‖d.1.2‖ ≤ max (Real.exp 1 * ρ) (Real.exp (-C)) ∧ ‖d.2‖ ≤ Real.exp (-C)}

/-- Seam input: all equations hold, the vertical parameterization is
material (no vertical coordinate drift), and initial horizontal momentum
is prescribed. -/
structure Sheet (W : Window) (Q : Set 𝓡) (f : Film) (g : Graph)
    (e : 𝓡) (b : Spot → 𝓡) (force : Spot → AsymptoticVector3) (C : ℝ) : Prop where
  reg : RegularOn f (W.strip Q)
  jet : ∀ s ∈ W.strip Q, JetBound (seamBox W.rad C) f s (Real.exp C)
  positive : ∀ s ∈ W.strip Q, 0 < f.m s
  continuity : ∀ s ∈ W.strip Q, ContinuityAt f s
  graph : g.Regular
  regular : RegularOn force (W.strip Q)
  flat : ∀ s ∈ W.strip Q, f.v s 2 = 0
  surface : ∀ s ∈ W.strip Q, SurfaceAt f g s
  motion : ∀ s ∈ W.strip Q, MotionAt f g s (force s)
  launch : ∀ s ∈ W.strip Q, LaunchAt W f g e b s

/-!
## Spooling out verification data

Coordinates for storing fields through the step from individual strips
to the whole layer. A `Spool` stores the data *before* restricting the
virtual parameter y to the grid; `atPin` and `melt` read the spooled data
at a pin (fixed block, y-value and strip) and respectively after unrolling
to the full label band. The `Spot` in `atPin` and `melt` uses wide label
coordinate x₂; local coordinates appear only in the raw stored array.

If storing vector components such as velocity, it's up to the user to
store them in the right coordinates (include label pitch and orientation).
A wide velocity component is pitch times the local one. Conversely
vertical differentiation in wide label picks up the inverse pitch.
This change of coordinates is affine.
-/

open Filter Topology

def pitch (i : Strip) : 𝓡 := eta * i.sgn

lemma norm_pitch (i : Strip) : ‖pitch i‖ = ‖eta‖ := by
  unfold pitch Strip.sgn
  split <;> simp

lemma pitch_ne_zero (i : Strip) : pitch i ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_pitch]
  exact norm_ne_zero_iff.mpr (cpowN_pos _).ne'

def atLevel (x : AsymptoticVector3) (q : 𝓡) : AsymptoticVector3 := ![x 0, x 1, q]

def stretch (k : 𝓡) (v : AsymptoticVector3) := atLevel v (k * v 2)

@[simp] lemma atLevel_self (x : AsymptoticVector3) : atLevel x (x 2) = x := by
  funext i; fin_cases i <;> rfl

@[simp] lemma atLevel_atLevel (x : AsymptoticVector3) (q q' : 𝓡) :
    atLevel (atLevel x q) q' = atLevel x q' := rfl

@[simp] lemma atLevel_zero (x : AsymptoticVector3) (q) : atLevel x q 0 = x 0 := rfl
@[simp] lemma atLevel_one (x : AsymptoticVector3) (q) : atLevel x q 1 = x 1 := rfl
@[simp] lemma atLevel_two (x : AsymptoticVector3) (q) : atLevel x q 2 = q := rfl

def stretchL (k : 𝓡) : AsymptoticVector3 →L[𝓡] AsymptoticVector3 where
  toFun := stretch k
  map_add' x y := by funext i; fin_cases i <;> simp [stretch, mul_add]
  map_smul' r x := by funext i; fin_cases i <;> simp [stretch, mul_left_comm]
  cont := by
    apply continuous_pi; intro i; fin_cases i
    · exact continuous_apply 0
    · exact continuous_apply 1
    · exact continuous_const.mul (continuous_apply 2)

lemma stretchL_apply (k : 𝓡) (x) : stretchL k x = stretch k x := rfl

lemma stretch_mul (k l : 𝓡) (x) : stretch (k * l) x = stretch k (stretch l x) := by
  simp [stretch, mul_assoc]

@[simp] lemma stretch_one (x) : stretch (1 : 𝓡) x = x := by simp [stretch]

lemma norm_stretch_le (k : 𝓡) {B : ℝ} (h1 : 1 ≤ B) (hk : ‖k‖ ≤ B) (x : AsymptoticVector3) :
    ‖stretch k x‖ ≤ B * ‖x‖ := by
  have hx i : ‖x i‖ ≤ B * ‖x‖ :=
    (norm_le_pi_norm x i).trans (le_mul_of_one_le_left (norm_nonneg _) h1)
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (zero_le_one.trans h1) (norm_nonneg _))).mpr ?_
  intro i; fin_cases i
  · exact hx 0
  · exact hx 1
  · exact (norm_mul_le _ _).trans
      (mul_le_mul hk (norm_le_pi_norm x 2) (norm_nonneg _) (zero_le_one.trans h1))

/-- Replace the height label x₂. -/
def setQ (s : Spot) (q : 𝓡) : Spot := (s.1, ![s.2 0, s.2 1, q])

/-- Use local coordinates. -/
def localize (p : StripGridPoint) (s : Spot) : Spot := setQ s (p.localQ (s.2 2))

/-- Height levels in one strip (in wide coordinate). -/
def ribbon (p : StripGridPoint) : Set 𝓡 := p.localQ ⁻¹' qBand.dom

/-- On the inner or outer margin of the strip. -/
def rim (p : StripGridPoint) (s : Spot) : Prop := p.localQ (s.2 2) ∈ qBand.rims

/-- Data parameterized by block, strip, virtual height and spot (using local labels). -/
abbrev Spool (E : Type) := Block → Strip → 𝓡 × Spot → E

namespace Spool
variable {E : Type}

def atPin (r : Spool E) (p : StripGridPoint) (s : Spot) :=
  r p.block p.strip (p.y, localize p s)

/-- Unroll the layer. -/
def melt (r : Spool E) (s : Spot) :=
  r.atPin (readPin (s.2 2)) s

/-- Agreement on overlaps between pin descriptions.
It only matters within *some* positive width. -/
def Overlap (r : Spool E) (W : Window) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ ⦃p p' : StripGridPoint⦄, p.Adj p' → ∀ ⦃s : Spot⦄, s.1 ∈ W.base →
    ‖s.2 2 - p'.offset‖ ≤ δ → r.atPin p s = r.atPin p' s

variable {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E]

def Regular (r : Spool E) (W : Window) : Prop :=
  ∀ b i, RegularOn (r b i) (yBand.dom ×ˢ W.strip qBand.dom)

/-- A cap on pointwise readings, already in wide coordinates. -/
def Caps (r : Spool E) (W : Window) (C : ℝ) : Prop :=
  ∀ p, ∀ s ∈ W.strip (ribbon p),
    JetBound (seamBox W.rad C) (r.atPin p) s (Real.exp C)

/-- Desired unrolling property. -/
structure Melted (r : Spool E) (W : Window) : Prop where
  reg : RegularOn r.melt (W.strip wide.dom)
  agree {p : StripGridPoint} {s : Spot} : s ∈ W.strip wide.dom → p.Covers (s.2 2) →
    r.melt =ᶠ[𝓝 s] r.atPin p

/-- A strip of film data. -/
abbrev strip (f : Spool Values) (p : StripGridPoint) : Film := f.atPin p

/-- The whole layer. -/
abbrev whole (f : Spool Values) : Film := f.melt

end Spool

/-- Basic assumptions on a spooled film. -/
structure Sound (W : Window) (g : Graph) (f : Spool Values) : Prop where
  graph : g.Regular
  regular : f.Regular W
  positive : ∀ p, ∀ s ∈ W.strip (ribbon p), 0 < (f.strip p).m s
  surface : ∀ p, ∀ s ∈ W.strip (ribbon p), SurfaceAt (f.strip p) g s
  continuity : ∀ p, ∀ s ∈ W.strip (ribbon p), ContinuityAt (f.strip p) s
  collar : ∀ p, ∀ s ∈ W.strip (ribbon p), rim p s → (f.strip p).v s 2 = 0

/-- Vertical traces and launch data on a junction of two strips. These are
the direct matching conditions (before proving actual overlap). -/
structure MatchOn (W : Window) (g : Graph) (f f' : Film) (Q : Set 𝓡)
    (center : 𝓡) : Prop where
  height : ∀ s ∈ W.strip Q, s.2 2 = center → f.height s = f'.height s
  pressure : ∀ s ∈ W.strip Q, s.2 2 = center → f.pressure s = f'.pressure s
  init : ∀ s ∈ W.strip Q, s.2 2 = center → f.init s = f'.init s
  mass : ∀ s ∈ W.strip Q, s.1.1 = W.start → f.m s = f'.m s
  momentum : ∃ e b, RegularOn b (W.strip Q) ∧ ∀ s ∈ W.strip Q,
    dirDerivWithin univ (axis 1) b s = 0 ∧ LaunchAt W f g e b s ∧ LaunchAt W f' g e b s

/-- Match the vertical traces and launch data, on some uniform width. -/
def Joined (W : Window) (g : Graph) (f : Spool Values) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ δ ≤ wide.margin ∧ ∀ ⦃p p' : StripGridPoint⦄, p.Adj p' →
    MatchOn W g (f.strip p) (f.strip p') (Metric.closedBall p'.offset δ) p'.offset

lemma open_ribbon (p : StripGridPoint) : IsOpen (ribbon p) :=
  qBand.isOpen_dom.preimage (by unfold StripGridPoint.localQ StripGridPoint.start; fun_prop)

lemma localize_mem {W : Window} {p : StripGridPoint} {s : Spot} (h : s ∈ W.strip (ribbon p)) :
    localize p s ∈ W.strip qBand.dom := ⟨h.1, h.2⟩

namespace Spool

/-- Read back the velocity field in local coordinates `(z, a, q)`. -/
def laneVelocity (f : Spool Values) (p : StripGridPoint) (s : Spot) : AsymptoticVector3 :=
  stretch (pitch p.strip)⁻¹ (f p.block p.strip (p.y, s)).1

end Spool

/-- Velocity at fixed parameter. -/
abbrev Film.velocity (f : Film) (l t : 𝓡) (x : AsymptoticVector3) := f.v ((t, l), x)

variable {W : Window} {b : Band} {f : Film} {l : 𝓡}

lemma Film.reg_velocity (hr : RegularOn f (W.strip b.dom)) (hl : ‖l‖ < W.rad) :
    RegularOn (Function.uncurry (f.velocity l)) (W.I ×ˢ b.space) :=
  hr.fst.comp ((RegularOn.id.fst.prod (.const l)).prod RegularOn.id.snd)
    (fun _ h => ⟨⟨h.1, hl⟩, h.2⟩)

lemma Film.duct {B : ℝ} (hr : RegularOn f (W.strip b.dom))
    (cb : ∀ s ∈ W.strip b.dom, s.2 2 ∈ b.rims → f.v s 2 = 0)
    (bound : ∀ s ∈ W.strip b.dom, ‖f.v s‖ ≤ B) (hl : ‖l‖ < W.rad) :
    b.Duct W.I (Function.uncurry (f.velocity l)) where
  ord := W.ord
  ni := (reg_velocity hr hl).ni
  bounded := ⟨_, fun s h => bound ((s.1, l), s.2) ⟨⟨h.1, hl⟩, h.2⟩⟩
  collar s h := cb ((s.1, l), s.2) ⟨⟨h.1, hl⟩, h.2⟩

end HarmonicTransfer.InteriorSeam

end

end OAI.MathematicalPhysics.NavierStokes
