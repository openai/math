module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GraphHorizon
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTends
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Switch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Data.LaunchVacLambda
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# A star core, its interface on the fold, and persistence

Conventions of World, in particular World.Panel for the marking.
Part of the Reflecting application; cf. ADk1–3.

The spacetime here is still in stationary units, before scaling to the core mass
in the insertion lemma. A small cosmological constant is included. The other
input is ordinary vacuum data on the launch disk. We record the emerging heading
(horizon and the vacuum data to continue evolving from the fold). The geometry of
the singular tip and its claimed behaviors are certified by additional conditions
(including those collected as `good`, opaque here).

An `Offer` specifies a persistent option: at *each* of its outputs, one can perturb
the input and find an output stable in the fold readout, through a fixed margin.
No persistence of any width of spacetime beyond the horizon is claimed. In fact,
the heading is taken from the data after repair; this is important because it
gives us the needed fixed-width stability of the outgoing data, even though in
constructing the spacetime itself we may have had to restrict to some thinner side.
This is the form of stability we use instead of continuity (a single choice of
repair across the entire neighborhood) or power bounds on a smooth collar.

We use the perturbation property both when inserting into the reflecting solution
and at the perturbed reply, for openness.

This is just the interface for the central region. To record the asymptotically
flat calibration, we give the unperturbed sample a further certificate. Its launch
data have an exact static end, and its heading is then that of an outgoing AF box
up to the final cut in the asymptotically flat seed.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Star

set_option autoImplicit false

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise

/-- Physical input, raw fields (tested for launch only through radius `0.14`). -/
structure Inp where
  lam : ℝ
  d : Data

/-- Chamber fields, horizon and parameters of a singular core. -/
structure Core extends Inp where
  gi : V 4 → Mat 4 4
  /-- Auxiliary E field (horizon profile takes this as input). -/
  ge : V 4 → Mat 4 4
  /-- E field after whole-face repair. -/
  repaired : V 4 → Mat 4 4
  h : Graph.Horizon
  /-- Data at the rounded fold. -/
  fold : Data
  /-- Readout width. -/
  b : ℝ
  /-- Long period. -/
  T : ℝ
  /-- Red seam point. -/
  x : V 3
  /-- Affine decay exponent. -/
  decay : ℝ

instance : Nonempty Core :=
  ⟨⟨⟨0, 0⟩, 0, 0, 0, ⟨⟨0⟩, 0, 0, 0⟩, 0, 0, 0, 0, 0⟩⟩

/-- Radial section of the horizon through the fold (inversion of E chart). We use the
extension homogeneous of degree zero, off 0; here and below `angle` totalizes at 0. -/
def Core.sec (c : Core) (x : V 3) : ℝ := 1 / (64 * c.h.r (0, angle x))

/-- Part of the fold used, through a margin of the section. -/
def Core.ann (c : Core) : Set (V 3) :=
  {z | c.sec z - c.b ≤ rad z ∧ rad z ≤ 0.14}

/-- Bundle of certificates of success. Besides geometric properties of the fold
alone (`Clean`), various other certificates project from this predicate. -/
class CoreKit where
  good : ℕ → Core → Prop

export CoreKit (good)

/-- A persistent option. -/
structure Offer where
  sample : Core
  reply : Core → Prop

/-- Smooth vacuum through the launch disk. -/
structure Inp.Valid (u : Inp) : Prop where
  smooth {z : V 3} (hz : rad z ≤ 0.14) : ∀ᶠ x in 𝓝 z, ContDiffAt ℝ ∞ u.d x
  vac {z : V 3} (hz : rad z ≤ 0.14) : ∀ᶠ x in 𝓝 z, u.d.VacAtΛ u.lam x

/-- Well-formed inputs, horizon profile and fold readout. -/
structure Clean (r : ℕ) (c : Core) : Prop where
  input : c.toInp.Valid
  horizon : c.h.Basic ((r + 1 : ℕ) : ℕ∞ω) (Iic 0)
  b_pos : 0 < c.b
  section_lb (x : V 3) : 0.08 < c.sec x - c.b
  regular {z : V 3} (hz : z ∈ c.ann) : ContDiffAt ℝ r c.fold z
  vacuum {z : V 3} (hz : z ∈ c.ann) : ∀ᶠ x in 𝓝 z, c.fold.VacAtΛ c.lam x
  leg {z : V 3} (hz : 1 / 4 < World.radClock z) : c.fold z = c.d z

class CoreClean [CoreKit] : Prop where
  clean {r : ℕ} {c : Core} (h : good r c) : Clean r c

/-- Input convergence tested on the disk. -/
structure Inp.Tends {ι : Type} (l : Filter ι) (u : ι → Inp) (u₀ : Inp) : Prop where
  lam : Tendsto (fun i => (u i).lam) l (𝓝 u₀.lam)
  data (z : V 3) : rad z ≤ 0.14 → TendsCAt ∞ l (fun i => (u i).d) u₀.d z

/-- Readout convergence up to order `r`. -/
structure Core.Tends (r : ℕ) {ι : Type} (l : Filter ι) (c : ι → Core) (c₀ : Core) : Prop where
  margin : ∀ᶠ i in l, (c i).b = c₀.b
  sec {x : V 3} (hx : x ≠ 0) : TendsCAt r l (fun i => (c i).sec) c₀.sec x
  fold {z : V 3} (hz : z ∈ c₀.ann) : TendsCAt r l (fun i => (c i).fold) c₀.fold z

/-- Perturbation property of an offer. We allow an arbitrary filter supporting
a sequence of tolerances shrinking to 0, in order to use the same statement
for the ultrafilter in the NSA comparisons. -/
structure Offer.Valid [CoreKit] (o : Offer) (r : ℕ) : Prop where
  sample : o.reply o.sample
  zero : o.sample.lam = 0
  good {c : Core} (hc : o.reply c) : good r c
  perturb {ι : Type} {l : Filter ι} {c₀ : Core} (hc : o.reply c₀)
      {u : ι → Inp}
      (hl : ∃ f : ι → ℕ, Tendsto f l atTop)
      (hu : ∀ᶠ i in l, (u i).Valid) (ht : Inp.Tends l u c₀.toInp) :
      ∃ c : ι → Core,
        (∀ᶠ i in l, o.reply (c i) ∧ (c i).toInp = u i) ∧
        Core.Tends r l c c₀

/-! ## Using the readout -/

lemma Core.sec_angle (c : Core) (x : V 3) : c.sec (angle x) = c.sec x := by
  rw [sec, angle_angle]
  rfl

lemma Core.sec_smul (c : Core) {r : ℝ} (hr : 0 < r) (x : V 3) :
    c.sec (r • x) = c.sec x := by
  rw [sec, angle_smul hr]
  rfl

namespace Clean
open scoped RealArith

variable {c : Core} {r : ℕ} (h : Clean r c)
include h

lemma sec_lt_rim (x : V 3) : c.sec x < World.rim := by
  have hp := h.horizon.reg.pos (mem_Iic.mpr le_rfl) (rad_angle x)
  have hq := h.horizon.lower (mem_Iic.mpr le_rfl) (rad_angle x)
  rw [Core.sec, div_lt_iff₀ (mul_pos (by rarith) hp)]
  unfold World.rim at *
  rarith [hq]

lemma sec_pos (x : V 3) : 0 < c.sec x := by
  have h0 : (0 : ℝ) < 0.08 := by norm_num
  rarith [h.section_lb x, h.b_pos, h0]

lemma sec_cd {x : V 3} (hx : x ≠ 0) :
    ContDiffAt ℝ ((r + 1 : ℕ) : ℕ∞ω) c.sec x := by
  have hr := h.horizon.reg
  refine contDiffAt_const.div (contDiffAt_const.mul ?_) ?_
  · exact (hr.cd (mem_Iic.mpr le_rfl) (rad_angle x)).comp x
      (contDiffAt_const.prodMk (contDiffAt_angle hx))
  · exact (mul_pos (by rarith) (hr.pos (mem_Iic.mpr le_rfl) (rad_angle x))).ne'

end Clean

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Star
