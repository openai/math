module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gear.Zephyr
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CalParamTurf
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.PoleDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.DAG

/-!
# Climate: exact chamber geometry

Contract on `Warm`, the geometric package used for renewal in chamber I
(Hb5, Hc, He). No equations or calibration inputs here: it makes sense
also at trial profiles. There are two main pieces:

* an `Enclosure`, recording the geometry behind the forward trapped-ray
  classification;
* the rack, with detuning footprints, supplying chart geometry at the
  bridges.

These suffice also for selecting fixed damping pads. We include locality
and stability of the reference hypothesis; actual detuned geometry for a
renewal estimate does *not* itself have to be warm.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gear

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Filter Set Bichar
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

open Code

structure Enclosure where
  circuit : Circuit
  sheet : Geometry.Sheet
  north : ℝ → V 3
  south : ℝ → V 3
  b : V 2
  k : ℝ

def Enclosure.sink (e : Enclosure) : Phase := e.sheet.phase 0 (e.south 0)

structure Enclosure.OK (e : Enclosure) (θ : Turf) (P κ : ℝ) (src : Phase)
    (g : Met) (r : Rack) : Prop where
  nodes : e.circuit.nodes = r.nodes
  valid : e.circuit.Valid
  src_eq : src = e.sheet.phase 0 (e.north 0)
  band (t : ℝ) (x : V 3) : e.sheet.r t x ∈ Ioo 0.0995 0.104
  reg : e.sheet.Reg 200000
  gentle : e.sheet.Gentle g (-1) κ
  pole : e.sheet.Pole g P θ.a e.north e.south κ e.b e.k
  periodic_north : Function.Periodic e.north P
  periodic_south : Function.Periodic e.south P
  dag : Hb.DAG e.circuit P 0.133 g e.sheet (r.bridge g)

/-- Set of bridge directions, lifted to the chamber coordinates. -/
def Rack.bridges (r : Rack) (g : Met) : Set Phase := r.bridge g '' r.nodes

/-- Normalized, returns to itself with the indicated contact rate. -/
structure Loop (P : ℝ) (g : Met) (z : Phase) (k : ℝ) : Prop where
  through (t : ℝ) : Through g (sp ⁻¹' interior disk) 0 z t
  fixed : pRay g 0 z P = z
  mult : Bichar.mult g 0 z P = Real.exp (P * k)

/-- The fixed directions with their rates and the basic trapping law. -/
structure Enclosure.Laws (e : Enclosure) (P κ : ℝ) (src : Phase)
    (g : Met) (r : Rack) : Prop where
  source_loop : Loop P g src κ
  sink_loop : Loop P g e.sink e.k
  bridge_loop : ∀ z ∈ r.bridges g, Loop P g z 0
  k_gt : κ < e.k
  disjoint : ∀ z ∈ r.bridges g, z.1 ≠ src.1 ∧ z.1 ≠ e.sink.1
  trapped (z : Phase) : (∀ t ≥ 0, Through g (sp ⁻¹' disk) 0 z t) →
    ∃ y, (y = src ∨ y = e.sink ∨ y ∈ r.bridges g) ∧
      Tendsto (fun n : ℕ => pRay g 0 z (n * P)) atTop (𝓝 y)

class EnclosureAPI : Prop where
  laws {e : Enclosure} {θ : Turf} {P κ : ℝ} {src : Phase} {g : Met} {r : Rack}
    (h : e.OK θ P κ src g r) : e.Laws P κ src g r

namespace Enclosure.OK
export EnclosureAPI (laws)
end Enclosure.OK

/-- The cell window tests impose at least this much transverse contraction. -/
def Quick (θ : Turf) (P : ℝ) (s : Hb.Setting) : Prop :=
  ∀ b ∈ s.win.tests, ∀ v,
    ‖b.1 v‖ ≤ Real.exp (-0.9 * θ.Λ * P) * ‖v‖ ∧
    Real.exp (0.9 * θ.Λ * P) * ‖v‖ ≤ ‖b.2 v‖

structure WarmLaws (θ : Turf) (P κ : ℝ) (src : Phase) (g : Met) (r : Rack) : Prop where
  turf : θ.Valid
  large : 10^12 ≤ θ.Λ
  positive : 0 < κ
  planned : |κ⁻¹ + 1/2 - θ.Splan| < (θ.S : ℝ)⁻¹
  enclosure : ∃ e : Enclosure, e.OK θ P κ src g r
  zephyr : Zephyr P (1.05 / θ.S) g disk
  compact : IsCompact r.keep
  keep : r.keep ⊆ sp ⁻¹' interior disk
  cd : ∀ z ∈ r.keep, ContDiffAt ℝ 200000 g z
  setting : ∀ n ∈ r.nodes, (r.slot n).Works 200000 P
  quick : ∀ n ∈ r.nodes, Quick θ P (r.slot n)
  pass : ∀ n ∈ r.nodes, (r.slot n).pass g
  pinned : ∀ n ∈ r.nodes, (r.cell g n).Pinned P g
  zero : ∀ n ∈ r.nodes, r.detune g n = 0

class ClimateAPI [Climate] : Prop where
  laws {θ : Turf} {P κ : ℝ} {src : Phase} {g : Met} {r : Rack}
    (h : Warm θ P κ src g r) : WarmLaws θ P κ src g r
  eqOn {θ : Turf} {P κ : ℝ} {src : Phase} {g : Met} {r : Rack}
    (h : Warm θ P κ src g r)
    {g' : Met} (hp : Function.Periodic g' (tx P 0))
    (hr : ∀ z, sp z ∈ disk → Regular g' z)
    (hc : ∀ z, sp z ∈ disk → ContDiffAt ℝ 3 g' z)
    (he : ∀ z, sp z ∈ disk → g' z = g z) :
    Warm θ P κ src g' r
  persists {θ : Turf} {P κ : ℝ} {src : Phase} {g : Met} {r : Rack}
    (h : Warm θ P κ src g r)
    {ι : Type} {l : Filter ι} {gi : ι → Met} {κi : ι → ℝ} {srci : ι → Phase}
    (ht : TendsCOn 10000000 l gi g univ)
    (hs : ∀ᶠ i in l, ∀ z, (gi i z).IsSymm)
    (hp : ∀ᶠ i in l, Function.Periodic (gi i) (tx P 0))
    (hsrc : Tendsto srci l (𝓝 src))
    (hret : ∀ᶠ i in l, Lives (gi i) 0 (srci i) P ∧ pRay (gi i) 0 (srci i) P = srci i ∧
      mult (gi i) 0 (srci i) P = Real.exp (P * κi i))
    (hz : ∀ᶠ i in l, ∀ n ∈ r.nodes, r.detune (gi i) n = 0) :
    ∀ᶠ i in l, Warm θ P (κi i) (srci i) (gi i) r

namespace Climate.Warm
open SmoothBranching.Extensions
export ClimateAPI (laws eqOn persists)

variable [Climate] [ClimateAPI] {θ : Turf} {P κ : ℝ} {src : Phase} {g : Met} {r : Rack}
  (h : Warm θ P κ src g r)
include h

lemma zephyr : Zephyr P (1.05 / θ.S) g disk := h.laws.zephyr

lemma enclosure : ∃ e : Enclosure, e.OK θ P κ src g r := h.laws.enclosure

lemma admissible (k : ℝ) : r.Admit θ P k g := by
  have hΛ : 0 ≤ θ.Λ := le_trans (by positivity) h.laws.large
  have hP : 0 ≤ P := zero_le_one.trans h.zephyr.one
  refine ⟨0, le_rfl, by rw [zero_mul]; positivity, fun _ => rfl, fun n hn => ?_⟩
  rw [h.laws.zero _ hn, abs_zero]
  exact sq_nonneg _

open Ultra in
lemma weather (k : Hy ℝ) : Weather θ P κ src g r k g where
  warm := h
  tends z hz := (h.laws.cd z hz).tendsCAt
  regular z hz := tendsto_snd.eventually
    (h.zephyr.reg z (interior_subset (h.laws.keep hz))).eventually
  admit := .of_forall (h.admissible k)

end Climate.Warm

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gear
