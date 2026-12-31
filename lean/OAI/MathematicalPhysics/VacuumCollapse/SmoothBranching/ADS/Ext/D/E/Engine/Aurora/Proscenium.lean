module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Fourier
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Anchor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.EngineAuroraHalo
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.EngineOffice

/-!
# EH dock and slot calibrations

An EH design accepting all the calendar programs at once. It

* has a frequency plan fitting a common cosmological term;
* fits metrics close to the annular background in a suitable
  aperture neighborhood (we won't need it beyond the aperture);
* allows contraction, also after restricting to suitably (step-)closed regions;
* only acts on the EH sector;
* is presented by lifted paths, with coefficients, moves and retentions
  independent of the harmonic on the pulse clock;
* uses precisely our anchor windows;
* allows a finer reading: not just on each mode through frequency-plan
  qualifications, but satisfying the C and T answer formulas on arbitrary
  liftable inputs at an anchor. This notably allows reading through an
  operation on slots at a fixed raw pulse clock.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Place Axis

variable [Request] [Design] [Forecast] [Zoom]

/-- An allowance also used for contraction in the solver. -/
abbrev priceTag (b : Book) : ℝ := b.d * c 13.1

/-- Metric trust through the aperture. -/
def Trust (b : Book) (g : MF) : Prop :=
  ∃ r : ℝ, 0 ≤ r ∧ ∀ X, b.Lit X → Hol g (disc r X) ∧
    Price (priceTag b + 2*r) (g X - Pane.cm (b.ann.gCart X))

variable [Size] [Socket]

abbrev Loft (b : Book) := Fin (G.dim b.page)

variable {b : Book} {j : Jar b} {m : Menu}

/-- Ticket of a frequency. -/
def stub (k : Spool m) : Ticket m := (eh k, gh k)

/-- TT retention. In macroscopic inversions, keep all TT on-rail
labels, but if a date is specified only keep through the previous day.
Otherwise (wall and full inversions) keep nothing. -/
def keep (r : Ret) (l : Ticket m) : Prop :=
  OnRail l ∧ ∃ o, r = .mac o ∧ ∀ d, o = some d → l.1.point.node.date.val < d

open scoped Classical

namespace ReelBox
variable (i : ReelBox j) (d : Dock (Loft b))

/-- Calibration also for slots. -/
structure Calibrated : Prop where
  windows (k w) : w ∈ d.plan.windows k ↔
    ∃ c job, Anchor j c job (eh k) ∧ w = i.window c (stub k)
  answers ⦃k w⦄ : CartInt k → w ∈ d.plan.windows k →
    ∀ y f, Lifts y → Lifts f →
      w.Answers y f (d.horn.C k y - d.horn.T k f)
  buzz ⦃k w⦄ : CartInt k → w ∈ d.plan.windows k → ∀ r y q, q ∈ w.S →
    w.Y (d.buzz r k y) q =
      if keep r (stub k) then w.render q (w.label y q) else 0
  ignores ⦃k k'⦄ : stub k = stub k' →
    d.horn.C k = d.horn.C k' ∧ d.horn.T k = d.horn.T k' ∧
    ∀ r, d.buzz r k = d.buzz r k'

end ReelBox

variable (d : Dock (Loft b))

/-- TT-trimmed kernel. -/
def cutback (u : Kernel (Loft b)) (r : Ret) : Kernel (Loft b) :=
  fun k y => u k y - d.buzz r k (u k y)

/-- Clear through the upper aperture on all qualified modes. -/
def ClearSky (y : MP (Loft b)) :=
  ∀ k, d.plan.Has k → ∀ w ∈ d.plan.windows k, ∀ q ∈ w.S,
    Fuzzy b.stepup (b.ann.level (w.chart q)) → w.Clear q (Clock.mode y k)

/-- Contribution to the rig from the EH sector. -/
structure Proscenium : Prop where
  safe : d.Safe
  lambda : d.plan.Λ = {(b.lam : KC)}
  eh_only (k) : d.plan.Has k → eh k ≠ 0
  solid : ∃ ε > 0, ∀ U, b.PocketWide U →
    (∀ ⦃X Y⦄, b.Step X Y → X ∈ U → Y ∈ U) →
      d.Solid U (priceTag b) ε
  weight : Clock.Weight d.plan.range (priceTag b)
  fits (k w g) : w ∈ d.plan.windows k → Trust b g → w.Fits b.lam g
  wall : d.buzz .wall = 0
  clear : ClearSky d 0
  lit (k w) : w ∈ d.plan.windows k → ∀ z ∈ w.S, b.Lit (w.chart z)
  wide (k w U) : w ∈ d.plan.windows k → b.PocketWide U →
    w.Wide (w.S ∩ w.chart ⁻¹' U)
  buzz_local (r k y X) : CartInt k → y X = 0 → d.buzz r k y X = 0
  stationary (k X) : CartInt k → ∃ C T : KM →ₗ[KC] KM,
    ∀ y, Lifts y → d.plan.OnFace k y →
      cutback d d.horn.C (.mac none) k y X = C (y X) ∧
      cutback d d.horn.T (.mac none) k y X = T (y X)
  neg {k} : d.plan.Has k → d.plan.Has (-k)
  twin {k} : d.plan.Has k → ∀ w ∈ d.plan.windows k,
    ∃ v ∈ d.plan.windows (-k), w.chart = v.chart ∧ w.S = v.S ∧
      ∀ z ∈ w.S, ∃ c : KC, w.v z = c • star (v.v z)
  hm {U} {φ : Rotate.Map} :
    (∀ ⦃X Y⦄, b.Step X Y → X ∈ U → Y ∈ U) → (∃ t z, φ.iso = .az t z) →
      Rotate.KernelMatch φ U false d.plan d.plan d.horn.C d.horn.C ∧
      Rotate.KernelMatch φ U false d.plan d.plan d.horn.T d.horn.T ∧
      ∀ r, Rotate.KernelMatch φ U false d.plan d.plan (d.buzz r) (d.buzz r)

/-- Fineness of paid fields, EH part. -/
structure Illuminated (s : Show j) : Prop where
  extra (a) {f} : s.canvas.Holds f → d.plan.extra (Clock.osc (fun z => f (a, z)))
  fine (a k) : CartInt k → eh k ≠ 0 → ∀ f, s.canvas.Holds f →
    let x := Clock.mode (fun z => f (a, z)) k
    (x ≠ 0 → d.plan.Has k) ∧
    d.plan.OnFace k x ∧ ∀ w ∈ d.plan.windows k, w.Soft x
  face (a θ k) : CartInt k → eh k ≠ 0 → ∀ f, s.canvas.Holds f →
    d.plan.OnFace k (fun X => seat f (a, θ, X) (stub k))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora
