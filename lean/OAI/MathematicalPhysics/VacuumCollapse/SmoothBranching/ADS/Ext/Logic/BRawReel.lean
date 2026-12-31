module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorBRawRender
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BLogicAPI

/-!
# Rendering the many-clock engine

Alongside the zoom-field engine, we have a real version. Though the
nonarchimedean convergence argument is not part of the real
implementation, we can make the two agree. We use the limit renderer
with rates from a very crude tariff.

This gives a particular real specification of the outputs based on
real input data and two scale parameters. This kind of *algorithm*
needn't be computable: it's important instead that it's fixed (over
possible arguments to the output fields, and over the zooms under
consideration).

See `RenderTheory` (API contract).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Logic

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Ultra

variable {α : Type} {ι : α → Type} {σ β : Type}

abbrev ScalarR (ι : α → Type) := ClocksR ι × K4R → ℂ
abbrev MeterR (σ : Type) (ι : α → Type) := Series σ (GMR ι)
abbrev ThreadsR (σ : Type) (ι : α → Type) := α → MeterR σ ι

/-- A real counterpart of a loom. -/
structure LoomR (ι : α → Type) where
  Λ : ℂ
  ops : α → Raw.OpsR (ClocksR ι)

section

def packR (h : MeterR σ ι) (z : ClocksR ι × K4R) :
    Matrix (Fin 4) (Fin 4) (Series σ ℂ) :=
  Matrix.of fun i j => ⟨fun n => h n z i j⟩

def pointR (h : Series σ (ScalarR ι)) (z : ClocksR ι × K4R) : Series σ ℂ :=
  ⟨fun n => h n z⟩

variable [Finite σ]

def upperR (h : MeterR σ ι) : MeterR σ ι :=
  ⟨fun n z => Matrix.of fun i j =>
    Series.invMIt n.size (Series.C (h 0 z).det⁻¹) (packR h z) i j n⟩

def volumeR (h : MeterR σ ι) : Series σ (ScalarR ι) :=
  ⟨fun n z => Series.volMIt n.size (Series.C EE.half) (Series.C (h 0 z).det⁻¹)
    (Series.C (Render.csqrt (-(h 0 z).det))) (packR h z) n⟩

def dxMeterR (scale : ℝ) (k : Fin 4) (h : MeterR σ ι) : MeterR σ ι :=
  ⟨fun n z => Matrix.of fun i j =>
    Render.difZ scale (fun x => h n (z.1, x) i j) z.2 (Pi.single k 1)⟩

def densR (scale : ℝ) (Λ : ℂ) (h : MeterR σ ι) : MeterR σ ι :=
  ⟨fun n z => Matrix.of fun i j =>
    EE.density (Series.C Λ) (pointR (volumeR h) z) (packR h z) (packR (upperR h) z)
      (fun k => packR (dxMeterR scale k h) z)
      (fun k l => packR (dxMeterR scale k (dxMeterR scale l h)) z)
      i j n⟩

def stitchR [Finite α] (g : MeterR σ ι) (y : ThreadsR σ ι) : MeterR σ ι :=
  ⟨fun n =>
    letI := Fintype.ofFinite α
    g n + ∑ a, y a n⟩

end

namespace LoomR

variable [Finite σ] [Finite α] [∀ a, Finite (ι a)] [LinearOrder α]
    (l : LoomR ι) (cost : RenderCost) (g : MeterR σ ι) (seed : ThreadsR σ ι)

/-- Use the direct formula in each trial. -/
def turn (y : ThreadsR σ ι) : ThreadsR σ ι :=
  fun a => ⟨fun n =>
    seed a n + (l.ops a).C (y a n) -
      (l.ops a).T (Clocks.projR a (densR cost.scale l.Λ (stitchR g y) n))⟩

def trial : ℕ → ThreadsR σ ι :=
  Nat.rec 0 fun _ => l.turn cost g seed

def solve : ThreadsR σ ι :=
  fun a => ⟨fun n z =>
    cost.limit (10^10 * n.size) (fun j => l.trial cost g seed j a n z)⟩

def fabric : MeterR σ ι :=
  stitchR g (l.solve cost g seed)

def corr : MeterR σ ι :=
  ⟨fun n =>
    Clocks.beforeR Set.univ (densR cost.scale l.Λ (l.fabric cost g seed) n) -
    densR cost.scale l.Λ g n⟩

end LoomR

/-! ## Hypotheses and outputs -/

section
variable [Zoom]

/-- A loom implementation renders the operations correctly,
on the required inputs. -/
structure Loom.Runs (L : Loom ι) (zone : α → Raw.Zone (Clocks ι))
    (l : Hy (LoomR ι)) : Prop where
  lambda : Reads L.Λ l.Λ
  ops (a) : (L.ops a).Runs (zone a) (l.ops a)

variable [Finite σ] [Finite α] [∀ a, Finite (ι a)] [LinearOrder α]

/-- Besides the qualification of the original engine run, we need:

* rendered input data and operators;
* parameters compatible with frame width and gain;
* very crude prices for the input.

These need only concern one particular case, and through a particular
set of degrees.
-/
structure Renderable (F : Frame σ β ι) (D : Set (MI σ)) (b : β)
    (L : Loom ι) (g : Meter σ ι) (seed : Threads σ ι)
    (l : Hy (LoomR ι)) (c : Hy RenderCost) (g' : Hy (MeterR σ ι)) (seed' : Hy (ThreadsR σ ι)) :
    Prop where
  down : MI.Down D
  sub : D ⊆ F.D
  loom : L.Runs (F.zone b) l
  meter : g.Renders D g'
  threads (a) : (seed a).Renders D (seed' a)
  clean : RenderCost.Clean c F.w F.gain
  price : ∀ ⦃n⦄, n ∈ D → n ≠ 0 → Price (-(10^8 * F.w)) (g n)
  seed_price : ∀ ⦃n⦄, n ∈ D → n ≠ 0 → ∀ a, Price (-(10^8 * F.w)) (seed a n)

/-- Successful rendering through `D`. -/
structure Loom.Rendered (L : Loom ι) (g : Meter σ ι) (seed : Threads σ ι)
    (D : Set (MI σ)) (l : Hy (LoomR ι)) (c : Hy RenderCost)
    (g' : Hy (MeterR σ ι)) (seed' : Hy (ThreadsR σ ι)) : Prop where
  trial (j a) :
    (L.trial g seed j a).Renders D (l.trial c g' seed' j a)
  solve (a) :
    (L.solve g seed a).Renders D (l.solve c g' seed' a)
  fabric :
    (L.fabric g seed).Renders D (l.fabric c g' seed')
  upper :
    (upper (L.fabric g seed)).Renders D (upperR (l.fabric c g' seed'))
  volume :
    (volume (L.fabric g seed)).Renders D (volumeR (l.fabric c g' seed'))
  dens :
    (dens L.Λ (L.fabric g seed)).Renders D (densR c.scale l.Λ (l.fabric c g' seed'))
  corr :
    (L.corr g seed).Renders D (l.corr c g' seed')

end

/-! ## API -/

local macro "∀wkb " σ:ident ppSpace α:ident ppSpace ι:ident ", " e:term : term =>
  `(∀ [Zoom] {$σ $α : Type} {$ι : $α → Type} [Finite $σ], $e)

class RenderTheory : Prop where
  upper : ∀wkb σ α ι, ∀ {D}, MI.Down D →
    ∀ {f : Meter σ ι} {g : Hy (MeterR σ ι)} {U},
    f.RendersOn D g U → (∀ z ∈ U, (f 0 z).det ≠ 0) →
    (upper f).RendersOn D (upperR g) U
  volume : ∀wkb σ α ι, ∀ {D}, MI.Down D →
    ∀ {f : Meter σ ι} {g : Hy (MeterR σ ι)} {U},
    f.RendersOn D g U → (∀ z ∈ U, (f 0 z).det.re < 0) →
    (volume f).RendersOn D (volumeR g) U
  dens : ∀wkb σ α ι, ∀ [Finite α] [∀ a, Finite (ι a)] {D}, MI.Down D →
    ∀ {f : Meter σ ι} {g : Hy (MeterR σ ι)} {w},
    f.Renders D g → (∀ z, (f 0 z).det.re < 0) → (∀ n ∈ D, UniformZ w (f n)) →
    ∀ {Λ} {t : Hy ℂ} {s : Hy ℝ}, Reads Λ t → RenderCost.Scale s w →
    (dens Λ f).Renders D (densR s t g)
  render : ∀wkb σ α ι, ∀ [Finite α] [∀ a, Finite (ι a)] [LinearOrder α] {β : Type}
    {F : Frame σ β ι} {L : β → Loom ι} {g : β → Meter σ ι} {seed : β → Threads σ ι},
    Ready F L g seed →
    ∀ {D} {b : β} {l : Hy (LoomR ι)} {c : Hy RenderCost}
      {g' : Hy (MeterR σ ι)} {seed' : Hy (ThreadsR σ ι)},
      Renderable F D b (L b) (g b) (seed b) l c g' seed' →
      (L b).Rendered (g b) (seed b) D l c g' seed'

namespace Ready
export RenderTheory (render)
end Ready

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Logic
