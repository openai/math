module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Diag.Net

/-!
# The principal terms

Compare ADS Xray on summation and principal action.
We keep some exchanges. In block conventions:

* Small exchange parameter (`Low`).
* Both high bands in a hard pair.

For terms with two events (B and C), keep a symmetric set
of event pairs. Within this set the radii are comparable and
centers aren't too separated in time.

Here are the principal terms constructed from ray nets. Entry
variables match blocks. `F` denotes the contribution from a
quadratic correction tested on the source.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Diag

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra Micro RM Years Action Front MeasureTheory

variable [Request] [Design]

/-! ## Masks -/

section Masks

variable [Moment]

def Low (e : Event) : Prop := e.k * e.tile.R ≤ N ^ (2 * thicken)

def Keep (e : Event) (p q : ℝ) : Prop :=
  Low e ∧ (p, q) ∈ hardPairs e.tile.G

def NearRadius (e f : Event) : Prop :=
  e.tile.R ≤ 10^8 * f.tile.R ∧ f.tile.R ≤ 10^8 * e.tile.R

def Neighbors (e f : Event) : Prop :=
  NearRadius e f ∧ arc e.center.1 f.center.1 ≤ d ^ (-0.2 : ℝ)

def Matched (e f : Event) : Prop :=
  e.k ≤ 1024 * f.k ∧ f.k ≤ 1024 * e.k

def MaskB (e f : Event) : Prop :=
  Neighbors e f ∧ e.k = f.k

def MaskC (e f : Event) : Prop :=
  Neighbors e f ∧ (Matched e f ∨ max e.k f.k ≤ N ^ thicken)

end Masks

/-! ## Terms -/

section Terms

variable [Moment] [Horizon] [RakePt] [KitPt] [StagePt] [RawKit] [TieSym]

def leaf (e : Event) (p q : ℝ) (x y : RunField) : Net :=
  entry e p q (wavePart x) (wavePart y)

def traceA (e : Event) (p q : ℝ) (x y z : RunField) : ℂ :=
  crossA e (leaf e p q y z) (injectPair x)

def traceB (e : Event) (p q : ℝ) (f : Event) (r s : ℝ)
    (x y z t : RunField) : ℂ :=
  crossB e (leaf e p q x y) f (leaf f r s z t)

def traceC (e : Event) (p q : ℝ) (f : Event) (r s : ℝ)
    (x y z t : RunField) : ℂ :=
  crossC e (leaf e p q x y) f (leaf f r s z t)

def traceF (e : Event) (p q : ℝ) (F : RawField) (x y : RunField) : ℂ :=
  cbra (emit e (leaf e p q x y)) F

end Terms

/-! ## Summed -/

variable [Scene] [Mosaic] [UIdx]

def gather (g : Event → ℝ → ℝ → ℂ) : ℂ := by
  classical
  exact ∑ e ∈ events with Low e, ∑ pq ∈ hardPairs e.tile.G, g e pq.1 pq.2

def gather₂ (mask : Event → Event → Prop)
    (g : Event → ℝ → ℝ → Event → ℝ → ℝ → ℂ) : ℂ := by
  classical
  exact gather fun e p q => gather fun f r s => if mask e f then g e p q f r s else 0

variable [Horizon] [RakePt] [KitPt] [StagePt] [RawKit] [TieSym]

def principalA (x y z : RunField) : ℂ :=
  gather fun e p q => traceA e p q x y z

def principalB (x y z t : RunField) : ℂ :=
  gather₂ MaskB fun e p q f r s => traceB e p q f r s x y z t

def principalC (x y z t : RunField) : ℂ :=
  gather₂ MaskC fun e p q f r s => traceC e p q f r s x y z t

def principalF (F : RawField) (x y : RunField) : ℂ :=
  gather fun e p q => traceF e p q F x y

attribute [irreducible] principalA principalB principalC principalF

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Diag
