module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Twin
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.RefBox
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.RPieces
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzADM

/-!
# The stages of perturbation
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Mid

open scoped Accelerate FastAdditive

@[expose] public section
noncomputable section

set_option autoImplicit false

open Set Filter Topology
open Cyl (rad)

abbrev Ten := X 4 → Mat 4
abbrev Data := CData (X 3)

/-- Induced data on time slice. -/
def slice (g : Ten) (t : ℝ) : Data := induced (X.cons t) g

structure Tiny (ε : ℋ ℝ) : Prop where
  cv : Cv ε 0
  pos : Ev (0 < ε)

/-- Test zooms at points converging, radius limit r. -/
inductive Wide (D : ℋ ℝ) (r : ℝ) : Prop where
  | compact {d} (cv : Cv D d) (pos : 0 < d)
  | tail (top : Tendsto @D curU atTop) (pos : 0 < r)

def err (ε D : ℝ) := ε * D ^ (-3/2 : ℝ)

def GoodDataAt (d : Data) (x : X 3) : Prop :=
  (d.1 x).PosDef ∧ (d.2 x).Symm

/-! ## Folded data

At this stage we have the actual data in x coordinates, after
correction across the fold edge. We keep two certificates:
* `Folded`, quantitative and geometric properties in x.
* `Labels`, purely for identification at the end.
-/

structure Folded (B : RefBox) (δ : ℋ ℝ) (d : ℋ Data) : Prop where
  vac : Ev (∀ x, 1 - 5 * δ < len x →
    GoodDataAt d x ∧ ConstraintsAt 0 d.1 d.2 x)
  /-- Uniform bounds through a collar (only need near edge). -/
  collar {x : ℋ (X 3)} :
    Cv (len x) 1 →
    OB 940 d.eval x 1
  /-- High accuracy pre-edge. -/
  close {D : ℋ ℝ} {x : ℋ (X 3)} {x₀ : X 3} :
    Wide D (len x₀) → Cv x x₀ → Ev (1 < len (D • x)) →
    Twin 940 (err (δ ^ 1000) D)
      (rescaleData D d).eval (rescaleData D (slice B.g 0)).eval x x

structure Labels where
  label : X 3 → X 3
  loc : X 3 → X 3

def Labels.zone (L : Labels) (δ : ℝ) := L.label '' wideBand δ

structure Labels.OK (L : Labels) (J : ℕ) (E : EarlySlab) (v : AFData)
    (δ : ℝ) (d : Data) : Prop where
  early : E.Sound 0 J
  ball : ∀ x : X 3, len x ≤ 0.48 → v.data.eval x = E.data.eval x
  label_reg : COn 100 L.label (wideBand δ)
  loc_reg : COn 100 L.loc (L.zone δ)
  left : LeftInvOn L.loc L.label (wideBand δ)
  level : ∀ z ∈ L.zone δ,
    HAt J (d.pull L.loc).1 z ∧ HAt (J-1) (d.pull L.loc).2 z
  face : E.face = L.label '' preBand
  edge : ∀ z ∈ E.face, len (L.loc z) = 1 ↔ E.sEdge (ang z) = Fold.s z
  fold : ∀ z ∈ E.face, Fold.s z ≤ 0.01 → E.foldData.eval z = (d.pull L.loc).eval z
  late : ∀ z : X 3, Fold.width ≤ Fold.s z →
    z ∈ E.face ∧ (v.data.pull Fold.launch).eval z = (d.pull L.loc).eval z

/-! ## Capped wave problem -/

def Stable (g : ℋ (Mat 4)) : Prop :=
  ∃ g₀, Cv g g₀ ∧ Temporal g₀

/-- Reference metric capped in the post-horizon direction. -/
structure Base (B : RefBox) (β : Ten) : Prop where
  metric : ∀ p, p 0 ∈ B.time → TemporalAt 1000 β p
  agree : ∀ p, p 0 ∈ B.time → 1 - B.a / 2 < rad p → β =ᶠ[𝓝 p] B.g
  bound {D : ℋ ℝ} {p : ℋ (X 4)} {p₀ : X 4} :
    Wide D (rad p₀) → Cv p p₀ → p₀ 0 ∈ B.time →
    OB 1000 (scaled D β) p 1 ∧ Stable (scaled D β p)

/-- Preparation for wave evolution: prescribed initial data u and stress f. -/
structure Plan (B : RefBox) (β : Ten) (δ : ℋ ℝ)
    (d u : ℋ Data) (f : ℋ Ten) : Prop where
  good : Ev (∀ x, GoodDataAt u x ∧
    (1 - 2 * δ < len x →
      u.eval x = d.eval x ∧ ConstraintsAt 0 u.1 u.2 x))
  stress : Ev (∀ p, p 0 ∈ B.time →
    (∃ c : ℝ, f p = c • ein β p) ∧ (1 - 2 * δ < rad p → f p = 0))
  initial {D : ℋ ℝ} {x : ℋ (X 3)} {x₀ : X 3} :
    Wide D (len x₀) → Cv x x₀ →
    Twin 920 (err (δ ^ 3) D) (rescaleData D u).eval
      (slice (scaled D β) 0).eval x x
  forcing {D : ℋ ℝ} {p : ℋ (X 4)} {p₀ : X 4} :
    Wide D (rad p₀) → Cv p p₀ → p₀ 0 ∈ B.time →
    Twin 920 (err (δ ^ 3) D) (pullMetric (zoom D) f)
      (pullMetric (zoom D) (ein β)) p p

/-! ## Wave output and horizon straightening -/

/-- Time interval with margin b. -/
def times (b : ℝ) := Ioo (-b) (1 + b)

/-- A solution near the reference, with some post vacuum reserve. -/
structure Sky (β : Ten) (δ : ℋ ℝ) (d : ℋ Data)
    (k : ℕ) (b : ℝ) (g : ℋ Ten) : Prop where
  metric : Ev (∀ p, p 0 ∈ times b → TemporalAt k g p)
  close {D : ℋ ℝ} {p : ℋ (X 4)} {p₀ : X 4} :
    Wide D (rad p₀) → Cv p p₀ → p₀ 0 ∈ times b →
    Twin k (err (δ ^ 3) D) (scaled D g) (scaled D β) p p
  initial : Ev (∀ x ∈ wideBand δ, (slice g 0).eval x = d.eval x)
  vac : ∃ c > (0 : ℝ), Ev (∀ p, p 0 ∈ times b → 0 ≤ p 0 →
    1 - c * δ < rad p → ric g p = 0)

def Straight (b : ℝ) (g : Ten) : Prop :=
  ∀ p, p 0 ∈ times b → rad p = 1 → RefBox.cylinderAt (g p) p

/-- Far solution matching g on gate. -/
def GoesFar (width : ℝ) (g : Ten) : Prop :=
  ∃ F : Far, F.OK width ∧
    ∀ x ∈ wideBand width,
      (slice g 1).eval x = (slice F.g (-F.gate)).eval x

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Mid
