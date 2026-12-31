module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.ReductionAnchor
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Gear.SolveNorm

/-!
# Hypotheses for the closed reduction estimates

`k` is period length in octaves. No upper bound needed. `K` is a positive
constant for uniform bounds/margins.

* `Base` metric regularity
* `Room` condition to solve gas
* `Dock` admissibility of an anchor (reference recipe)
* `Safe` condition to run a reduction with this reference at a new metric

The positive orders are measured by Sobolev norms. Field **membership** and
uniform bounds per-annulus are recorded; we don't need uniform bounds on
global norms of the reference. Dependence on K can be arbitrary. For estimates
where K doesn't vary along a sequence we have external versions below.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red

set_option autoImplicit false

/-- Regular periodic metric with x⁰ temporal. -/
structure Base (k : ℕ) (s : ℝ) (g : Met) (K : ℝ) : Prop where
  pos : 0 < k
  one_le : 1 ≤ K
  has : Gear.Has k s g
  ub : Gear.Ub s g K
  temp : Temp g
  bound : ∀ x, x ≠ 0 → temporalSize (g x) ≤ K

/-- Condition to solve gas through H^n.
We use this regime only for n≥20 (with lower norm estimates too). -/
structure Room (n k : ℕ) (g : Met) (K : ℝ) : Prop extends Base k (n+1) g K where
  gentle : GentleBound g (rate n) K

/-- Parameters determining the reduction's Ref. -/
structure Anchor where
  /-- Threshold for cap support preservation (also all thresholds in (0,e]). -/
  e : ℝ
  /-- Threshold for imaginary principal symbol. -/
  d : ℝ
  /-- Reference metric. -/
  g : Met

/-- Quantitative witness criterion at a point, via the Gram determinant. -/
def witDet (g : Met) (x : X 4) : ℝ :=
  let J := witJac false g x
  (J.tp.mm J).det

/-- Anchor admissible through level n.
We keep a large reserve (e.g. Dock at n=0 still allows order 20). -/
structure Dock (n k : ℕ) (a : Anchor) (K : ℝ) : Prop extends Base k (fuel n) a.g K where
  outer : 1/K ≤ a.e
  gap : a.e + 1/K ≤ a.d
  inner : a.d ≤ 1 - 1/K
  witness : ∀ t : ℝ, 0 < t → 1/K ≤ witDet (Gear.scale t a.g) (X.cons 1 0)

/-- Condition to run a reduction using r at a new metric g:
cap series contraction and absence of gauge kernel, quantitative.
For applications pair with Dock and Base at order at least 20. -/
structure Safe (k : ℕ) (r : Ref) (g : Met) (K : ℝ) : Prop where
  one_le : 1 ≤ K
  cap_bound : ∀ f : Met, Gear.Has k 10 f →
    Gear.norm k 0.505 (r.B (subD g r.g f)) ≤ (1 - 1/K) * Gear.norm k 0.505 f
  gauge : ∀ u : Vec, Gear.Has k 10 u →
    Gear.norm k 1.505 u ≤ K * Gear.norm k (-0.495) (D g (Z r.g u))

/-! ## External versions with unspecified uniform constants -/

def Based (k : ℋ ℕ) (s : ℝ) (g : ℋ Met) : Prop :=
  ∃ K : ℝ, Ev (Base k s g K)

def Roomy (n : ℕ) (k : ℋ ℕ) (g : ℋ Met) : Prop :=
  ∃ K : ℝ, Ev (Room n k g K)

def Moored (n : ℕ) (k : ℋ ℕ) (a : ℋ Anchor) : Prop :=
  ∃ K : ℝ, Ev (Dock n k a K)

def Secure (k : ℋ ℕ) (r : ℋ Ref) (g : ℋ Met) : Prop :=
  ∃ K : ℝ, Ev (Safe k r g K)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red
