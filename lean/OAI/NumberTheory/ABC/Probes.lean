module

public import OAI.NumberTheory.ABC.Scale
public import OAI.NumberTheory.Transcendence.Arith.Gauge.NF

/-!
# Probe matrices for the finite obstruction

We use the finite-weighted-sum gauge API on places of number fields. The
function witnessing `saving` is a finite-support upper bound on the placewise
minimum of the log norms; as we also need the identity of a small alternative
at each place, we ask for it explicitly.

The effective argument uses `LooseProbeData` with an arbitrary set of labels.
On an ordered list, `Wins` imposes saving and height separation at one label.
`ProbeData` requires these conditions at every label.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ABC
open NumberField
open OAI.NumberTheory.Transcendence.Arith

/-- Probe matrices as in the finite obstruction theorem, with dimensions and
labels stored as customizable types. The decoded
sections will imply the ranks required for the price argument. -/
structure LooseProbeData (K : Type) [Field K] [NumberField K] (σ : Scale)
    (Label : Type := Fin σ.N) where
  /-- Probe row index. -/
  Row : Type
  /-- Probe column index. -/
  Col : Type
  /-- Set of alternatives. -/
  Alt : Type
  [rowFin : Fintype Row]
  [colFin : Fintype Col]
  [altFin : Fintype Alt]
  [rowDec : DecidableEq Row]
  [colDec : DecidableEq Col]
  [altDec : DecidableEq Alt]
  [rowNe : Nonempty Row]
  [colNe : Nonempty Col]
  [altNe : Nonempty Alt]
  /-- Distinguished probe number 1. -/
  first : Alt
  another : ∃ l : Alt, l ≠ first
  halt : Fintype.card Alt ≤ σ.S
  /-- Scaled heights (`T * H i` in the construction). -/
  h : Label → ℝ
  h_pos : ∀ i, 0 < h i
  /-- Probe matrices. -/
  probe : Label → Alt → Matrix Row Col (𝓞 K)
  upper : ∀ i l (v : Place K) r c,
    v.abv (probe i l r c : K) ≤ Real.exp (Gauge.arch v (3 * h i))
  disjoint : ∀ i l, l ≠ first → ∀ r c, probe i first r c ≠ 0 →
    ∀ c', probe i l r c' = 0
  aspect : Real.log (Fintype.card Row) ≤ σ.n + Real.log (Fintype.card Col)

attribute [instance] LooseProbeData.rowFin LooseProbeData.colFin LooseProbeData.altFin
  LooseProbeData.rowDec LooseProbeData.colDec LooseProbeData.altDec
  LooseProbeData.rowNe LooseProbeData.colNe LooseProbeData.altNe

variable {K : Type} [Field K] [NumberField K] {σ : Scale} {L L' : Type}

/-- Local-minimum saving (see above). -/
def LooseProbeData.Saves (d : LooseProbeData K σ L) (i : L) : Prop :=
  ∃ f : Place K → ℝ, Gauge.Light f ∧
    Gauge.mean f ≤ -σ.zeta * d.h i ∧
    ∀ v, ∃ l, ∀ r c, v.abv (d.probe i l r c : K) ≤ Real.exp (f v)

/-- Pull back the data along a function on labels (may e.g. produce repeated probes). -/
def LooseProbeData.restrict (d : LooseProbeData K σ L) (f : L' → L) : LooseProbeData K σ L' where
  h i := d.h (f i)
  h_pos i := d.h_pos (f i)
  probe i := d.probe (f i)
  upper i := d.upper (f i)
  disjoint i := d.disjoint (f i)
  __ := d

/-- Height separation from predecessors, and saving, at label `i`. -/
structure LooseProbeData.Wins (d : LooseProbeData K σ) (i : Fin σ.N) : Prop where
  sep : ∀ j, j < i → σ.separation * d.h j ≤ d.h i
  saving : d.Saves i

/-- Probe data as in Theorem 'Finite obstruction'. -/
structure ProbeData (K : Type) [Field K] [NumberField K] (σ : Scale) extends
    LooseProbeData K σ where
  h_sep : ∀ i j, i < j → σ.separation * h i ≤ h j
  saving : ∀ i, toLooseProbeData.Saves i

theorem ProbeData.wins (d : ProbeData K σ) (i : Fin σ.N) : d.Wins i where
  sep j := d.h_sep j i
  saving := d.saving i

end OAI.NumberTheory.ABC
