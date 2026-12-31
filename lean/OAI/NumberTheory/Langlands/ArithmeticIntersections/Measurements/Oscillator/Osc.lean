module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Polynomial

/-!
## Component oscillator data (§Spectral projections...)
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator

open OC Filter

/-- Interval, intercepts and auxiliary data of one oscillator. -/
@[ext] structure Port where
  row : ℝ
  power : ℝ
  cut : ℝ
  bRow : ℝ
  bPower : ℝ
  level : ℕ
  /-- Default Gauss depth. -/
  base : ℝ

namespace Port

variable (r : Port)

def lo : ℝ := min r.row r.power
def hi : ℝ := max r.row r.power
def Active (t : ℝ) : Prop := r.lo < t ∧ t < r.hi

/-- True if input at row, output at power. -/
def rowFirst : Bool := decide (r.row ≤ r.power)

structure Good : Prop where
  active : r.Active r.cut
  row : r.base + 2 ≤ r.bRow
  power : r.base + 2 ≤ r.bPower

/-- Does the chart use power coordinates? At tie, default convention
(`right=false`) uses coordinates coming from the left. -/
def shifted (t : ℝ) (right : Bool := false) : Bool :=
  (decide (r.cut < t) || (decide (r.cut = t) && right)) == r.rowFirst

/-- Add t to every time. -/
def shift (t : ℝ) : Port := { r with row := r.row + t, power := r.power + t, cut := r.cut + t }

def blank : Port := ⟨0,0,0,0,0,0,0⟩

end Port

/-- Global variables. Each kit uses a finite subset. -/
abbrev Var := ℕ

/-- A finite family of oscillators. Transition polynomials are given
in raw row variables. See `Osc.Good`. -/
@[ext] structure Osc (p : ℕ) [Fact p.Prime] (L : Type) where
  dom : Finset Var
  port : Var → Port
  delta : Var → L → Poly p Var
  outside : ∀ o ∉ dom, port o = .blank ∧ delta o = 0

namespace Osc

variable {p : ℕ} [Fact p.Prime] {L L' : Type} (M : Osc p L)

def active (t : ℝ) : Set Var := {o | o ∈ M.dom ∧ (M.port o).Active t}

def prior (o : Var) : Set Var := {a | a ∈ M.dom ∧ (M.port a).level < (M.port o).level}

def base (o : Var) : ℝ := (M.port o).base

def row (_ : Osc p L) (o : Var) (_ : L) : Poly p Var := .X o

def power (o : Var) (l : L) : Poly p Var := .X o + M.delta o l

def coord (t : ℝ) (right : Bool) (o : Var) (l : L) : Poly p Var :=
  if (M.port o).shifted t right then M.power o l else M.row o l

def fromSide (t : ℝ) (right : Bool) (l : L) :
    Poly p Var →ₐ[QpBar p] Poly p Var :=
  MvPolynomial.bind₁ fun o ↦ M.coord t right o l

open Classical in
/-- Re-express a polynomial from raw row variables in the chart variables at t. -/
def chartSide (t : ℝ) (right : Bool) (l : L) : Poly p Var →ₐ[QpBar p] Poly p Var :=
  if h : Function.Bijective (M.fromSide t right l) then
    (AlgEquiv.ofBijective _ h).symm.toAlgHom
  else .id _ _

def chart (t : ℝ) := M.chartSide t false

def fromChart (t : ℝ) := M.fromSide t false

/-- A polynomial in active variables in the chart (open-label liveness). -/
def Here (t : ℝ) (l : L) (P : Poly p Var) : Prop :=
  Uses (M.chart t l P) (M.active t)

/-- Chart expression uses active variables, with coefficients controlled by
the records inducing equivalence relation `R` here. -/
structure Live (t : ℝ) (R : L → L → Prop) (P : L → Poly p Var) : Prop where
  here : ∀ l, M.Here t l (P l)
  control : ∀ {l l'}, R l l' → M.chart t l (P l) = M.chart t l' (P l')

/-- Well-formed, except for label control. -/
structure Valid : Prop where
  good : ∀ o ∈ M.dom, (M.port o).Good
  prior : ∀ o l, Uses (M.delta o l) (M.prior o)
  gauss : ∀ o l, Gauss M.base (M.delta o l) (M.base o + 2)
  here : ∀ o l, M.Here (M.port o).cut l (M.delta o l)

/-- Well-formed relative to label equivalence at each transition time.
`R t` typically equality on all records held at t. -/
structure Good (R : ℝ → L → L → Prop) : Prop extends M.Valid where
  control : ∀ o {l l'}, R (M.port o).cut l l' →
    M.chart (M.port o).cut l (M.delta o l) =
    M.chart (M.port o).cut l' (M.delta o l')

/-- May serve as a (product of) surrounding request entries. A witness
charts it as a product of factors live in possibly different charts. -/
def Legal (s : Scale) (l : L) (P : s.ι → Poly p Var) : Prop :=
  ∃ (T : Finset ℝ) (q : ℝ → s.ι → Poly p Var),
    (∀ t ∈ T, Tame s (fun i ↦ {q t i}) ∧ ∀ i, M.Here t l (q t i)) ∧
    (∀ i, P i = ∏ t ∈ T, q t i)

/-- Raw constructor; discards data outside domain. -/
def make (D : Finset Var) (r : Var → Port) (z : Var → L → Poly p Var) : Osc p L where
  dom := D
  port o := if o ∈ D then r o else .blank
  delta o := if o ∈ D then z o else 0
  outside _ h := ⟨ite_eq_right h, ite_eq_right h⟩

def empty : Osc p L := ⟨∅, fun _ ↦ .blank, 0, fun _ _ ↦ ⟨rfl,rfl⟩⟩

def single (o : Var) (r : Port) (z : L → Poly p Var) : Osc p L :=
  make {o} (fun _ ↦ r) (fun _ ↦ z)

def pull (f : L' → L) : Osc p L' where
  dom := M.dom
  port := M.port
  delta o := M.delta o ∘ f
  outside o h := ⟨(M.outside o h).1, by rw [(M.outside o h).2]; rfl⟩

def rename (e : Equiv.Perm Var) : Osc p L where
  dom := M.dom.map e.toEmbedding
  port o := M.port (e.symm o)
  delta o l := MvPolynomial.rename e (M.delta (e.symm o) l)
  outside o h := by
    have hm : e.symm o ∉ M.dom := fun h' ↦
      h <| Finset.mem_map.mpr ⟨_, h', e.apply_symm_apply o⟩
    obtain ⟨hp,hd⟩ := M.outside _ hm
    refine ⟨hp, ?_⟩
    funext l
    simp [hd]

/-- Add t to every time. -/
def shift (t : ℝ) : Osc p L where
  dom := M.dom
  port o := if o ∈ M.dom then (M.port o).shift t else .blank
  delta := M.delta
  outside o h := ⟨ite_eq_right h, (M.outside o h).2⟩

/-- Subgraph relation. -/
structure Sub (M' : Osc p L) : Prop where
  dom : M.dom ⊆ M'.dom
  port : ∀ o ∈ M.dom, M'.port o = M.port o
  delta : ∀ o ∈ M.dom, M'.delta o = M.delta o

/-- Left-biased union. -/
def union (M' : Osc p L) : Osc p L where
  dom := M.dom ∪ M'.dom
  port o := if o ∈ M.dom then M.port o else M'.port o
  delta o := if o ∈ M.dom then M.delta o else M'.delta o
  outside o h := by
    obtain ⟨h,h'⟩ := not_or.mp (mt Finset.mem_union.mpr h)
    simpa [h] using M'.outside o h'

def Compat (M' : Osc p L) : Prop :=
  ∀ o ∈ M.dom, o ∈ M'.dom → M.port o = M'.port o ∧ M.delta o = M'.delta o

/-- Add one fresh oscillator. -/
def insert (o : Var) (r : Port) (z : L → Poly p Var) : Osc p L :=
  M.union (single o r z)

end Osc
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator
