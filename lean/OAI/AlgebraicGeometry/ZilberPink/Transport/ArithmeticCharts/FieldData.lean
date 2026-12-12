module

public import OAI.AlgebraicGeometry.ZilberPink.Transport.Continuation.ChartConditions
public import OAI.AlgebraicGeometry.ZilberPink.Transport.ArithmeticCharts.ExpressionDepth

/-!
Peg inventory; scene describes the field of definition and
geometry-cost bounds for an admissible grove. FieldBounds is an
economic interface tailored to network construction.

This uses the chart conditions for transport.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Transport.Transit.Maps

def gauss (d : ℕ) : Set ℂ :=
  {z | ∃ a b : ℚ, z = a + b*Complex.I ∧
    a.num.natAbs + a.den + b.num.natAbs + b.den ≤ d}

def inventory (O : VariationTuple) (d : ℕ) : Set ℂ :=
  {0,1,-1,20,21} ∪ {x | O.Pin x} ∪ gauss d

def pegs (O : VariationTuple) (E : IntermediateField ℚ ℂ) (d : ℕ) : Set E :=
  (algebraMap E ℂ) ⁻¹' inventory O d

structure ArityBounds (O : VariationTuple) (E : IntermediateField ℚ ℂ) (Φ : Set Move) (d : ℕ) : Prop where
  factors : Fintype.card O.J ≤ d
  arity (j) : Fintype.card (O.t j).ι ≤ d
  degree (j) : (O.B j).poly.totalDegree ≤ d
  center (j) : (O.G j).center none = 1
  above : O.Above E
  still {φ} : valid Φ φ → O.Still φ
  fix {φ} : valid Φ φ → φ Complex.I = Complex.I
  home {x} : x ∈ inventory O d → x ∈ E

/-- Depth cap: eval of bed polynomial on depth-four coordinates;
add one for boundary; unite all trunks; tack on hyperbolic punctures
and possibly w. -/
def reach (d : ℕ) := 4+d+(d+1)+1 + terms d + 1 + d + 4

def limitHoles (d : ℕ) := 2 ^ reach d

open MvPolynomial in
structure FieldBounds (O : VariationTuple) (E : IntermediateField ℚ ℂ) [FiniteDimensional ℚ E]
    (Φ : Set Move) (d : ℕ) (L : TensorBand) (p : Adapter.Pool) (r : ℝ) : Prop where
  pay {P : Plane E} (u : Port P) :
    ExpressionDepth (fabric (pegs O E d) _) (reach d) u.A.poly → Pays L p u
  ledge {I : Type} {φ} (move : φ ∈ Φ) (q : MvPolynomial I E)
    (cost : ExpressionDepth (fabric (pegs O E d) _) (reach d) q)
    (u : I → E) (base : ∀ i, u i ∈ pegs O E d) (ne : eval u q ≠ 0)
    (z : I → ℂ) (close : ∀ i, ‖z i - field φ (u i)‖ ≤ r) :
      eval₂Hom (field φ) z q ≠ 0

variable {O : VariationTuple} {E : IntermediateField ℚ ℂ} {Φ : Set Move} {d : ℕ}

theorem primed : ContainsGenerators (pegs O E d) :=
  ⟨.inl (.inl (by simp)),.inl (.inl (by simp)),.inl (.inl (by simp))⟩

theorem twenty : (20:E) ∈ pegs O E d := .inl (.inl (by rw [map_ofNat]; simp))

theorem twentyOne : (21:E) ∈ pegs O E d := .inl (.inl (by rw [map_ofNat]; simp))

theorem pin {x : ℂ} (h : O.Pin x) : x ∈ inventory O d := .inl (.inr h)

variable (O)

/-- Coordinate vector, one block per trunk. -/
abbrev Zones (R : Type) := ∀ j, Option (O.t j).ι → R

abbrev cpAt : Zones O ℂ := fun j i => (O.G j).center i
abbrev bAt : Zones O ℂ := fun j => splice (O.a j).b 0
abbrev slopeAt : Zones O ℂ := fun j => splice (O.a j).slope 0

theorem cp_inv (j i) : cpAt O j i ∈ inventory O d :=
  pin ⟨j,.inr (.inr ⟨i,rfl⟩)⟩

theorem b_inv (j i) : bAt O j i ∈ inventory O d := by
  cases i with
  | none => exact .inl (.inl (.inl rfl))
  | some i => exact pin ⟨j,.inl (.inl ⟨i,rfl⟩)⟩

theorem slope_inv (j i) : slopeAt O j i ∈ inventory O d := by
  cases i with
  | none => exact .inl (.inl (.inl rfl))
  | some i => exact pin ⟨j,.inl (.inr ⟨i,rfl⟩)⟩

variable {O}

abbrev addr (x : O.Mark) : Zones O ℂ := fun j => (O.B j).z (x j)

theorem coord (O : VariationTuple) (j) : addr O.cp j = cpAt O j := (O.G j).coord

theorem addr_inv {x} (h : O.Cheap x d) (j i) : addr x j i ∈ inventory O d := by
  rcases h j with c|c
  · rw [show addr x j = addr O.cp j from c,coord]
    exact cp_inv ..
  · exact .inr (c i)

namespace ArityBounds
variable (s : ArityBounds O E Φ d) {φ : Move}

def inc (j) : (O.t j).E →+* E := (IntermediateField.inclusion (s.above j)).toRingHom

theorem inc_coeff (j e) : s.inc j ((O.B j).poly.coeff e) ∈ pegs O E d :=
  pin ⟨j,.inr (.inl ⟨e,rfl⟩)⟩

theorem inc_fixed (m : valid Φ φ) (j) : (field φ).comp (s.inc j) = algebraMap _ _ :=
  RingHom.ext (s.still m j)

include s

theorem addr_fixed (m : valid Φ φ) {x} (h : O.Cheap x d) (j i) :
    φ (addr x j i) = addr x j i := by
  rcases h j with c|c
  · rw [show addr x j = addr O.cp j from c,coord]
    exact s.still m j _
  · obtain ⟨a,b,e,-⟩ := c i
    rw [show addr x j i = a + b*Complex.I from e]
    simp [s.fix m]

theorem along (m : valid Φ φ) {x} (h : O.Cheap x d) : O.Along φ x x := by
  intro j
  apply (O.B j).open.ext_ring _ (s.addr_fixed m h j)
  intro a
  rw [RingHom.comp_apply,
      show O.loc x j (algebraMap _ _ a) = a from ((O.U j).loc (x j)).commutes a]
  exact s.still m j _

end ArityBounds

end OAI.AlgebraicGeometry.ZilberPink.Transport.Transit.Maps
