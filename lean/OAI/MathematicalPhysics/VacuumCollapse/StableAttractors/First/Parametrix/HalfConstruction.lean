module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Semi.HalfOp
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Beam.Path.HalfPath
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Roll.Width
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Tay.StatVert
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.FirstLPBasic

/-!
# Construction of the high-frequency right solution

[V] D1.4. The operator is a finite sum of dyadic,
patchwise cylinder solves, iterated and symmetrized. We use:

* smooth Laurent decomposition along the characteristics;
* unitary evolution in a finite frequency box and beam synthesis;
* three chunks of the source in a patch, with propagation forward (two)
  or backward (one). Sources have spacetime semiclassical frequency cutoffs.

Formulas are given for the future branch; at the end we take twice the
real part. The elliptic portion is split equally.

Notation: s=−iε, semiclassical derivative s∂; w damping; u ratio of
length scales; e pointwise metric; g patch metric; ζ cylinder spacetime
frequency, ξ the corresponding punctured frequency in units of S.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Parametrix

set_option autoImplicit false

open Beam Beam.Path Roll Root Semi
open scoped Accelerate

-- Large Pi normed space paths in this chapter

set_option synthInstance.maxSize 512

/-! ## Root charts -/

abbrev Column := D × D
abbrev CX := Tay.MX ℂ

section
variable (e : Mat 4) (ξ : X 4)

def root := Ray.cov e 0 ξ.tail

def gap : ℝ := ξ 0 - root e ξ 0

def height := e.inv.mv ξ 0

def speed : ℝ := height e (root e ξ)

def divisor : ℝ := height e ξ + speed e ξ

def needle : ℝ := height e ξ * (ξ.tail ⬝ᵥ ξ.tail)

def den : ℝ := needle e ξ ^ 2 + Root.q e ξ ^ 2 * (ξ ⬝ᵥ ξ)

/-- Charting scalar; positively homogeneous of degree zero, odd. -/
def ratio : ℝ := needle e ξ * (Real.sqrt (den e ξ))⁻¹

def morning : ℝ := Real.smoothTransition (3 * ratio e ξ - 1)

def elliptic : ℝ := 1 - (morning e ξ + morning e (-ξ))

/-- Morning plus half elliptic; sums to 1 with its reflection. -/
def rise : ℝ := elliptic e ξ / 2 + morning e ξ

/-- T, divided difference of the quadratic symbol in the temporal frequency. -/
def secant (f : Mat 4) : Mat 4 :=
  let p := root e ξ
  let t := axis (X 4) 0
  Tay.lsym e (p+t) f - Tay.lsym e p f + (gap e ξ - 1) • Tay.lsym e t f

/--
At the root, differentiating `ℓ res = q` gives I = ℓ Rescue + T Frame Frameᵀ.
Continuing the identity away from the root costs a multiple of gap,
which can be divided out explicitly; the resulting identity is
I = ℓ escape + T Frame Frameᵀ.
-/
def escape (a : Column) : Mat 4 :=
  let R := rescue e ξ.tail a.1 a.2
  let F := frame e ξ.tail
  let P := ∑ i, F i a.1 a.2 • F i
  R - (divisor e ξ)⁻¹ • res e ξ (secant e ξ R + Tay.lsym e (axis (X 4) 0) P)

def route (a : Column) : Mat 4 :=
  (elliptic e ξ / 2 * (Root.q e ξ)⁻¹) • res e ξ (Tay.Component.unit a)
    + morning e ξ • escape e ξ a

end

/-! ## Shell symbols -/

def belt (ζ : X 4) := ‖ζ‖ ∈ Set.Icc (1/2:ℝ) 2

def launch : Chunk → ℝ
  | .center => -2.6
  | _ => 0

variable [Trial]

def covector (z ζ : X 4) : X 4 := fun a => ζ ⬝ᵥ dir a z

def side (q : ℝ) : ℝ := Real.smoothTransition (q / d - 1)

def split : Chunk → ℝ → ℝ
  | .right => side
  | .left => fun q => side (-q)
  | .center => fun q => 1 - side q - side (-q)

def source (z : X 4) : ℝ := DSS.χ (pun z) ^ 2

def paper (j : Chunk) (z : X 4) : ℝ := source z * split j (Roll.q (z 0))

section
variable (j : Chunk) (g : Met)

/-- Partition of unity weight from patch, chunk and shell. -/
def address (p : Stage) : ℝ :=
  paper j (torCell p.1) * domeRing p.2

def claim (p : Stage) : ℝ :=
  let z := torCell p.1
  address j p * rise (g (pun z)) (covector z p.2)

/-- Elliptic solution symbol E. -/
def direct (p : Stage) (a : Column) : Mat 4 :=
  let z := torCell p.1
  address j p • (u z ^ 2)⁻¹ • route (g (pun z)) (covector z p.2) a

/-- Beam forcing symbol V. -/
def via (p : Stage) (a : Column) (i : Polar) : ℝ :=
  let z := torCell p.1
  let e := g (pun z)
  let ξ := covector z p.2
  address j p * (morning e ξ * ((w z)⁻¹ * c * (u z ^ 2)⁻¹ * frame e ξ.tail i a.1 a.2))

end

/-! ## Frequency radii -/

def Covers (r : ℝ) : Prop :=
  ∀ z ζ, Large z → belt ζ →
    ∀ e : Mat 4, Temporal e → temporalSize e ≤ bank ^ (0.01:ℝ) →
      morning e (covector z ζ) ≠ 0 → ζ.tail ∈ band r

/-- Source radius of spatial frequencies for the beam plateau. -/
def radius : ℝ := max 1 (1 + sInf {r | 1 ≤ r ∧ Covers r})

def width : ℝ := max radius (spread radius)

def size (ε : ℝ) : ℕ := ⌈(20 * width) / ε⌉₊

def deck (j : Chunk) (g : Met) : Deck :=
  ⟨g, g, plateau g j radius, 0, 0⟩

def spool (j : Chunk) (g : Met) (ε : ℝ) : Spool :=
  (deck j g).reel width ε

/-! ## The shell solver -/

abbrev Stereo := X 4 → CX

def double : CX →L[ℝ] Mat 4 := (2 : ℝ) • realPart

def stereo : Met →ₗ[ℝ] Stereo := promote.toLinearMap.compLeft _

def twice : Stereo →ₗ[ℝ] Met := double.toLinearMap.compLeft _

def entry (a : Column) : Stereo →ₗ[ℝ] (X 4 → ℂ) where
  toFun f z := f z a.1 a.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def spanBox (ε : ℝ) : Finset (Torus.Z 4) := grid (2 / ε)

def matrixOp {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
    (ε : ℝ) (b : Stage → Column → E) : Stereo →ₗ[ℝ] (X 4 → E) :=
  ∑ a, op ε (spanBox ε) (fun p => b p a) ∘ₗ entry a

section
variable (j : Chunk) (g : Met) (ε : ℝ)

/-- Elliptic solution operator. -/
def jump : Stereo →ₗ[ℝ] Stereo :=
  matrixOp ε (fun p a => Tay.cx (direct j g p a))

/-- Beam forcing operator. -/
def forward : Stereo →ₗ[ℝ] (X 4 → Audio) :=
  matrixOp ε (fun p a i => via j g p a i)

def rotor : Gen (size ε) :=
  (spool j g ε).gen ε

def departure : Slot (size ε) → Stereo :=
  fun i => tile (row ε (spool j g ε).b i)

def travel : (X 4 → Audio) →ₗ[ℝ] Track (size ε) :=
  march (rotor j g ε) (launch j) ∘ₗ listen _

/-- ε⁻² times the solution on this shell and chunk (future contribution). -/
def half : Stereo →ₗ[ℝ] Stereo :=
  jump j g ε + (Deck.spiral ε)⁻¹ •
    (castRow (departure j g ε) ∘ₗ travel j g ε ∘ₗ forward j g ε)

/-- ε⁻² times the solution (both branches). -/
def both : Met →ₗ[ℝ] Met :=
  twice ∘ₗ half j g ε ∘ₗ stereo

def portion : Met →ₗ[ℝ] Met :=
  (ε ^ 2) • (assemble 1 ∘ₗ LinearMap.pi (fun i => both j (DSS.patch i g) ε ∘ₗ view 1 i))

end

/-! ## Final assembly -/

def chunks : Finset Chunk := {.center, .right, .left}

def span : ℕ := DSS.index (freq ^ (3:ℝ))

def waveLength (k : ℕ) : ℝ := ((2:ℝ)^k)⁻¹

def range : Finset ℕ := Finset.Ico 1 (span+1)

/-- The first approximation, summing all the pieces. -/
def pass (g : Met) : Met →ₗ[ℝ] Met :=
  ∑ j ∈ chunks, ∑ k ∈ range, portion j g (waveLength k)

def bounce (g : Met) : Met →ₗ[ℝ] Met :=
  LinearMap.id - (Tay.Lop g g) ∘ₗ pass g

/-- Neumann corrections. -/
def series (g : Met) : ℕ → (Met →ₗ[ℝ] Met)
  | 0 => 0
  | n+1 => pass g + series g n ∘ₗ bounce g

def flip : Met →ₗ[ℝ] Met where
  toFun f x a b := f x b a
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def paired (A : Met →ₗ[ℝ] Met) := (2:ℝ)⁻¹ • (A + flip ∘ₗ A ∘ₗ flip)

/-- Number of correction steps. Behind a choice to avoid deep reduction. -/
def rounds : ℕ := Classical.epsilon (· = 10000)

omit [Trial] in
lemma rounds_eq : rounds = 10000 :=
  Classical.epsilon_spec (show ∃ n : ℕ, n = 10000 from ⟨_, rfl⟩)

/-- Final solution, with symmetry enforced. -/
def full (g : Met) := paired (series g rounds)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Parametrix
