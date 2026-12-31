module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSym
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcX
public import Mathlib.Analysis.Matrix.Normed

/-!
# Local stencil for left products

Defs used for packet and radiation symbol calculations (EPacket, Slice,
PLine, QLine).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PS

set_option autoImplicit false
public section
noncomputable section

@[expose] section

/-- Symbol arguments `(x, ξ)`: (space or spacetime) × spatial-frequency. -/
abbrev Z (n : ℕ) := X n × X 3
abbrev Z4 := Z 4
abbrev Z3 := Z 3

/-- Select three spatial axes; used for spatial slice (3) and spacetime (4). -/
class Dim (n : ℕ) where
  sp : Fin 3 → Fin n
  inj : Function.Injective sp
  lift : X 3 → X n
  spec (r) : lift r = ∑ i, r i • axis (X n) (sp i)

export Dim (sp)

instance : Dim 3 :=
  ⟨id, Function.injective_id, id, by
    intro r; funext j
    change _ = (∑ i, r i • Pi.single i (1 : ℝ)) j
    simp [Pi.single_apply]⟩

instance : Dim 4 :=
  ⟨Fin.succ, Fin.succ_injective _, X.cons 0, by
    intro r; funext j
    change Fin.cons 0 r j = (∑ i, r i • Pi.single i.succ (1 : ℝ)) j
    cases j using Fin.cases <;> simp [Pi.single_apply, eq_comm]⟩

/-- Multiplication pairing for left product (scalar, matrix or matrix-vector). -/
class Join (A B : Type) (C : outParam Type) where
  m : A → B → C

instance {A : Type} [SMul ℂ A] : Join ℂ A A := ⟨(· • ·)⟩

section
variable {i j k : Type}

instance : Join (Matrix i j ℂ) ℂ (Matrix i j ℂ) := ⟨fun a t => t • a⟩

instance [Fintype j] : Join (Matrix i j ℂ) (Matrix j k ℂ) (Matrix i k ℂ) :=
  ⟨(· * ·)⟩

instance [Fintype j] : Join (Matrix i j ℂ) (j → ℂ) (i → ℂ) := ⟨Matrix.mulVec⟩
end

/-- Sampling plan in phase space; spatial offset cost `-d`, frequency offset
cost `d` before multiplying by `h`. -/
structure Plan where
  K : Scale
  d : ℝ

/-- Quadrature points; `s` gives spatial offsets, `t` frequency offsets before scaling. -/
structure Cloud where
  card : ℕ
  wt : Fin card → ℂ
  s : Fin card → X 3
  t : Fin card → X 3

namespace Hidden

/-! Implementation: quadrature for a formal complex-variance Gaussian
with covariance `E ssᵀ = E ttᵀ = 0, E stᵀ = −i I`.
Degree grows sufficiently slowly so costs are subpower at `K`.
These helpers are exposed for sharing among implementation files;
the actual `cloud` is opaque to users. -/

abbrev Axis := Fin 3 × Bool

def variance (a : Axis) : ℂ := if a.2 then Complex.I / 2 else -Complex.I / 2

def moment (v : ℂ) : ℕ → ℂ
  | 0 => 1
  | 1 => 0
  | n + 2 => v * (n + 1) * moment v n

/-- Weights for moments through degree `m` in one coordinate. -/
def weight (m : ℕ) (a : Axis) : Fin (m + 1) → ℂ :=
  Classical.epsilon fun w =>
    ∀ j : Fin (m + 1), ∑ i, w i * (i.val : ℂ) ^ j.val = moment (variance a) j.val

/-- Tensor-product grid of nodes `0` through `m`. -/
abbrev Batch (m : ℕ) := Axis → Fin (m + 1)
variable {m : ℕ}

def vector (w : Batch m) (a : Axis) : ℝ := (w a).val

/-- Combine the two triples, diagonal in `u` coordinates, to get `(s,t)`. -/
def pair (u : Axis → ℝ) : X 3 × X 3 :=
  (fun i => u (i, false) + u (i, true), fun i => u (i, false) - u (i, true))

def mass (w : Batch m) : ℂ :=
  ∏ a, weight m a (w a)

def price (m : ℕ) : ℝ :=
  m + ∑ a, ∑ i, ‖weight m a i‖

def stage (K : Scale) : Cur → ℕ :=
  Classical.epsilon fun M =>
    (∀ n : ℕ, Ev (n ≤ M inferInstance)) ∧ K.Bd 0 (price (M inferInstance))

def toBatch (m : ℕ) := (Fintype.equivFin (Batch m)).symm

def batchCloud (m : ℕ) : Cloud :=
  ⟨Fintype.card (Batch m),
   fun i => mass (toBatch m i),
   fun i => (pair (vector (toBatch m i))).1,
   fun i => (pair (vector (toBatch m i))).2⟩

end Hidden

end

/-- Universal stencil; points, weights and count subpower at `K`. -/
def cloud (K : Scale) : ℋ Cloud := Hidden.batchCloud (Hidden.stage K inferInstance)

@[expose] section

namespace Plan

variable (P : Plan) {n : ℕ} [Dim n] {A B C : Type}

/-- Left symbol product using weighted sums of samples; only local
values on a tiny box needed. `h=1` for ordinary physical calculus. -/
def prod [Join A B C] [AddCommMonoid C] [SMul ℂ C] [Cur] (h : ℝ)
    (a : Z n → A) (b : Z n → B) (z : Z n) : C :=
  ∑ i, (cloud P.K).wt i • Join.m
    (a (z.1, z.2 + (P.K.val ^ P.d * h) • (cloud P.K).t i))
    (b (z.1 + Dim.lift (P.K.val ^ (-P.d) • (cloud P.K).s i), z.2))

/-- External stencil box at `z`, for `h` of cost `c`. An equivalence relation. -/
def inBox (c : ℝ) (z y : ℋ (Z n)) : Prop :=
  (∃ v : ℋ (X 3), P.K.Bd (-P.d) v ∧ Ev (y.1 = z.1 + Dim.lift v)) ∧
    P.K.Bd (P.d + c) (y.2 - z.2)

/-- `m` growth, `x` cost per spacetime derivative, `k` cost per frequency derivative.
When `h` has growth ≤ `c`, use `x < P.d` and `k < -(P.d+c)`. -/
def S [NormedAddCommGroup A] [NormedSpace ℝ A] (c : ℝ)
    (a : ℋ (Z n → A)) (z : ℋ (Z n)) (x k m : ℝ) : Prop :=
  ∀ y : ℋ (Z n), P.inBox c z y →
    P.K.g.Sym ⊤ a y (Sum.elim (fun _ => P.K.val ^ x) (fun _ => P.K.val ^ k)) (P.K.val ^ m)

end Plan

variable {n : ℕ} [Dim n] {A B C : Type} [Join A B C]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
  [AddCommMonoid C]

/-- Unnormalized contraction powers. -/
def contract : ℕ → (Z n → A) → (Z n → B) → Z n → C
  | 0, a, b, z => Join.m (a z) (b z)
  | r + 1, a, b, z =>
    ∑ i : Fin 3, contract r (pd (.inr i) a) (pd (.inl (sp i)) b) z

/-- Expansion, first `N` orders (excluding `N`). -/
def approx [SMul ℂ C] (h : ℝ) (N : ℕ) (a : Z n → A) (b : Z n → B) (z : Z n) : C :=
  ∑ r ∈ Finset.range N,
    ((-Complex.I * (h : ℂ)) ^ r / (r.factorial : ℂ)) • contract r a b z

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PS
