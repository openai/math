module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Tree.Theory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.SW.Core
public import Mathlib.Analysis.Complex.Basic

/-!
# Interaction generator — contracts

As in F, A3, we need to know that the action amplitudes and optical
sources are generically nonzero, even on the planar locus. (See
`Tree.Core` for definitions.) Also, see ADS, bchirp, on choosing the
data and transporting the ranks to Rosen frames.

* `Gen.Planar`: physical rank and optical sources, with gaps even
  for general integer combinations of the momenta.
* `Gen.Frame`: calculations in affine frames. Propagation of ranks
  along the collinear locus; precise scaling of the amplitude and
  optical source rows, and of their sums of squares.
* `Gen.Spin`: five-leg amplitude, and soft-leg prolongation,
  with circular polarizations.

Conventions: Rosen coordinates $(U,y^1,y^2,s)$, metric
$-2\,dU\,ds + \Gamma_{ab} dy^a dy^b$. Polarization pair with each
squared norm $2$. Velocity components are **covariant**, and together
with a weight $w$ determine a null momentum with longitudinal component
$w$.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Gen

set_option autoImplicit false

noncomputable section

open Filter Ext.Tree
open scoped Topology Matrix

abbrev V2 (R : Type) := Fin 2 → R
abbrev M2 (R : Type) := Matrix (Fin 2) (Fin 2) R
abbrev Word (σ : Type) := σ → Fin 2

/-! ## Amplitude rows -/

section Rows
variable {σ R : Type} [Field R] [CharZero R]

/-- Momentum data. $G$ is the inverse of $\Gamma$. -/
def momenta (G : M2 R) (t : σ → V2 R) (w : σ → R) (i : σ) : V R :=
  SW.Rosen.mom G (t i) (w i)

/-- Polarizations given a frame $E$ on the screen ($EE^t=G$). -/
def pol (Γ E : M2 R) (x : V2 R) : Fin 2 → M R :=
  SW.pols (SW.Rosen.co Γ E x)

/-- Polarizations at all legs given a word $k$. -/
def basis (Γ E : M2 R) (t : σ → V2 R) (k : Word σ) (i : σ) : M R :=
  pol Γ E (t i) (k i)

def combo (Γ E : M2 R) (t a : σ → V2 R) (i : σ) : M R :=
  SW.writeTT (pol Γ E (t i)) (a i)

def line (u : σ → R) (i : σ) : V2 R :=
  ![u i, 0]

variable [Finite σ]

/-- Row of action amplitudes on a label $L$. Bits outside $L$ do not matter. -/
def row (Γ G E : M2 R) (t : σ → V2 R) (w : σ → R) (L : Finset σ) (k : Word σ) : R :=
  amp (SW.Rosen.metric Γ) (momenta G t w) (basis Γ E t k) L

/-- Row of optical sources on a label $L$. -/
def opticRow (Γ G E : M2 R) (t : σ → V2 R) (w : σ → R) (L : Finset σ) (k : Word σ) : R :=
  optic (SW.Rosen.metric Γ) (momenta G t w) (basis Γ E t k) (SW.Rosen.gauge 1) L

end Rows

/-! ## Planar data -/

section Plane
variable {σ : Type} [Fintype σ]

structure Balance (u w : σ → ℝ) : Prop where
  mass : ∑ i, w i = 0
  first : ∑ i, w i * u i = 0
  second : ∑ i, w i * u i ^ 2 = 0

def disc (u w : σ → ℝ) : ℝ :=
  (∑ i, w i) * (∑ i, w i * u i ^ 2) - (∑ i, w i * u i) ^ 2

/-- Balanced, with prescribed half incidence (use $I=∅$ for none).
Even between arbitrary signed combinations, there are gaps unless
forced by momentum conservation/nullity or the prescribed incidence.
Optionally restrict such tests to a smaller set. -/
structure Gaps (I : Finset σ) (u w : σ → ℝ)
    (S : Set (σ → ℤ) := Set.univ) : Prop extends Balance u w where
  half : ∑ i ∈ I, w i = 0
  longitudinal (c : σ → ℤ) (hc : c ∈ S) (h : ∑ i, c i * w i = 0) :
    ∀ i j, (i ∈ I ↔ j ∈ I) → c i = c j
  transverse (c : σ → ℤ) (hc : c ∈ S) (h : disc u (fun i => c i * w i) = 0) :
    ∃ i : σ, ∃ a, ∀ j, j ≠ i → c j = a

  nonzero (i : σ) : w i ≠ 0
  distinct : Function.Injective u
  conserve : mom (momenta 1 (line u) w) Finset.univ = 0
  hard : Hard (SW.Rosen.metric 1) (momenta 1 (line u) w) Finset.univ (channel Finset.univ)

/-- Physical seed, F A3. The diagonal words already certify surjectivity
of every flattening, by reflection parity. -/
structure Physical (u w : σ → ℝ)
    (S : Set (σ → ℤ) := Set.univ) : Prop extends Gaps ∅ u w S where
  test (a) : row 1 1 1 (line u) w Finset.univ (fun _ => a) ≠ 0
  diagonal (i : σ) [DecidableEq σ] {a b} (h : a ≠ b) :
    row 1 1 1 (line u) w Finset.univ (Function.update (fun _ => a) i b) = 0

structure Bright (I : Finset σ) (u w : σ → ℝ) : Prop where
  test : opticRow 1 1 1 (line u) w I 0 ≠ 0
  incident : ∑ i ∈ I, w i = 0
  tilt : ∑ i ∈ I, w i * u i ≠ 0
  sep : ∀ J, J ⊂ I → J.Nonempty → ∑ i ∈ J, w i ≠ 0
  hard : Hard (SW.Rosen.metric 1) (momenta 1 (line u) w) I Set.univ

/-- Complementary incidence seed, F A3. -/
structure Optical [DecidableEq σ] (I : Finset σ) (u w : σ → ℝ)
    (S : Set (σ → ℤ) := Set.univ) : Prop extends Gaps I u w S where
  left : Bright I u w
  right : Bright Iᶜ u w

end Plane

def RatData {σ : Type} (u : σ → ℝ) : Prop :=
  ∀ i, ∃ q : ℚ, ↑q = u i

/-- Contract. Planar rank seeds with gaps. -/
class Planar : Prop where
  physical {σ : Type} [Fintype σ]
      (hn : Even (Fintype.card σ)) (h6 : 6 ≤ Fintype.card σ) {u w : σ → ℝ}
      (h : Balance u w) (hr : 3 ≤ (Finset.univ.image u).card) :
    ∃ᶠ z in 𝓝 (u, w), Physical z.1 z.2
  optical {σ : Type} [Fintype σ] [DecidableEq σ] {I : Finset σ}
      (hn : Even I.card) (h6 : 6 ≤ I.card)
      (hn' : Even Iᶜ.card) (h6' : 6 ≤ Iᶜ.card)
      {u w : σ → ℝ} (h : Balance u w) (hI : ∑ i ∈ I, w i = 0)
      (hr : 3 ≤ (I.image u).card) :
    ∃ᶠ z in 𝓝 (u, w), Optical I z.1 z.2

  physical_rat {σ : Type} [Fintype σ]
      (hn : Even (Fintype.card σ)) (h6 : 6 ≤ Fintype.card σ) {u w : σ → ℝ}
      (h : Balance u w) (hr : 3 ≤ (Finset.univ.image u).card) {S : Set (σ → ℤ)} (hS : S.Finite) :
    ∃ᶠ z in 𝓝 (u, w), Physical z.1 z.2 S ∧ RatData z.1 ∧ RatData z.2
  optical_rat {σ : Type} [Fintype σ] [DecidableEq σ] {I : Finset σ}
      (hn : Even I.card) (h6 : 6 ≤ I.card)
      (hn' : Even Iᶜ.card) (h6' : 6 ≤ Iᶜ.card)
      {u w : σ → ℝ} (h : Balance u w) (hI : ∑ i ∈ I, w i = 0)
      (hr : 3 ≤ (I.image u).card) {S : Set (σ → ℤ)} (hS : S.Finite) :
    ∃ᶠ z in 𝓝 (u, w), Optical I z.1 z.2 S ∧ RatData z.1 ∧ RatData z.2

  reflection {σ R : Type} [Finite σ] [Field R] [CharZero R]
      (u w : σ → R) (L : Finset σ) (k : Word σ) (h : Odd (L.filter (k · = 1)).card) :
    row 1 1 1 (line u) w L k = 0

section
variable {σ : Type} [Fintype σ]

theorem Balance.zero (u : σ → ℝ) : Balance u 0 :=
  ⟨by simp, by simp, by simp⟩

theorem exists_physical [Planar] (hn : Even (Fintype.card σ)) (h6 : 6 ≤ Fintype.card σ) :
    ∃ u w : σ → ℝ, Physical u w := by
  obtain ⟨e⟩ := nonempty_embedding_nat σ
  let u := e.trans (Infinite.natEmbedding ℝ)
  obtain ⟨⟨_, _⟩, h⟩ := (Planar.physical hn h6 (Balance.zero u)
    (by rw [Finset.card_image_of_injective _ u.injective, Finset.card_univ]; omega)).exists
  exact ⟨_, _, h⟩

theorem exists_optical [Planar] [DecidableEq σ] {I : Finset σ}
    (hn : Even I.card) (h6 : 6 ≤ I.card)
    (hn' : Even Iᶜ.card) (h6' : 6 ≤ Iᶜ.card) :
    ∃ u w, Optical I u w := by
  obtain ⟨e⟩ := nonempty_embedding_nat σ
  let u := e.trans (Infinite.natEmbedding ℝ)
  obtain ⟨⟨_, _⟩, h⟩ := (Planar.optical hn h6 hn' h6' (Balance.zero u) (by simp)
    (by rw [Finset.card_image_of_injective _ u.injective]; omega)).exists
  exact ⟨_, _, h⟩

end

/-! ## Affine frames

Take a non-null transverse covector $d$ for the screen inverse $G$,
and a Rosen polarization frame $E$. We propagate from flat velocity
coordinates $x$ by $x \mapsto b + L x$, where $L e_0=d$ and $L$
is a similarity. The squared scaling $s=d^t G d$ governs all
squares and amplitudes. The polarizations undergo a double-angle
rotation $Q$, defined over the given field (no square roots). We give
also the underlying frame change $J$; it pulls the flat metric back to
$s$ times the Rosen metric. -/

section Frames
variable {R : Type} [Field R] [CharZero R]

def stretch (G : M2 R) (d : V2 R) : R :=
  d ⬝ᵥ (G *ᵥ d)

def rot (E : M2 R) (d : V2 R) : M2 R :=
  let v := Eᵀ *ᵥ d
  !![v 0, -v 1; v 1, v 0]

def boost (Γ E : M2 R) (d : V2 R) : M2 R :=
  Γ * E * rot E d

def turn (G E : M2 R) (d : V2 R) : M2 R :=
  (stretch G d)⁻¹ • (rot E d * rot E d)

/-- Frame Jacobian. -/
def jac (Γ G E : M2 R) (d b : V2 R) : M R :=
  let A := boost Γ E d
  let B := Aᵀ *ᵥ (G *ᵥ b)
  !![1, b 0, b 1, SW.Rosen.omega G b;
     0, A 0 0, A 1 0, B 0;
     0, A 0 1, A 1 1, B 1;
     0, 0, 0, stretch G d]

structure Affine (Γ G E : M2 R) (d : V2 R) : Prop where
  inverse : Γ * G = 1
  frame : E * Eᵀ = G
  ne : stretch G d ≠ 0

variable {σ : Type}

def gram [Fintype σ] [DecidableEq σ] (A : Word σ → R) : R :=
  ∑ k, A k ^ 2

def cols (Q : M2 R) (k : Word σ) (i : σ) : V2 R :=
  Qᵀ (k i)

/-- Tensor product, using the identity in slots outside the label. -/
def spinMat [Fintype σ] [DecidableEq σ] (I : Finset σ) (Q : M2 R) :
    Matrix (Word σ) (Word σ) R :=
  Matrix.of fun k l => ∏ i, (if i ∈ I then Q else 1) (k i) (l i)

/-- Amplitudes in the new frame are $s$ times the rotated amplitudes
in the old frame. Equivalently we can test on the columns of $Q$ to
recover precisely the flat row times $s$. For optical sources use
$s^{-1}$ instead. -/
structure RowFacts [Fintype σ] (Γ G E : M2 R) (I : Finset σ) (t t' : σ → V2 R)
    (w : σ → R) (s : R) (Q : M2 R) (J : M R) : Prop where
  frame : Tree.Frame s⁻¹ 1 J I (SW.Rosen.metric 1) (SW.Rosen.metric Γ)
    (momenta 1 t w) (momenta G t' w)
  square :
    Tree.sq (SW.Rosen.metric Γ) (mom (momenta G t' w) I) =
      s * Tree.sq (SW.Rosen.metric 1) (mom (momenta 1 t w) I)

  test (k) :
    amp (SW.Rosen.metric Γ) (momenta G t' w) (combo Γ E t' (cols Q k)) I =
      s * row 1 1 1 t w I k
  optic_test (h2 : 2 ≤ I.card) (k) :
    optic (SW.Rosen.metric Γ) (momenta G t' w) (combo Γ E t' (cols Q k)) (SW.Rosen.gauge 1) I =
      s⁻¹ * opticRow 1 1 1 t w I k

  row_eq [DecidableEq σ] :
    row Γ G E t' w I = s • (spinMat I Q *ᵥ row 1 1 1 t w I)
  opticRow_eq [DecidableEq σ] (h2 : 2 ≤ I.card) :
    opticRow Γ G E t' w I = s⁻¹ • (spinMat I Q *ᵥ opticRow 1 1 1 t w I)

  gram_row [DecidableEq σ] :
    gram (row Γ G E t' w I) = s ^ 2 * gram (row 1 1 1 t w I)
  gram_opticRow [DecidableEq σ] (h2 : 2 ≤ I.card) :
    gram (opticRow Γ G E t' w I) = (s⁻¹) ^ 2 * gram (opticRow 1 1 1 t w I)

structure FrameFacts (Γ G E : M2 R) (d b : V2 R) (s : R) (L Q : M2 R) (J : M R) : Prop where
  orthogonal : Qᵀ * Q = 1
  spin_orthogonal {σ : Type} [Fintype σ] [DecidableEq σ] (I : Finset σ) :
    (spinMat I Q)ᵀ * spinMat I Q = 1
  axis (u : R) : L *ᵥ ![u, 0] = u • d
  similar : Lᵀ * G * L = s • (1 : M2 R)

  det_ne : L.det ≠ 0
  boost_inverse : L⁻¹ = s⁻¹ • (Lᵀ * G)

  metric : Jᵀ * SW.Rosen.metric 1 * J = s • SW.Rosen.metric Γ
  jac_det_ne : J.det ≠ 0
  gauge (c) : J *ᵥ SW.Rosen.gauge c = SW.Rosen.gauge c
  momentum (x w) : SW.Rosen.mom G (b + L *ᵥ x) w = Jᵀ *ᵥ SW.Rosen.mom 1 x w
  polarization (x i) :
    SW.writeTT (pol Γ E (b + L *ᵥ x)) (Qᵀ i) =
      s⁻¹ • (Jᵀ * pol 1 1 x i * J)

  rows {σ : Type} [Fintype σ] (I : Finset σ)
      (t t') (ht : ∀ i ∈ I, t' i = b + L *ᵥ t i) (w) :
    RowFacts Γ G E I t t' w s Q J
  planar {σ : Type} [Fintype σ] (I : Finset σ)
      (u t') (ht : ∀ i ∈ I, t' i = b + u i • d) (w) :
    RowFacts Γ G E I (line u) t' w s Q J

end Frames

/-- Contract. Transport formulas to Rosen affine frames. -/
class Frame : Prop where
  frameFacts {R : Type} [Field R] [CharZero R]
    {Γ G E : M2 R} {d : V2 R} (h : Affine Γ G E d) (b : V2 R) :
    FrameFacts Γ G E d b (stretch G d) (boost Γ E d) (turn G E d) (jac Γ G E d b)

namespace Affine
export Gen.Frame (frameFacts)
end Affine

/-! ## Circular polarizations -/

section
variable {σ : Type} [Finite σ]

def circle (x : V2 ℝ) (s : ℝ) : M ℂ :=
  let h := pol 1 1 x
  (2⁻¹ : ℂ) • ((h 0).map Complex.ofReal + (s * Complex.I) • (h 1).map Complex.ofReal)

/-- Amplitude with circular polarizations at signs $s$ in the flat frame. -/
def circular (t : σ → V2 ℝ) (w : σ → ℝ) (L : Finset σ) (s : σ → ℝ) : ℂ :=
  amp (SW.Rosen.metric 1)
    (fun i a => Complex.ofReal (momenta 1 t w i a)) (fun i => circle (t i) (s i)) L

/-- Rank-four velocity data. -/
def Full (L : Finset σ) (t : σ → V2 ℝ) : Prop :=
  Function.Surjective fun w => mom (momenta 1 t w) L

structure Regular (L : Finset σ) (t : σ → V2 ℝ) (w : σ → ℝ) : Prop where
  conserve : mom (momenta 1 t w) L = 0
  hard : Hard (SW.Rosen.metric 1) (momenta 1 t w) L (channel L)

end

/-- Contract. Rank with circular polarizations in two velocity dimensions. -/
class Spin : Prop where
  five {σ : Type} [Finite σ] {L : Finset σ} (h5 : L.card = 5)
      {t w} (hf : Full L t) (hc : mom (momenta 1 t w) L = 0) :
    ∃ᶠ z in 𝓝 (t, w), Full L z.1 ∧ Regular L z.1 z.2 ∧
      ∃ s, (∀ i, s i = 1 ∨ s i = -1) ∧ circular z.1 z.2 L s ≠ 0

  /-- Appending a soft leg in a generic direction preserves nonvanishing
  on any sufficiently close balanced data (if the soft weight is nonzero).
  Only the sign at the new leg matters for the soft factor. -/
  soft {σ : Type} [Finite σ] [DecidableEq σ] {L : Finset σ} (h4 : 4 ≤ L.card)
      {j} (hj : j ∉ L) {t w} (hr : Regular L t w) :
    ∃ U, IsOpen U ∧ Dense U ∧
      ∀ x ∈ U, ∀ s : σ → ℝ, s j = 1 ∨ s j = -1 →
      circular t w L s ≠ 0 →
      ∀ᶠ z in 𝓝 (Function.update t j x, Function.update w j 0),
        mom (momenta 1 z.1 z.2) (insert j L) = 0 → z.2 j ≠ 0 →
        Regular (insert j L) z.1 z.2 ∧ circular z.1 z.2 (insert j L) s ≠ 0
  persistent {σ : Type} [Finite σ] {L : Finset σ}
      {t w} (hr : Regular L t w) {s} (h : circular t w L s ≠ 0) :
    ∀ᶠ z in 𝓝 (t, w), mom (momenta 1 z.1 z.2) L = 0 →
      Regular L z.1 z.2 ∧ circular z.1 z.2 L s ≠ 0

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Gen
