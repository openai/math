module

public import Mathlib.Topology.Algebra.Group.Units

public import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Step
public import OAI.NumberTheory.Langlands.BlochKato.TP.BKF.Kit

/-!
# Local lattice specifications for transport

A `Shader` prescribes local matrix data from which to patch lattices;
an effective frame (controlled by height w) and an inverse Tate
factor of weight n. Unary patching uses light equations
`P v = Q w` comparing local étale coordinates v to decoded
coordinates w. The condition `Quotes` describes, by a boundary
equation, matrices mediating transfer across an edge in decoded
coordinates. We formulate common geometric eligibility conditions
ensuring availability of such quotes from BKF transport.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace ENV

open TopologicalSpace Local BKF

variable (p : ℕ) [Fact p.Prime] (I : Type) [Fintype I] [DecidableEq I]

/-- Local lattice specification: effective part tensored with inverse Tate.
Carries a local (not global) representation. -/
structure Shader where
  ρ : Gp p →* Matrix I I ℤ_[p]
  w : ℕ
  n : ℕ
  up : Cut → Cut → Matrix I I (AinfC p)
  dn : Cut → Cut → Matrix I I (AinfC p)
  idle : Prop
  colors : Finset (Clopens (Gp p))

variable {p I}

namespace Shader

def ofKit (K : Kit p I) : Shader p I where
  ρ := K.ρ
  w := K.w
  n := K.n
  up := K.up
  dn := K.dn
  idle := False
  colors := K.colors

variable (S : Shader p I)

/-- Positive matrix at a leg. -/
abbrev pm (i : Cut) := S.up ⊥ i

/-- Negative denominator at a leg. -/
abbrev qm (i : Cut) := δ p i ^ S.n

/-- Positive matrix, rounded. -/
def P (a : ℝ) : Matrix I I (Light p) :=
  .of fun i j ↦ Steps.map (ix p a) (fun k ↦ S.pm k i j)

/-- Negative denominator, rounded. -/
def Q (c : ℝ) : Light p := Steps.map (ix p c) S.qm

theorem P_apply (a) (r : Ray p) (i j) : S.P a i j r = S.pm (ix p a r) i j := rfl
theorem Q_apply (c) (r : Ray p) : S.Q c r = S.qm (ix p c r) := rfl

abbrev um (i : Cut) := S.dn ⊥ i
abbrev bm (i : Cut) := δ p i ^ S.w

/-- Partial inverse: `PU = UP = B`. -/
def U (a : ℝ) : Matrix I I (Light p) :=
  .of fun i j ↦ Steps.map (ix p a) (fun k ↦ S.um k i j)

def B (a : ℝ) : Light p := Steps.map (ix p a) S.bm

theorem U_apply (a) (r : Ray p) (i j) : S.U a i j r = S.um (ix p a r) i j := rfl
theorem B_apply (a) (r : Ray p) : S.B a r = S.bm (ix p a r) := rfl

/-- Inclusion condition for changing cutoffs. -/
def Step (a c a' c' : ℝ) : Prop :=
  (¬S.idle → a ≤ a') ∧ (S.n ≠ 0 → c' ≤ c)

/-- Cutoff radius, accounting for absent factors. -/
def radius (a c : ℝ) : ℝ := by
  classical
  exact max (max 0 (if S.idle then 0 else a)) (if S.n = 0 then 0 else c)

/-- Geometric eligibility: the edge y→x lies in a sash of bounds [l,h], height ≤ b
on x. Crossing conditions chosen according to the factors. -/
def Eligible (l h b ax cx ay cy : ℝ) : Prop :=
  (ay = cy ∧ Real.exp h * b < cy ∧ ay < Real.exp l * ax ∧ Real.exp h * cx < cy) ∨
  (S.n = 0 ∧ b < ax ∧ ay < Real.exp l * ax) ∨
  (S.idle ∧ Real.exp h * b < cy ∧ Real.exp h * cx < cy)

/-- A common intermediate cutoff k in root index, k+i in leaf index. -/
structure Via (i : ℤ) (ax cx ay cy : Cut) (k : ℤ) : Prop where
  pos : ¬S.idle → ↑k ≤ ax ∧ ay ≤ ↑(k+i : ℤ)
  neg : S.n ≠ 0 → cx ≤ ↑k ∧ ↑(k+i : ℤ) ≤ cy

variable {R : Type} [CommRing R]

/-- Characteristic equation for F, mediating transport after paying c.
The leaf test map executes a Frobenius pre-composition φⁱ; thus to
evaluate actual leaf coefficients use T.y after φ⁻ⁱ. -/
def Quotes (T : Test p R) (i : ℤ) (ax cx ay cy : Cut) (c : R)
    (F : Matrix I I R) : Prop :=
  ∀ (m : ℕ) (U : Clopens (Gp p)) (L : Matrix I I ℤ_[p]),
    (∀ g ∈ U, CongMat ((p : ℤ_[p]) ^ m) (S.ρ g) L) →
    let py := (S.pm ay).map (T.yl.comp (phi p (-i)).toRingHom)
    let qy := T.yl (phi p (-i) (S.qm cy))
    CongMat ((p : T.S) ^ m)
      (T.mask U • T.xl (S.qm cx) • (F.map T.loc * py))
      (T.mask U • T.loc c • qy • ((S.pm ax).map T.xl * L.map T.coeff))

/-- Local BKF properties for patching. -/
structure Good : Prop where
  continuous : Continuous S.ρ
  up_self (i) : S.up i i = 1
  up_comp {i j k} : i ≤ j → j ≤ k → S.up j k * S.up i j = S.up i k
  up_dn {i j} : i ≤ j → S.up i j * S.dn i j = jump p i j ^ S.w • 1
  dn_up {i j} : i ≤ j → S.dn i j * S.up i j = jump p i j ^ S.w • 1
  w_idle : S.idle → S.w = 0
  up_idle : S.idle → ∀ i j, S.up i j = 1
  quotes {R : Type} [CommRing R] (T : Test p R) :
    T.Sound → ∀ ⦃i ax cx ay cy k⦄, S.Via i ax cx ay cy k → T.Clean k →
    ∀ ⦃h g c⦄, T.RatioBound h → T.MaskBound S.colors g → h * g ∣ c →
      ∃ F, S.Quotes T i ax cx ay cy c F

end Shader
end ENV

namespace ENV.Shader

open ArithmeticGeometry.Langlands

open BKF

/-- Integral cyclotomic representation on one letter. -/
def square (L : Type) [Field L] (p : ℕ) [Fact p.Prime] (n : ℤ) :
    AbsGal L →* Matrix Unit Unit ℤ_[p] where
  toFun g := Matrix.of fun _ _ ↦ (cyclo L p g ^ n).val
  map_one' := by ext ⟨⟩ ⟨⟩; simp
  map_mul' g h := by ext ⟨⟩ ⟨⟩; simp [mul_zpow, Matrix.mul_apply]

variable (p : ℕ) [Fact p.Prime]

theorem square_apply {L : Type} [Field L] (n) (g) (i j) :
    square L p n g i j = (cyclo L p g ^ n).val := rfl

theorem continuous_square (L : Type) [Field L] (n) : Continuous (square L p n) := by
  apply continuous_matrix
  intro i j
  simp_rw [square_apply]
  exact Units.continuous_val.comp ((cyclo L p).continuous.zpow n)

/-- Positive Tate: effective part only. -/
def plus (k : ℕ) : Shader p Unit where
  ρ := square _ p k
  w := k
  n := 0
  up := fun i j ↦ jump p i j ^ k • 1
  dn := fun _ _ ↦ 1
  idle := False
  colors := ∅

/-- Negative Tate: ineffective part only. -/
def minus (k : ℕ) : Shader p Unit where
  ρ := square _ p (-(k : ℤ))
  w := 0
  n := k
  up := fun _ _ ↦ 1
  dn := fun _ _ ↦ 1
  idle := True
  colors := ∅

end ENV.Shader
end OAI.NumberTheory.Langlands.BlochKato.TP
