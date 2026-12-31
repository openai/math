module

public import OAI.NumberTheory.Langlands.BlochKato.Test.Data

/-!
# Local arithmetic of certificate tests

Four kinds of local test suffice. Here are the feasibility conditions for their demands.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Test

/-- Requested revenue coefficients from one test, in a specified order. The charge is
subtracted and each coefficient is multiplied by the corresponding leakage unit. -/
structure Demand where
  a : ℝ
  b : ℝ
  c : ℝ
  charge : ℝ

/-- Weight for a relay pair. -/
def relay (a b : Temp) := (a.W⁻¹ + b.W⁻¹)⁻¹

/-- Plus: positive weight, participants A (relative), C (axis), H (axis), in that order.
Exchange axes if needed to put A at low pitch. S = exp(pitch magnitude),
`e` = exp(- w × magnitude). Use triangle or square (the latter probe coefficient is
`g`). -/
def PlusAt (req : Demand) (D e S : ℝ) (A C H : Temp) (s y M N g : ℝ) : Prop :=
  let a := y * A.W * (N - A.τ)
  let c := y * C.W * (N - C.τ)
  let h := H.W * (s * M - H.τ)
  let r := s * relay A C * (M - N) / (1 - s / y)
  0 < s ∧ s < y ∧ y < S ∧ 0 < N ∧ 0 < M ∧
  D * req.a ≤ a ∧ D * req.b ≤ c ∧ D * req.c ≤ h / s ∧
  0 ≤ g ∧ a ≤ g ∧ 2 * g ≤ r ∧ e * r ≤ -h ∧
    ((c ≤ g ∧ g^2 ≤ (D * req.charge) * y * A.W * C.W) ∨
     (c ≤ -(2 * g) ∧ 0 ≤ req.charge))

/-- Square: SW N3. Participants H (high), L (low), Z (low).
`R` additional low node at L pitch and `C` vertical, relay pair (separately require
matching temperature). `p` is first-vertex square coefficient in curvature. -/
def SquareAt (req : Demand) (D surcharge trace h l z : ℝ) (H L Z R C : Temp) (s y p : ℝ)
    : Prop :=
  let rise := s * L.τ - H.τ
  0 < s ∧ s < y ∧ y < l ∧ 1 / h < s ∧ y < z ∧
  0 < p ∧ 0 < L.τ ∧ 0 < C.τ ∧
  s * p ≤ H.W * rise ∧ p * (1 - s / y) ≤ relay R C * (C.τ - L.τ) ∧
  s * p ≤ y * Z.W * (Z.τ - C.τ) ∧
  D * req.a ≤ p ∧ D * req.b ≤ s * p * trace ∧ D * req.c ≤ -(s * p) ∧
  p * rise ≤ D * surcharge * L.W ∧
  8 * (s * p^2) ≤ D * (req.charge - surcharge * trace) * L.W^2

/-- Desired curvature coefficient `c` is nonzero, between zero and full magnitude `k`. -/
def CanTune (c k : ℝ) : Prop := (0 < c ∧ c ≤ k) ∨ (c < 0 ∧ k ≤ c)

/-- Bridge: SW N4. Participants U (low), C (vertical), V (low); relay R (low)
and B (vertical) separately required same temperature. Apply projection of
error ≤ η and average rank fraction β. Here a,c,b are curvature coefficients times radius;
relay has coefficients-times-radius b,-b. -/
def BridgeAt (req : Demand) (D η β u z v : ℝ) (U C V R B : Temp)
    (s y M a c b ε : ℝ) : Prop :=
  let g := min s u
  0 < s ∧ s < y ∧ y < z ∧ y < v ∧ 0 < M ∧ 0 < B.τ ∧
  CanTune a (U.W * (s * M - g * U.τ)) ∧
  CanTune c (s * C.W * (M - C.τ)) ∧
  CanTune b (y * V.W * (B.τ - V.τ)) ∧
  CanTune b (s * relay R B * (M - B.τ) / (1 - s / y)) ∧
  D * req.a ≤ β * a * g / s ∧ D * req.b ≤ c ∧ D * req.c ≤ β * b ∧
  0 < ε ∧
    ((0 ≤ a ∧ -(1 + ε) * a ≥ b ∧ (1 + 1/ε) * η^2 * a ≤ -c) ∨
     (0 ≤ b ∧ -(1 + ε) * b ≥ a ∧ (1 + 1/ε) * η^2 * b ≤ -c))

/-- Subsidy: SW N2. Participants U (low), C (vertical), V (low).
Coefficients-times-radius -2b, b, -2b respectively. -/
def SubsidyAt (req : Demand) (D u v : ℝ) (U C V : Temp) (s M b : ℝ) : Prop :=
  0 < s ∧ s < u ∧ s < v ∧ 0 < M ∧ 0 < b ∧
  2*b ≤ s * U.W * (U.τ - M) ∧ b ≤ s * C.W * (M - C.τ) ∧ 2*b ≤ s * V.W * (V.τ - M) ∧
  D * req.a ≤ -(2*b) ∧ D * req.b ≤ b ∧ D * req.c ≤ -(2*b)

end OAI.NumberTheory.Langlands.BlochKato.Test
