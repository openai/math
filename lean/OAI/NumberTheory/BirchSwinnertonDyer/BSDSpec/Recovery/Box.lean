module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.FP.FP
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Observation
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Prime


set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery

def Prior (m : ℂ → ℝ) (M : ℕ) (Y L : ℝ) : Prop :=
  ∃ s ≤ Real.exp L, HasSum (fun z => |m z| / (1 + ‖z - Complex.I * Y‖)^M) s

namespace Box

open FP Real

/-- A finite observation. -/
abbrev Observation := List (ℂ × ℝ)
abbrev Tape := List (Gauss × ℚ)
def observation (t : Tape) : Observation := t.map (fun zw => (embed zw.1, zw.2))

/-- Hypotheses on a box observation. -/
def Promise (M g : ℕ) (Y L R D k β : ℝ) (T : Target) (d : Observation) : Prop :=
  T.g ≤ g ∧ Prior T.m M Y L ∧ Fits T.m (box Y R D) k β d

abbrev Query := ℕ × ℕ

def Allowed (P : ℕ) (W : ℝ) (p j : ℕ) : Prop :=
  p.Prime ∧ (p ≤ P ∨ (0 < j ∧ (p : ℝ)^j ≤ W))

/-- Recovery criterion.

Results of queries are traces `t(p^j)` at all primes through P (all j),
and also (large box) all prime powers through W.
Agreement on all j gives the entire local factor.

Error tolerances `k β` are number of arbitrary corruptions and bounded-
Lipschitz error. Rational mode supports also twice this BL error — so with
positive β, finite precision suffices to approximate the data. -/
structure Reads (M g P : ℕ) (Y L R D k β W : ℝ) (f : Tape × Query → ℤ) : Prop where
  traces : ∀ d T U, Promise M g Y L R D k β T d → Promise M g Y L R D k β U d →
    ∀ p j, Allowed P W p j → T.t p j = U.t p j
  factors : ∀ d T U, Promise M g Y L R D k β T d → Promise M g Y L R D k β U d →
    ∀ p : ℕ, p.Prime → p ≤ P → T.P p = U.P p
  digital : ∀ t T, Promise M g Y L R D k (2 * β) T (observation t) →
    ∀ p j, Allowed P W p j → f (t, p, j) = T.t p j
  short : ∀ d T, Promise M g Y L R D k β T d → d.length ≤ k →
    ∀ p j, Allowed P W p j → T.t p j = 0


abbrev Settings := ℕ × ℕ × ℕ × ℕ

def Coarse (Y L : ℝ) (y l : ℚ) : Prop :=
  |(y : ℝ) - Y| ≤ 1 ∧ L / 2 ≤ l ∧ (l : ℝ) ≤ 2 * L

/-! ## Tall boxes -/

def scale (M u : ℕ) : ℕ := 10^12 * (M + 1) * u
def rate (M u : ℕ) : ℝ := exp ((-10 : ℝ) * scale M u)
def start (M g P u : ℕ) : ℕ :=
  (P + 3 ^ (3 * scale M u)) ^ (8 * scale M u + 4 * g)

def TallBoxes : Prop :=
  ∃ f : Settings × ℚ × ℚ × ℚ × ℕ × Tape × Query → ℤ, F f ∧
    ∀ (M g P u : ℕ) (Y L R W : ℝ),
      let c := rate M u
      10 ≤ u → 1000 * (u : ℝ) ≤ L →
      L / u ≤ R → R ≤ exp L →
      start M g P u ≤ W → W ≤ c * R →
      ∀ (y l r : ℚ) (B : ℕ), Coarse Y L y l → R / 2 ≤ r → (r : ℝ) ≤ 2 * R → W ≤ B →
        Reads M g P Y L R (L / u)
          (c * R / W)
          (c * R / (W * Real.sqrt W * log (2 * W)))
          W (fun d => f ((M,g,P,u), y,l,r,B,d))

/-! ## Small squares -/

def constant (M P u : ℕ) : ℕ :=
  scale M 1 * (scale M u * (P+1))

def SmallSquares : Prop :=
  ∃ f : Settings × ℚ × ℚ × Tape × Query → ℤ, F f ∧
    ∀ (M g P u : ℕ) (Y L : ℝ),
      let C : ℝ := constant M P u
      let R := C * L / log L
      let k := L ^ (1 - 1 / (u : ℝ))
      10 ≤ u → exp (C ^ 2 * (g + 1)) ≤ L →
      ∀ y l : ℚ, Coarse Y L y l →
        Reads M g P Y L R R k k 0
          (fun d => f ((M,g,P,u), y,l,d))

end Box

open Box Filter Real

structure BoxRecovery : Prop where
  prior (T : Target) (ε : ℝ) (h : 0 < ε) :
    ∃ H : ℝ, ∀ Y : ℝ, H ≤ |Y| →
      Prior T.m 3 Y ((1+ε) * log (log (3 + |Y|)))
  tall : TallBoxes
  square : SmallSquares
  isogeny : ∀ M g P Y L R D k β W f, Reads M g P Y L R D k β W f →
    ∀ N, width g N ≤ P →
    ∀ d T U, Promise M g Y L R D k β T d → Promise M g Y L R D k β U d →
      T.Bound N → U.Bound N → T.A.Isogenous U.A
  family : ∀ (g N : ℕ) (η : ℝ), 0 < η → η < 1 →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Y : ℝ in atTop,
      let R := C * log (log Y) / log (log (log Y))
      let k := log (log Y) ^ (1 - η)
      ∀ d (T U : Target), T.g ≤ g → U.g ≤ g → T.Bound N → U.Bound N →
        Fits T.m (box Y R R) k k d → Fits U.m (box Y R R) k k d →
          T.A.Isogenous U.A

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery
