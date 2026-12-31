module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Meter
public import OAI.NumberTheory.Langlands.Base.Sector
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.ScenePath
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Link
public import OAI.NumberTheory.Langlands.LatticeModifications.PlayedAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Msg.Peels
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.RealAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.RayAPI

/-!
# Pulse transfer API

Internal interface for the pulse at a *single* physical repetition
rate. Output a generic horizontal state whose specialization:

* follows every sufficiently activated target trajectory;
* has a lag echo with total budget controlled by high time. No
  activation hypothesis at the lag tests!

Duration and all distances here in actual (not normalized)
metric units. The unspecified constants may depend on the rate and
fleet; the explicit response radius `leeway` doesn't depend on the
fleet.

Source in Paper 5: `pulse:row`, `pulse:lag`. API tailored to the
use for interpolation.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open EN ArithmeticIntersections Meters LatticeModifications Compression Filter

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] {M : Lab finiteKit}
  {B : Base} (N : Sky finiteKit B.R)

/-- Short bounds with net condition on periods. -/
def Netting (Λ : Period ι) {p : ℕ} [Fact p.Prime] (path : ℝ → Fr p ι) (R : ℝ) : Prop :=
  ∃ g b t, 0 < t ∧ Fr.Bounds g b path t ∧ (Λ.atP b).Net R

/-- Error per unit duration per root-rate. Peel error `ε`, activation
deficit tolerance `δ`. -/
def leeway (ι : Type) (M : Lab finiteKit) (ε δ : ℝ) : ℝ :=
  pairC * √δ + (20 * pairFactor M δ + 2 * (realC * dimCost ι * ε ^ (1/3 : ℝ)))

/-- Lag mismatch per unit duration. -/
def lagGap (B : Base) (N : Sky finiteKit B.R)
    {E : GField} {p : Nat.Primes} (v : AbovePrime E p) (T : ℝ) (x y : State N.gen M) : ℝ :=
  dist (N.sun (spot B v) (dilate T x)) (N.sun (spot B v) (dilate T y)) / T

def LagEcho (B : Base) (N : Sky finiteKit B.R) (E : GField)
    (F : Set (Scene ι E κ)) (x : Scene ι E κ → State N.gen M) : Prop :=
  ∀ η > (0 : ℝ), ∃ δ > (0 : ℝ), ∃ C : ℝ,
    ∀ L : Set (Scene ι E κ), L.Finite → L ⊆ F →
      ∀ᶠ t in atTop, ∀ h ∈ F, h.Before t →
        ∀ {I : Type} (W : Finset I) (l : I → Scene ι E κ)
          (p : I → Nat.Primes) (v : ∀ i, AbovePrime E (p i)) (T : I → ℝ),
        Set.InjOn p W →
        (∀ i ∈ W, l i ∈ L ∧ Digit.logP (p i).val ≤ t^2 ∧ 0 < T i ∧
          (l i).Link h (v i) (T i) δ) →
        (∑ i ∈ W, T i * max 0 (lagGap B N (v i) (T i) (x (l i)) (x h) - η) ^ 2)
          ≤ C * Real.exp t

structure Response (E : GField) (P : PlaceTower) (mtr : Meter B N)
    (hor : Region N) (w : ℝ) (F : Set (Scene ι E κ)) (m : Msg ι Unit M)
    (x : Scene ι E κ → State N.gen M) : Prop where
  horizontal (s) : s ∈ F → hor _ (x s)
  bounded : ∃ C, ∀ s ∈ F, dist (x s) 0 ≤ C
  height : ∀ η > (0 : ℝ), ∃ C : ℝ, ∀ s ∈ F, ∀ t : ℝ, s.Before t →
    ∃ y, hor _ y ∧ dist y (x s) ≤ η ∧ N.height y ≤ (C * Real.exp t : ℝ)
  activated {s : Scene ι E κ} (hs : s ∈ F)
      {p : Nat.Primes} {v : AbovePrime E p} (hg : s.Good v)
      {R ε H : ℝ} (net : Netting s.Λ (s.path P v) R)
      (peels : m.Peels R ε H) (he : 0 ≤ ε)
      {ω : (B.prime p).Eval} (hv : B.sector p ω E.toLField = v.val)
      {t δ : ℝ} (ht : 0 ≤ t) (hd : 0 ≤ δ)
      (env : Traj.Env p ι) (hΛ : env.Λ = s.Λ)
      (b : Fr.Bounds env.g env.b (s.path P v) t)
      (c : cost m env.dest t (env.point (mtr p ω) (s.path P v) t) ≤ δ * t * w) :
    dist (N.fiberSun ω (dilate t (x s))) (played (mtr p ω) m s.Λ (s.path P v) t)
      ≤ leeway ι M ε δ * t * √w
  echo : LagEcho B N E F x

/-- Lag API proposition. -/
structure LagAPI (B : Base) (N : Sky finiteKit B.R) (E : GField)
    (P : PlaceTower) (mtr : Meter B N) (hor : Region N) (w : ℝ) : Prop where
  response {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] {M : Lab finiteKit}
      {F : Set (Scene ι E κ)} (hf : Fleet F) {m : Msg ι Unit M} (hm : m.Valid) :
    ∃ x, Response N E P mtr hor w F m x

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse
