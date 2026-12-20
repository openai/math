module
public import OAI.NumberTheory.BSD.C04.Herm.Defs
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C11.E.Walk

open Filter Topology
open scoped Matrix

abbrev Mat := Herm (Fin 2) ℝ
abbrev Vec := Fin 2 → ℝ
abbrev Mark := Mat × Mat

/-- Charge square with correction. -/
def bill (β : ℝ) (x y : Vec) (g : Mat) : ℝ :=
  g.quad x * g.quad y - β * (x ⬝ᵥ g.mat *ᵥ y) ^ 2

/-- Coordinates for rounding, in the basis u₀², u₁², (u₀+u₁)². -/
def coef (t : Mat) : Fin 3 → ℝ :=
  ![t 0 0 - t 0 1, t 1 1 - t 0 1, t 0 1]

def axisZ : Fin 3 → Fin 2 → ℤ :=
  ![![1,0], ![0,1], ![1,1]]

def axis (i : Fin 3) : Vec := fun j => axisZ i j

abbrev Label := Fin 3 → Bool

def label (t : Mat) : Label := fun i => decide (0 ≤ coef t i)

def stamp (l : Label) : Herm (Fin 2) ℤ :=
  ∑ i, (if l i then (1 : ℤ) else -1) • Herm.outer (axisZ i)

def nearest (t : Mat) : Mat := (stamp (label t)).cast ℝ

structure Pack where
  I : Type
  [finite : Fintype I]
  p : I → ℝ
  nonneg (i : I) : 0 ≤ p i
  sum_p : ∑ i, p i = 1
  /-- first mean g and second mean t, sampled on graded cells -/
  z : I → Mark
  /-- Bundle variance on arithmetic plane coordinate probes -/
  h : Fin 2 → ℝ
  /-- Slope variance (normalized) on section plane integral probes -/
  d : (Fin 2 → ℤ) → ℝ
  /-- Euler cost on arithmetic plane coordinate pairs (real) -/
  e : Vec → Vec → ℝ

attribute [instance] Pack.finite

namespace Pack

variable (P : Pack)

/-- Expectation of a mark statistic. -/
def av (f : Mark → ℝ) : ℝ := ∑ i, P.p i * f (P.z i)

def live (z : Mark) : Prop := ∃ i, 0 < P.p i ∧ P.z i = z

def ae (f : Mark → Prop) : Prop := ∀ z, P.live z → f z

def Centered : Prop := ∑ i, P.p i • P.z i = 0

def pot : ℝ := P.av fun z => ∑ i, coef z.2 i ^ 2

def prob (A : Mark → Bool) : ℝ := P.av fun z => if A z then 1 else 0

/-- `R` is the extension of `P` by increments `A` if `ok`, `B` otherwise.
Orientation: the old grade (from P) is sampled first; it determines the
filtration used in the appended letter. -/
structure App (ok : Mark → Bool) (A B R : Pack) : Prop where
  law (f : Mark → ℝ) :
    R.av f = P.av fun z => (if ok z then A else B).av fun y => f (z+y)
  h (i : Fin 2) :
    R.h i = P.h i + P.av fun z => (if ok z then A else B).h i
  d (w : Fin 2 → ℤ) :
    R.d w = P.d w + P.av fun z => (if ok z then A else B).d w
  e (x y : Vec) :
    R.e x y = P.e x y + P.av fun z => (if ok z then A else B).e x y

structure Blank : Prop where
  ae : P.ae (· = 0)
  h (i : Fin 2) : P.h i = 0
  d (w : Fin 2 → ℤ) : P.d w = 0
  e (x y : Vec) : P.e x y = 0

end Pack

/-- The additive goals. -/
inductive Test where
| h (i : Fin 2)
| d (w : Fin 2 → ℤ)
| fee (x y : Vec)
| det
| mix (x w : Vec)

def Pack.test (P : Pack) (β : ℝ) : Test → ℝ
  | .h i => P.h i
  | .d w => P.d w
  | .fee x y => P.e x y - P.av (fun z => bill β x y z.1)
  | .det => P.av (fun z => z.2.det)
  | .mix x w => P.av (fun z => z.1.quad x * z.2.quad w)

def target (a : ℝ) : Test → ℝ
  | .mix x w => a * (x ⬝ᵥ w) ^ 2
  | _ => 0

structure Kit where
  Reach : Pack → Prop
  /-- time step (the fourth power of the probe scaling δ) -/
  q : ℝ
  /-- uniform bound on each t-coordinate increment -/
  η : ℝ
  /-- active main step -/
  A : Pack
  /-- passive main step -/
  B : Pack
  /-- active correction step -/
  C : Fin 3 → Pack
  /-- passive correction step -/
  D : Fin 3 → Pack

structure Kit.Works (K : Kit) : Prop where
  seed : ∃ P : Pack, K.Reach P ∧ P.Blank
  main (P : Pack) (ok : Mark → Bool) : K.Reach P →
    ∃ R, K.Reach R ∧ P.App ok K.A K.B R
  correct (i : Fin 3) (P : Pack) (ok : Mark → Bool) : K.Reach P →
    ∃ R, K.Reach R ∧ P.App ok (K.C i) (K.D i) R

structure Pack.Sweet (P : Pack) (b : ℝ) : Prop where
  center : P.Centered
  bound : P.ae fun z => ∀ i j, |z.1 i j| ≤ 1
  sq (i j : Fin 2) : P.av (fun z => z.1 i j ^ 2) ≤ b

def Cube (r : ℝ) (z : Mark) : Prop := ∀ i, |coef z.2 i| ≤ r

structure Kit.Speed (K : Kit) (r H c : ℝ) : Prop where
  q_pos : 0 < K.q
  η_pos : 0 < K.η
  η_le : K.η ≤ 1/2
  a_sweet : K.A.Sweet (H*K.q)
  a_cube : K.A.ae (Cube K.η)
  a_low : r * K.A.pot ≤ K.q / 8
  b_sweet : K.B.Sweet (H*K.q)
  b_zero : K.B.ae (fun z => z.2 = 0)
  c_center (i : Fin 3) : (K.C i).Centered
  c_ae (i : Fin 3) : (K.C i).ae fun z =>
    z.1 = 0 ∧ Cube K.η z ∧ ∀ j, j ≠ i → coef z.2 j = 0
  c_gain (i : Fin 3) : c * K.q ≤ (K.C i).pot
  d_blank (i : Fin 3) : (K.D i).Blank

structure Runs (β a r H c : ℝ) (K : ℕ → Kit) : Prop where
  r_pos : 0 < r
  H_pos : 0 < H
  c_pos : 0 < c
  works (n : ℕ) : (K n).Works
  speed : ∀ᶠ n in atTop, (K n).Speed r H c
  q_lim : Tendsto (fun n => (K n).q) atTop (𝓝 0)
  η_lim : Tendsto (fun n => (K n).η) atTop (𝓝 0)
  a_lim (t : Test) : Tendsto (fun n => (K n).A.test β t / (K n).q)
    atTop (𝓝 (target a t / r))
  b_lim (t : Test) : Tendsto (fun n => (K n).B.test β t / (K n).q)
    atTop (𝓝 0)
  c_lim (i : Fin 3) (t : Test) : Tendsto (fun n => ((K n).C i).test β t / (K n).q)
    atTop (𝓝 0)

structure Success (β a : ℝ) (P : ℕ → Pack) : Prop where
  center (n : ℕ) : (P n).Centered
  fourth : ∃ b, ∀ n i j, (P n).av (fun z => z.1 i j ^ 4) ≤ b
  limit (t : Test) : Tendsto (fun n => (P n).test β t) atTop (𝓝 (target a t))
  rounded (w : Vec) :
    Tendsto (fun n => (P n).av (fun z => (z.2.quad w - (nearest z.2).quad w)^2)) atTop (𝓝 0)
  mean (i j : Fin 2) :
    Tendsto (fun n => (P n).av (fun z => nearest z.2 i j)) atTop (𝓝 0)
  det : Tendsto (fun n => (P n).av (fun z => (nearest z.2).det)) atTop (𝓝 0)
  mix (x w : Vec) :
    Tendsto (fun n => (P n).av (fun z => z.1.quad x * (nearest z.2).quad w))
      atTop (𝓝 (a * (x ⬝ᵥ w)^2))

class Stopping : Prop where
  run {β a r H c : ℝ} {K : ℕ → Kit} : Runs β a r H c K →
    ∃ P : ℕ → Pack, (∀ n, (K n).Reach (P n)) ∧ Success β a P

end OAI.NumberTheory.BSD.C11.E.Walk
