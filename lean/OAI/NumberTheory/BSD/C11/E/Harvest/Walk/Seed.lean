module
public import OAI.NumberTheory.BSD.C11.E.Harvest.Walk.Model

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C11.E.Walk

open Filter Topology
open scoped Matrix

/-- Unrestricted or directional step. -/
abbrev Dir := Option (Fin 3)

def turn : Dir → Matrix (Fin 2) (Fin 2) ℤ
  | none => 1
  | some i => Matrix.vecMulVec (Pi.single 0 1) (axisZ i)

def turnMat (r : Dir) (t : Mat) : Mat :=
  match r with
  | none => t
  | some i => t 0 0 • Herm.outer (axis i)

def scaled (δ c : ℝ) (r : Dir) (z : Mark) : Mark :=
  (c^2 • z.1, δ^2 • turnMat r z.2)

def Pack.step (P : Pack) (δ c : ℝ) (r : Dir) : Pack :=
  { P with
    z := fun j => scaled δ c r (P.z j)
    h := fun i => c^4 * P.h i
    d := fun w => δ^4 * P.d (turn r *ᵥ w)
    e := fun x y => c^4 * P.e x y }

structure Seed where
  day : Pack
  night : Pack
  /-- Realizability at chosen scale 1/N. -/
  reach : ℕ → Pack → Prop

structure Seed.Valid (s : Seed) : Prop where
  night_zero : s.night.ae (fun z => z.2 = 0)
  night_free (w) : s.night.d w = 0
  init {N : ℕ} (hN : 0 < N) (c : ℝ) (r : Dir) :
    s.reach N (s.night.step (N : ℝ)⁻¹ c r)
  app {N : ℕ} (hN : 0 < N) (c : ℝ) (r : Dir)
      (P : Pack) (hp : s.reach N P) (ok : Mark → Bool) :
    ∃ R, s.reach N R ∧ P.App ok (s.day.step (N : ℝ)⁻¹ c r)
      (s.night.step (N : ℝ)⁻¹ c r) R

structure Clean (β : ℝ) (P : ℕ → Pack) : Prop where
  center (n) : (P n).Centered
  small_h (i) : Tendsto (fun n => (P n).h i) atTop (𝓝 0)
  small_d (w) : Tendsto (fun n => (P n).d w) atTop (𝓝 0)
  calib (x y) : Tendsto (fun n => (P n).test β (.fee x y)) atTop (𝓝 0)
  tight (x : Vec) : ∃ b, ∀ᶠ n in atTop, (P n).av (fun z => z.1.quad x ^ 2) ≤ b

structure Spark (β α : ℝ) (s : ℕ → Seed) : Prop where
  valid (n) : (s n).Valid
  day : Clean β (fun n => (s n).day)
  night : Clean β (fun n => (s n).night)
  alpha_pos : 0 < α
  mix (x w : Vec) :
    Tendsto (fun n => (s n).day.av (fun z => z.1.quad x * z.2.quad w))
      atTop (𝓝 (α * (x ⬝ᵥ w)^2))
  gram (x w : Vec) :
    Tendsto (fun n => (s n).day.av (fun z => z.2.quad x * z.2.quad w))
      atTop (𝓝 (α * ((x ⬝ᵥ w)^2 + (x ⬝ᵥ x)*(w ⬝ᵥ w)/2)))

class Germination : Prop where
  grow {β α a : ℝ} (ha : 0 < a) {s} (hs : Spark β α s) :
    ∃ (N : ℕ → ℕ) (P : ℕ → Pack), (∀ n, 0 < N n) ∧ (∀ n, (s n).reach (N n) (P n)) ∧
      Success β a P

end OAI.NumberTheory.BSD.C11.E.Walk
