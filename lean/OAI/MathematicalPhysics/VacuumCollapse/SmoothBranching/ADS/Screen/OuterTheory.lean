module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.HearMatch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Tone
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Tip.Mechanics
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.TidyTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Collar.CommonEmptyGeoCollar

/-!
# Outer-face correction solver

See ADS. Space radius ρ in compact
lab coordinates; ρ=0 excluded. A Jacobi equation at the *regular*
filling on these punctured coordinates. The usual wall conditions.

* `feed`: the RHS can have order −2 and we solve at order 0,
  controlling the residual by incompatibility. Match any consistent
  corner, i.e., if one prescribes the indicial solution in degree-zero
  metric weight then our output agrees, up to a space-constant
  correction.
* `J`: solves the homogeneous problem with singularity of one
  mass unit, thus the term we need in first outer order. Also
  controls the next order at the corner, which adjusts the lapse.

Following the matching construction, these solutions use regular
Jacobi solving, after regularizing the residual using indicial
recursion. In keeping with using *full* expansions here, the
positive-degree recursion is a contraction on the whole series.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen

set_option autoImplicit false

noncomputable section

open ZoomCalc AxK
open scoped Matrix

open Wave Wave.Lab Echo Hear Tip

namespace Outer

variable [Request] [Design] [Block] [Loom]

abbrev high (k : ℝ) := lumen / 2 - c 121 * k
abbrev low (k : ℝ) := high k - 10 ^ 70 * k
abbrev loss (k : ℝ) := 10 ^ 50 * k

/-- Inner corner (lab time, stationary argument). -/
abbrev Ch := K → Inn

namespace Truck

/-- Change of metric. -/
def up (Q : KMat 3 3) : KMat 4 4 →ₗ[K] KMat 4 4 where
  toFun g := (Kin.cabinMat Q)ᵀ * g * Kin.cabinMat Q
  map_add' _ _ := by rw [mul_add, add_mul]
  map_smul' _ _ := by simp

def down (Q : KMat 3 3) : KMat 4 4 →ₗ[K] KMat 4 4 where
  toFun g := (Kin.cabinMat Q)⁻¹ᵀ * g * (Kin.cabinMat Q)⁻¹
  map_add' _ _ := by rw [mul_add, add_mul]
  map_smul' _ _ := by simp

/-- Change of contravariant density. -/
def carry (Q : KMat 3 3) : KMat 4 4 →ₗ[K] KMat 4 4 where
  toFun g := (8 : K)⁻¹ • ((Kin.cabinMat Q)⁻¹ * g * (Kin.cabinMat Q)⁻¹ᵀ)
  map_add' _ _ := by rw [mul_add, add_mul, smul_add]
  map_smul' _ _ := by rw [Matrix.mul_smul, Matrix.smul_mul]; exact smul_comm ..

end Truck

section
variable {X R : Type} [Reps X R] (S : Scope X)

structure Base (j : ℝ) (g : X → LabTen) : Prop
    extends S.Valid j, S.Master (high S.F.k) g where
  fast (a) : a ∈ S.F.dom → Price (high S.F.k) (S.σ a)
  centered (a) : a ∈ S.F.dom → Centered (g a)
  lapse : S.Item (high S.F.k) (fun a => lapse (g a) - 1)
  conn : S.Item (high S.F.k) (fun a => centerConn (g a))

structure Input (j v : ℝ) (f : X → LabTen) (p : X → WallTen) (c : X → Ch) : Prop where
  lyric : S.Lyric 0 j 2 v f
  hymn : S.Hymn v p
  notch : S.Notch v c
  symm (a) : a ∈ S.F.dom → ∀ t y, y ∈ punctured → (c a t y).IsSymm
  even (a) : a ∈ S.F.dom → ∀ t y, y ∈ punctured → EvenAt (c a t) y

/-- Compatibility up to price e. In `corner`, chop computed at
Minkowski; hence we also charge `lapse`. -/
structure Keys (e : ℝ) (g f : X → LabTen) (c : X → Ch) (a : X) : Prop where
  div (θ x) : x ∈ fieldSet 0 → Price e (pitch 3 (S.divB g f) a θ x)
  lapse (t y) : y ∈ punctured → Price e ((lapse (g a) - 1) • c a t y)
  corner (t y) : y ∈ punctured →
    Price e ((srad y)^2 • chop level (c a t) y -
      Truck.carry (S.Q a) (corner (S.Q a) (pitch 2 f a) t y))

structure Fed (j' v : ℝ) (g f : X → LabTen) (p : X → WallTen)
    (c : X → Ch) (h : X → LabTen) : Prop where
  hold : S.Hold 0 j' 0 (v - loss S.F.k) g h
  mom (a) : a ∈ S.F.dom → S.dmom g h a = p a
  corner (a) : a ∈ S.F.dom → ∀ t, ∃ C, ∀ y ∈ punctured,
    Truck.up (S.Q a) (corner (S.Q a) (h a) t y) = c a t y + C
  error (a) : a ∈ S.F.dom → ∀ {e}, Keys S e g f c a →
    ∀ θ x, x ∈ fieldSet 0 → Price (e - loss S.F.k) (pitch 2 (S.linRes g h - f) a θ x)

/-- Approximate stationarity and spherical symmetry. -/
def RadialDiff (q : ℝ) (u : LabTen) : Prop :=
  ∀ θ θ' t (M : KMat 3 3), Mᵀ * M = 1 → ∀ x ∈ fieldSet 0,
    Price q (u θ x - (ADS.Collar.border M)ᵀ *
      u θ' (ktx t (M *ᵥ space x)) * ADS.Collar.border M)

/-- Area-gauge mass mode and change of central lapse L by `l`, in cabin coordinates. -/
def Jhead (L l : K) (y : KV 4) : KMat 4 4 :=
  (2 / (ftn * srad y)) •
    (L^2 • Matrix.vecMulVec dt dt + Matrix.vecMulVec (dr y) (dr y)) -
    (2 * L * l) • Matrix.vecMulVec dt dt

structure Started (g h : X → LabTen) (l : X → K → K) : Prop where
  hold : S.Hold 0 12.125 1 0 g h
  bell : S.Bell 0 l
  drive : S.Hymn (low S.F.k) (S.dDrive h)
  mom (a) : a ∈ S.F.dom → S.dmom g h a = 0
  eq (a) : a ∈ S.F.dom → ∀ θ x, x ∈ fieldSet 0 → S.linRes g h a θ x = 0
  radial (a) : a ∈ S.F.dom → RadialDiff (low S.F.k) (pitch 1 h a)
  expansion (a) : a ∈ S.F.dom → ∀ y ∈ punctured,
    let x := Kin.toLab ftn (S.Q a) y
    High 0 (xRat (S.F.strip a) 12.125 x) → Price (-loss S.F.k)
      ((rhoDisk x)⁻¹ • (Kin.inner ftn (S.Q a) (h a) y -
        Jhead (lapse (g a)) (l a (x 0)) y))

end

abbrev Feeder := ℝ → ℝ → Strip → Speed → KMat 3 3 → LabTen → LabTen → WallTen → Ch → LabTen
abbrev Starter := Strip → Speed → KMat 3 3 → LabTen → LabTen × (K → K)

def Feeds (A : Feeder) : Prop :=
  ∀ {X R : Type} [Reps X R] {S : Scope X} {j j' g v f p c},
    Base S j g → j < j' → j' ≤ 15 → Input S j v f p c →
    Fed S j' v g f p c
      (fun a => A j j' (S.F.strip a) (S.σ a) (S.Q a) (g a) (f a) (p a) (c a))

def Starts (A : Starter) : Prop :=
  ∀ {X R : Type} [Reps X R] {S : Scope X} {g}, Base S 12 g →
    let r := fun a => A (S.F.strip a) (S.σ a) (S.Q a) (g a)
    Started S g (fun a => (r a).1) (fun a => (r a).2)

def feed : Feeder := Classical.epsilon Feeds
def J : Starter := Classical.epsilon Starts

end Outer

open Outer

class OuterTheory [Request] [Design] [Block] [Loom] : Prop where
  feeds : Feeds feed
  starts : Starts J

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen
