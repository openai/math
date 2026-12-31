module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Radiation.CovRadiation
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.CloseRaw
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.HalfRaySolve
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.FirstLPExtension
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Roll.Bounds
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Mass.CohBox

/-!
# Statistical metric: formulas and specs

This is [V] D4–5: from the radiation law,
through estimates for all components of the statistical wave needed
for mass cancellation and assembly in D6–7.

* Formulas for a `Script` (as in `First.Close.Raw`). Lowercase letters
  typically denote tensors (Wick coefficients); suffix `1` on a cubic
  picks the first-chaos term. Uppercase letters typically denote
  realizations. `p` is the adaptive input. J is the noise label set.
* Specs: given `Data`, we aim to prove `HS` and `Win` (the latter for
  most noises), plus some stability.

## Formulas
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Stat

set_option autoImplicit false

section

/-- Ingredients. `M` is the coherent mass of D6;
`total` includes cap principal part. -/
structure Scene (J : Type) where
  c : Cell
  F : Radiation J
  M : MOp
  total : MOp

/-- Price D of D5. -/
def Dexp : ℝ := -1 + 3e-10

variable [Trial]

/-- Dyads used in high-pass solution. -/
def highSet : Finset ℕ := Finset.Ioc (cut 0.46) (cut 2)

/-- Cutoff just below hard, to select metric insertion bands. -/
def lowI : MOp := DSS.loPass (freq ^ Iexp)

/-- Base through 0.39. -/
def outer (p : Inlet) : Met := baseAt 0.39 p

/-- Perturbed operator on left-hand side. -/
def Lw (g w : Met) : MOp := Tay.Lop g g + (2:ℝ) • Tay.Qop g w

/-- Solution for an error on left-hand side (thus includes negative sign). -/
def solveW (g w : Met) : MOp :=
  - pert steps (raySolve g) ((2:ℝ) • Tay.Qop g w)

namespace Scene

open Classical
variable {J : Type} [Fintype J]
variable (s : Scene J) (p : Inlet) (x : J → ℝ)

abbrev g : Met := s.c.g
abbrev L : MOp := Tay.Lop s.g s.g
abbrev Q : Met →ₗ[ℝ] MOp := Tay.Qop s.g
abbrev T := Tay.Top s.g

/-- Hard wave. -/
def A : Met := ∑ j, x j • s.F.A p j

/-- Reference; set the adaptive input to zero, normalize at hard. -/
def shadow : Met := freq • s.A 0 x

/-- Quadratic forcing. -/
def y (i j : J) : Met := Qw s.g (base p) (s.F.A p i) (s.F.A p j)

/-- Quadratic solution coefficients. -/
def zk (k : ℕ) (i j : J) : Met :=
  solveW s.g (outer p) (DSS.dyPass k (s.y p i j))

def z (i j : J) : Met := ∑ k ∈ highSet, s.zk p k i j

def Zk (k : ℕ) : Met := ∑ ij : J × J, wick2 x ij • s.zk p k ij.1 ij.2

/-- Quadratic solution (high-pass; low frequencies of forcing go to residual). -/
def Z : Met := ∑ k ∈ highSet, s.Zk p x k

def zplus (i j : J) : Met := s.z p i j - lowI (s.z p i j)

def r : Met := lowI (s.Z p x)

def rStar : Met := DSS.loPass (freq ^ (0.56:ℝ)) (s.r p x)

/-- Cubic correction due to insertion. -/
def h (i j k : J) : Met :=
  s.F.B p i (lowI (s.z p j k))

def h1 (j : J) : Met := (2:ℝ) • ∑ i, s.h p i i j

/-- The wave due to inserting `r`, given here in Wick form. -/
def H : Met :=
  (∑ t, wick3 x t • s.h p t.1 t.2.1 t.2.2) + (∑ i, x i • s.h1 p i)

/-- Remaining cubic forcing. -/
def src (i j k : J) : Met :=
  s.T (s.F.A p i) (s.F.A p j) (s.F.A p k) +
    (2:ℝ) • s.Q (s.F.A p i) (s.zplus p j k)

def src1 (j : J) : Met :=
  (∑ i,
    ((3:ℝ) • s.T (s.F.A p i) (s.F.A p i) (s.F.A p j) +
      (4:ℝ) • s.Q (s.F.A p i) (s.zplus p i j))) - s.M (s.F.A p j)

/-- Remaining cubic solution. -/
def vk (k : ℕ) (i j l : J) : Met :=
  solveW s.g (outer p) (DSS.dyPass k (s.src p i j l))

def vk1 (k : ℕ) (j : J) : Met :=
  solveW s.g (outer p) (DSS.dyPass k (s.src1 p j))

def Vk (k : ℕ) : Met :=
  (∑ t, wick3 x t • s.vk p k t.1 t.2.1 t.2.2) + (∑ i, x i • s.vk1 p k i)

def V : Met := ∑ k ∈ highSet, s.Vk p x k

/-- Correction to H. -/
def W : Met :=
  solveW s.g (base p) ((2:ℝ) • s.Q (s.rStar p x) (s.H p x))

/-- The statistical wave. -/
def wave : Met :=
  s.A p x + s.Z p x + s.H p x + s.V p x + s.W p x

def script : Script where
  shadow := s.shadow x
  a p := s.A p x
  wave p := s.wave p x

end Scene

end

namespace Scene

/-! ## Specs -/

variable [Cut] [Run]
attribute [local instance] Run.curr

variable {J : ℋ Type} [∀ [Cur], Fintype J]

/-- Hypotheses at a fixed macro point sequence (also assume nonempty J). -/
structure Data (q : ℋ (Set Inlet)) (s : ℋ (Scene J)) : Prop where
  bg : Roll.Background s.c
  zero : ∀ [Cur], 0 ∈ q
  feed (p : ℋ (↥q)) : Feeds s.g p
  card : N.Bd 3 (Nat.cast (R := ℝ) (Fintype.card J))
  law : Radiation.Law s.c s.total q s.F
  mass : ∃ b : ℋ Mass.Box, Mass.Good b ∧ Mass.Represents b s.M
  total : ∃ b : ℋ Mass.Box, Mass.Good b ∧ Mass.Represents b s.total

/-- Effective frequency of a high dyad. For an actual standard frequency
exponent above 1 (empty band), can use any level in the indicated range. -/
structure Level (k : ℋ ℕ) (i : ℝ) : Prop where
  lo : 0.46 ≤ i
  hi : i ≤ 1
  cases' : N.Mag i (DSS.level k) ∨ ∃ i', 1 < i' ∧ N.Mag i' (DSS.level k)

/-- Some deterministic bounds on coefficient tensors (for D6–7;
Hilbert-Schmidt norms over any noise indices). -/
structure HS (s : ℋ (Scene J)) (p : ℋ Inlet) : Prop where
  A : Price 1 1 .sup (-1) (fun (_ : Unit) j (_ : Unit) => s.F.A p j)
  LA : Price 1 1 .sup 0 (fun (_ : Unit) j (_ : Unit) => s.L (s.F.A p j))
  h1 : Price 1 1 .slice (-2 - 0.5e-10)
    (fun (_ : Unit) j (_ : Unit) => s.h1 p j)
  Lh1 : Price 1 1 .slice (-1 - 0.5e-10)
    (fun (_ : Unit) j (_ : Unit) => s.L (s.h1 p j))
  zplus : Price Iexp 1 .slice (-1.99) (fun (_ : Unit) i j => s.zplus p i j)
  Lzplus : Price Iexp 1 .slice (-0.5) (fun (_ : Unit) i j =>
    s.L (s.zplus p i j) +
    (s.Q (s.F.A p i) (s.F.A p j) - lowI (s.Q (s.F.A p i) (s.F.A p j))))
  Lvk1 {k : ℋ ℕ} {i : ℝ} : Level k i →
    Price i i .slice Dexp (fun (_ : Unit) j (_ : Unit) => s.L (s.vk1 p k j))
  vk1_void {k : ℋ ℕ} {i : ℝ} : N.Mag i (DSS.level k) → 1 < i →
    ∀ e, Price 1 1 .slice e (fun (_ : Unit) j (_ : Unit) => s.vk1 p k j)

/-! ### Realization goals

Bounds on sizes (sometimes for each high dyad; `i` its level),
approximate equations (`Pass`), and outer pair claims (Q with A,
subtracting the deterministic trace).
-/

variable (s : ℋ (Scene J)) (x : ℋ (J → ℝ)) (p : ℋ Inlet)

structure WinA : Prop where
  shadow : Cost 0 1 .sup 0 (s.shadow x)
  match_a : ∃ e < (0 : ℝ), Cost 0 1 .sup e (freq • s.A p x - s.shadow x)
  A : Cost 1 1 .sup (-1) (s.A p x)
  LA : Cost 1 1 .sup 0 (s.L (s.A p x))
  eq_A : Pass s.g ((s.L + KOp s.g s.total (base p)) (s.A p x))

structure WinZ : Prop where
  Z {k : ℋ ℕ} {i : ℝ} : Level k i →
    Cost i i .sup (-1.5 - 0.5 * i) (s.Zk p x k)
  eq_Z : Pass s.g (Lw s.g (outer p) (s.Z p x) + Qw s.g (base p) (s.A p x) (s.A p x) +
    Red.G s.c + Red.dG s.c p.cell)

structure WinH : Prop where
  H : Cost 1 1 .sup (-1.73) (s.H p x)
  LH : Cost 1 1 .sup (-0.73) (s.L (s.H p x))
  eq_H : Pass s.g (Lw s.g (base p) (s.H p x) + (2:ℝ) • s.Q (s.r p x) (s.A p x))
  outer_H : Pass s.g (s.Q (s.A p x) (s.H p x) - ∑ j, s.Q (s.F.A p j) (s.h1 p j))

structure WinV : Prop where
  V {k : ℋ ℕ} {i : ℝ} : Level k i →
    Cost i i .sup (-1.5 + Dexp + 0.5 * i) (s.Vk p x k)
  LV {k : ℋ ℕ} {i : ℝ} : Level k i →
    Cost i i .sup (-1.5 + Dexp + 1.5 * i) (s.L (s.Vk p x k))
  eq_V : Pass s.g (Lw s.g (outer p) (s.V p x) +
    s.T (s.A p x) (s.A p x) (s.A p x) +
    (2:ℝ) • s.Q (s.A p x) (s.Z p x - s.r p x) - s.M (s.A p x))
  outer_V {k : ℋ ℕ} : Level k 1 →
    Pass s.g (s.Q (s.A p x) (s.Vk p x k) - ∑ j, s.Q (s.F.A p j) (s.vk1 p k j))

structure WinW : Prop where
  W : Cost 1 1 .sup (-1.62) (s.W p x)
  Wslice : Cost 1 1 .slice (-2.46) (s.W p x)
  LW : Cost 1 1 .slice (-1.46) (s.L (s.W p x))
  eq_W : Pass s.g (Lw s.g (base p) (s.W p x) + (2:ℝ) • s.Q (s.rStar p x) (s.H p x))

/-- Desired properties of a noise sample and adaptive input. -/
structure Win : Prop
    extends WinA s x p, WinZ s x p, WinH s x p, WinV s x p, WinW s x p where
  line : Spectrum.GoodLine N (spectrum s.c) (s.shadow x)

end Scene

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Stat
