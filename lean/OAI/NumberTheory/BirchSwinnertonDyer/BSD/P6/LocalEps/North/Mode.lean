module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.North.Hue
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.North.Weight
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Coord.Tone
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Ell

/-!
# A critical-mode frame
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.North

open Common Common.Hodge Module
open scoped BSD.ModuleTop

variable {p : Nat.Primes}

open Band

namespace Hue
variable (V : Hue p)

section
variable {F : Type} [NormedField F] [NormedAlgebra ℚ_[p] F] [IsUltrametricDist F]

structure Bright (w : F) : Prop where
  inj : Function.Injective (V.c.v w (core p))
  bij : Function.Bijective (V.c.v w (pt Band.c))

abbrev Vert (w : F) := V.c.coker w (core p)
abbrev Edge (w : F) := Basis (Fin 2) F (V.Vert w)

/-- Varying a, take the H¹ basis given by a vertical edge basis. -/
def high {w : F} (h : V.Bright w) (e : V.Edge w) (a : F) :
    Basis (Fin 2) F (V.c.cube a w).H1 :=
  e.map (LinearEquiv.ofBijective _ (V.c.proj_bijective h.bij a)).symm

lemma proj_high {w : F} (h : V.Bright w) (e : V.Edge w) (a : F) (i) :
    V.c.proj a w (V.high h e a i) = e i := by
  rw [high, Basis.map_apply]
  exact (LinearEquiv.ofBijective _ (V.c.proj_bijective h.bij a)).apply_symm_apply _

def send (w : F) (x : V.c.D (core p)) : V.Vert w :=
  V.c.qv _ _ (Box.tmul 1 x)

/-- A critical mode working at w for a finite set of natural shifts divisible
by the tame period. `v` lists the T^t translates of `x`. -/
structure Clear (x : Fin 2 → V.c.D (core p)) (T : Finset ℕ) (K : ℕ) (ε : ℝ)
    (w : F) extends V.Bright w where
  edge : V.Edge w
  eqn (i) : edge i = V.send w (x i)
  big : 1 ≤ ε * ‖ell p w‖
  det (t : ℕ) (ht : t ∈ T) (v : Fin 2 → V.c.D (core p))
      (hv : ∀ i, (v i).val = B.t p (core p) ^ t • (x i).val) :
    Near ε (edge.det (fun i => V.send w (v i)))
      (((p : F)^K * ell p w)^(2*t))

end
end Hue

/-- Critical-mode principle. -/
def HasMode (p : Nat.Primes) : Prop :=
  ∀ V : Hue p, V.c.Integral → ∀ (T : Finset ℕ), (∀ t ∈ T, tame p ∣ t) →
    ∀ ε s : ℝ, 0 < ε → ε < 1 → s < 1 →
      ∃ r, s < r ∧ r < 1 ∧ Solo p r ∧
        ∃ (K : ℕ) (x : Fin 2 → V.c.D (core p)),
          ∀ {F : Type} [NormedField F] [NormedAlgebra ℚ_[p] F]
            [IsUltrametricDist F] [CompleteSpace F] (w : F), ‖w‖ = r →
            Nonempty (V.Clear x T K ε w)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.North
