module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Quartic.Flat
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.ConDefs

/-!
# Correction of a rapid error in the inner Helmholtz equation

Specifications for V K3.3; theorem in Quartic.Optics.
`S` is the slow time domain, cylindrical extension `cyl S`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Quartic

set_option autoImplicit false
@[expose] public section
noncomputable section

open Corner

def cyl (S : Set ℝ) : Set Pt := {x | x 0 ∈ S}

/-- Rapid decay on the cylinder. -/
def IsRapid (G : Gauge) (S : Set ℝ) (f : ℋ W) : Prop :=
  ∀ n : ℕ, CB G (cyl S) (fun x => ((1 + rad x) ^ n)⁻¹) f

/-- Conic bounds. For nonzero k: polynomial growth bounds of
symbol type on dephased field in each of two caps; rapid decay
away from the two smaller caps (ε used small here). -/
def IsConic (S : Set ℝ) (d : X 3) (k ε : ℝ) (u : W) : Prop :=
  COn ⊤ u (cyl S) ∧
  (if k = 0 then
    ∃ n : ℕ, CN ordinary {x ∈ cyl S | 1 ≤ rad x} (fun x => rad x ^ n) u
  else
    (∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∃ n : ℕ,
      CN ordinary {x ∈ cyl S | 1 ≤ rad x ∧ len (dir x + σ • d) ≤ 1 / 4}
        (fun x => rad x ^ n)
        (fun x => cis (-k * σ * rad x) * u x)) ∧
    ∀ n : ℕ,
      CB ordinary {x ∈ cyl S | 1 ≤ rad x ∧ ε ≤ len (dir x + d) ∧ ε ≤ len (dir x - d)}
        (fun x => (rad x ^ n)⁻¹) u)

def StdRapid (S : Set ℝ) (f : W) : Prop := IsRapid ordinary S f

/-- Provisional field `u`, rapid error `f`, with bandlimited source. -/
structure ErrorData (G : Gauge) (S : Set ℝ) (d : X 3) (b k : ℝ)
    (u f : ℋ W) : Prop where
  rapid : IsRapid G S f
  rapid_ev : Ev (StdRapid S f)
  conic : ∀ ε : ℝ, b < ε → Ev (IsConic S d k ε u)
  source : HyperBand S d b k (hel4 k u + f)

def farSet (S : Set ℝ) : Set (ℝ × Pt) :=
  Set.Icc 0 1 ×ˢ {x ∈ cyl S | rad x = 1}

def ampBound (G : Gauge) (S : Set ℝ) (a : ℋ (ℝ × Pt → ℂ)) : Prop :=
  ∀ x : ℋ (ℝ × Pt), Ev (x ∈ farSet S) → G.Sym ⊤ a x (fun _ => 1) 1

def stdAmpBound (S : Set ℝ) (a : ℝ × Pt → ℂ) : Prop := ampBound ordinary S a
def StdBound (S : Set ℝ) (f : W) : Prop := CB ordinary (cyl S) (fun _ => 1) f

/-- Outgoing correction `helm4 k f` has smooth compactified amplitude
`a` (with outgoing phase and `1/r` extracted) and gives the desired
band after correction (`band`). For nonzero k, its expansion is supported
in the specified cap up to slack: full jet vanishes elsewhere at infinity. -/
structure Correction (G : Gauge) (S : Set ℝ) (d : X 3) (b k : ℝ)
    (u f : ℋ W) (a : ℋ (ℝ × Pt → ℂ)) : Prop where
  solved : Ev (∀ x ∈ cyl S, hel4 k (helm4 k f) x = f x)
  bd : CB G (cyl S) (fun _ => 1) (helm4 k f)
  bd_ev : Ev (StdBound S (helm4 k f))
  band : HyperBand S d b k (u + helm4 k f)
  amp : ampBound G S a
  amp_ev : Ev (stdAmpBound S a)
  eval : Ev (∀ x ∈ cyl S, 1 ≤ rad x →
    helm4 k f x =
      ((rad x)⁻¹ : ℝ) • (cis (-k * rad x) * a ((rad x)⁻¹, X.cons (x 0) (dir x))))
  flat : k ≠ 0 → ∀ ε : ℝ, b < ε →
    Ev (∀ x ∈ cyl S, rad x = 1 → ε ≤ len (dir x - d) →
      ∀ w, pds w a (0, x) = 0)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Quartic
