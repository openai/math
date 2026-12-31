module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Storm.Dock
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Storm.FloorBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.OutwardRough

/-!
# Comparison waves

`Gale`: a certificate supplying smooth supported energy-level
solutions for a wave and a comparison wave. These need not be
exact solutions of the wave equations without feedback; `smooth`
here is through every **ordinary** order. We control the errors
and the change. Cf. PRS III.G1. Use of this certificate only needs
coefficients, not their stabilization or chamber hypotheses.

`GaleAPI`: sufficient conditions for `Gale`. The hypotheses concern
two forward media, sharing divergence-form lower terms, and include
hypotheses for the associated backward transposed media. All the
perturbative geometry is in the hypotheses; the residual bounds in
the conclusion do *not* assume special source structure.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Storm

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Set WJ Ha Micro
open scoped Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

open Ultra

variable {I : Type} [Fintype I]

def divg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : V 4 → Fin 4 → E)
    (x : V 4) : E := ∑ i, pd i v x i

/-- Polynomial isotropic cost. -/
def Ballast (K P : Hy ℝ) {E : Type*} [NormedAddCommGroup E]
    (u : Hy (Ground E)) : Prop :=
  ∀ j : ℕ, u ≲g[Budget.poly 0 K, Ground.Iso j (Icc 0 P)] 1

/-- Effectively inverting `L` on input `f`. -/
structure Wake (K r P : Hy ℝ) (z : Hy ℂ) (R : Hy (V 4 → ℝ))
    (L : Hy (Ground (LC I ℝ))) (f u : Hy (Ground (I → ℂ))) : Prop
    extends Player r P z u where
  poly : Ballast K P f → Ballast K P u
  zn_le :
    zn (cell P) R u.uncurry ≲[Budget.subpow 0 K] dn (cell P) R f.uncurry
  short (g : Hy (Ground (Fin 4 → I → ℂ))) :
    Ev (g.Class 1 univ) → Ev (g.Per univ) → Ev (Twist P z g) →
      xn (cell P) R u.uncurry ≲[Budget.subpow 0 K]
        dn (cell P) R (R • (f.uncurry - divg g.uncurry)) + dn (cell P) R g.uncurry
  smooth : Ev (ContDiff ℝ (⊤ : ENat) (wcC L u - f).uncurry)
  sup (x : Hy (V 4)) : Ev (x ∈ cell P) →
    ‖(wcC L u - f).uncurry x‖ ≲[Budget.subpow 0 K] xn (cell P) R u.uncurry
  iso (j : ℕ) :
    wcC L u - f ≲g[Budget.subpow 0 K, Ground.Iso j (Icc 0 P)] xn (cell P) R u.uncurry

/-- Comparison solver. Only smooth inputs. No gauge completions needed. -/
def Gale (K r P : Hy ℝ) (z : Hy ℂ) (R : Hy (V 4 → ℝ))
    (L L₀ : Hy (Ground (LC I ℝ))) : Prop :=
  ∀ f : Hy (Ground (I → ℂ)), Player r P z f →
    ∃ u u₀ : Hy (Ground (I → ℂ)),
      Wake K r P z R L f u ∧
      Wake K r P z R L₀ f u₀ ∧
      ∀ d : Hy ℝ,
        (∀ x : Hy (V 4), Ev (x ∈ cell P ∧ sp x ∉ outer r) →
          R x * ‖(L.uncurry x).a - (L₀.uncurry x).a‖ ≲[Budget.subpow 0 K] d) →
        xn (cell P) R (u - u₀).uncurry ≲[Budget.subpow 0 K] d * dn (cell P) R f.uncurry

variable [DecidableEq I]

structure Active (r P : Hy ℝ) (q : Hy (DivLC I)) : Prop where
  nice : Ev (q.Nice P 2)
  ice (j : ℕ) : 1 ≤ j → Ev (Icicle false r P q.lc j 0)
  back (j : ℕ) : 1 ≤ j → j ≤ 40 → Ev (Icicle true r P q.back.lc j 0)

/-- Admissible wave for reference `ref`. -/
structure Upright (n : ℕ) (K r P : Hy ℝ) (R : Hy (V 4 → ℝ)) (ref q : Hy (DivLC I))
    : Prop extends Active r P q where
  forward : Harbor n K false r P ref.lc q.lc R
  backward : Harbor n K true r P ref.back.lc q.back.lc (R ∘ revT 0)
  smooth (j : ℕ) : Ev (q.lc.Class j univ)
  poly : Ballast K P q.lc

class GaleAPI : Prop where
  gale {I : Type} [Fintype I] [DecidableEq I]
    {n : ℕ} {K r P : Hy ℝ} {z : Hy ℂ} {R : Hy (V 4 → ℝ)}
    {ref q q₀ : Hy (DivLC I)} :
    Active r P ref → Upright n K r P R ref q → Upright n K r P R ref q₀ →
    (∀ x : Hy (V 4), Ev (sp x ∉ ball r) → 1 ≲[Budget.subpow n K] R x) →
    Ev (q.b = q₀.b) → Ev (q.c = q₀.c) →
    Ev (1 ≤ ‖z‖) → ‖z‖ ≲[Budget.poly 0 K] 1 →
    Gale K r P z R q.lc q₀.lc

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Storm
