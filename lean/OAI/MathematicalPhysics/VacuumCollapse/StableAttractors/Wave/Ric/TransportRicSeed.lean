module

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSafe
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Rules
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWeight
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.TransportRicFormula
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF.TransportSignDefs

/-!
# Massive models

Common definitions (`Seed`) for Riccati diagonalization.
Also basic estimates about the low-frequency mass.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Ric

set_option autoImplicit false

open scoped Accelerate FastAdditive FastMat

@[expose] public section
noncomputable section

open scoped Dominance
open Torus Ray PDO HF
open scoped Matrix.Norms.Elementwise

abbrev TSy (E : Type) := ℝ → Symb 3 E
abbrev TM (ι : Type) := TSy (EndMat ι)

def toWeyl {ι : Type} (x : TM ι) : TM ι := fun t => rebaseM (-(1/2)) (x t)

/-- First left-to-Weyl correction, i/2 times the mixed trace. -/
def J {ι : Type} [Fintype ι] (x : TM ι) : TM ι := fun t => rebaseTerm (-(1/2)) 1 (x t)

/-! ## Engineering a regularized symbol pair -/

/-- Seed for constructing Weyl symbols of the wave system and Riccati
graphs. Scalar-principal wave: think of `M=h²−g²`, `N=2ih`. Both here
and in constructing the wave symbols exactly, `g,h` are taken as primitives.
This helps achieve exact characteristic cancellation in the algebra. -/
structure Seed (ι : Type) where
  g : TSy ℝ    -- massive gap
  inv : TSy ℝ  -- (approximate) inverse of g
  h : TSy ℝ    -- shift dot ξ
  μ : TM ι      -- i μ: subprincipal in m
  ν : TM ι      -- subprincipal in n
  low : TM ι -- potential

variable {ι : Type}

namespace Seed
variable (s : Seed ι)

def root (e : Bool) : TSy ℝ := sign e • s.g - s.h

def speed : TSy ℝ := (-2:ℝ) • s.h

def invErr : TSy ℝ := 1 - s.g * s.inv

variable [DecidableEq ι]

def M : TM ι := fun t z =>
  ((s.h * s.h - s.g * s.g) t z) • (1 : EndMat ι)

def N : TM ι := fun t => skew (s.speed t)

def C (e : Bool) : TM ι := fun t => skew (s.root e t)

def rhs (e : Bool) : TM ι := fun t z =>
  s.μ t z - s.root e t z • s.ν t z +
    (dt (s.root e) t z - pois (s.h t) (s.root e t) z) • (1 : EndMat ι)

def B (e : Bool) : TM ι := fun t z =>
  (-sign e / 2 * s.inv t z) • s.rhs e t z

/-- Initial approximation: principal plus subprincipal. -/
def A0 (e : Bool) : TM ι := s.C e + s.B e

def L (e : Bool) : TM ι := fun t => skew (((2 * sign e) • s.g) t)
def Linv (e : Bool) : TM ι := fun t => skew (((-sign e / 2) • s.inv) t)

variable [Fintype ι]

-- Left-symbol models.

def lowM : TM ι := (Complex.I • s.μ - J s.M) + s.low
def lowN : TM ι := s.ν - J s.N
def ml : TM ι := s.M + s.lowM
def nl : TM ι := s.N + s.lowN

-- Weyl rebasing.

def m : TM ι := toWeyl s.ml
def n : TM ι := toWeyl s.nl
def R (A : TM ι) : TM ι := res s.m s.n A

/-- One correction. The linearization symbol on the residual
is multiplication by `L`, a scalar gap. -/
def step (e : Bool) (A : TM ι) : TM ι :=
  A - s.Linv e * s.R A

end Seed

/-! ## Raw seeds -/
section

def low (L : LinearEq ι) : TM ι :=
  fun t z => (Matrix.of ((L (event t z)).low none)).map Complex.ofReal

variable [DecidableEq ι]

def seed (R : ℝ) (L : LinearEq ι) : Seed ι :=
  ⟨gap R L, fun t z => (gap R L t z)⁻¹, shiftDot L,
   fun t => cplx (mu L t), fun t => cplx (nu L t), low L⟩

theorem seed_root (R : ℝ) (L : LinearEq ι) (e : Bool) : (seed R L).root e = p R L e := rfl

section
variable [Fintype ι]

def embed : Matrix ι ι ℝ →L[ℝ] EndMat ι :=
  Complex.ofRealCLM.toLinearMap.mapMatrix.toContinuousLinearMap

def realPart : EndMat ι →L[ℝ] Matrix ι ι ℝ :=
  Complex.reCLM.toLinearMap.mapMatrix.toContinuousLinearMap

theorem embed_one : embed 1 = (1 : EndMat ι) :=
  map_one (Complex.ofRealHom.mapMatrix (m := ι))

end

omit [DecidableEq ι] in
theorem denom (R) (L : LinearEq ι) (e t z) :
    (-2 * (p R L e t z + shiftDot L t z))⁻¹ = -sign e / 2 * (gap R L t z)⁻¹ := by
  rw [p, sub_add_cancel]
  cases e <;> simp [sign] <;> ring

theorem seed_B [Fintype ι] (R : ℝ) (L : LinearEq ι) (e : Bool) :
    (seed R L).B e = fun t => cplx (B R L e t) := by
  funext t z
  rw [Seed.B, Seed.rhs, seed_root]
  change _ = embed (B R L e t z)
  simp only [B, denom, map_smul, map_add, map_sub, embed_one]
  rfl

end

/-! ## The mass cutoff -/

open Gauge
variable {G : Gauge} {k : ℕ∞} {R : ℋ ℝ}
  {E α : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E α]
  {x : ℋ E} {c : ℋ (α → ℝ)} {v : ℋ (E → X 3)}

-- Off the support, use vanishing; on it, normalize the fiber safely and use smoothness.

private theorem mass_sym_aux {r b : ℋ ℝ} (hR : Ev (0 < R))
    (h : G.Sym k v x c r)
    (lo : Ev (len (v x) ≤ 2*R) → G.Dom r R ∧ G.Dom (R^2) b) :
    G.Sym k (fun y => mass R (v y)) x c b := by
  rcases Ev.or_iff.mp (Ev.all (lt_or_ge (2*R) (len (v x)))) with high | he
  · refine Sym.zero.congr ?_
    evt [high, hR, h.uc 0 (by simp)] with hi hp hc
    exact ((continuous_len.continuousAt.comp hc.continuousAt).eventually
      (lt_mem_nhds hi)).mono (fun _ => mass_high hp)
  obtain ⟨hr, hb⟩ := lo he
  have hs : G.Safe Set.univ (R⁻¹ • v x) := by
    refine (Safe.of_compact (isCompact_closedBall 0 2) ?_).univ
    evt [hR, he] with hp he
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp)]
    exact (inv_mul_le_iff₀ hp).mpr ((norm_le_len _).trans (he.trans (mul_comm _ _).le))
  have g : G.Sym k (fun y => R⁻¹ • v y) x c 1 :=
    ((Sym.const .refl).smul h).mono (by dominance only [hR, hr])
  have u := g.smooth (fun ξ _ => cAt_mass one_pos ξ) hs
  refine (((Sym.const hb).mul u).mono (by dominance only)).congr ?_
  evt [hR] with hp
  filter_upwards with y
  rw [mass, mass, len_smul, abs_of_pos (inv_pos.mpr hp), one_pow, one_mul, div_one, inv_mul_eq_div]

theorem dom_br {S b : ℋ ℝ} {ξ : ℋ (X 3)} (hs : G.Dom S b) (hξ : G.Dom (len ξ) b) :
    G.Dom (brR S ξ) b := by
  dominance only [hs, hξ, Ev.all (brR_le S ξ), Ev.all (brR_nonneg S ξ)]

theorem mass_sym (hR : Ev (0 < R)) (h : G.Sym k v x c (brR R (v x))) :
    G.Sym k (fun y => mass R (v y)) x c (brR R (v x)^2) := by
  refine mass_sym_aux hR h fun lo => ⟨dom_br .refl ?_, ?_⟩
  · dominance only [lo, Ev.all (len_nonneg (v x))]
  · dominance only [hR, Ev.all (le_brR R (v x))]

theorem mass_S (P : Plan 3) : P.S 2 1 (fun z => mass P.R z.2) := by
  refine ⟨Ev.all (fun _ _ _ => rfl), fun z => ?_⟩
  simp only [one_mul, Real.rpow_two]
  refine mass_sym (v := Prod.snd) (P.one_le_R.mono fun h => one_pos.trans_le h) ?_
  simpa only [one_mul, Real.rpow_one] using! P.s_freq.jet z

theorem mass_fixed {r : ℝ} (h : 0 < r) (q : Rates 3) (m : ℝ) :
    q.ord.S m 1 (fun z => mass r z.2) := by
  refine ⟨Ev.all (fun _ _ _ => rfl), fun z => ?_⟩
  have hv := q.ord.s_freq.jet z
  simp only [Real.rpow_one, one_mul] at hv ⊢
  refine mass_sym_aux (v := Prod.snd) (.all h) hv ?_
  intro lo
  change ordinary.Dom (brR 1 z.2) r ∧ ordinary.Dom (r^2) (brR 1 z.2 ^ m)
  have hs : ordinary.Dom (brR 1 z.2) 1 :=
    dom_br .refl (by dominance only [lo, Ev.all (len_nonneg z.2)])
  constructor
  · dominance only [hs, h]
  · dominance only [hs, h, Ev.all (le_brR 1 z.2)]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Ric
