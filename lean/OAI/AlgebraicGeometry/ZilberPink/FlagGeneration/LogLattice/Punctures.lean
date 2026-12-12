module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.Integral
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.Frobenius

/-!
# Clearing at all punctures
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice
open Polynomial Matrix OAI.NumberTheory.Transcendence

open PeriodBounds MarkedSystems Coefficients

variable {E : IntermediateField ℚ ℂ} {ι n : Type} [FiniteDimensional ℚ E] [Finite ι]
  [DecidableEq n] [Fintype n] {P : Plain E ι}

open Filter _root_.Topology PurePeriod
open scoped Matrix.Norms.Operator

variable {s : P.Strip} {V : Coeff s.total.H n} {h : P.A[X]} {p : P.H.Pt}

omit [DecidableEq n] in
private lemma eventually_clear (c : ℂ) (M : ℂ → Matrix n n ℂ)
    (mer : ∃ N : ℕ, Ext (fun z => q z ^ N • M z))
    (other : ev p.toRingHom c h ≠ 0 → Ext M) :
    ∀ᶠ N : ℕ in atTop, Ext (fun z => germ p.toRingHom c z (h ^ N) • M z) := by
  by_cases hc : ev p.toRingHom c h = 0
  · obtain ⟨d,r⟩ := mer
    filter_upwards [eventually_ge_atTop d] with N hN
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hN
    refine ((reg_germ (p := p.toRingHom) (c := c) (h^k)).ext.smul
      (((reg_div hc).pow d).ext.smul r)).cong (.of_forall fun z => ?_)
    dsimp only
    rw [smul_smul ( _ ^ d), ← mul_pow, div_mul_cancel₀ _ (q_ne z), smul_smul,
      mul_comm, ← map_pow, ← map_mul, ← pow_add]
  exact .of_forall fun _ => (reg_germ _).ext.smul (other hc)

theorem clearing (l : Line p.toRingHom s.poly)
    {R : ℂ → Matrix n n ℂ} {D : ℂ → ℂ → GL n ℂ} (i : ∀ c, ev p.toRingHom c s.poly = 0 →
      Initial p V c (ev p.toRingHom c h) (R c) (D c)) :
    ∃ N : ℕ, Clearing p.toRingHom s.poly (h ^ N) D := by
  obtain ⟨N,ok⟩ := (l.finite.eventually_all.mpr fun c hc =>
    (eventually_clear _ _ (i c hc).mer (i c hc).ext).and
      (eventually_clear _ _ (i c hc).mer_inv (i c hc).ext_inv)).exists
  exact ⟨N,(fun c hc => (ok c hc).1),(fun c hc => (ok c hc).2)⟩
