module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.Absolute
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.PairingEquation
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.PoleRemoval
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.Resonance
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.Localization

/-!
# Normalized pairing on the finite line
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

namespace Stage

variable {s : P.Strip} {V : Coeff s.total.H n}
  {h : P.A[X]} {δ : n → ℤ} (t : Stage V h δ)

namespace Logarithmic

variable {t} {num : Option ι → Matrix n n P.A[X]} {M : Matrix n n P.A[X]}

variable (y : t.Logarithmic num M)
include y

private lemma pos {k : ℕ} {T : Matrix n n P.A[X]}
    (e : T.map s.ringMap = s.ringMap (s.poly ^ k) • V.J.val)
    {P' : P.A[X] →+* ℂ} (pg : P' s.poly = 0)
    (w : k ≠ 0 ∨ P' h = 0) :
    T.map P' = 0 := by
  by_contra ne
  rw [map_pow] at e
  have eq := congrArg (·.map P') (pos_rate y e)
  rw [rate_eval _ _ pg,act_add,Matrix.map_mul,Matrix.map_mul,transpose_map,
    y.residue P' pg,P.lineD_none,transpose_smul,Matrix.smul_mul,Matrix.mul_smul,
    ← smul_add, ← neg_smul,smul_comm] at eq
  obtain ⟨u,hu,v,hv,d⟩ := resonance_sum ne
    (smul_right_injective _ (t.line.dg P' pg) eq.symm)
  have hu' := spectrum_trans hu
  have := congrArg Complex.re d
  simp only [Complex.add_re,Complex.neg_re,Complex.natCast_re] at this
  have vpos := (y.spec.bound pg hv).1
  rcases w with kpos|ph
  · have : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero kpos
    linarith [(y.spec.bound pg hu').1]
  · linarith [(y.spec.clean P' pg ph u hu').2.1]

private lemma neg {k : ℕ} {T : Matrix n n P.A[X]}
    (e : T.map s.ringMap = s.ringMap (s.poly ^ k) •
      s.ringMap s.poly • (V.J⁻¹).val)
    {P' : P.A[X] →+* ℂ} (pg : P' s.poly = 0)
    (w : k ≠ 0 ∨ P' h ≠ 0) :
    T.map P' = 0 := by
  by_contra ne
  rw [map_pow,smul_smul, ← pow_succ] at e
  have eq := congrArg (·.map P') (inv_rate y e)
  rw [act_add,rate_eval _ _ pg,act_add,Matrix.map_mul,Matrix.map_mul,transpose_map,
    y.residue P' pg,P.lineD_none,transpose_smul,Matrix.smul_mul,Matrix.mul_smul,
    ← smul_add, smul_comm (↑(k+1 : ℕ) : ℂ)] at eq
  simp only [Matrix.map_zero, map_zero, ← sub_eq_add_neg, sub_eq_zero] at eq
  obtain ⟨u,hu,v,hv,d⟩ := resonance_sum ne
    (smul_right_injective _ (t.line.dg P' pg) eq)
  have hv' := spectrum_trans hv
  have := congrArg Complex.re d
  simp only [Complex.add_re,Complex.natCast_re,Nat.cast_add,Nat.cast_one,Complex.one_re] at this
  rcases w with kpos|ph
  · have : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr kpos
    linarith [(y.spec.bound pg hu).2,(y.spec.bound pg hv').2]
  · rw [y.spec.zero pg ph hu,y.spec.zero pg ph hv',Complex.zero_re] at this
    linarith

theorem pairing :
    ∃ Q : GL n P.A[X],
      V.J.val = s.ringMap h • Q.val.map s.ringMap ∧
      (Q⁻¹).val.map s.ringMap = s.ringMap h • (V.J⁻¹).val := by
  obtain ⟨A,e⟩ := remove t.line (fun _ hk _ a _ pg => pos y a pg (.inl hk))
  obtain ⟨Q,rfl⟩ := (t.line.divisor t.mon t.dvd).dvd_mat (M := A) (by
    rintro c hc
    have z : ev t.p.toRingHom c s.poly = 0 :=
      zero_dvd_iff.mp (hc ▸ map_dvd _ t.dvd)
    exact pos y (k := 0) (by simpa using e) z (.inr hc))
  rw [mat_map_smul] at e
  obtain ⟨B,b⟩ := remove t.line (fun _ hk _ a _ pg => neg y a pg (.inl hk))
  obtain ⟨R,d⟩ := t.line.dvd_mat (M := h • B) (by
    intro c hc
    rw [mat_map_smul]
    by_cases z : ev t.p.toRingHom c h = 0
    · rw [z,zero_smul]
    rw [neg y (k := 0) (by simpa using b) hc (.inr z),smul_zero])
  have r : R.map s.ringMap = s.ringMap h • (V.J⁻¹).val := by
    have eq := congrArg (·.map s.ringMap) d.symm
    rw [mat_map_smul,mat_map_smul,b,smul_comm (s.ringMap h)] at eq
    exact Matrix.ext fun i j => s.unit.mul_right_inj.mp (congrFun (congrFun eq i) j)
  have qr : Q * R = 1 := by
    apply act_inj s.ringMap_injective
    dsimp only
    rw [Matrix.map_mul,r,Matrix.mul_smul, ← Matrix.smul_mul,e]
    simp
  exact ⟨⟨Q,R,qr,mul_eq_one_comm.mp qr⟩,e.symm,r⟩
