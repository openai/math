module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.Vertical
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.PoleRemoval
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.AnalyticExponents

/-!
# Relative connection log at finite punctures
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

private lemma gauge_couple {c : ℂ} (hc : ev t.p.toRingHom c s.poly = 0)
    {a} (o : Over s t.p (fun z => c + q z) a)
    (ca : ∀ᶠ z in high, ContinuousAt a z) :
    Reg (fun z => t.localGauge c z * (q z •
        (conn V none).map (s.total.H.eval (a z)))) (t.exponent c * t.value c) := by
  obtain ⟨F,d,e⟩ := t.frob c hc _ o ca
  have r := t.reg c hc
  obtain ⟨diff,der⟩ := r.deriv
  have v := ((Reg.const (t.exponent c)).mul r).add ((Reg.const tau⁻¹).smul der)
  rw [smul_zero,add_zero] at v
  refine v.congr ?_
  change Over s t.p (chart (some c) ∘ q) a at o
  filter_upwards [o.der ca t.sound (fun z => (dq z).const_add c),high_nhds e,diff] with z w f k
  have eq := (((d z).mul k.hasDerivAt).congr_of_eventuallyEq f).unique w
  rw [f.self_of_nhds,mul_assoc,mul_assoc,← mul_add] at eq
  have x := (F z).mul_right_inj.mp eq
  rw [Matrix.smul_mul] at x
  apply smul_right_injective _ tau_ne
  dsimp only
  rw [smul_add,smul_inv_smul₀ tau_ne,x,Matrix.mul_smul, Matrix.mul_smul,smul_smul]

lemma couple (u : P.A[X]) {T : Matrix n n P.A[X]}
    (e : T.map s.ringMap = s.ringMap (u * s.poly) • conn V none)
    {c : ℂ} (hc : ev t.p.toRingHom c s.poly = 0) :
    t.value c * T.map (ev t.p.toRingHom c) =
      ev t.p.toRingHom c u • ev t.p.toRingHom c (derivative s.poly) •
        (t.exponent c * t.value c) := by
  obtain ⟨a,_,m,o⟩ := meridian t.line.ne V.toArithmeticSystem (some c)
  have v := (reg_germ (p := t.p.toRingHom) (c := c) u).smul
    ((reg_div hc).smul (t.gauge_couple hc o m.cont))
  refine ((t.reg c hc).mul (reg_germ_mat T)).unique (v.congr ?_)
  change Over s t.p (fun z => c + q z) a at o
  filter_upwards [o.num e] with z hz
  simp only [germ,hz,map_mul]
  rw [← Matrix.mul_smul, ← Matrix.mul_smul,smul_smul _ (q z),div_mul_cancel₀ _ (q_ne z),
    smul_smul]

include t in
lemma relative : Rep s (s.ringMap s.poly • conn V none) := by
  refine remove t.line (fun k hk T e => t.sat T ?_)
  intro c hc
  rw [smul_smul, ← map_mul] at e
  rw [t.couple _ e hc,map_pow,hc,zero_pow hk,zero_smul]

lemma relative_log :
    ∃ (N M B : Matrix n n P.A[X]),
      N.map s.ringMap = s.ringMap s.poly • conn V none ∧
      N = derivative s.poly • M + s.poly • B ∧
      ∀ c, ev t.p.toRingHom c s.poly = 0 →
        SemiconjBy (t.value c) (M.map (ev t.p.toRingHom c)) (t.exponent c) := by
  obtain ⟨N,e⟩ := t.relative
  obtain ⟨a,b,d⟩ := t.line.sep
  refine ⟨N,b • N,a • N,e,?_,?_⟩
  · rw [smul_smul,smul_smul, ← add_smul,mul_comm _ b,add_comm,mul_comm _ a,d,one_smul]
  intro c hc
  have bd := congrArg (ev t.p.toRingHom c) d
  rw [map_add,map_mul,hc,mul_zero,zero_add,map_mul,map_one] at bd
  unfold SemiconjBy
  rw [mat_map_smul,Matrix.mul_smul,t.couple 1 (by rw [one_mul,e]) hc,map_one,one_smul,
    smul_smul,bd,one_smul]
