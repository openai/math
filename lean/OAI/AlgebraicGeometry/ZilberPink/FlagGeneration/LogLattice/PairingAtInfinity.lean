module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.AnalyticExponents
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.Meridians
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.DegreeAtInfinity

/-!
# Pairing growth bounds at infinity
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

private lemma pair_growth {a}
    (o : Over s t.p (fun z => (q z)⁻¹) a) (ca : ∀ᶠ z in high, ContinuousAt a z)
    (i j : n) :
    OrderBound (fun z => s.total.H.eval (a z) (V.J.val i j)) (-δ i + -δ j) ∧
    OrderBound (fun z => s.total.H.eval (a z) ((V.J⁻¹).val i j)) (δ i + δ j) := by
  let U z := V.P (a z) * weight δ z
  let X z := weight δ z * GeneralLinearGroup.map (s.total.H.eval (a z)) V.J * weight δ z
  obtain ⟨u,v⟩ := t.ordinary _ o ca
  change Ext (fun z => (U z).val) at u
  change Ext (fun z => ((U z)⁻¹).val) at v
  have eq z : (U z).valᵀ * V.B.Q * (U z).val = V.c.val • (X z).val := by
    simp only [X,U, Units.val_mul, transpose_mul]
    rw [mul_assoc _ _ V.B.Q,mul_assoc, ← mul_assoc _ (V.P _).val, t.sound.pol,
      Matrix.smul_mul,Matrix.mul_smul,mul_assoc (weight δ z).val, weight_val, diagonal_transpose]
    rfl
  have ieq z :
      ((U z)⁻¹).val * V.B.Q⁻¹ * ((U z)⁻¹).valᵀ = V.c.val⁻¹ • ((X z)⁻¹).val := by
    let := V.c.invertible
    have det := (isUnit_iff_isUnit_det _).mp (X z).isUnit
    have iv := congrArg (·⁻¹) (eq z)
    rw [Matrix.mul_inv_rev,Matrix.mul_inv_rev, ← transpose_nonsing_inv,
      Matrix.inv_smul _ V.c.val det, ← mul_assoc] at iv
    simpa using iv
  have tr {f : ℂ → Matrix n n ℂ} (e : Ext f) : Ext (fun z => (f z)ᵀ) :=
    Ext.mat fun _ _ => e.entry _ _
  have r : Ext (fun z => (X z).val) :=
    ((Ext.const V.c.val⁻¹).smul (((tr u).mul (Ext.const V.B.Q)).mul u)).cong
      (.of_forall fun z => by simp only [eq, inv_smul_smul₀ V.c.ne_zero])
  have ri : Ext (fun z => ((X z)⁻¹).val) :=
    ((Ext.const V.c.val).smul ((v.mul (Ext.const V.B.Q⁻¹)).mul (tr v))).cong
      (.of_forall fun z => by simp only [ieq, smul_inv_smul₀ V.c.ne_zero])
  constructor
  · refine (r.entry i j).cong (.of_forall fun z => ?_)
    simp only [X,Units.val_mul,weight_val,mul_diagonal,diagonal_mul,zpow_add₀ (q_ne _)]
    rw [mul_right_comm]
    rfl
  · refine (ri.entry i j).cong (.of_forall fun z => ?_)
    dsimp only; unfold X
    rw [_root_.mul_inv_rev,_root_.mul_inv_rev, ← mul_assoc, Units.val_mul,Units.val_mul,
      weight_inv,mul_diagonal,diagonal_mul,zpow_add₀ (q_ne _), mul_right_comm]
    rfl

include t in
lemma pair_bounds (Q : GL n P.A[X])
    (e : V.J.val = s.ringMap h • Q.val.map s.ringMap)
    (r : (Q⁻¹).val.map s.ringMap = s.ringMap h • (V.J⁻¹).val)
    (i j : n) :
    Deg (Q.val i j) (- (h.natDegree : ℤ) - δ i - δ j) ∧
    Deg ((Q⁻¹).val i j) (h.natDegree + δ i + δ j) := by
  obtain ⟨a,_,m,o⟩ := meridian t.line.ne V.toArithmeticSystem none
  change Over s t.p (fun z => (q z)⁻¹) a at o
  obtain ⟨p,n⟩ := pair_growth t o m.cont i j
  have unit : IsUnit (s.ringMap h) := isUnit_of_dvd_unit (map_dvd _ t.dvd) s.unit
  constructor
  · refine (((OrderBound.inv_monic t.mon t.p.toRingHom).mul p).mono
        (by omega) |>.congr ?_).degree t.line.inj
    filter_upwards [o.eval] with z hz
    rw [infinity,ev_def,ev_def, ← hz, ← hz,e,Matrix.smul_apply,smul_eq_mul,
      map_mul, inv_mul_cancel_left₀ (unit.map _).ne_zero]
    rfl
  · refine (((OrderBound.poly (f := h) Deg.natural t.p.toRingHom).mul n).mono
        (by omega) |>.congr ?_).degree t.line.inj
    filter_upwards [o.eval] with z hz
    rw [infinity,ev_def,ev_def, ← hz, ← hz, ← map_mul]
    exact congrArg _ (congrFun (congrFun r i) j).symm
