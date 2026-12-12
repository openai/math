module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.Absolute
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.WeightBounds
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.DegreeAtInfinity
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.Deriv.Prod
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.FlatConnection

/-!
# Vertical connection and weight at infinity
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

private def D (δ : n → ℤ) : Matrix n n ℂ := diagonal (fun i => (δ i : ℂ))

private lemma d_weight (δ : n → ℤ) (z : ℂ) :
    HasDerivAt (fun w => (weight δ w).val) (-tau • (D δ * (weight δ z).val)) z := by
  let f w i := q w ^ (-δ i)
  have df : HasDerivAt f (fun i => -tau * ((δ i : ℂ) * f z i)) z := by
    refine hasDerivAt_pi.mpr fun i => ?_
    have := (hasDerivAt_zpow (-δ i) (q z) (.inl (q_ne z))).comp _ (dq z)
    rw [mul_mul_mul_comm, ← zpow_add_one₀ (q_ne _), sub_add_cancel,
      Int.cast_neg, neg_mul, mul_comm (δ i : ℂ), neg_mul, mul_assoc, ← neg_mul] at this
    exact this
  have der := (diagonalLinearMap n ℂ ℂ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt _ df
  simp only [weight_val, D,diagonal_mul_diagonal]
  have eq (v : n → ℂ) : -tau • diagonal v = diagonal (fun i => -tau * v i) := by
    ext
    simp only [Matrix.smul_apply,smul_eq_mul,diagonal_apply,mul_ite,mul_zero]
  rw [eq]
  exact der

private lemma regD (t : Stage V h δ) {a}
    (o : Over s t.p (chart none ∘ q) a) (ca : ∀ᶠ z in high, ContinuousAt a z) :
    Reg (fun z => ((weight δ z)⁻¹).val *
      ((q z)⁻¹ • (conn V none).map (s.total.H.eval (a z)) + D δ) *
      (weight δ z).val) 0 := by
  let U z := V.P (a z) * weight δ z
  obtain ⟨⟨_,r⟩,_,ri⟩ := t.ordinary _ o ca
  change Reg (fun z => (U z).val) _ at r
  change Reg (fun z => ((U z)⁻¹).val) _ at ri
  have v := (Reg.const (-tau)⁻¹).smul (ri.mul r.deriv.2)
  rw [mul_zero,smul_zero] at v
  have dx (z) : HasDerivAt (chart none ∘ q) (-tau * (q z)⁻¹) z := by
    have := (dq z).inv (q_ne z)
    rw [show -(tau * q z) / q z ^ 2 = -tau * (q z)⁻¹ by field_simp [q_ne]] at this
    exact this
  refine v.congr ?_
  filter_upwards [o.der ca t.sound dx] with z dz
  have e := dz.mul (d_weight δ z)
  change HasDerivAt (fun z => (U z).val) _ _ at e
  rw [mul_assoc, ← mul_add, mul_smul, Matrix.smul_mul, ← smul_add, ← add_mul] at e
  have left : ((U z)⁻¹).val * (V.P (a z)).val = ((weight δ z)⁻¹).val := by
    unfold U; rw [← Units.val_mul, _root_.mul_inv_rev,mul_assoc,inv_mul_cancel,mul_one]
  rw [e.deriv, ← mul_assoc,left,Matrix.mul_smul,inv_smul_smul₀ (neg_ne_zero.mpr tau_ne), ← mul_assoc]

private lemma lowered {u : ℂ → ℂ} (r : Reg u 0) : OrderBound u (-1) := by
  unfold OrderBound
  exact Reg.cancel (r.congr (.of_forall (fun z => by
    dsimp only; rw [smul_eq_mul, _root_.zpow_neg,zpow_one,mul_inv_cancel_left₀ (q_ne z)])))

private lemma unweight {f : ℂ → Matrix n n ℂ}
    (r : Reg (fun z => ((weight δ z)⁻¹).val * f z * (weight δ z).val) 0)
    (i j : n) : OrderBound (fun z => f z i j) (-1 + (δ i - δ j)) := by
  have x := lowered (r.entry i j)
  simpa only [OrderBound,zpow_add₀ (q_ne _),weight_shift,mul_assoc] using x

include y in
lemma vertical : bound δ (top δ (num none) s.poly) (s.poly.natDegree - 1) := by
  obtain ⟨a,_,m,o⟩ := meridian t.line.ne V.toArithmeticSystem none
  intro i j
  have v := (OrderBound.poly (f := s.poly) Deg.natural t.p.toRingHom).mul
    (unweight (regD t o m.cont) i j)
  refine ((v.mono (by omega)).congr ?_).degree t.line.inj
  filter_upwards [o.num (y.conn_eq none)] with z hz
  let φ := infinity t.p.toRingHom z
  change (num none).map φ = φ s.poly • _ at hz
  have dg : (weightDiag δ).map φ = D δ := by
    ext i j
    simp only [weightDiag,D,Matrix.map_apply,diagonal_apply]
    split
    · rw [map_intCast,map_intCast]
    · rw [map_zero]
  have Xeq : φ X = (q z)⁻¹ := eval₂_X ..
  symm
  change (top _ _ _).map φ i j = _
  rw [top, act_add,mat_map_smul,mat_map_smul,Xeq,hz,dg,
    smul_comm (q z)⁻¹, ← smul_add]
  rfl

omit [Finite ι] in
private lemma base_deg (a : ι) {f : P.A[X]} {d} (h : Deg f d) :
    Deg (P.lineD (some a) f) d := by
  intro k hk
  rw [P.lineD_some, coeff_polyD,h _ hk,map_zero]

include y in
lemma base_bound (a : ι) : bound δ (num (some a)) s.poly.natDegree := by
  have eq := t.commutate (some a) 0 (y.conn_eq none)
    (T := num (some a)) (by simpa using y.conn_eq (some a))
  rw [pow_zero,one_smul, zero_add, rate,Nat.cast_one,one_mul] at eq
  have : CharZero P.A := ⟨fun m n e => by
    have := congrArg t.p.toRingHom e
    rw [map_natCast,map_natCast] at this
    exact_mod_cast this⟩
  refine absolute_bound s.ne (vertical y) ?_ eq
  intro i j
  rw [rate,Nat.cast_one,one_mul]
  have h := vertical_bound Deg.natural (vertical y) i j
  exact ((Deg.natural (a := s.poly) |>.mul (base_deg a h)).sub
    ((base_deg a Deg.natural).mul h)).mono (by omega)
