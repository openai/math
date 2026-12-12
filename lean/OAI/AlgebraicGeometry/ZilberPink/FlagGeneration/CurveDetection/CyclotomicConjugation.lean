module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.PeriodOperations
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.Degeneration
import OAI.AlgebraicGeometry.ZilberPink.Tangent.Conjugacy
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Cyclotomic conjugation in an extension

 Conjugation limit setup (including tr_pow,
coe convergence) adapted from Metric.Cyclo, modified to calculate
on meridian coinvariants rather than nilpotent logarithms.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix

namespace CyclotomicConjugation
open Filter _root_.Topology
open scoped Matrix.Norms.Elementwise

local notation "K" => ℚ_[2]

variable {n : Type} [DecidableEq n] [Fintype n]

private lemma tr_pow {H : Hall} (V : ArithmeticSystem 2 H n) (x r) (k : ℕ) :
    V.tr x x (r^k) = (V.tr x x r)^k :=
  let f : H.Route (H.loc x) (H.loc x) →* GL n K :=
    ⟨⟨V.tr x x,V.tr_refl _⟩,fun a b => V.tr_trans _ _ _ b a⟩
  map_pow f _ _

def Scale (c : K) (T M M' : Matrix n n K) : Prop :=
  ∃ k : ℕ → ℕ,
    Tendsto (fun i => (k i : K)) atTop (𝓝 c) ∧
    Tendsto (fun i => M'^(k i) * T) atTop (𝓝 (T * M))

section
variable [Tangent.Current] {H J : Hall} {x y : H.Pt}
  {E : Tangent.Edge H.A J.A}
  (a : MarkedRay J E x.toRingHom) (b : MarkedRay J E y.toRingHom) (r : H.Route x y)

lemma scales (V : ArithmeticSystem 2 J n) :
    Scale (J.chi 2 (a.up b r)).val (V.tr _ _ (a.up b r)).val
      (V.tr _ _ a.inertia)⁻¹.val (V.tr _ _ b.inertia)⁻¹.val := by
  obtain ⟨k,hk,ht⟩ := Tangent.Edge.conjugate_inertia 2 (J := J)
    a.runs b.runs r
  refine ⟨k,?_,?_⟩
  · unfold MarkedRay.up
    erw [Tangent.Edge.chi_up 2 _ _ r]
    refine ((continuous_subtype_val.tendsto _).comp hk).congr fun i => ?_
    exact map_natCast (algebraMap ℤ_[2] ℚ_[2]) (k i)
  let A := a.lift 1
  let B := b.lift 1
  let p := a.up b r
  let q : J.Route (J.loc B) (J.loc B) := p.symm.trans (a.inertia.trans p)
  let f := fun s => (V.tr B B s)⁻¹.val * (V.tr A B p).val
  have cont : Continuous f :=
    (((Units.continuous_val.comp continuous_inv).comp (V.continuous_tr B B)).mul
      continuous_const)
  have lim := (cont.tendsto q).comp
    (show Tendsto (fun i => b.inertia^(k i)) atTop (𝓝 q) from ht)
  have eq : f q = (V.tr A B p).val * (V.tr A A a.inertia)⁻¹.val := by
    change ((V.tr B B q)⁻¹ * V.tr A B p).val = (V.tr A B p * (V.tr A A a.inertia)⁻¹).val
    apply congrArg Units.val
    unfold q
    rw [V.tr_trans B A B,V.tr_trans A A B,V.tr_symm]
    group
  rw [eq] at lim
  refine lim.congr fun i => ?_
  rw [Function.comp_apply]
  unfold f
  rw [tr_pow,← inv_pow,Units.val_pow_eq_pow_val]

end

variable {m p : Type} [DecidableEq m] [Fintype m]

private lemma row (S : Matrix n n K) (L : Matrix p n K) (h : L * S = L)
    (U : Matrix n m K) (k : ℕ) :
    fromCols L (0 : Matrix p m K) * fromBlocks S U 0 (1 : Matrix m m K) ^ k =
      fromCols L ((k:K) • (L * U)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,← Matrix.mul_assoc,ih,fromCols_mul_fromBlocks,h,Matrix.mul_zero,add_zero,
      Matrix.mul_one,Nat.cast_succ,add_smul,one_smul,add_comm]

lemma Scale.row {c : K} (hc : c ≠ 0)
    {S S' A : Matrix n n K} {U U' B : Matrix n m K} {D : Matrix m m K}
    (sc : Scale c (fromBlocks A B 0 D)
      (fromBlocks S U 0 1) (fromBlocks S' U' 0 1))
    [Fintype p] {L L' : Matrix p n K} {V : Matrix p p K}
    (fix : L' * S' = L') (ar : L' * A = c • (V * L)) :
    V * (L * U) = L' * U' * D := by
  obtain ⟨k,hk,ht⟩ := sc
  let f := fun M : Matrix (n ⊕ m) (n ⊕ m) K =>
    (fromCols L' 0 * M).submatrix id Sum.inr
  have cont : Continuous f := by unfold f; fun_prop
  have eval : ∀ X Y, (fromCols X Y : Matrix p (n ⊕ m) K).submatrix id Sum.inr = Y :=
    fun _ _ => rfl
  have t := (cont.tendsto _).comp ht
  unfold f at t
  rw [← Matrix.mul_assoc,fromCols_mul_fromBlocks,fromCols_mul_fromBlocks,eval,
    Matrix.mul_one,Matrix.zero_mul,Matrix.zero_mul,add_zero,add_zero] at t
  have e : L' * A * U + L' * B = L' * B + c • (L' * U' * D) := by
    refine tendsto_nhds_unique t ?_
    refine (tendsto_const_nhds.add (hk.smul_const (L' * U' * D))).congr fun i => ?_
    rw [Function.comp_apply,← Matrix.mul_assoc,CyclotomicConjugation.row _ _ fix,
      fromCols_mul_fromBlocks,eval,Matrix.smul_mul]
  rw [ar,Matrix.smul_mul,Matrix.mul_assoc,add_comm] at e
  exact smul_right_injective _ hc (add_left_cancel e)
