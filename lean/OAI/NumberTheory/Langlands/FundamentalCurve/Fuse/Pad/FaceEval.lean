module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Fuse.Pad.Sheet
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.EvalAverage
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.WindowLattice
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.WindowSpTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SpecializationBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.EvalSubrank

/-!
# Face expansion at windows
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Fuse

open ArithmeticIntersections Arith Filter Topology
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ}
variable {p : Nat.Primes} {u v w : ℝ} {X Y Z : Box L}
variable {A B : Tape P L} {D E : Box L}

open Jet

namespace Pad

variable [Ambient R] (ha : Pad A)
include ha
variable (hb : Pad B)
include hb
local notation:max "Sh" => sheet A B
local notation:max "Q₀" => Q A B D
local notation:max "ep" => q A B D
local notation:max "J" => wall A B D
local notation:max "r₀" => m B D

variable {a b : ℝ}

local notation:max "s" => P.spec p
local notation:max "v₀" => P.place p
local notation:max "W" => P.reduce p a b
local notation:max "row" => Place.rgt (P.place p) a b
local notation:max "col" => Place.lft (P.place p) a b
local notation:max "loc" => Place.isLocal_reduce (P.place p) a b _

variable [CostsAPI]

local notation:max "Fg" => F A B D
local notation:max "Fw" => WF A B D p a b
local notation:max "S" => A.S
local notation:max "T" => B.T


open _root_.MeasureTheory

omit ha hb [CostsAPI] [Ambient R] in
private lemma average {m : ℝ} {C S₀ : R.C} {U : Sb (W C)} {V : Sb (W S₀)}
    (wt : (P.place p).weight = 1)
    (le : ∀ e : (P.place p).Eval, m * e.len U.obj ≤ e.len V.obj) :
    m * rk U ≤ rk V ∧
      (rk V = m * rk U → ∀ e : (P.place p).Eval, e.len V.obj = m * e.len U.obj) := by
  let f (e : (P.place p).Eval) := e.len V.obj - m * e.len U.obj
  have hf : Continuous f := (Place.Eval.continuous_len ..).sub
    (continuous_const.mul (Place.Eval.continuous_len ..))
  have nonneg (e) : 0 ≤ f e := sub_nonneg.mpr (le e)
  have int : (∫ e, f e ∂(P.place p).law) = rk V - m * rk U := by
    unfold f
    rw [integral_sub ((v₀).integrable_len _) (((v₀).integrable_len _).const_mul m),
      integral_const_mul, Place.integral_len _ ((loc).of_monic V.incl_monic),
      Place.integral_len _ ((loc).of_monic U.incl_monic), Place.len, Place.len, wt,
      div_one, div_one, rk_sb, rk_sb]
  refine ⟨sub_nonneg.mp (int ▸ integral_nonneg nonneg), ?_⟩
  intro eq e
  rw [eq, sub_self] at int
  by_contra! h
  exact (hf.integral_pos_of_hasCompactSupport_nonneg_nonzero
    (HasCompactSupport.of_compactSpace f) nonneg (sub_ne_zero.mpr h)).ne' int

lemma expansion (hab : a ≤ b) (X u) (hv : D.mass < v) (U) :
    r₀ * rk U ≤ rk (Fw X u v U) ∧
      (rk (Fw X u v U) = r₀ * rk U → ∀ e : (P.place p).Eval,
        e.len (Fw X u v U).obj = r₀ * e.len U.obj) := by
  refine average (ha.weight p) (fun e => ?_)
  have h := (CostsAPI.costs ha.toReady hb.toReady X u hv).window p e hab (r := 0) (V := ⊥)
    (fun _ _ _ _ _ _ => by rw [zero_mul]; exact e.len_nonneg _)
  exact h.expand U

lemma expandsW (hab : a ≤ b) (p : Nat.Primes) (X u) (hv : D.mass < v) :
    Expands r₀ (WF A B D p a b X u v) := by
  have bot : WF A B D p a b X u v ⊥ = ⊥ := by rw [WF,Place.rgt_bot, Mor.push_bot]
  have top : WF A B D p a b X u v ⊤ = ⊤ := by
    rw [WF,Place.rgt_top,Mor.push_top]
    exact ((ha.proj hb X u hv).win _ _ _).range
  refine ⟨bot,top,?_,?_,?_,fun U => (ha.expansion hb hab X u hv U).1⟩
  · intro U V
    unfold WF
    rw [Place.rgt_sup, Mor.push_sup]
  · rw [ExactAt, bot, rk_sb_bot, rk_sb_bot, mul_zero]
  · rw [ExactAt, top, rk_sb_top, rk_sb_top]
    unfold PrimePlaces.reduce
    rw [Place.deg_reduce, Place.deg_reduce, ← Bundle.rank_eq_rk, ← Bundle.rank_eq_rk,
      ha.rank hb X u hv, mul_left_comm]

lemma sp (hab : a ≤ b) {U} (ht : Tight A B D X u U) (hv : D.mass < v) :
    Fw X u v ((s).sp a b (S X u) U) =
      (s).sp a b (Q₀ X u v) (Fg X u v U) := by
  have := ha.good p
  apply eq_of_le_of_rk_ge
  · rw [WF, ← Specialization.sp_rgt, Sb.top_tensor]
    exact (s).push_sp_le _ _ (Sh X u v) (Q₀ X u v) _ le_rfl
  · refine le_trans ?_ ((ha.expandsW hb hab p X u hv).expand _)
    rw [Specialization.rk_sp, Specialization.rk_sp, ht hv, mul_left_comm]

lemma sp_tight (hab : a ≤ b) {U} (ht : Tight A B D X u U) :
    WTight A B D p a b X u ((s).sp a b (S X u) U) := by
  intro v hv
  have := ha.good p
  rw [ha.sp hb hab ht hv, Specialization.rk_sp, Specialization.rk_sp, ht hv, mul_left_comm]

end Pad

end OAI.NumberTheory.Langlands.FundamentalCurve.Fuse
