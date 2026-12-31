module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hushing
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Veil
public import OAI.NumberTheory.Langlands.SinglePrimeIdele
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.Kernel
import OAI.NumberTheory.Langlands.ProductFormula

/-! Whole turns in splitter motion. -/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Bandstand
open Pulse LatticeModifications FundamentalCurve GlobalLanglandsGroup

variable {F : Type} [Field F] [NumberField F]
variable {B : Base} [B.Regular] [B.R.Grouping] [B.R.GroupingEval] [B.R.NeutralTensor]
variable {T : Tower B} [ScopeAPI T]
variable (g : Config F) (P : PlaceTower) (d : Donor T.K)
variable (h : d.p ∉ g.S₀)

@[expose]
noncomputable def stage (n : ℤ) : ℤ := (g.scope P d h).v.val.inertiaDeg ℚ * n

variable (hv : (g.scope P d h).v.val.ramIdx ℚ = 1)
include hv

lemma stage_motion (n : ℤ) : ∃ z, ZF.subtype T.K g.i z = d.F ^ stage g P d h n := by
  rw [← Config.frob_one_iff, map_zpow, ← g.scope_theta P d h, stage, zpow_mul,
    zpow_natCast, FieldSetup.Scope.theta, ← (g.scope P d h).v.order_arFrob hv, pow_orderOf_eq_one, one_zpow]


omit [ScopeAPI T] in
lemma stage_veiled [HasPicard T.K] [Picard T.K] [Hushing T] {S} (hd : d.p ∉ S)
    (n : ℤ) {z} (e : ZF.subtype T.K g.i z = d.F ^ stage g P d h n) :
    picard T.K g.i z / (IdeleClass.mk g.E (g.scope P d h).v.atom)^n ∈ veil g.E S := by
  let v := (g.scope P d h).v
  obtain ⟨a,_,ha⟩ := Hushing.single g P d h _ _ e
  have hv' : v.val.p ∉ S := by rw [v.property]; exact hd
  suffices IdeleClass.time g.E (picard T.K g.i z) =
      IdeleClass.time g.E ((IdeleClass.mk g.E v.atom)^n) by
    rw [← div_eq_one, ← map_div, ← ha, AbovePrime.atom, IdeleClass.mk_single, ← map_zpow,
      ← map_div] at this
    rw [← ha, AbovePrime.atom, IdeleClass.mk_single, ← map_zpow, ← map_div]
    exact single_mem_veil _ hv' _ this
  rw [Picard.time, map_zpow, IdeleClass.time_mk]
  change (ZF.subtype T.K g.i z).1 = _
  rw [e]
  apply Multiplicative.toAdd.injective
  simp [v.time_atom hv, stage, d.time]
  ring
open Filter

omit [ScopeAPI T] in
lemma stage_mono : StrictMono (stage g P d h) := by
  intro a b hab
  unfold stage
  rw [← (g.scope P d h).v.order_arFrob hv]
  exact mul_lt_mul_of_pos_left hab (by exact_mod_cast orderOf_pos _)

omit [ScopeAPI T] in
lemma stage_tendsto : Tendsto (stage g P d h) atTop atTop := by
  unfold stage
  rw [← (g.scope P d h).v.order_arFrob hv]
  exact tendsto_atTop_mono' _ (by
    filter_upwards [eventually_ge_atTop (0:ℤ)] with n hn
    exact le_mul_of_one_le_left hn (by exact_mod_cast orderOf_pos _)) tendsto_id

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Bandstand
