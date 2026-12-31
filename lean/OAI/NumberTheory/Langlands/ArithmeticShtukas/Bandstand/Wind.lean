module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bandstand.Daybook
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bandstand.Winder

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Bandstand

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup Pulse _root_.Filter

variable {B : Base} [B.Regular] [B.R.Grouping] [B.R.GroupingEval] [B.R.NeutralTensor]
variable {T : Tower B} [HasPicard T.K] [Picard T.K] [Hushing T] [ScopeAPI T]
variable {F : Type} [Field F] [NumberField F] (g : Config F) {S : Finset Nat.Primes}
variable (P : PlaceTower) (d : Donor T.K) (h : d.p ∉ g.S₀)

omit [B.Regular] [B.R.Grouping] [B.R.GroupingEval] [B.R.NeutralTensor] [Hushing T] [ScopeAPI T] in
lemma ct_step (z : Dancer T g) : ct (step T g z) = beat T g z := by
  rw [ct, step, map_inv, Picard.time]
  exact neg_neg _

lemma wind (hd : d.p ∉ S) (hv : (g.scope P d h).v.val.ramIdx ℚ = 1)
    {a : T.Z} {x} (ha : rep T g a x) :
    ∃ s : ℤ → Dancer T g,
      Tendsto s atTop (lateBeat T g) ∧
      (∀ n, ZF.subtype T.K g.i (s n) = a * d.F ^ stage g P d h n) ∧
      ∀ n, IdeleClass.mk g.E ((g.scope P d h).v.atom ^ (-n) * x) /
        step T g (s n) ∈ veil g.E S := by
  choose z hz using stage_motion g P d h hv
  obtain ⟨b,rfl,e⟩ := ha
  let s n := b * z n
  have es n : ZF.subtype T.K g.i (s n) = _ :=
    (map_mul _ b (z n)).trans (congrArg (_ * ·) (hz n))
  refine ⟨s, tendsto_comap_iff.mpr ?_, es, ?_⟩
  · have hp : 0 < d.F.1.toAdd := by
      rw [d.time]; exact Real.log_pos (by exact_mod_cast d.p.prop.one_lt)
    have h₁ : Tendsto (fun n => (stage g P d h n : ℝ)) atTop atTop :=
      tendsto_intCast_atTop_atTop.comp (stage_tendsto g P d h hv)
    have h₂ := tendsto_atTop_add_const_left _ b.1.toAdd (h₁.atTop_mul_const hp)
    refine h₂.congr fun n => ?_
    change _ = (ZF.subtype T.K g.i (s n)).1.toAdd
    rw [es]
    simp
  · intro n
    dsimp only [s]
    rw [map_mul, map_zpow, e, zpow_neg, step, map_mul, div_eq_mul_inv, inv_inv, mul_assoc,
      inv_mul_cancel_left, mul_comm, ← div_eq_mul_inv]
    exact stage_veiled g P d h hv hd n (hz n)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Bandstand
