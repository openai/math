module

public import OAI.NumberTheory.Langlands.MotionEval.Anchor
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Scope
public import OAI.NumberTheory.Langlands.ArtinContact
import OAI.NumberTheory.Langlands.DArtin
import OAI.NumberTheory.Langlands.FinPlace.UnramDisc

/-! Branch data of motions via inertia and Frobenius. -/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open FundamentalCurve Tower

variable [HaveStabCompat] {B : Base} [B.Valid]
  (T : Tower B) [T.Valid] [SecondCountableTopology T.K]
  [HasContact T.K] [ArtinContact T.K]
variable {F : Type} [Field F] [NumberField F]

omit [HaveStabCompat] in
private lemma ok (g : Config F) (v : FinPlace g.E) (h : v.p ∉ g.S₀) :
    v.inertia ℚ = ⊥ := by
  rw [← Subgroup.card_eq_one,v.card_inertia ℚ]
  exact v.ramIdx_off (g.good h).discE

lemma inertia_fixed [B.R.Grouping] [B.R.GroupingEval]
    (g : Config F) {p} (h : p ∉ g.S₀)
    (ω : MotionEval T.K p) (k : T.K) (hk : (1,k) ∈ ω.stab) :
    g.frob (1,k) = 1 := by
  rw [ω.stab_anchor] at hk
  have q := (ω.anchor.one_mem_DOn_artin _ _ (ω.anchor_sector g.split)
    (g.frob (1,k))).mp ⟨_, hk, rfl⟩
  rw [ok g _ (by rwa [B.p_sector])] at q
  exact q

theorem scopeAPI [B.R.Grouping] [B.R.GroupingEval] : ScopeAPI T where
  theta g P d h := by
    let v := (g.scope P d h).v.val
    have e : v.p = d.p := (g.scope P d h).v.property
    have hv : d.ω.anchor.place g.i = v := d.ω.anchor_sector g.split
    have q := (d.ω.anchor.pitchPoint_mem_DOn_artin g.split v hv 1 (g.frob d.F)).mp
      ⟨d.F,d.ω.stab_anchor ▸ d.mem,Prod.ext (by
        apply Multiplicative.toAdd.injective
        change d.F.1.toAdd = (1:ℤ) * logPrime v.p
        rw [d.time,e,Int.cast_one,one_mul]; rfl) rfl⟩
    rw [v.isFrobPow_iff,ok g v (by rwa [e]),zpow_neg,zpow_one,Subgroup.mem_bot,
      mul_inv_eq_one] at q
    exact q.symm

end OAI.NumberTheory.Langlands.ArithmeticShtukas
