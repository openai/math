module

import Mathlib.Topology.Algebra.Group.Units
public import OAI.AlgebraicGeometry.ZilberPink.Pink.LieSubquotientGrade
public import OAI.AlgebraicGeometry.ZilberPink.Pink.RationalFiltration
import OAI.NumberTheory.Transcendence.Groups.Hodge.Action

/-!
# Reading high weight contributions
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix QGrp Hodge Filter Topology DirectSum

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : Type} [Fintype n] [DecidableEq n]

lemma drip_mulVec {f : ℂˣ → GL n ℂ} {v : ℂˣ → n → ℂ} {a b}
    (hf : Tendsto f drip (𝓝 a)) (hv : Tendsto v drip (𝓝 b)) :
    Tendsto (fun t => (f t).val *ᵥ v t) drip (𝓝 (a.val *ᵥ b)) :=
  have h : Continuous fun p : GL n ℂ × (n → ℂ) => p.1.val *ᵥ p.2 := by fun_prop
  (h.tendsto _).comp (hf.prodMk_nhds hv)

lemma in_weight (M : Groups.MHS n) (w : ℂˣ →* GL n ℂ)
    {a} (ha : Tendsto (fun t => w t * M.action (t,t)) drip (𝓝 a))
    {x y} (h : Tendsto (fun t => (w t).val *ᵥ x) drip (𝓝 y)) :
    x ∈ M.W 0 := by
  let k : Hodge (gl n) := {
    hom := (M.action.comp (invMonoidHom (α := SDel))).codRestrict _ (fun _ => trivial)
    regular := (M.regular_action.comp regular_inv).subtype_mk _ }
  have kM : k.Realizes M := by
    intro t; change M.action t = M.action t⁻¹⁻¹; rw [inv_inv]
  rw [kM.weight]
  suffices x ∈ FiltrationLimits.weight.step k.hue 0 by simpa only [FiltrationLimits.weight_step, neg_zero] using this
  refine FiltrationLimits.weight.detect k.hue ((drip_mulVec ha.inv h).congr (fun t => ?_))
  rw [mulVec_mulVec, ← Units.val_mul, _root_.mul_inv_rev, inv_mul_cancel_right,
    neg_zero,zpow_zero,one_smul, ← map_inv]
  rfl

namespace DeligneAction

variable (s : DeligneAction (n → ℂ))

omit [Fintype n] [DecidableEq n] in
lemma W_limit {x j} (hx : x ∈ s.W j) :
    ∃ y, Tendsto (fun t : ℂˣ => ((t:ℂ)^j) • s.act (t,t) x) drip (𝓝 y) := by
  simpa only [neg_neg] using FiltrationLimits.weight.tendsto s (d := -j) (x := x)
    (by rw [FiltrationLimits.weight_step,neg_neg]; exact hx)

omit [DecidableEq n] in
lemma top_limit {x} (hx : x ∉ s.W 0) :
    ∃ j : ℤ, 0 < j ∧ ∃ u ∈ s.band j, u ≠ 0 ∧ x-u ∈ s.W (j-1) ∧
      Tendsto (fun t : ℂˣ => ((t:ℂ)^j) • s.act (t,t) x) drip (𝓝 u) := by
  obtain ⟨l,hl⟩ := s.splits.topW
  let I := {j | x ∈ s.W j}
  have pos (j) (hj : x ∈ s.W j) : 0 < j :=
    lt_of_not_ge fun h => hx (s.splits.monoW h hj)
  let j := sInf I
  have b : BddBelow I := ⟨0,fun _ h => (pos _ h).le⟩
  have hj : x ∈ s.W j := Int.csInf_mem ⟨l,show x ∈ s.W l from hl.symm ▸ trivial⟩ b
  have hnot : x ∉ s.W (j-1) := fun e => not_le.mpr (sub_lt_self j zero_lt_one) (csInf_le b e)
  obtain ⟨u,hu,v,hv,eq⟩ := Submodule.mem_sup.mp ((s.band_sup j).ge hj)
  have vl : x-u ∈ s.W (j-1) := by rw [← eq,add_sub_cancel_left]; exact hv
  refine ⟨_,pos _ hj,u,hu,?_,vl,?_⟩
  · intro e; rw [e,sub_zero] at vl; exact hnot vl
  · obtain ⟨y,t⟩ := s.W_limit hv
    rw [← add_zero u, ← zero_smul ℂ y]
    refine (tendsto_const_nhds.add (drip_val.smul t)).congr (fun z => ?_)
    rw [← eq,map_add,smul_add,(s.mem_band ..).mp hu z,
      smul_smul, smul_smul, ← zpow_add₀ z.ne_zero]
    simp [zpow_sub₀ z.ne_zero,mul_div_cancel₀ _ z.ne_zero]

end DeligneAction

lemma high_note (w : ℂˣ →* GL n ℂ) (wr : Regular w)
    (wg : ∀ σ t, w (twist σ t) = twist σ (w t)) {x : n → ℂ}
    (rat : IsRationalPoint ℚ x) (pole : ¬ ∃ y, Tendsto (fun t => (w t).val *ᵥ x) drip (𝓝 y)) :
    ∃ j : ℤ, 0 < j ∧ ∃ u, u ≠ 0 ∧ IsRationalPoint ℚ u ∧
      (∀ t, (w t).val *ᵥ u = ((t:ℂ)^(-j)) • u) ∧
      Tendsto (fun t : ℂˣ => ((t:ℂ)^j) • ((w t).val *ᵥ x)) drip (𝓝 u) := by
  let k : Hodge (gl n) := {
    hom := (w.comp (MonoidHom.fst _ _)).codRestrict _ (fun _ => trivial)
    regular := (wr.comp regular_fst).subtype_mk _ }
  have kw : k.RationalW := k.rationalW (gl n).id (fun σ t => Subtype.ext (wg σ t))
  have h : x ∉ k.hue.W 0 := by
    intro hx
    obtain ⟨y,hy⟩ := k.hue.W_limit hx
    simp only [zpow_zero,one_smul] at hy
    exact pole ⟨y,hy⟩
  obtain ⟨j,p,u,hu,nu,v,t⟩ := k.hue.top_limit h
  have e (z) : (w z).val *ᵥ u = ((z:ℂ)^(-j)) • u := (k.hue.mem_band ..).mp hu z
  refine ⟨j,p,u,nu,?_,e,t⟩
  intro σ hσ
  have b : twist σ u ∈ k.hue.band j := by
    refine (k.hue.mem_band ..).mpr (fun z => ?_)
    obtain ⟨z,rfl⟩ := twist_surjective σ z
    change (w (twist σ z)).val *ᵥ _ = _
    rw [wg]
    change twist σ (w z).val *ᵥ _ = _
    rw [← twist_matrix_mulVec,e, twist_smul, twist_complex,map_zpow₀]; rfl
  refine sub_eq_zero.mp ((Submodule.disjoint_def.mp (k.hue.band_disjoint j)) _ (sub_mem b hu) ?_)
  have wv := kw (j-1) σ hσ v
  rw [twist_sub,rat σ hσ] at wv
  simpa using sub_mem v (show x - twist σ u ∈ k.hue.W (j-1) from wv)
