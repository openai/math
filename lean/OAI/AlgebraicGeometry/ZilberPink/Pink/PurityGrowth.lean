module

import OAI.NumberTheory.Transcendence.Groups.Affine.Euclidean
import OAI.NumberTheory.Transcendence.Groups.RSys.Joint
public import OAI.AlgebraicGeometry.ZilberPink.Pink.UpperWeights
public import OAI.AlgebraicGeometry.ZilberPink.Pink.PurityCycle
public import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.WeightCondition
import OAI.AlgebraicGeometry.ZilberPink.Period.TensorPanels
import OAI.AlgebraicGeometry.ZilberPink.AdjointTensor.Instability
import OAI.NumberTheory.Transcendence.Groups.Hodge.Closed

/-!
# Purity implies weightCondition
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Period QGrp Filter _root_.Topology Arith.Local

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Purity

variable {n : Type} [Fintype n] [DecidableEq n]

lemma inherits {w : ℂˣ →* GL n ℂ} {G R : GL n ℂ} {z : ℂˣ} {j : ℤ} {u x : n → ℂ}
    (h : Tendsto (fun t => w t * G * (w t)⁻¹) drip (𝓝 (w z * R)))
    (l : Tendsto (fun t : ℂˣ => ((t:ℂ)^j) • ((w t).val *ᵥ x)) drip (𝓝 u))
    (e : ∀ t, (w t).val *ᵥ u = ((t:ℂ)^(-j)) • u) (fix : G.val *ᵥ x = x) :
    R.val *ᵥ u = ((z:ℂ)^j) • u := by
  have top : (w z * R).val *ᵥ u = u :=
    tendsto_nhds_unique (drip_mulVec h l) (l.congr fun t => by
      rw [mulVec_smul,mulVec_mulVec,← Units.val_mul,inv_mul_cancel_right,Units.val_mul,
        ← mulVec_mulVec,fix])
  have t := congrArg (fun v => (w z⁻¹).val *ᵥ v) top
  rwa [mulVec_mulVec, ← Units.val_mul, e,map_inv, inv_mul_cancel_left,
    Units.val_inv_eq_inv_val,_root_.inv_zpow,_root_.zpow_neg,inv_inv] at t

lemma dyad_fixes (e : TensorExpr) (g : GL n ℚ_[2]) (v : e.idx n → ℤ)
    (h : (e.eval g).val *ᵥ (Int.cast ∘ v) = Int.cast ∘ v) :
    (e.eval (dyad g)).val *ᵥ (Int.cast ∘ v) = Int.cast ∘ v := by
  rw [dyad, ← TensorExpr.map_eval]
  have c : stdEmb 2 ∘ Int.cast ∘ v = Int.cast ∘ v := funext (fun _ => map_intCast ..)
  rw [← c]
  ext i
  exact ((stdEmb 2).map_mulVec _ _ i).symm.trans (congrArg _ (congrFun h i))

theorem weightCondition {i : FI} {X : AffineSystem i} (pure : Purity X) : MumfordTate.WeightCondition X := by
  obtain ⟨D,ρ,w,W⟩ := pure
  intro s E fin h e v invar
  rw [pan_fiber]
  let x : e.idx X.n → ℂ := Int.cast ∘ v
  have rat : IsRationalPoint ℚ x := fun σ _ => funext (fun _ => map_intCast σ _)
  obtain ⟨a,ta⟩ := W.wt s
  let w' := e.eval.comp w
  have ta' : Tendsto (fun t => w' t * ((X.V.fiber s).eval e).action (t,t))
      drip (𝓝 (e.eval a)) :=
    ((e.regular_eval.continuous_euclidean.tendsto _).comp ta).congr fun t => by
      rw [Function.comp_apply,map_mul,MHS.eval_action]; rfl
  by_contra no
  obtain ⟨j,p,u,n,r,b,l⟩ := high_note w' (e.regular_eval.comp W.regular)
    (fun σ t => by rw [MonoidHom.comp_apply,MonoidHom.comp_apply,e.twist_eval,W.gal]) rat
    (fun ⟨_,t⟩ => no (in_weight _ w' ta' t))
  let R := e.eval.comp ρ.rep
  let clear := W.clearAt s E fin h
  have eigen {σ hσ z d} (g : Graded ρ w (dyad (X.V.tr s s (loop h σ hσ))) z d) :
      (R d).val *ᵥ u = ((z:ℂ)^j) • u := by
    refine inherits (G := e.eval (dyad (X.V.tr s s (loop h σ hσ)))) ?_ l b ?_
    · have t := (e.regular_eval.continuous_euclidean.tendsto _).comp g
      rw [map_mul] at t
      refine t.congr fun t => ?_
      rw [Function.comp_apply,map_mul,map_mul,map_inv]; rfl
    · exact dyad_fixes e _ _ (invar { σ with commutes' := hσ })
  obtain ⟨σ,hσ,z,ze,zbig⟩ := loud E
  obtain ⟨d,g⟩ := clear.graded σ hσ z ze
  have inf : ¬ IsOfFinOrder ((z:ℂ)^j) := by
    intro f
    have t := f.norm_eq_one
    rw [norm_zpow] at t
    exact (one_lt_zpow₀ zbig p).ne' t
  have gal (σ d) : R (D.gal σ d) = twist σ (R d) := by
    unfold R
    simp only [MonoidHom.comp_apply,e.twist_eval]
    exact congrArg e.eval (congrArg Subtype.val (ρ.gal σ d))
  obtain ⟨t,m,rt,gt,f⟩ := AdjointTensor.instability_theorem D W.red R
    (e.regular_eval.comp ρ.regular_rep) gal u r n ⟨d,_,inf,eigen g⟩
  obtain ⟨_,_,_,d',-,g',ne⟩ := clear.escape t ⟨m,rt,gt⟩
  exact ne (f d' ⟨_,eigen g'⟩)
