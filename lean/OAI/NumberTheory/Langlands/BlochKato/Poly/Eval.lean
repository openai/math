module

public import OAI.NumberTheory.Langlands.BlochKato.Poly.Common
public import OAI.NumberTheory.Langlands.GlobalMap

/-!
# Equivariant evaluation with coefficient action
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Poly

open FRep

section

variable {k G H : Type} [Field k] [CharZero k] [TopologicalSpace k] [IsTopologicalRing k]
  [Group H] [Fintype H] [Group G] [TopologicalSpace G]
  {m : (X : FRep k G) → Submodule k X.H1} (hm : H1Functorial m)
  (X : FRep k (H × G))

lemma project_addBack_m (z) :
    hm.map (project X) (hm.map (addBack X) z) = z := by
  apply Subtype.ext
  rw [H1Functorial.map_val, H1Functorial.map_val]
  generalize z.val = v
  induction v using H1.inductionOn
  rw [Hom.pushH1_mkH1, Hom.pushH1_mkH1]
  congr 1
  rename_i c
  exact Z1.ext _ _ (fun g => project_addBack X (c g))

omit [CharZero k] [Fintype H] in
lemma act_addBack_m (h z) :
    hm.map (act X h) (hm.map (addBack X) z) = hm.map (addBack X) z := by
  apply Subtype.ext
  simp only [H1Functorial.map_val]
  generalize z.val = v
  induction v using H1.inductionOn
  rw [Hom.pushH1_mkH1, Hom.pushH1_mkH1]
  congr 1
  rename_i c
  exact Z1.ext _ _ (fun g => act_addBack X h (c g))

omit [CharZero k] in
lemma addBack_project_m (z) :
    hm.map (addBack X) (hm.map (project X) z) =
      (Fintype.card H : k)⁻¹ • ∑ h, hm.map (act X h) z := by
  apply Subtype.ext
  simp only [Submodule.coe_smul_of_tower, Submodule.coe_sum, H1Functorial.map_val]
  generalize z.val = v
  induction v using H1.inductionOn
  simp_rw [Hom.pushH1_mkH1]
  rw [← map_sum, ← map_smul]
  congr 1
  rename_i c
  apply Z1.ext
  intro g
  change addBack X (project X (c g)) = Z1.eval g ((Fintype.card H : k)⁻¹ • ∑ h, (act X h).pushZ1 c)
  rw [addBack_project, avg_apply, map_smul, map_sum]
  rfl

lemma addBack_project_fixed (z) (hz : ∀ h, hm.map (act X h) z = z) :
    hm.map (addBack X) (hm.map (project X) z) = z := by
  simp_rw [addBack_project_m, hz, Finset.sum_const, Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul k]
  rw [smul_smul, inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero), one_smul]

end

variable [PeriodRings]
  {F H : Type} [Field F] [NumberField F] [Group H]
  (p : ℕ) [Fact p.Prime]
  {k : Type} [Field k] [TopologicalSpace k] [IsTopologicalRing k] [Algebra ℚ_[p] k]
  (X : FRep k (H × AbsGal F))

variable {τ : FRep k (H × AbsGal F)} (hτ : (down τ).OpenKer)

abbrev ev :
    (down (τ.linHom X)).selmerOver p ∅ ≃ₗ[k]
      (down τ).ρ.IntertwiningMap ((down X).selmerTower p ∅) :=
  (selmerOver_functorial p ∅).congr (downLinHom X τ) ≪≫ₗ
    (down X).selmerEvalEquiv p ∅ hτ

def redirect : (down (τ.linHom X)).H1 →ₗ[k] ((down τ).linHom (down X)).Germ :=
  ((down τ).linHom (down X)).germH1 ∘ₗ
    Hom.pushH1 (downLinHom X τ).toIntertwiningMap

omit [PeriodRings] [NumberField F] in
lemma eval_carry (z : (down (τ.linHom X)).H1) (h t) :
    (down X).evalGerm hτ (redirect X
      ((act (τ.linHom X) h).pushH1 z)) (τ.ρ (h,1) t) =
    carry X h ((down X).evalGerm hτ (redirect X z) t) := by
  induction z using H1.inductionOn
  rename_i c
  simp only [redirect, LinearMap.comp_apply, Hom.pushH1_mkH1]
  rw [germH1_mkH1, germH1_mkH1, evalGerm_apply, evalGerm_apply,
    evalGermAt_germ, evalGermAt_germ, carry, postGerm_germ]
  congr 1
  funext g
  let f : τ →ₗ[k] X := c g
  change X.ρ (h,1) (f (τ.ρ _ (τ.ρ _ t))) = X.ρ (h,1) (f t)
  rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]
  rfl

lemma ev_left (z h t) :
    ev p X hτ ((selmerOver_functorial p ∅).map (act (τ.linHom X) h) z)
      (τ.ρ (h,1) t) = (tower p X).ρ (h,1) (ev p X hτ z t) := by
  apply Subtype.ext
  rw [tower_apply, joint_left]
  exact eval_carry X hτ z h t

lemma ev_right (z g t) :
    ev p X hτ z (τ.ρ (1,g) t) = (tower p X).ρ (1,g) (ev p X hτ z t) := by
  apply Subtype.ext
  rw [tower_apply, joint_right]
  exact congrArg Subtype.val ((ev p X hτ z).isIntertwining _ _ g t)

def evalMap :
    (part (τ.linHom X)).selmerOver p ∅ →ₗ[k] τ.ρ.IntertwiningMap (tower p X).ρ :=
  let L := (ev p X hτ).toLinearMap ∘ₗ
    (selmerOver_functorial p ∅).map (addBack (τ.linHom X))
  { toFun := fun z => ⟨(L z).toLinearMap, by
      rintro ⟨h,g⟩
      refine LinearMap.ext fun t => ?_
      let w := (selmerOver_functorial p ∅).map (addBack (τ.linHom X)) z
      have hw : (selmerOver_functorial p ∅).map (act (τ.linHom X) h) w = w :=
        act_addBack_m ..
      change ev p X hτ w (τ.ρ (h,g) t) = (tower p X).ρ (h,g) (ev p X hτ w t)
      rw [show (h,g) = (h,1) * (1,g) by simp, map_mul, map_mul, Module.End.mul_apply,
          Module.End.mul_apply, ← ev_right, ← ev_left, hw]⟩
    map_add' := fun z w => DFunLike.ext _ _ (fun t =>
      (DFunLike.congr_fun (L.map_add z w) t : _))
    map_smul' := fun a z => DFunLike.ext _ _ (fun t =>
      (DFunLike.congr_fun (map_smul L a z) t : _)) }

lemma evalMap_apply (z t) :
    evalMap p X hτ z t =
    ev p X hτ ((selmerOver_functorial p ∅).map (addBack (τ.linHom X)) z) t := rfl

lemma evalMap_bijective [Finite H] : Function.Bijective (evalMap p X hτ) := by
  let := Fintype.ofFinite H
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
  constructor
  · intro z w h
    have hinj := Function.LeftInverse.injective
      (project_addBack_m (selmerOver_functorial p ∅) (τ.linHom X))
    exact hinj ((ev p X hτ).injective (DFunLike.ext _ _ fun t =>
      (DFunLike.congr_fun h t : _)))
  · intro f
    let b : (down τ).ρ.IntertwiningMap ((down X).selmerTower p ∅) :=
      ⟨f.toLinearMap, fun g => LinearMap.ext fun t => Subtype.ext (by
        change (f (τ.ρ (1,g) t)).val = _
        rw [f.isIntertwining, tower_apply, joint_right]
        rfl)⟩
    obtain ⟨w,hw⟩ := (ev p X hτ).surjective b
    refine ⟨(selmerOver_functorial p ∅).map (project (τ.linHom X)) w,
      DFunLike.ext _ _ fun t => ?_⟩
    rw [evalMap_apply, addBack_project_fixed, hw]; rfl
    intro h
    refine (ev p X hτ).injective (DFunLike.ext _ _ fun x => ?_)
    have : x = τ.ρ (h,1) (τ.ρ (h,1)⁻¹ x) := by
      rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
    rw [this, ev_left, hw]
    exact (f.isIntertwining _ _ _ _).symm

end OAI.NumberTheory.Langlands.BlochKato.Poly
