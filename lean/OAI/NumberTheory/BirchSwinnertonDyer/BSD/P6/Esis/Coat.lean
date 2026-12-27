module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Thews
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Book.Forms
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Y.Fleece.CuspWeights

/-!
# The differential of explicit reciprocity

Analytic construction over the complex numbers.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis

open BSD.Common BSD.Plate Garden Polar
open BSD.Modular.GF Filter
open scoped BSD.Common.Analytic

variable {D : ℕ} [Tall D] (c d : ℕ) (P Q : Tile D) (r : ℚ →+* ℂ)

namespace Y.Fleece

@[expose] public section

abbrev fst : Plane 0 →ₗ[ℝ] ℂ := LinearMap.fst ℝ ℂ (Fiber 0)
abbrev dz := Blade.of fst

lemma D_fst {f : ℂ → ℂ} {a} {x : Plane 0} (hf : HasDerivAt f a x.1) :
    (flat 0).D (Room ℂ) (fun y => f y.1) x = a • fst := by
  change (flat 0).D (Room ℂ) (f ∘ Prod.fst) x = _
  rw [Stage.D_room, ((hf.hasFDerivAt.restrictScalars ℝ).comp x
    (ContinuousLinearMap.fst ℝ ℂ (Fiber 0)).hasFDerivAt).fderiv]
  ext1 v
  change v.1 * a = a * v.1
  rw [mul_comm]

end

lemma dz_pull (γ : Mob) {x : Plane 0} (hx : 0 < x.1.im) :
    Blade.pull ((flat 0).D (flat 0) (move γ) x) dz =
      ((md γ x.1 ^ 2)⁻¹ : ℂ) • dz := by
  have m := mz_deriv (det_pos γ) hx
  rw [γ.prop,Int.cast_one,one_div] at m
  have e := (move_smoothAt γ hx).D_trans (Stage.smooth_linear fst _)
  rw [Stage.D_linear] at e
  rw [dz]
  erw [Blade.pull_of, ← e]
  exact (congrArg Blade.of (D_fst m)).trans (map_smul ..)

variable (M : Label D)

def weave : (flat 0).Form :=
  (fun x : Plane 0 => wool c d P Q M x.1) • (fun _ : Plane 0 => dz)

variable {x : Plane 0}

lemma weave_switch (γ : Mob) (hx : 0 < x.1.im) :
    (flat 0).pull (flat 0) (move γ) (weave c d P Q (tag γ M)) x = weave c d P Q M x := by
  rw [Stage.pull_apply]
  change Blade.pull _ (wool c d P Q (tag γ M) (mz γ x.1) • dz) = wool c d P Q M x.1 • dz
  rw [map_smul]
  erw [dz_pull γ hx, smul_smul]
  rw [wool_switch _ _ _ _ _ _ hx,mul_comm _ (wool ..),mul_inv_cancel_right₀
    (pow_ne_zero _ (md_ne (det_pos γ) hx))]

lemma weave_good (hx : 0 < x.1.im) :
    (flat 0).Good (weave c d P Q M) x ∧ (flat 0).d (weave c d P Q M) x = 0 := by
  have a := analytic_wool c d P Q M hx
  have s : (flat 0).SmoothAt (Room ℂ) (fun y => wool c d P Q M y.1) x :=
    (Stage.smooth_linear fst x).trans (Scene.holAt_salon_iff.mpr a).smooth
  refine ⟨(Stage.good_const dz).smul_fn s, ?_⟩
  rw [weave,(Stage.good_const dz).d_smul_fn s,Stage.d_const,Pi.zero_apply,smul_zero,
    add_zero,s.df_apply,← Stage.D_eq_dv,D_fst a.differentiableAt.hasDerivAt,map_smul,
    smul_mul_assoc, dz]
  erw [Blade.of_sq, smul_zero]

lemma exists_coat :
    ∃ ω : ((vine D 0).scene r).Form,
      (∀ x, ((vine D 0).scene r).Good ω x) ∧
      ((vine D 0).scene r).Deg 1 ω ∧
      ((vine D 0).scene r).d ω = 0 ∧
      ∀ M (x : Plane 0), 0 < x.1.im →
        (book D 0 r).pull M ω x = wool c d P Q M x.1 • dz := by
  let b := book D 0 r
  obtain ⟨ω,e⟩ := b.exists_form (weave c d P Q)
    (fun γ M _ hx => weave_switch _ _ _ _ M γ hx)
    (fun _ _ _ _ => rfl)
  have eq M (x : Plane 0) (hx : 0 < x.1.im) :
      (flat 0).Agree x (b.pull M ω) (weave c d P Q M) :=
    (near_high hx).mono (e M)
  have g : ∀ x, ((vine D 0).scene r).Good ω x :=
    b.good_iff.mpr (fun M x hx => (weave_good _ _ _ _ _ hx).1.congr (eq M x hx).symm)
  refine ⟨ω,g,b.deg_iff.mpr ?_, b.pull_ext ?_, ?_⟩
  · intro M x hx
    rw [e M x hx]
    change Blade.Deg 1 (wool c d P Q M x.1 • Blade.of fst)
    rw [← map_smul]
    exact Blade.deg_of _
  · intro M x hx
    rw [map_zero,b.pull_d M hx (g _),Stage.d_congr _ (eq M x hx)]
    exact (weave_good _ _ _ _ _ hx).2
  · exact e

end Y.Fleece

namespace Garden

open Y.Fleece

/-- A differential of explicit reciprocity. -/
public def coat : ((vine D 0).scene r).Form :=
  (exists_coat c d P Q r).choose

public lemma coat_good (x) : ((vine D 0).scene r).Good (coat c d P Q r) x :=
  (exists_coat c d P Q r).choose_spec.1 x

public lemma coat_deg : ((vine D 0).scene r).Deg 1 (coat c d P Q r) :=
  (exists_coat c d P Q r).choose_spec.2.1

public lemma coat_closed : ((vine D 0).scene r).d (coat c d P Q r) = 0 :=
  (exists_coat c d P Q r).choose_spec.2.2.1

public lemma coat_pull (M) (x : Plane 0) (hx : 0 < x.1.im) :
    (book D 0 r).pull M (coat c d P Q r) x =
      (rho * V c P M x.1 * V d Q M x.1 / D^2) • Blade.of (LinearMap.fst ℝ ℂ (Fiber 0)) :=
  (exists_coat c d P Q r).choose_spec.2.2.2 M x hx

end Garden
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis
