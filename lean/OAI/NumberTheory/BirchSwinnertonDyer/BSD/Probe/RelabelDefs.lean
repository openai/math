module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ProbeCore
public import Mathlib.CategoryTheory.EqToHom
public import Mathlib.Algebra.Group.MinimalAxioms


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
open scoped NNReal ENNReal

universe u

namespace BSD.Probe

/-- A strict automorphism of the probes, with positive scale factor. -/
structure Relabel (P : Probe.{u}) where
  obj : Equiv.Perm P.C
  map {U V} : (U ⟶ V) ≃ (obj U ⟶ obj V)
  scale : ℝ≥0
  map_id (U) : map (𝟙 U) = 𝟙 _
  map_comp {U V W} (a : U ⟶ V) (b : V ⟶ W) : map (a ≫ b) = map a ≫ map b
  scale_pos : 0 < scale
  silent {U V} (a : U ⟶ V) : P.k.silent (map a) ↔ P.k.silent a
  loss {U V} (a : U ⟶ V) : P.loss (map a) = scale * P.loss a

namespace Relabel

attribute [simp] map_id map_comp silent loss

variable {P : Probe.{u}} (σ τ : P.Relabel) {U V W : P.C}

@[simp] theorem quiet (U) : P.k.quiet (σ.obj U) ↔ P.k.quiet U := by
  simpa only [map_id, Kit.quiet] using σ.silent (𝟙 U)

@[simp] theorem map_eqToHom (h : U = V) :
    σ.map (eqToHom h) = eqToHom (congrArg σ.obj h) := by
  subst h; exact σ.map_id _

theorem ext {σ τ : P.Relabel}
    (ho : ∀ U, σ.obj U = τ.obj U)
    (hm : ∀ ⦃U V⦄ (a : U ⟶ V),
      σ.map a = eqToHom (ho U) ≫ τ.map a ≫ eqToHom (ho V).symm)
    (hs : σ.scale = τ.scale) : σ = τ := by
  have ho' : σ.obj = τ.obj := Equiv.ext ho
  obtain ⟨_, _, _, _, _, _, _, _⟩ := σ
  obtain ⟨_, _, _, _, _, _, _, _⟩ := τ
  cases ho'
  cases hs
  congr
  exact funext fun _ => funext fun _ => Equiv.ext fun a => by simpa using hm a

theorem map_congr {σ τ : P.Relabel} (h : σ = τ) (a : U ⟶ V) :
    σ.map a = eqToHom (by rw [h]) ≫ τ.map a ≫ eqToHom (by rw [h]) := by
  subst h; simp

-- Expose functions of the identity and of a product at instances transparency.
abbrev idEquiv {A : Type*} : A ≃ A := ⟨fun x => x, fun x => x, fun _ => rfl, fun _ => rfl⟩
abbrev compEquiv {A B C : Type*} (f : B ≃ C) (g : A ≃ B) : A ≃ C :=
  ⟨fun x => f (g x), fun x => g.invFun (f.invFun x),
    (g.trans f).left_inv, (g.trans f).right_inv⟩

instance : One P.Relabel :=
  ⟨{ obj := idEquiv
     map := idEquiv
     scale := 1
     map_id := fun _ => rfl
     map_comp := fun _ _ => rfl
     scale_pos := one_pos
     silent := fun _ => Iff.rfl
     loss := fun _ => by rw [ENNReal.coe_one, one_mul]; rfl }⟩

instance : Mul P.Relabel :=
  ⟨fun σ τ =>
    { obj := compEquiv σ.obj τ.obj
      map := compEquiv σ.map τ.map
      scale := σ.scale * τ.scale
      map_id := fun _ => (congrArg σ.map (τ.map_id _)).trans (σ.map_id _)
      map_comp := fun _ _ => (congrArg σ.map (τ.map_comp _ _)).trans (σ.map_comp _ _)
      scale_pos := mul_pos σ.scale_pos τ.scale_pos
      silent := fun _ => (σ.silent _).trans (τ.silent _)
      loss := fun a => (σ.loss (τ.map a)).trans (by rw [τ.loss, ENNReal.coe_mul, mul_assoc]) }⟩


@[simp] theorem one_obj (U : P.C) : (1 : P.Relabel).obj U = U := rfl
@[simp] theorem one_map (a : U ⟶ V) : (1 : P.Relabel).map a = a := rfl
@[simp] theorem one_scale : (1 : P.Relabel).scale = 1 := rfl

theorem mul_obj (U : P.C) : (σ * τ).obj U = σ.obj (τ.obj U) := rfl
theorem mul_map (a : U ⟶ V) : (σ * τ).map a = σ.map (τ.map a) := rfl
theorem mul_scale : (σ * τ).scale = σ.scale * τ.scale := rfl

-- Transport of morphisms along object equalities.
def castHom {U' V' : P.C} (h : U' = U) (k : V' = V) : (U ⟶ V) ≃ (U' ⟶ V') where
  toFun a := eqToHom h ≫ a ≫ eqToHom k.symm
  invFun a := eqToHom h.symm ≫ a ≫ eqToHom k
  left_inv a := by simp
  right_inv a := by simp

@[simp] theorem castHom_id (h : V = U) : castHom h h (𝟙 U) = 𝟙 _ := by simp [castHom]

theorem castHom_comp {U' V' W' : P.C} (h : U' = U) (k : V' = V) (l : W' = W)
    (a : U ⟶ V) (b : V ⟶ W) :
    castHom h l (a ≫ b) = castHom h k a ≫ castHom k l b := by simp [castHom]

@[simp] theorem silent_castHom {U' V' : P.C} (h : U' = U) (k : V' = V) (a : U ⟶ V) :
    P.k.silent (castHom h k a) ↔ P.k.silent a := by cases h; cases k; simp [castHom]

@[simp] theorem loss_castHom {U' V' : P.C} (h : U' = U) (k : V' = V) (a : U ⟶ V) :
    P.loss (castHom h k a) = P.loss a := by cases h; cases k; simp [castHom]

instance : Inv P.Relabel :=
  ⟨fun σ =>
    { obj := σ.obj.symm
      map := (castHom (σ.obj.apply_symm_apply _) (σ.obj.apply_symm_apply _)).trans σ.map.symm
      scale := σ.scale⁻¹
      scale_pos := inv_pos.mpr σ.scale_pos
      map_id := by intro U; apply σ.map.injective; simp
      map_comp := by
        intro U V W a b
        apply σ.map.injective
        simp only [Equiv.trans_apply, Equiv.apply_symm_apply, map_comp]
        exact castHom_comp _ _ _ _ _
      silent := fun a => by rw [← σ.silent]; simp
      loss := by
        intro U V a
        let h := σ.obj.apply_symm_apply U
        let k := σ.obj.apply_symm_apply V
        have e := σ.loss (σ.map.symm (castHom h k a))
        simp only [Equiv.apply_symm_apply, loss_castHom] at e
        rw [e, ← mul_assoc, ← ENNReal.coe_mul, inv_mul_cancel₀ σ.scale_pos.ne',
          ENNReal.coe_one, one_mul]
        rfl }⟩

theorem inv_obj : (σ⁻¹).obj = σ.obj.symm := rfl
theorem inv_scale : (σ⁻¹).scale = σ.scale⁻¹ := rfl

theorem obj_inv_obj (U : P.C) : σ.obj ((σ⁻¹).obj U) = U := σ.obj.apply_symm_apply U
theorem inv_obj_obj (U : P.C) : (σ⁻¹).obj (σ.obj U) = U := σ.obj.symm_apply_apply U

theorem map_inv_map (a : U ⟶ V) :
    σ.map ((σ⁻¹).map a) = eqToHom (σ.obj_inv_obj U) ≫ a ≫ eqToHom (σ.obj_inv_obj V).symm :=
  σ.map.apply_symm_apply _

instance : Group P.Relabel :=
  .ofRightAxioms
    (fun _ _ _ => ext (fun _ => rfl)
      (by intros; simp only [eqToHom_refl, Category.comp_id, Category.id_comp]; rfl)
      (mul_assoc _ _ _))
    (fun _ => ext (fun _ => rfl)
      (by intros; simp only [eqToHom_refl, Category.comp_id, Category.id_comp]; rfl)
      (mul_one _))
    (fun σ => ext (fun U => σ.obj_inv_obj U) (fun _ _ a => σ.map_inv_map a)
      (mul_inv_cancel₀ σ.scale_pos.ne'))

theorem inv_map_map (a : U ⟶ V) :
    (σ⁻¹).map (σ.map a) = eqToHom (σ.inv_obj_obj U) ≫ a ≫ eqToHom (σ.inv_obj_obj V).symm :=
  map_congr (inv_mul_cancel σ) a

end Relabel
end BSD.Probe

end OAI.NumberTheory.BirchSwinnertonDyer
