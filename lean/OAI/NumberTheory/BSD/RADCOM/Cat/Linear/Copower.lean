module
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Cols
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Length
public import OAI.NumberTheory.BSD.RADCOM.Cat.Linear.Tensor
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Tensor
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Plus

/-!
# Finite copowers in a linear Sheet
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet

open Module
open Ob Arr
variable {C : Sheet}
variable {K : Type*} [Field K] [C.Linear K]
variable {V W U : Type*} [AddCommGroup V] [AddCommGroup W] [AddCommGroup U]
  [Module K V] [Module K W] [Module K U]

/-- A linear family presents `X` as a finite copower of `R` by `V`. -/
def Copower {R X : C.Ob} (g : V →ₗ[K] R.Hom X) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (b : Basis ι K V) (s : C.Stack ι),
      s.total = X ∧ (∀ i, s.part i = R) ∧ ∀ i, (g (b i)).arr = s.inc i


namespace Copower

variable {R S X Y Z : C.Ob} {g : V →ₗ[K] R.Hom X} {h : W →ₗ[K] S.Hom Y}

theorem exists_gen (K V : Type*) [Field K] [C.Linear K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (R : C.Ob) :
    ∃ X, ∃ g : V →ₗ[K] R.Hom X, Copower g := by
  let b := finBasis K V
  let s := R.colsStack (Fin (finrank K V))
  let g := b.constr K (fun i ↦ (⟨_, s.inc_on i⟩ : R.Hom s.total))
  refine ⟨_, g, _, inferInstance, b, s, rfl, fun _ ↦ rfl, fun i ↦ ?_⟩
  dsimp only [g]
  rw [Basis.constr_basis]

theorem exists_single (R : C.Ob) (b : Basis Unit K V) :
    ∃ g : V →ₗ[K] R.Hom R, Copower g ∧ g (b ()) = 1 := by
  refine ⟨b.constr K (fun _ ↦ 1), ⟨_, inferInstance, b, .single R, rfl,
    fun _ ↦ rfl, fun i ↦ ?_⟩, b.constr_basis ..⟩
  rw [Basis.constr_basis]
  rfl

theorem rk [C.Length] (hg : Copower g) :
    X.rk = finrank K V * R.rk := by
  obtain ⟨ι, _, b, s, rfl, p, _⟩ := hg
  let := Fintype.ofFinite ι
  rw [finrank_eq_card_basis b, s.rk_total]
  simp [p]


theorem ext (hg : Copower g) {a b : C.Arr} (ha : a :ₒ X ⟶ Y) (hb : b :ₒ X ⟶ Y)
    (hab : ∀ v, a ⊚ (g v).arr = b ⊚ (g v).arr) : a = b := by
  obtain ⟨ι, _, v, s, rfl, _, t⟩ := hg
  exact s.inc_ext ha hb fun i ↦ by rw [← t, hab]

private def post (g : V →ₗ[K] R.Hom X) (a : X.Hom Y) : V →ₗ[K] R.Hom Y where
  toFun v := a.comp (g v)
  map_add' := by intros; apply Hom.ext; simp; rwₒ [comp_add]
  map_smul' := by intros; apply Hom.ext; simp; rwₒ [comp_smul]

private def pre (g : V →ₗ[K] R.Hom X) (a : S.Hom R) : V →ₗ[K] S.Hom X where
  toFun v := (g v).comp a
  map_add' := by intros; apply Hom.ext; simp; rwₒ [add_comp]
  map_smul' := by intros; apply Hom.ext; simp; rwₒ [smul_comp]


theorem desc (hg : Copower g) (t : V →ₗ[K] R.Hom Y) :
    ∃ a : C.Arr, (a :ₒ X ⟶ Y) ∧ ∀ v, a ⊚ (g v).arr = (t v).arr := by
  obtain ⟨ι, _, b, s, rfl, p, hs⟩ := hg
  let a : s.total.Hom Y := ⟨s.desc Y fun i ↦ (t (b i)).arr, by wt⟩
  refine ⟨a.arr, a.on, ?_⟩
  have : post g a = t := by
    refine b.ext fun i ↦ Hom.ext ?_
    change s.desc _ _ ⊚ (g (b i)).arr = _
    rw [hs, s.desc_inc]
    intro j; rw [p]; exact (t _).on
  exact fun v ↦ congrArg Hom.arr (DFunLike.congr_fun this v)

theorem desc_map (hg : Copower g) (h : W →ₗ[K] S.Hom Y)
    {d : C.Arr} (hd : d :ₒ R ⟶ S) (l : V →ₗ[K] W) :
    ∃ a : C.Arr, (a :ₒ X ⟶ Y) ∧ ∀ v, a ⊚ (g v).arr = (h (l v)).arr ⊚ d :=
  hg.desc ((pre h ⟨d, hd⟩).comp l)


theorem desc_iso (hg : Copower g) (hh : Copower h)
    {d : C.Arr} (hd : d :ₒ R ⟶ S) (id : d.Iso) (e : V ≃ₗ[K] W) :
    ∃ a : C.Arr, (a :ₒ X ⟶ Y) ∧ a.Iso ∧ ∀ v, a ⊚ (g v).arr = (h (e v)).arr ⊚ d := by
  obtain ⟨a, ha, ag⟩ := hg.desc_map h hd e.toLinearMap
  obtain ⟨b, hb, bh⟩ := hh.desc_map g (show d.inv :ₒ S ⟶ R from by wt) e.symm.toLinearMap
  simp only [LinearEquiv.coe_coe] at ag bh
  refine ⟨_, ha, ⟨mono_of_left_inv (g:=b) ?_, epi_of_right_inv (g:=b) ?_⟩, ag⟩
  · refine hg.ext (hb.comp ha) (by wt) fun v ↦ ?_
    rwₒ [comp_assoc, ag, ← comp_assoc, bh, e.symm_apply_apply, comp_assoc,
      id.inv_comp, comp_id, id_comp]
  · refine hh.ext (ha.comp hb) (by wt) fun w ↦ ?_
    rwₒ [comp_assoc, bh, ← comp_assoc, ag, e.apply_symm_apply, comp_assoc,
      id.comp_inv, comp_id, id_comp]

theorem im_le (hg : Copower g) {a : C.Arr} {D : C.Cut} (ha : a.src = X)
    (hD : ∀ v, (a ⊚ (g v).arr).im ≤ D) : a.im ≤ D := by
  obtain ⟨ι, _, b, s, rfl, _, p⟩ := hg
  rw [← map_full ha, ← s.box_full, s.map_box_le_iff]
  intro i
  simpa [p] using hD (b i)


theorem full_le (hg : Copower g) {D : C.Cut}
    (hD : ∀ v, (g v).arr.im ≤ D) : X.full ≤ D := by
  rw [← X.im_id]
  exact hg.im_le rfl fun v ↦ by rwₒ [id_comp]; exact hD v

section
open scoped TensorProduct
variable [C.Tensor] [C.Compatible K]

private def tensorGen (g : V →ₗ[K] R.Hom X) (h : W →ₗ[K] S.Hom Y) :
    V →ₗ[K] W →ₗ[K] (R * S).Hom (X * Y) where
  toFun v := {
    toFun := fun w ↦ ⟨(g v).arr * (h w).arr, by wt⟩
    map_add' := by intros; apply Hom.ext; simp; rwₒ [mul_add_arr]
    map_smul' := by intros; apply Hom.ext; simp; rw [mul_smul_arr] }
  map_add' := by intros; apply LinearMap.ext; intro; apply Hom.ext; simp; rwₒ [add_mul_arr]
  map_smul' := by intros; apply LinearMap.ext; intro; apply Hom.ext; simp; rw [smul_mul_arr]

theorem tensor (hg : Copower g) (hh : Copower h) :
    ∃ k : (V ⊗[K] W) →ₗ[K] (R * S).Hom (X * Y), Copower k ∧
      ∀ v w, (k (v ⊗ₜ w)).arr = (g v).arr * (h w).arr := by
  let k := TensorProduct.lift (tensorGen g h)
  have kp v w : (k (v ⊗ₜ w)).arr = (g v).arr * (h w).arr := by
    rw [TensorProduct.lift.tmul]
    rfl
  refine ⟨k, ?_, kp⟩

  obtain ⟨ι, _, b, s, rfl, p, t⟩ := hg
  obtain ⟨ι', _, b', s', rfl, p', t'⟩ := hh
  refine ⟨_, inferInstance, b.tensorProduct b', s.tensor s', rfl, fun _ ↦ by simp [p,p'], fun i ↦ ?_⟩
  rw [Basis.tensorProduct_apply', kp, t, t']
  rfl

end

section
variable [C.Tensor]
variable {P T : C.Ob} {k : U →ₗ[K] T.Hom Z}

theorem ext₂ (hg : Copower g) (hh : Copower h) {a b : C.Arr}
    (ha : a :ₒ X * Y ⟶ P) (hb : b :ₒ X * Y ⟶ P)
    (hab : ∀ v w, a ⊚ ((g v).arr * (h w).arr) = b ⊚ ((g v).arr * (h w).arr)) : a = b := by
  obtain ⟨ι, _, v, s, rfl, _, t⟩ := hg
  obtain ⟨ι', _, v', s', rfl, _, t'⟩ := hh
  exact (s.tensor s').inc_ext ha hb fun i ↦ by rw [Stack.tensor_inc, ← t, ← t', hab]

theorem ext₃ (hg : Copower g) (hh : Copower h) (hk : Copower k) {a b : C.Arr}
    (ha : a :ₒ X * Y * Z ⟶ P) (hb : b :ₒ X * Y * Z ⟶ P)
    (hab : ∀ v w u,
      a ⊚ ((g v).arr * (h w).arr * (k u).arr) = b ⊚ ((g v).arr * (h w).arr * (k u).arr)) :
    a = b := by
  obtain ⟨ι, _, v, s, rfl, _, t⟩ := hg
  obtain ⟨ι', _, v', s', rfl, _, t'⟩ := hh
  obtain ⟨ι'', _, v'', s'', rfl, _, t''⟩ := hk
  exact ((s.tensor s').tensor s'').inc_ext ha hb fun i ↦ by
    rw [Stack.tensor_inc, Stack.tensor_inc, ← t, ← t', ← t'', hab]

end
end Copower
end OAI.NumberTheory.BSD.RADCOM.Sheet
