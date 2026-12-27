module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Kunneth

@[expose] public noncomputable section

/-!
# Helpers for the `DG.Pair.Kunneth` property
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Pair

open Function
open scoped TensorProduct

variable {R : Type} [CommRing R] {A B C D : DG}
  [Module R A] [Module R B] [Module R C] [A.Linear R] [B.Linear R]
  {p : A.Pair B C} {k : ℤ}

/-- Pass from ordinary tensor lift to DG tensor lift. -/
theorem Bilinear.lift_eq (h : p.Bilinear R) :
    ⇑(TensorProduct.lift h.map) = ⇑(p.liftTensor h.balanced) := by
  funext z
  induction z with
  | tmul x y =>
    rw [TensorProduct.lift.tmul]
    exact (p.liftTensor_tmul _ x y).symm
  | add _ _ h h' => rw [map_add,h,h']; exact (map_add ..).symm

variable [C.Linear R]

theorem kunneth_iff_tensor (h : p.Bilinear R) :
    p.Kunneth R ↔ Bijective (TensorProduct.lift h.H.map) := by
  rw [h.H.lift_eq]
  exact ⟨fun k => k.bijective,fun b => ⟨h,b⟩⟩

namespace Kunneth

variable (h : p.Kunneth R)
include h

/-- The induced map of ordinary (mathlib) tensor products is bijective. -/
theorem bijective_tensor : Bijective (TensorProduct.lift h.bilinear.H.map) :=
  (kunneth_iff_tensor h.bilinear).mp h

/-! ## Induction -/

@[elab_as_elim]
theorem degree_induction {P : C.H → Prop} (z)
    (deg : ∀ i j x y, A.H.Deg i x → B.H.Deg j y → P (p.H x y))
    (add : ∀ z z', P z → P z' → P (z + z')) : P z := by
  obtain ⟨t,rfl⟩ := h.bijective.surjective z
  induction t using tensor.degree_induction with
  | deg i j x y hx hy => rw [liftTensor_tmul]; exact deg i j x y hx hy
  | add _ _ h h' => rw [map_add]; exact add _ _ h h'

@[elab_as_elim]
theorem induction {P : C.H → Prop} (z)
    (pair : ∀ x y, P (p.H x y))
    (add : ∀ z z', P z → P z' → P (z + z')) : P z :=
  h.degree_induction z (fun _ _ _ _ _ _ => pair _ _) add

@[elab_as_elim]
theorem deg_induction {P : C.H → Prop} {z} (hz : C.H.Deg k z)
    (deg : ∀ i j, i+j = k → ∀ x y, A.H.Deg i x → B.H.Deg j y → P (p.H x y))
    (add : ∀ z z', C.H.Deg k z → C.H.Deg k z' → P z → P z' → P (z + z')) : P z := by
  rw [← hz.eq]
  clear hz
  induction z using h.degree_induction with
  | deg i j x y hx hy =>
    rw [(p.H.deg hx hy).part]
    split
    · exact deg i j (by omega) x y hx hy
    · simpa using deg k 0 (add_zero _) 0 0 (deg_zero ..) (deg_zero ..)
  | add _ _ h h' => rw [map_add]; exact add _ _ (deg_part ..) (deg_part ..) h h'

theorem exists_sum (z : C.H) :
    ∃ (ι : Type) (_ : Fintype ι) (x : ι → A.H) (y : ι → B.H),
      ∑ i, p.H (x i) (y i) = z := by
  induction z using h.induction with
  | pair x y => exact ⟨Unit, inferInstance, fun _ => x, fun _ => y, by simp⟩
  | add _ _ h h' =>
    obtain ⟨ι, _, x, y, rfl⟩ := h
    obtain ⟨κ, _, u, v, rfl⟩ := h'
    exact ⟨ι ⊕ κ, inferInstance, Sum.elim x u, Sum.elim y v, by simp⟩

theorem exists_sum_deg {z} (hz : C.H.Deg k z) :
    ∃ (ι : Type) (_ : Fintype ι) (x : ι → A.H) (y : ι → B.H),
      ∑ i, p.H (x i) (y i) = z ∧
      ∀ i, ∃ j l, j+l = k ∧ A.H.Deg j (x i) ∧ B.H.Deg l (y i) := by
  refine h.deg_induction hz ?_ ?_
  · intro i j e x y hx hy
    exact ⟨Unit, inferInstance, fun _ => x, fun _ => y, by simp, fun _ => ⟨i,j,e,hx,hy⟩⟩
  · rintro _ _ _ _ ⟨ι, _, x, y, rfl,h⟩ ⟨κ, _, u, v, rfl,h'⟩
    exact ⟨ι ⊕ κ, inferInstance, Sum.elim x u, Sum.elim y v, by simp,
      fun | .inl i => h i | .inr i => h' i⟩

/-! ## Lifting -/

/-- The inverse of the canonical map. -/
def split : C.H.Hom (tensor R A.H B.H) :=
  (p.H.liftTensor h.bilinear.H.balanced).inverse₀ h.bijective

theorem linear_split : h.split.Linear R :=
  h.bilinear.H.linear_liftTensor.inverse h.bijective

@[simp] theorem split_pair (x y) : h.split (p.H x y) = tmul R _ _ x y := by
  rw [← liftTensor_tmul p.H h.bilinear.H.balanced]
  exact Hom.inverse_apply ..

theorem bijective_split : Bijective h.split :=
  bijective_iff_has_inverse.mpr ⟨_, Hom.apply_inverse _ h.bijective, Hom.inverse_apply _ _⟩

variable {M : Type*} [AddCommGroup M] [Module R M]

/-- Build a linear map on C.H from a bilinear map. -/
def lift (f : A.H →ₗ[R] B.H →ₗ[R] M) : C.H →ₗ[R] M :=
  (TensorProduct.lift f).comp h.linear_split.map

@[simp] theorem lift_pair (f : A.H →ₗ[R] B.H →ₗ[R] M) (x y) :
    h.lift f (p.H x y) = f x y := by
  change TensorProduct.lift f (h.split _) = _
  rw [split_pair]
  exact TensorProduct.lift.tmul ..

theorem lift_bijective (f : A.H →ₗ[R] B.H →ₗ[R] M) :
    Bijective (h.lift f) ↔ Bijective (TensorProduct.lift f) :=
  h.bijective_split.of_comp_iff _

end Kunneth

/-! ## Squares -/

section

variable {A' B' C' : DG}
  [Module R A'] [Module R B'] [Module R C'] [A'.Linear R] [B'.Linear R] [C'.Linear R]
  {p' : A'.Pair B' C'}
  {F : Type*} [FunLike F C.H C'.H] [AddMonoidHomClass F C.H C'.H]
  (u : A.H →ₗ[R] A'.H) (v : B.H →ₗ[R] B'.H) (w : F)

theorem Bilinear.square_tensor (hp : p.Bilinear R) (hp' : p'.Bilinear R)
    (e : ∀ x y, w (p.H x y) = p'.H (u x) (v y)) :
    w ∘ TensorProduct.lift hp.H.map = TensorProduct.lift hp'.H.map ∘ TensorProduct.map u v := by
  funext z
  dsimp only [Function.comp]
  induction z with
  | tmul => simp [e]
  | add _ _ h h' => simp [h,h']

theorem Kunneth.square (hp : p.Kunneth R) (hp' : p'.Bilinear R)
    (hu : Bijective u) (hv : Bijective v) (e : ∀ x y, w (p.H x y) = p'.H (u x) (v y)) :
    Bijective w ↔ p'.Kunneth R := by
  rw [kunneth_iff_tensor hp', ← hp.bijective_tensor.of_comp_iff,
    hp.bilinear.square_tensor u v w hp' e]
  exact (TensorProduct.map_bijective hu hv).of_comp_iff _

theorem kunneth_congr (hp : p.Bilinear R) (hp' : p'.Bilinear R)
    (hu : Bijective u) (hv : Bijective v) (hw : Bijective w)
    (e : ∀ x y, w (p.H x y) = p'.H (u x) (v y)) :
    p.Kunneth R ↔ p'.Kunneth R := by
  rw [kunneth_iff_tensor hp, kunneth_iff_tensor hp', ← hw.of_comp_iff',
    hp.square_tensor u v w hp' e]
  exact (TensorProduct.map_bijective hu hv).of_comp_iff _

theorem Kunneth.congr (hp : p.Kunneth R) (hp' : p'.Bilinear R)
    (hu : Bijective u) (hv : Bijective v) (hw : Bijective w)
    (e : ∀ x y, w (p.H x y) = p'.H (u x) (v y)) :
    p'.Kunneth R :=
  (hp.square u v w hp' hu hv e).mp hw

theorem Kunneth.congr' (hp' : p'.Kunneth R) (hp : p.Bilinear R)
    (hu : Bijective u) (hv : Bijective v) (hw : Bijective w)
    (e : ∀ x y, w (p.H x y) = p'.H (u x) (v y)) :
    p.Kunneth R :=
  (kunneth_congr u v w hp hp'.bilinear hu hv hw e).mpr hp'

theorem Kunneth.bijective_output (hp : p.Kunneth R) (hp' : p'.Kunneth R)
    (hu : Bijective u) (hv : Bijective v)
    (e : ∀ x y, w (p.H x y) = p'.H (u x) (v y)) :
    Bijective w :=
  (hp.square u v w hp'.bilinear hu hv e).mpr hp'

section DG

variable (f : A.Hom A') (g : B.Hom B') (l : C.Hom C')
    (hf : f.Linear R) (hg : g.Linear R) (qf : f.QI) (qg : g.QI)
include hf hg qf qg

theorem kunneth_congr_QI (hp : p.Bilinear R) (hp' : p'.Bilinear R)
    (ql : l.QI) (e : ∀ x y, l (p x y) = p' (f x) (g y)) :
    p.Kunneth R ↔ p'.Kunneth R := by
  apply kunneth_congr hf.H.map hg.H.map l.H hp hp' qf qg ql
  intro x y; change _ = p'.H (f.H x) (g.H y)
  induction x using H_induction; induction y using H_induction; simp [e]

theorem Kunneth.qi_output (hp : p.Kunneth R) (hp' : p'.Kunneth R)
    (e : ∀ x y, l (p x y) = p' (f x) (g y)) : l.QI := by
  apply hp.bijective_output hf.H.map hg.H.map l.H hp' qf qg
  intro x y; change _ = p'.H (f.H x) (g.H y)
  induction x using H_induction; induction y using H_induction; simp [e]

end DG

theorem kunneth_comp_iff (f : A'.Hom A) (g : B'.Hom B)
    (hp : p.Bilinear R) (hf : f.Linear R) (hg : g.Linear R) (qf : f.QI) (qg : g.QI) :
    (p.comp f g).Kunneth R ↔ p.Kunneth R :=
  kunneth_congr_QI f g C.id hf hg qf qg (hp.comp hf hg) hp (by simp) (fun _ _ => rfl)

theorem kunneth_post_iff (l : C.Hom C') (hp : p.Bilinear R) (hl : l.Linear R) (ql : l.QI) :
    (p.post l).Kunneth R ↔ p.Kunneth R :=
  (kunneth_congr_QI A.id B.id l (A.id_linear R) (B.id_linear R)
    (by simp) (by simp) hp (hp.post hl) ql (fun _ _ => rfl)).symm

theorem Kunneth.comp (hp : p.Kunneth R) (f : A'.Hom A) (g : B'.Hom B)
    (hf : f.Linear R) (hg : g.Linear R) (qf : f.QI) (qg : g.QI) :
    (p.comp f g).Kunneth R :=
  (kunneth_comp_iff f g hp.bilinear hf hg qf qg).mpr hp

theorem Kunneth.post (hp : p.Kunneth R) (l : C.Hom C') (hl : l.Linear R) (ql : l.QI) :
    (p.post l).Kunneth R :=
  (kunneth_post_iff l hp.bilinear hl ql).mpr hp

end

/-! ## Flip -/

theorem Kunneth.flip (hp : p.Kunneth R) : p.flip.Kunneth R := by
  refine ⟨hp.bilinear.flip, ?_⟩
  have e : p.flip.H.liftTensor hp.bilinear.flip.H.balanced =
      (p.H.liftTensor hp.bilinear.H.balanced).comp (tensor.swap R B.H A.H) := by
    ext z
    induction z using tensor.degree_induction with
    | deg i j x y hx hy =>
      rw [Hom.comp_apply,tensor.swap_tmul_left _ _ _ hx,liftTensor_tmul,
        liftTensor_tmul,H_flip,p.H.flip_left hx]
    | add _ _ h h' => rw [map_add,map_add,h,h']
  rw [e]; exact hp.bijective.comp (tensor.bijective_swap ..)

theorem kunneth_flip_iff : p.flip.Kunneth R ↔ p.Kunneth R :=
  ⟨fun h => by simpa using h.flip, .flip⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Pair
