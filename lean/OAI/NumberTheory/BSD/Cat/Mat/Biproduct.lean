module

public import OAI.NumberTheory.BSD.Cat.Mat.Defs
public import OAI.NumberTheory.BSD.Cat.Compose

/-!
# Biproduct identities on stages

For morphism computations use `Hom.pi_ext` (test by postcomposing
with projections), `pi_coext` (precompose inclusions), similarly
`prod_ext`/`prod_coext`. Or use elements (`ext`, `funext`) and
`simp`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Stage.Obj
open Function
variable {C : Stage} {X Y Z W X' Y' Z' : C.Obj}

@[simp] lemma fst_inl (X Y : C.Obj) : fst X Y ∘ₒ inl X Y = X.id := rfl

@[simp] lemma fst_inr (X Y : C.Obj) : fst X Y ∘ₒ inr X Y = 0 := rfl

@[simp] lemma snd_inl (X Y : C.Obj) : snd X Y ∘ₒ inl X Y = 0 := rfl

@[simp] lemma snd_inr (X Y : C.Obj) : snd X Y ∘ₒ inr X Y = Y.id := rfl

lemma fst_surjective : Surjective (fst X Y) := fun x => ⟨inl X Y x,rfl⟩

lemma snd_surjective : Surjective (snd X Y) := fun y => ⟨inr X Y y,rfl⟩

lemma inl_add_inr (x : X) (y : Y) : inl X Y x + inr X Y y = (x,y) := by
  exact Prod.ext (add_zero _) (zero_add _)

lemma inl_fst_add_inr_snd (X Y : C.Obj) :
    inl X Y ∘ₒ fst X Y + inr X Y ∘ₒ snd X Y = (X ×ₒ Y).id :=
  Hom.ext (fun _ => inl_add_inr _ _)

namespace Hom

lemma prod_ext {f g : X ⟶ₒ Y ×ₒ Z}
    (hl : fst Y Z ∘ₒ f = fst Y Z ∘ₒ g)
    (hr : snd Y Z ∘ₒ f = snd Y Z ∘ₒ g) : f = g :=
  Hom.ext (fun x => Prod.ext (DFunLike.congr_fun hl x) (DFunLike.congr_fun hr x))

lemma prod_coext {f g : (X ×ₒ Y) ⟶ₒ Z}
    (hl : f ∘ₒ inl X Y = g ∘ₒ inl X Y)
    (hr : f ∘ₒ inr X Y = g ∘ₒ inr X Y) : f = g := by
  apply Hom.ext
  rintro ⟨x,y⟩
  rw [← inl_add_inr, map_add, map_add]
  exact congrArg₂ (· + ·) (DFunLike.congr_fun hl x) (DFunLike.congr_fun hr y)

@[simp] lemma fst_prod (f : X ⟶ₒ Y) (g : X ⟶ₒ Z) :
    fst Y Z ∘ₒ f.prod g = f := rfl

@[simp] lemma snd_prod (f : X ⟶ₒ Y) (g : X ⟶ₒ Z) :
    snd Y Z ∘ₒ f.prod g = g := rfl

@[simp] lemma prod_fst_snd (X Y : C.Obj) :
    (fst X Y).prod (snd X Y) = (X ×ₒ Y).id := rfl

lemma prod_comp (f : X ⟶ₒ Y) (g : X ⟶ₒ Z) (h : W ⟶ₒ X) :
    f.prod g ∘ₒ h = (f ∘ₒ h).prod (g ∘ₒ h) := rfl

@[simp] lemma desc_inl (f : X ⟶ₒ Z) (g : Y ⟶ₒ Z) :
    f.desc g ∘ₒ inl X Y = f := by ext; simp

@[simp] lemma desc_inr (f : X ⟶ₒ Z) (g : Y ⟶ₒ Z) :
    f.desc g ∘ₒ inr X Y = g := by ext; simp

@[simp] lemma desc_inl_inr (X Y : C.Obj) :
    (inl X Y).desc (inr X Y) = (X ×ₒ Y).id :=
  inl_fst_add_inr_snd X Y

lemma comp_desc (h : Z ⟶ₒ W) (f : X ⟶ₒ Z) (g : Y ⟶ₒ Z) :
    h ∘ₒ f.desc g = (h ∘ₒ f).desc (h ∘ₒ g) := by ext; simp

lemma desc_prod (f : X ⟶ₒ Z) (g : Y ⟶ₒ Z) (h : W ⟶ₒ X) (k : W ⟶ₒ Y) :
    f.desc g ∘ₒ h.prod k = f ∘ₒ h + g ∘ₒ k := rfl

@[simp] lemma fst_prodMap (f : X ⟶ₒ X') (g : Y ⟶ₒ Y') :
    fst X' Y' ∘ₒ f.prodMap g = f ∘ₒ fst X Y := rfl

@[simp] lemma snd_prodMap (f : X ⟶ₒ X') (g : Y ⟶ₒ Y') :
    snd X' Y' ∘ₒ f.prodMap g = g ∘ₒ snd X Y := rfl

@[simp] lemma prodMap_inl (f : X ⟶ₒ X') (g : Y ⟶ₒ Y') :
    f.prodMap g ∘ₒ inl X Y = inl X' Y' ∘ₒ f := by ext; simp

@[simp] lemma prodMap_inr (f : X ⟶ₒ X') (g : Y ⟶ₒ Y') :
    f.prodMap g ∘ₒ inr X Y = inr X' Y' ∘ₒ g := by ext; simp

lemma prodMap_prod (f : X ⟶ₒ X') (g : Y ⟶ₒ Y') (h : W ⟶ₒ X) (k : W ⟶ₒ Y) :
    f.prodMap g ∘ₒ h.prod k = (f ∘ₒ h).prod (g ∘ₒ k) := rfl

lemma desc_prodMap (h : X' ⟶ₒ Z) (k : Y' ⟶ₒ Z) (f : X ⟶ₒ X') (g : Y ⟶ₒ Y') :
    h.desc k ∘ₒ f.prodMap g = (h ∘ₒ f).desc (k ∘ₒ g) := rfl

@[simp] lemma prodMap_id (X Y : C.Obj) : X.id.prodMap Y.id = (X ×ₒ Y).id := rfl

lemma prodMap_comp (h : X' ⟶ₒ Z) (k : Y' ⟶ₒ Z') (f : X ⟶ₒ X') (g : Y ⟶ₒ Y') :
    h.prodMap k ∘ₒ f.prodMap g = (h ∘ₒ f).prodMap (k ∘ₒ g) := rfl

lemma prod_add (f f' : X ⟶ₒ Y) (g g' : X ⟶ₒ Z) :
    (f + f').prod (g + g') = f.prod g + f'.prod g' := rfl

lemma prodMap_add (f f' : X ⟶ₒ X') (g g' : Y ⟶ₒ Y') :
    (f + f').prodMap (g + g') = f.prodMap g + f'.prodMap g' := rfl

end Hom

namespace Iso

lemma prod_hom (e : X ≅ₒ X') (d : Y ≅ₒ Y') :
    (e.prod d).hom = e.hom.prodMap d.hom := rfl

@[simp] lemma prod_symm_apply (e : X ≅ₒ X') (d : Y ≅ₒ Y') (p : X' ×ₒ Y') :
    (e.prod d).symm p = (e.symm p.1, d.symm p.2) := by
  apply (e.prod d).injective
  rw [Iso.apply_symm_apply, prod_apply]
  simp

lemma prod_symm (e : X ≅ₒ X') (d : Y ≅ₒ Y') :
    (e.prod d).symm = e.symm.prod d.symm :=
  Iso.ext (prod_symm_apply e d)

@[simp] lemma prod_refl (X Y : C.Obj) :
    (refl X).prod (refl Y) = .refl _ := rfl

lemma prod_trans (e : X ≅ₒ X') (d : Y ≅ₒ Y') (e' : X' ≅ₒ Z) (d' : Y' ≅ₒ Z') :
    (e.prod d).trans (e'.prod d') = (e.trans e').prod (d.trans d') := rfl

end Iso

variable {ι : Type} {A B D : ι → C.Obj}

lemma sum_single_eval [Fintype ι] [DecidableEq ι] (A : ι → C.Obj) :
    ∑ i, single A i ∘ₒ eval A i = (C.pi A).id := by
  ext x
  rw [Hom.sum_apply]
  exact sum_single x

namespace Hom

lemma descPi_pi [Fintype ι] (g : ∀ i, A i ⟶ₒ Y) (f : ∀ i, X ⟶ₒ A i) :
    descPi g ∘ₒ pi f = ∑ i, g i ∘ₒ f i := by
  ext; simp [descPi_apply]

end Hom

variable [Finite ι]

lemma eval_surjective (A : ι → C.Obj) (i) : Surjective (eval A i) := by
  classical
  exact fun x => ⟨single A i x, single_apply_same i x⟩

section
variable [DecidableEq ι]

lemma single_injective (A : ι → C.Obj) (i) : Injective (single A i) := by
  intro x y h
  simpa using congrFun h i

@[simp] lemma eval_single (A : ι → C.Obj) (i) :
    eval A i ∘ₒ single A i = (A i).id := by ext; simp

@[simp] lemma eval_single_of_ne (A : ι → C.Obj) {i j} (h : i ≠ j) :
    eval A i ∘ₒ single A j = 0 := by ext; simp [h]

end

namespace Hom

lemma pi_ext {f g : X ⟶ₒ C.pi A}
    (h : ∀ i, eval A i ∘ₒ f = eval A i ∘ₒ g) :
    f = g := by
  ext x
  funext i
  exact DFunLike.congr_fun (h i) x

lemma pi_coext [DecidableEq ι] {f g : C.pi A ⟶ₒ X}
    (h : ∀ i, f ∘ₒ single A i = g ∘ₒ single A i) :
    f = g := by
  cases nonempty_fintype ι
  rw [← comp_id f, ← comp_id g, ← sum_single_eval, comp_sum, comp_sum]
  simp_rw [← assoc, h]

@[simp] lemma eval_pi (f : ∀ i, X ⟶ₒ A i) (i) :
    eval A i ∘ₒ pi f = f i := rfl

@[simp] lemma pi_eval (A : ι → C.Obj) :
    pi (eval A) = (C.pi A).id := rfl

lemma pi_comp (g : ∀ i, Y ⟶ₒ A i) (f : X ⟶ₒ Y) :
    pi g ∘ₒ f = pi (fun i => g i ∘ₒ f) := rfl

@[simp] lemma descPi_comp_single [DecidableEq ι] (f : ∀ i, A i ⟶ₒ X) (i) :
    descPi f ∘ₒ single A i = f i := by ext; simp

@[simp] lemma descPi_single_eq_id [DecidableEq ι] (A : ι → C.Obj) :
    descPi (single A) = (C.pi A).id :=
  pi_coext (fun _ => descPi_comp_single ..)

lemma comp_descPi (g : X ⟶ₒ Y) (f : ∀ i, A i ⟶ₒ X) :
    g ∘ₒ descPi f = descPi (fun i => g ∘ₒ f i) := by
  classical
  apply pi_coext
  simp [assoc]

@[simp] lemma eval_piMap (f : ∀ i, A i ⟶ₒ B i) (i) :
    eval B i ∘ₒ piMap f = f i ∘ₒ eval A i := rfl

@[simp] lemma piMap_single [DecidableEq ι] (f : ∀ i, A i ⟶ₒ B i) (i) :
    piMap f ∘ₒ single A i = single B i ∘ₒ f i := by
  ext
  funext j
  rcases eq_or_ne j i with rfl | h
  · simp
  · simp [h]

@[simp] lemma piMap_id (A : ι → C.Obj) :
    piMap (fun i => (A i).id) = (C.pi A).id := rfl

lemma piMap_comp (g : ∀ i, B i ⟶ₒ D i) (f : ∀ i, A i ⟶ₒ B i) :
    piMap g ∘ₒ piMap f = piMap (fun i => g i ∘ₒ f i) := rfl

lemma piMap_pi (g : ∀ i, A i ⟶ₒ B i) (f : ∀ i, X ⟶ₒ A i) :
    piMap g ∘ₒ pi f = pi (fun i => g i ∘ₒ f i) := rfl

lemma descPi_piMap (g : ∀ i, B i ⟶ₒ X) (f : ∀ i, A i ⟶ₒ B i) :
    descPi g ∘ₒ piMap f = descPi (fun i => g i ∘ₒ f i) := by
  classical
  apply pi_coext
  intro i
  rw [assoc, piMap_single, ← assoc, descPi_comp_single, descPi_comp_single]

lemma injective_piMap {f : ∀ i, A i ⟶ₒ B i} (h : ∀ i, Injective (f i)) :
    Injective (piMap f) := by
  intro x y hxy
  funext i
  exact h i (congrFun hxy i)

lemma surjective_piMap {f : ∀ i, A i ⟶ₒ B i} (h : ∀ i, Surjective (f i)) :
    Surjective (piMap f) :=
  fun y => ⟨fun i => (h i (y i)).choose, funext fun i => (h i (y i)).choose_spec⟩

/-- Assemble diagonal endomorphisms, as a ring hom. -/
def piEnd (A : ι → C.Obj) : (∀ i, (A i).End) →+* (C.pi A).End where
  toFun := piMap
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] lemma piEnd_apply (A : ι → C.Obj) (f) : piEnd A f = piMap f := rfl

end Hom

namespace Iso

lemma pi_hom (e : ∀ i, A i ≅ₒ B i) :
    (pi e).hom = Hom.piMap (fun i => (e i).hom) := rfl

@[simp] lemma pi_symm_apply (e : ∀ i, A i ≅ₒ B i) (x : C.pi B) (i) :
    (pi e).symm x i = (e i).symm (x i) := by
  apply (e i).injective
  rw [Iso.apply_symm_apply, ← pi_apply, Iso.apply_symm_apply]

lemma pi_symm (e : ∀ i, A i ≅ₒ B i) :
    (pi e).symm = pi (fun i => (e i).symm) := by ext; funext; simp

@[simp] lemma pi_refl (A : ι → C.Obj) :
    pi (fun i => refl (A i)) = .refl _ := rfl

lemma pi_trans (e : ∀ i, A i ≅ₒ B i) (f : ∀ i, B i ≅ₒ D i) :
    (pi e).trans (pi f) = pi (fun i => (e i).trans (f i)) := rfl

end Iso

end OAI.NumberTheory.ShaFiniteness.Stage.Obj
