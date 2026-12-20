module

public import OAI.NumberTheory.ShaFiniteness.Bundle.Stage.Pi
public import OAI.NumberTheory.ShaFiniteness.Bundle.Stage.More
public import OAI.NumberTheory.BSD.Cat.Compose

set_option autoImplicit false

@[expose] public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR Function

namespace OAI.NumberTheory.ShaFiniteness.Stage
open Obj

variable {C : Stage} {ι : Type}

/-- A decomposition with given blocks. -/
structure Direct (X : C.Obj) (Y : ι → C.Obj) [Finite ι] where
  inj (i : ι) : Y i ⟶ₒ X
  proj (i : ι) : X ⟶ₒ Y i
  same (i : ι) : proj i ∘ₒ inj i = (Y i).id
  ne {i j : ι} (h : i ≠ j) : proj i ∘ₒ inj j = 0
  sum : ∑ᶠ i, inj i ∘ₒ proj i = X.id

namespace Direct
attribute [simp] same

variable {X X' Z : C.Obj} {Y Y' : ι → C.Obj}

lemma sum_univ [Fintype ι] (d : Direct X Y) : ∑ i, d.inj i ∘ₒ d.proj i = X.id :=
  finsum_eq_sum_of_fintype (fun i => d.inj i ∘ₒ d.proj i) ▸ d.sum

lemma sum_univ_apply [Fintype ι] (d : Direct X Y) (x : X) :
    ∑ i, d.inj i (d.proj i x) = x := by
  simpa using DFunLike.congr_fun d.sum_univ x

section

variable [Finite ι] (d : Direct X Y)

@[simp] lemma same_apply (i : ι) (x : Y i) : d.proj i (d.inj i x) = x :=
  DFunLike.congr_fun (d.same i) x

lemma ne_apply {i j : ι} (h : i ≠ j) (x : Y j) : d.proj i (d.inj j x) = 0 :=
  DFunLike.congr_fun (d.ne h) x

lemma injective_inj (i : ι) : Injective (d.inj i) :=
  Function.LeftInverse.injective (d.same_apply i)

lemma surjective_proj (i : ι) : Surjective (d.proj i) :=
  Function.RightInverse.surjective (d.same_apply i)

lemma ext_elem {x y : X} (h : ∀ i, d.proj i x = d.proj i y) : x = y := by
  cases nonempty_fintype ι
  calc x = ∑ i, d.inj i (d.proj i x) := (d.sum_univ_apply x).symm
       _ = ∑ i, d.inj i (d.proj i y) := by simp_rw [h]
       _ = y := d.sum_univ_apply y

lemma in_ext {f g : Z ⟶ₒ X} (h : ∀ i, d.proj i ∘ₒ f = d.proj i ∘ₒ g) :
    f = g := by
  exact DFunLike.ext _ _ (fun x => d.ext_elem fun i => DFunLike.congr_fun (h i) x)

lemma out_ext {f g : X ⟶ₒ Z} (h : ∀ i, f ∘ₒ d.inj i = g ∘ₒ d.inj i) :
    f = g := by
  cases nonempty_fintype ι
  rw [← Hom.comp_id f, ← Hom.comp_id g, ← d.sum_univ, Hom.comp_sum, Hom.comp_sum]
  simp_rw [← Hom.assoc, h]

lemma ext {d e : Direct X Y} (h : ∀ i, d.proj i = e.proj i) : d = e := by
  have hj : d.inj = e.inj := by
    funext j
    apply d.in_ext
    intro i
    by_cases he : i = j
    · subst j
      rw [same, h, same]
    · rw [d.ne he, h, e.ne he]
  have hp : d.proj = e.proj := funext h
  cases d
  cases e
  cases hp
  cases hj
  rfl

lemma ext_inj {d e : Direct X Y} (h : ∀ i, d.inj i = e.inj i) : d = e := by
  apply ext
  intro i
  apply d.out_ext
  intro j
  by_cases he : i = j
  · subst j
    rw [same, h, same]
  · rw [d.ne he, h, e.ne he]

/-- The associated pi iso. -/
def iso : X ≅ₒ C.pi Y where
  hom := Hom.pi d.proj
  bijective := by
    refine ⟨fun x y h => d.ext_elem (congrFun h), fun y => ?_⟩
    cases nonempty_fintype ι
    refine ⟨∑ j, d.inj j (y j), ?_⟩
    funext i
    rw [Hom.pi_apply, map_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · exact d.same_apply ..
    · exact fun j _ h => d.ne_apply (Ne.symm h) _

@[simp] lemma iso_apply (x : X) (i : ι) : d.iso x i = d.proj i x := rfl

@[simp] lemma iso_inj [DecidableEq ι] (i : ι) (x : Y i) :
    d.iso (d.inj i x) = single Y i x := by
  funext j
  rw [iso_apply]
  by_cases he : j = i
  · subst j; simp
  · rw [d.ne_apply he, single_apply_of_ne he]

/-- Idempotent of a block. -/
def e (i : ι) := d.inj i ∘ₒ d.proj i

lemma ortho : Ortho d.e where
  sq i := by
    change (_ ∘ₒ _) ∘ₒ _ ∘ₒ _ = _ ∘ₒ _
    rw [Hom.assoc, ← Hom.assoc (d.proj i), same, Hom.id_comp]
  mul {i j} h := by
    change (_ ∘ₒ _) ∘ₒ _ ∘ₒ _ = _
    rw [Hom.assoc, ← Hom.assoc (d.proj i), d.ne h, Hom.zero_comp, Hom.comp_zero]

/-- Blockwise direct sum of cuts. -/
def cut (A : ∀ i, (Y i).Cut) : X.Cut := d.iso.hom.comap (Cut.pi A)

variable {A B : ∀ i, (Y i).Cut}

lemma mem_cut {x : X} : x ∈ d.cut A ↔ ∀ i, d.proj i x ∈ A i :=
  Cut.mem_pi (x := d.iso x)

lemma inj_mem_cut {i : ι} {x : Y i} (h : x ∈ A i) : d.inj i x ∈ d.cut A := by
  apply d.mem_cut.mpr
  intro j
  by_cases he : j = i
  · subst j
    rwa [same_apply]
  · rw [d.ne_apply he]
    exact (A j).zero_mem

@[simp] lemma map_proj_cut (A : ∀ i, (Y i).Cut) (i : ι) :
    (d.proj i).map (d.cut A) = A i :=
  le_antisymm (Hom.map_le.mpr fun _ hx => d.mem_cut.mp hx i)
    (fun x hx => Hom.mem_map.mpr ⟨_, d.inj_mem_cut hx, d.same_apply i x⟩)

@[simp] lemma comap_inj_cut (A : ∀ i, (Y i).Cut) (i : ι) :
    (d.inj i).comap (d.cut A) = A i := by
  refine le_antisymm ?_ (fun _ hx => d.inj_mem_cut hx)
  intro x hx
  have := (d.mem_cut (A := A) (x := d.inj i x)).mp hx i
  rwa [same_apply] at this

lemma le_cut {W : X.Cut} : W ≤ d.cut A ↔ ∀ i, (d.proj i).map W ≤ A i :=
  ⟨fun h i => Hom.map_le.mpr fun _ hx => d.mem_cut.mp (h hx) i,
   fun h _ hx => d.mem_cut.mpr fun i => Hom.map_le.mp (h i) hx⟩

lemma cut_le {W : X.Cut} : d.cut A ≤ W ↔ ∀ i, (d.inj i).map (A i) ≤ W := by
  refine ⟨fun h _ => Hom.map_le.mpr fun _ hx => h (d.inj_mem_cut hx), fun h => ?_⟩
  cases nonempty_fintype ι
  rw [← Hom.id_map (d.cut A), ← d.sum_univ]
  apply Hom.sum_map_le
  intro i _
  rw [Hom.comp_map, map_proj_cut]
  exact h i

lemma map_inj_le (A : ∀ i, (Y i).Cut) (i : ι) : (d.inj i).map (A i) ≤ d.cut A :=
  d.cut_le.mp le_rfl i

lemma cut_le_cut : d.cut A ≤ d.cut B ↔ ∀ i, A i ≤ B i := by simp [d.le_cut]

lemma cut_mono : Monotone d.cut := fun _ _ => d.cut_le_cut.mpr

@[simp] lemma cut_top : d.cut (fun _ => ⊤) = ⊤ := by
  exact top_unique (d.le_cut.mpr fun _ => le_top)

@[simp] lemma cut_bot : d.cut (fun _ => ⊥) = ⊥ := by
  apply bot_unique
  simp [d.cut_le]

lemma cut_inf (A B : ∀ i, (Y i).Cut) :
    d.cut (fun i => A i ⊓ B i) = d.cut A ⊓ d.cut B := by
  apply eq_of_forall_le_iff
  intro W
  simp only [d.le_cut, le_inf_iff, forall_and]

lemma cut_sup (A B : ∀ i, (Y i).Cut) :
    d.cut (fun i => A i ⊔ B i) = d.cut A ⊔ d.cut B := by
  apply eq_of_forall_ge_iff
  intro W
  simp only [d.cut_le, sup_le_iff, Hom.map_sup, forall_and]

end

lemma len_cut [Fintype ι] (d : Direct X Y) (A : ∀ i, (Y i).Cut) :
    len (d.cut A) = ∑ i, len (A i) := by
  rw [← Hom.len_map_of_injective d.iso.bijective.1 (d.cut A), cut,
    Hom.map_comap_of_surjective d.iso.bijective.2, Cut.len_pi]

lemma vol_eq [Fintype ι] (d : Direct X Y) : X.vol = ∑ i, (Y i).vol :=
  d.iso.vol_eq.trans (vol_pi Y)

variable [Finite ι]

open Classical in
/-- Standard decomposition. Uses the classical decision procedure for equality. -/
def pi (Y : ι → C.Obj) : Direct (C.pi Y) Y where
  inj := single Y
  proj := eval Y
  same i := DFunLike.ext _ _ (single_apply_same i)
  ne h := DFunLike.ext _ _ (single_apply_of_ne h)
  sum := by
    cases nonempty_fintype ι
    rw [finsum_eq_sum_of_fintype]
    apply DFunLike.ext
    intro x
    rw [Hom.sum_apply]
    exact sum_single x

lemma inj_pi [inst : DecidableEq ι] (Y : ι → C.Obj) (i : ι) :
    (pi Y).inj i = single Y i := by
  rw [Subsingleton.elim inst (fun _ _ => Classical.propDecidable _)]
  rfl

@[simp] lemma proj_pi (Y : ι → C.Obj) (i : ι) : (pi Y).proj i = eval Y i := rfl

@[simp] lemma iso_pi (Y : ι → C.Obj) : (pi Y).iso = Iso.refl _ := rfl

@[simp] lemma cut_pi (A : ∀ i, (Y i).Cut) : (pi Y).cut A = Cut.pi A := rfl

variable (d : Direct X Y)

/-- Pull along an isomorphism of wholes. -/
def pull (g : X' ≅ₒ X) : Direct X' Y where
  inj i := g.symm.hom ∘ₒ d.inj i
  proj i := d.proj i ∘ₒ g.hom
  same i := DFunLike.ext _ _ (by simp [Iso.hom_apply])
  ne h := DFunLike.ext _ _ (by simp [Iso.hom_apply, d.ne_apply h])
  sum := by
    cases nonempty_fintype ι
    rw [finsum_eq_sum_of_fintype]
    apply DFunLike.ext
    intro x
    simp only [Hom.sum_apply, Hom.comp_apply, Iso.hom_apply, id_apply]
    rw [← map_sum, d.sum_univ_apply, Iso.symm_apply_apply]

@[simp] lemma inj_pull (g : X' ≅ₒ X) (i : ι) :
    (d.pull g).inj i = g.symm.hom ∘ₒ d.inj i := rfl

@[simp] lemma proj_pull (g : X' ≅ₒ X) (i : ι) :
    (d.pull g).proj i = d.proj i ∘ₒ g.hom := rfl

lemma cut_pull (g : X' ≅ₒ X) (A : ∀ i, (Y i).Cut) :
    (d.pull g).cut A = g.hom.comap (d.cut A) := rfl

/-- Decomposition associated to an isomorphism to a direct sum. -/
def ofIso (g : X ≅ₒ C.pi Y) : Direct X Y := (pi Y).pull g

@[simp] lemma iso_ofIso (g : X ≅ₒ C.pi Y) : (ofIso g).iso = g := rfl

@[simp] lemma ofIso_iso : ofIso d.iso = d := ext fun _ => rfl

/-- Change the summands via isomorphisms. -/
def change (g : ∀ i, Y i ≅ₒ Y' i) : Direct X Y' where
  inj i := d.inj i ∘ₒ (g i).symm.hom
  proj i := (g i).hom ∘ₒ d.proj i
  same i := DFunLike.ext _ _ (by simp [Iso.hom_apply])
  ne h := DFunLike.ext _ _ (by simp [Iso.hom_apply, d.ne_apply h])
  sum := by
    cases nonempty_fintype ι
    rw [finsum_eq_sum_of_fintype]
    apply DFunLike.ext
    intro x
    simp [Iso.hom_apply, d.sum_univ_apply]

@[simp] lemma inj_change (g : ∀ i, Y i ≅ₒ Y' i) (i : ι) :
    (d.change g).inj i = d.inj i ∘ₒ (g i).symm.hom := rfl

@[simp] lemma proj_change (g : ∀ i, Y i ≅ₒ Y' i) (i : ι) :
    (d.change g).proj i = (g i).hom ∘ₒ d.proj i := rfl

lemma cut_change (g : ∀ i, Y i ≅ₒ Y' i) (A : ∀ i, (Y' i).Cut) :
    (d.change g).cut A = d.cut (fun i => (g i).hom.comap (A i)) := by
  ext x
  rw [mem_cut, mem_cut]
  rfl

variable {κ : Type} [Finite κ]

/-- Pull along an equivalence of index types. -/
def reindex (f : κ ≃ ι) : Direct X (fun j => Y (f j)) where
  inj j := d.inj (f j)
  proj j := d.proj (f j)
  same j := d.same _
  ne h := d.ne (f.injective.ne h)
  sum := by
    cases nonempty_fintype κ
    cases nonempty_fintype ι
    rw [finsum_eq_sum_of_fintype, f.sum_comp (fun i => d.inj i ∘ₒ d.proj i), d.sum_univ]

@[simp] lemma inj_reindex (f : κ ≃ ι) (j : κ) :
    (d.reindex f).inj j = d.inj (f j) := rfl

@[simp] lemma proj_reindex (f : κ ≃ ι) (j : κ) :
    (d.reindex f).proj j = d.proj (f j) := rfl

lemma cut_reindex (f : κ ≃ ι) (A : ∀ i, (Y i).Cut) :
    (d.reindex f).cut (fun j => A (f j)) = d.cut A := by
  ext x
  simp only [mem_cut, proj_reindex]
  symm
  exact f.surjective.forall

end Direct

end OAI.NumberTheory.ShaFiniteness.Stage
