module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Arrays
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Packing

/-!
# Evaluating matrices on tail objects
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits

namespace BSD.P3.Global

open SharedCat Filter
attribute [local instance] Abelian.hasFiniteBiproducts

variable {C : Type*} [Category* C] [Abelian C]

variable {X Y : C}

/-- Coordinates on standard arrays. -/
abbrev std (X : C) (ι : Type) [Fintype ι] : Rows ι (arr X ι) X := .standard ..

/-- Diagonal map on standard arrays. -/
def amap (ι : Type) [Fintype ι] (f : X ⟶ Y) : arr X ι ⟶ arr Y ι :=
  (Tray.of ι).map f

theorem matches_amap (ι : Type) [Fintype ι] (f : X ⟶ Y) :
    (std X ι).Matches (std Y ι) (amap ι f) f :=
  (Tray.of ι).uniform _

instance (ι : Type) [Fintype ι] (f : X ⟶ Y) [Mono f] : Mono (amap ι f) :=
  (matches_amap ι f).mono

instance (ι : Type) [Fintype ι] (f : X ⟶ Y) [Epi f] : Epi (amap ι f) :=
  (matches_amap ι f).epi

variable {ι : Type} [Fintype ι]

/-- Column coordinates on adding an outer coordinate. -/
abbrev Rows.cols (r : Rows ι X Y) (κ : Type) [Fintype κ] :
    Rows ι (arr X κ) (arr Y κ) := r.fmap (Tray.of κ).toFunctor

variable {I : Type} {R : Type*} [Ring R] {σ : Supports I R}

namespace Act

variable {s t : Set I} {M N L : Mat (σ.R s)}

/-- Evaluate a matrix. Total, even without validity. -/
def eval (A : Act σ X) (f : M ⟶ N) : arr X M ⟶ arr X N :=
  biproduct.matrix fun j i => A (f.mat i j)

variable {A : Act σ X} {B : Act σ Y}

namespace Valid

theorem eval_eq (h : A.Valid s) (f : M ⟶ N) : A.eval f = h.obj.eval.map f := rfl

theorem eval_comp (h : A.Valid s) (f : M ⟶ N) (g : N ⟶ L) :
    A.eval (f ≫ g) = A.eval f ≫ A.eval g :=
  h.obj.eval.map_comp f g

theorem eval_zero (h : A.Valid s) : A.eval (0 : M ⟶ N) = 0 :=
  h.obj.eval.map_zero ..

theorem eval_id (h : A.Valid s) : A.eval (𝟙 M) = 𝟙 _ :=
  h.obj.eval.map_id _

end Valid

theorem eval_natural {u : X ⟶ Y} (f : M ⟶ N)
    (h : ∀ i j, A (f.mat i j) ≫ u = u ≫ B (f.mat i j)) :
    A.eval f ≫ amap N u = amap M u ≫ B.eval f := by
  change A.eval f ≫ biproduct.map (fun _ => u) =
    biproduct.map (fun _ => u) ≫ B.eval f
  unfold eval
  rw [biproduct.matrix_map, biproduct.map_matrix]
  simp_rw [h]

theorem Eqv.natural {u : X ⟶ Y} (h : A.Eqv B s u) (f : M ⟶ N) :
    A.eval f ≫ amap N u = amap M u ≫ B.eval f :=
  eval_natural f fun _ _ => h.here (f.mat _ _).property

theorem Valid.eval (h : A.Valid (s ∪ t)) (hs : s.Countable) (hd : Disjoint s t)
    (f : M ⟶ N) :
    (A.pow M).Eqv (A.pow N) t (A.eval f) := by
  have hk : ∀ᶠ x in σ.scalars t, ∀ i j, A (f.mat i j) ≫ A x = A x ≫ A (f.mat i j) :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      (h.scalar hs hd (f.mat i j).property).eqn.mono fun _ e => e.symm
  exact ⟨hk.mono fun _ e => (eval_natural f e).symm⟩

theorem Valid.eval_empty (h : A.Valid s) (hs : s.Countable) (f : M ⟶ N) :
    (A.pow M).Eqv (A.pow N) ∅ (A.eval f) :=
  Valid.eval (by simpa) hs (by simp) f

end Act

namespace Rows.Aligns

variable {A : Act σ X} {B : Act σ Y} {r : Rows ι X Y} {s : Set I}

theorem cols (h : r.Aligns A B s) (κ : Type) [Fintype κ] :
    (r.cols κ).Aligns (A.pow κ) (B.pow κ) s :=
  ⟨h.diag.mono fun _ e => e.fmap (Tray.of κ).toFunctor⟩

theorem eval (h : r.Aligns A B s) {M N : Mat (σ.R s)} (f : M ⟶ N) :
    (r.cols M).Matches (r.cols N) (A.eval f) (B.eval f) :=
  ⟨fun i => (h.π i).natural f⟩

end Rows.Aligns

theorem image_amap_arrow (S : Subobject X) :
    imageSubobject (amap ι S.arrow) = (std X ι).cut S := by
  rw [(matches_amap ..).image, Subobject.image_arrow]

theorem kernel_amap_proj (S : Subobject X) :
    kernelSubobject (amap ι S.proj) = (std X ι).cut S := by
  rw [(matches_amap ..).kernel, Subobject.kernel_proj]

namespace Act

variable {A : Act σ X} {B : Act σ Y} {s : Set I} {S : Subobject X}
variable {M N : Mat (σ.R s)}

theorem Eqv.pow {f : X ⟶ Y} (h : A.Eqv B s f) (ι : Type) [Fintype ι] :
    (A.pow ι).Eqv (B.pow ι) s (amap ι f) :=
  h.array _

theorem Inv.cut (h : A.Inv s S) (ι : Type) [Fintype ι] :
    (A.pow ι).Inv s ((std X ι).cut S) :=
  (A.align_pow _ _).cut h

theorem Eqv.push_image {u : X ⟶ Y} (h : A.Eqv B s u) (f : M ⟶ N) :
    (imageSubobject (A.eval f)).push (Global.amap N u) =
      ((std Y M).cut (imageSubobject u)).push (B.eval f) := by
  rw [← Subobject.image_comp, h.natural, Subobject.image_comp, (matches_amap ..).image]

theorem Eqv.pull_kernel {u : X ⟶ Y} (h : A.Eqv B s u) (f : M ⟶ N) :
    (kernelSubobject (B.eval f)).pull (Global.amap M u) =
      ((std X N).cut (kernelSubobject u)).pull (A.eval f) := by
  rw [← Subobject.kernel_comp, ← h.natural, Subobject.kernel_comp, (matches_amap ..).kernel]

theorem Eqv.push_image_of_epi {u : X ⟶ Y} (h : A.Eqv B s u) [Epi u] (f : M ⟶ N) :
    (imageSubobject (A.eval f)).push (amap N u) = imageSubobject (B.eval f) := by
  rw [h.push_image, Subobject.image_eq_top_iff.mpr (inferInstanceAs (Epi u)),
    Rows.cut_top, Subobject.push_top]

theorem Eqv.pull_kernel_of_mono {u : X ⟶ Y} (h : A.Eqv B s u) [Mono u] (f : M ⟶ N) :
    (kernelSubobject (B.eval f)).pull (amap M u) = kernelSubobject (A.eval f) := by
  rw [h.pull_kernel, Subobject.kernel_eq_bot_iff.mpr (inferInstanceAs (Mono u)),
    Rows.cut_bot, Subobject.pull_bot]

theorem Inv.push_image_arrow (h : A.Inv s S) (f : M ⟶ N) :
    (imageSubobject ((A.sub S).eval f)).push (amap N S.arrow) =
      ((std X M).cut S).push (A.eval f) := by
  rw [h.arrow.push_image, Subobject.image_arrow]

theorem Inv.push_kernel_arrow (h : A.Inv s S) (f : M ⟶ N) :
    (kernelSubobject ((A.sub S).eval f)).push (amap M S.arrow) =
      (std X M).cut S ⊓ kernelSubobject (A.eval f) := by
  rw [← h.arrow.pull_kernel_of_mono, Subobject.push_pull, image_amap_arrow]

theorem Inv.eval (h : A.Inv s S) (f : M ⟶ N) :
    Subobject.MapsTo (A.eval f) ((std X M).cut S) ((std X N).cut S) := by
  rw [Subobject.MapsTo, ← h.push_image_arrow, ← image_amap_arrow]
  exact Subobject.push_le_image ..

end Act

end BSD.P3.Global

end OAI.NumberTheory.BirchSwinnertonDyer
