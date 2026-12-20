module

public import OAI.NumberTheory.BSD.Cat.Mat.Defs
public import OAI.NumberTheory.ShaFiniteness.Flags.Canonical
public import OAI.NumberTheory.ShaFiniteness.Flags.ProductFlag
public import OAI.NumberTheory.ShaFiniteness.Flags.Simple
public import OAI.NumberTheory.ShaFiniteness.Bundle.Stage.Transport

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Stage.Obj
open Function
open HeckeWeil.AR

variable {C : Stage} [C.Full] {X Y Z : C.Obj}

abbrev Flt (X : C.Obj) := F X.Cut

namespace Hom

/-- Flag of images by a surjective morphism. -/
def mapF (f : X ⟶ₒ Y) : X.Flt → Y.Flt := pushF f.map

/-- Flag of preimages by an injective morphism. -/
def comapF (f : X ⟶ₒ Y) : Y.Flt → X.Flt := pushF f.comap

section
variable {f : X ⟶ₒ Y} (hf : Surjective f)
include hf

lemma push_map : Push 1 f.map where
  nonneg := zero_le_one
  bot := f.map_bot
  top := range_eq_top.mpr hf
  gap_le U V := by simpa only [one_mul] using f.gap_map_le_map U V

lemma cut_mapF (x : X.Flt) (t : ℝ) : cut (f.mapF x) t = f.map (cut x t) :=
  (push_map hf).cut_push (X := X.Flt) (Y := Y.Flt) x t

lemma mapF_zero : f.mapF 0 = 0 :=
  (push_map hf).push_zero (X := X.Flt) (Y := Y.Flt)

lemma mapF_mono : Monotone f.mapF :=
  (push_map hf).push_mono (X := X.Flt) (Y := Y.Flt)

lemma lipschitz_mapF : LipschitzWith 1 f.mapF := by
  simpa only [Real.sqrt_one, Real.toNNReal_one] using!
    (push_map hf).lipschitz_push (X := X.Flt) (Y := Y.Flt)

lemma simple_mapF {x : X.Flt} (hx : Simple x) : Simple (f.mapF x) :=
  (hx.finite.image f.map).subset (by
    rintro _ ⟨t,rfl⟩
    exact ⟨_, ⟨t,rfl⟩, (cut_mapF hf _ _).symm⟩)

end

section
variable {f : X ⟶ₒ Y} (hf : Injective f)
include hf

lemma push_comap : Push 1 f.comap where
  nonneg := zero_le_one
  bot := ker_eq_bot.mpr hf
  top := f.comap_top
  gap_le U V := by simpa only [one_mul] using f.gap_comap_le_comap U V

lemma cut_comapF (x : Y.Flt) (t : ℝ) : cut (f.comapF x) t = f.comap (cut x t) :=
  (push_comap hf).cut_push (X := Y.Flt) (Y := X.Flt) x t

lemma comapF_zero : f.comapF 0 = 0 :=
  (push_comap hf).push_zero (X := Y.Flt) (Y := X.Flt)

lemma comapF_mono : Monotone f.comapF :=
  (push_comap hf).push_mono (X := Y.Flt) (Y := X.Flt)

lemma lipschitz_comapF : LipschitzWith 1 f.comapF := by
  simpa only [Real.sqrt_one, Real.toNNReal_one] using!
    (push_comap hf).lipschitz_push (X := Y.Flt) (Y := X.Flt)

lemma simple_comapF {x : Y.Flt} (hx : Simple x) : Simple (f.comapF x) :=
  (hx.finite.image f.comap).subset (by
    rintro _ ⟨t,rfl⟩
    exact ⟨_, ⟨t,rfl⟩, (cut_comapF hf _ _).symm⟩)

end

lemma comp_mapF {f : X ⟶ₒ Y} {g : Y ⟶ₒ Z}
    (hg : Surjective g) (hf : Surjective f) (x : X.Flt) :
    (g.comp f).mapF x = g.mapF (f.mapF x) := by
  have h : Surjective (g.comp f) := hg.comp hf
  apply cut_ext
  intro t
  rw [cut_mapF h, cut_mapF hg, cut_mapF hf, comp_map]

lemma comp_comapF {f : X ⟶ₒ Y} {g : Y ⟶ₒ Z}
    (hg : Injective g) (hf : Injective f) (z : Z.Flt) :
    (g.comp f).comapF z = f.comapF (g.comapF z) := by
  have h : Injective (g.comp f) := hg.comp hf
  apply cut_ext
  intro t
  rw [cut_comapF h, cut_comapF hf, cut_comapF hg, comp_comap]

end Hom

namespace Iso

variable (e : X ≅ₒ Y)

def mapF : X.Flt → Y.Flt := e.hom.mapF

@[simp] lemma cut_mapF (x : X.Flt) (t : ℝ) :
    cut (e.mapF x) t = e.hom.map (cut x t) :=
  Hom.cut_mapF e.bijective.2 x t

lemma mapF_mono : Monotone e.mapF := Hom.mapF_mono e.bijective.2

lemma embed_map : Embed 1 e.hom.map :=
  (e.hom.rIso e.bijective).embed

lemma isometry_mapF : Isometry e.mapF :=
  (e.hom.rIso e.bijective).isometry_push (X := X.Flt) (Y := Y.Flt)

@[simp] lemma dist_mapF (x y : X.Flt) : dist (e.mapF x) (e.mapF y) = dist x y :=
  e.isometry_mapF.dist_eq _ _

@[simp] lemma mapF_zero : e.mapF 0 = 0 :=
  Hom.mapF_zero e.bijective.2

@[simp] lemma size_mapF (x : X.Flt) : size (e.mapF x) = size x := by
  simpa [size] using e.dist_mapF x 0

@[simp] lemma pair_mapF (x y : X.Flt) :
    pair (e.mapF x) (e.mapF y) = pair x y := by
  simp [pair]

@[simp] lemma len_mapF (x : X.Flt) : len (e.mapF x) = len x :=
  (e.embed_map.toGrade.len_push (X := X.Flt) (Y := Y.Flt) x).trans (one_mul _)

@[simp] lemma gap_mapF (x y : X.Flt) : gap (e.mapF x) (e.mapF y) = gap x y :=
  (e.embed_map.gap_push (X := X.Flt) (Y := Y.Flt) x y).trans (one_mul _)

lemma mapF_refl (x : X.Flt) : (refl X).mapF x = x := by
  apply cut_ext
  intro t
  rw [cut_mapF]
  exact Hom.id_map _

lemma mapF_trans (d : Y ≅ₒ Z) (x : X.Flt) :
    (e.trans d).mapF x = d.mapF (e.mapF x) :=
  Hom.comp_mapF d.bijective.2 e.bijective.2 x

@[simp] lemma symm_mapF_mapF (x : X.Flt) : e.symm.mapF (e.mapF x) = x := by
  have h : e.symm.hom.comp e.hom = X.id := Hom.ext e.symm_apply_apply
  rw [mapF, mapF, ← Hom.comp_mapF e.symm.bijective.2 e.bijective.2, h]
  exact mapF_refl x

@[simp] lemma mapF_symm_mapF (y : Y.Flt) : e.mapF (e.symm.mapF y) = y := by
  have h : e.hom.comp e.symm.hom = Y.id := Hom.ext e.apply_symm_apply
  rw [mapF, mapF, ← Hom.comp_mapF e.bijective.2 e.symm.bijective.2, h]
  exact mapF_refl y

@[simp] lemma mapF_le_mapF {x y : X.Flt} : e.mapF x ≤ e.mapF y ↔ x ≤ y :=
  ⟨fun h => by simpa using e.symm.mapF_mono h, fun h => e.mapF_mono h⟩

lemma simple_mapF {x : X.Flt} (hx : Simple x) : Simple (e.mapF x) :=
  Hom.simple_mapF e.bijective.2 hx

end Iso

namespace Flt
variable {ι : Type} {A : ι → C.Obj}

/-- Direct product flag. -/
def pi [Finite ι] (x : ∀ i, (A i).Flt) : (C.pi A).Flt :=
  assemble _ fun t => Cut.pi fun i => cut (x i) t

section WProd
variable [Fintype ι]

abbrev parts (A : ι → C.Obj) :=
  WProd (fun i => (A i).Cut) (fun _ => ⟨1,one_pos⟩)

lemma embed_pi : Embed 1 (fun U : parts A => Cut.pi (fun i => U i)) where
  nonneg := zero_le_one
  top := Cut.pi_top
  mono _ _ h _ hx := fun i => h i (hx i)
  len_eq U := by simp [Cut.len_pi, WProd.len_eq]
  inf U V := by
    ext
    simp [forall_and]

def merge : F (parts A) → (C.pi A).Flt :=
  pushF (fun U => Cut.pi (fun i => U i))

lemma cut_merge (x : F (parts A)) (t : ℝ) :
    cut (merge x) t = Cut.pi (fun i => (cut x t : parts A) i) :=
  embed_pi.toPush.cut_push (X := F (parts A)) (Y := (C.pi A).Flt) x t

lemma pi_eq_merge (x : ∀ i, (A i).Flt) :
    pi x = merge (A := A) (WProd.join x) := by
  have h : cut (merge (A := A) (WProd.join x)) =
      fun t => Cut.pi (fun i => cut (x i) t) := by
    funext t
    rw [cut_merge, WProd.cut_join]
    rfl
  unfold pi
  rw [← h, assemble_cut]

end WProd

@[simp] lemma cut_pi [Finite ι] (x : ∀ i, (A i).Flt) (t : ℝ) :
    cut (pi x) t = Cut.pi (fun i => cut (x i) t) := by
  cases nonempty_fintype ι
  rw [pi_eq_merge, cut_merge, WProd.cut_join]
  rfl

lemma len_merge [Fintype ι] (x : F (parts A)) :
    len (merge x) = len x :=
  (embed_pi.toGrade.len_push (X := F (parts A)) (Y := (C.pi A).Flt) x).trans
    (one_mul _)

lemma len_pi [Fintype ι] (x : ∀ i, (A i).Flt) :
    len (pi x) = ∑ i, len (x i) := by
  rw [pi_eq_merge, len_merge, WProd.len_get]
  simp

lemma size_sq_merge [Fintype ι] (x : F (parts A)) :
    size (merge x) ^ 2 = size x ^ 2 :=
  (embed_pi.toGrade.size_push_sq (X := F (parts A)) (Y := (C.pi A).Flt) x).trans
    (one_mul _)

lemma size_sq_pi [Fintype ι] (x : ∀ i, (A i).Flt) :
    size (pi x) ^ 2 = ∑ i, size (x i) ^ 2 := by
  rw [pi_eq_merge, size_sq_merge, WProd.size_sq_get]
  simp

lemma gap_merge [Fintype ι] (x y : F (parts A)) :
    gap (merge x) (merge y) = gap x y :=
  (embed_pi.gap_push (X := F (parts A)) (Y := (C.pi A).Flt) x y).trans
    (one_mul _)

lemma gap_pi [Fintype ι] (x y : ∀ i, (A i).Flt) :
    gap (pi x) (pi y) = ∑ i, gap (x i) (y i) := by
  rw [pi_eq_merge, pi_eq_merge, gap_merge, WProd.gap_get]
  simp

lemma pair_merge [Fintype ι] (x y : F (parts A)) :
    pair (merge x) (merge y) = pair x y :=
  (embed_pi.pair_push (X := F (parts A)) (Y := (C.pi A).Flt) x y).trans
    (one_mul _)

lemma pair_pi [Fintype ι] (x y : ∀ i, (A i).Flt) :
    pair (pi x) (pi y) = ∑ i, pair (x i) (y i) := by
  rw [pi_eq_merge, pi_eq_merge, pair_merge, WProd.pair_get]
  simp

lemma dist_sq_merge [Fintype ι] (x y : F (parts A)) :
    dist (merge x) (merge y) ^ 2 = dist x y ^ 2 :=
  (embed_pi.dist_push_sq (X := F (parts A)) (Y := (C.pi A).Flt) x y).trans
    (one_mul _)

lemma dist_sq_pi [Fintype ι] (x y : ∀ i, (A i).Flt) :
    dist (pi x) (pi y) ^ 2 = ∑ i, dist (x i) (y i) ^ 2 := by
  rw [pi_eq_merge, pi_eq_merge, dist_sq_merge, WProd.dist_sq_get]
  simp

section
variable [Finite ι]

lemma eval_pi (x : ∀ i, (A i).Flt) (i : ι) :
    (eval A i).mapF (pi x) = x i := by
  classical
  have h : Surjective (eval A i) := fun a => ⟨single _ i a, by simp⟩
  apply cut_ext
  intro t
  rw [Hom.cut_mapF h, cut_pi, Cut.eval_map_pi]

lemma pi_injective : Injective (pi (A := A)) := by
  intro x y h
  funext i
  rw [← eval_pi x i, ← eval_pi y i, h]

lemma pi_mono : Monotone (pi (A := A)) := by
  intro x y h
  rw [le_iff_cut]
  intro t
  rw [cut_pi, cut_pi]
  intro a ha i
  exact le_iff_cut.mp (h i) t (ha i)

lemma simple_pi {x : ∀ i, (A i).Flt} (h : ∀ i, Simple (x i)) : Simple (pi x) := by
  have hp : (Set.univ.pi fun i => Set.range (cut (x i))).Finite :=
    Set.Finite.pi h
  refine (hp.image Cut.pi).subset ?_
  rintro _ ⟨t,rfl⟩
  exact ⟨_, fun i _ => ⟨t,rfl⟩, (cut_pi x t).symm⟩

end

/-- Repeated flag. -/
def copies (ι : Type) [Finite ι] (x : X.Flt) : (C.copies ι X).Flt :=
  pi (fun _ => x)

@[simp] lemma cut_copies [Finite ι] (x : X.Flt) (t : ℝ) :
    cut (copies ι x) t = Cut.pi (fun _ => cut x t) := cut_pi _ t

end Flt
end OAI.NumberTheory.ShaFiniteness.Stage.Obj
