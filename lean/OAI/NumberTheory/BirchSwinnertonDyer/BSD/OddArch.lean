module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCatShape
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.IntRectWire
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.TidyPane
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Live
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.RawSum

/-!
# Archimedean slots on test axes

* `R.arch x s t`: piece on [s,t), on scalar wire (single pillar).
* `R.archL x n s t`: amplified, on Betti labels n.
* `R.cropL`, `R.archInt`: cropping, label matrices.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD
open Log P3 P4

namespace Log.Raw

variable {A : Type*} [Ring A] {X Y : Raw A} {S : Subring A} {m n k : BSD.Shape}

/-- Constant amplification. -/
abbrev copies (m : BSD.Shape) : Raw A ⥤ Raw A where
  obj X := sum (fun _ : m => X)
  map f := sumMap (fun _ => f)
  map_id _ := rfl
  map_comp _ _ := sumMap_comp _ _

instance : (copies (A := A) m).Additive where
  map_add := fun {_ _ f g} => sumMap_add (fun _ : m => f) (fun _ => g)

/-- Matrix of labels. -/
def copiesInt (X : Raw A) (μ : Matrix n m ℤ) :
    (copies m).obj X ⟶ (copies n).obj X :=
  sumDesc fun i => sumLift fun j => μ j i • 𝟙 X

lemma copiesInt_matrix (μ : Matrix n m ℤ) (i j y x) :
    (copiesInt X μ).matrix ⟨j,y⟩ ⟨i,x⟩ = μ j i • X.proj y x := by
  let read : (X ⟶ X) →+ A := ⟨⟨fun f => f.matrix y x, rfl⟩, fun _ _ => rfl⟩
  exact map_zsmul read (μ j i) (𝟙 X)

lemma copiesInt_over (μ : Matrix n m ℤ) (h : X.over S) : (copiesInt X μ).over S := by
  rintro ⟨j,y⟩ ⟨i,x⟩
  rw [copiesInt_matrix]
  exact S.zsmul_mem (h ..) _

@[reassoc]
lemma copiesInt_entry (μ : Matrix n m ℤ) (i j) :
    sumIncl _ i ≫ copiesInt X μ ≫ sumProj _ j = μ j i • 𝟙 X := by
  rw [copiesInt,sumIncl_desc_assoc,lift_sumProj]

lemma copiesInt_zero : copiesInt X (0 : Matrix n m ℤ) = 0 := by
  apply sumIncl_ext; intro i; apply sumProj_ext; intro j
  simp [copiesInt_entry]

lemma copiesInt_add (μ ν : Matrix n m ℤ) :
    copiesInt X (μ + ν) = copiesInt X μ + copiesInt X ν := by
  apply sumIncl_ext; intro i; apply sumProj_ext; intro j
  simp [copiesInt_entry, add_zsmul]

lemma copiesInt_one : copiesInt X (1 : Matrix n n ℤ) = 𝟙 _ := by
  apply sumIncl_ext; intro i; apply sumProj_ext; intro j
  rw [Category.assoc, copiesInt_entry, Matrix.one_apply, Category.comp_id]
  split_ifs with h
  · subst j; simp
  · rw [zero_zsmul,sumIncl_proj_ne (Ne.symm h)]

lemma copiesInt_mul (μ : Matrix k n ℤ) (ν : Matrix n m ℤ) :
    copiesInt X (μ * ν) = copiesInt X ν ≫ copiesInt X μ := by
  let B := fun _ : n => X
  rw [← Category.comp_id (copiesInt X ν), ← sum_total B]
  apply sumIncl_ext; intro i; apply sumProj_ext; intro j
  rw [Category.assoc, copiesInt_entry, Matrix.mul_apply]
  erw [Finset.sum_smul (R := ℤ) (x := 𝟙 X)]
  simp only [Preadditive.comp_sum, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Category.assoc]
  rw [copiesInt_entry_assoc,copiesInt_entry]
  rw [mul_smul, Preadditive.comp_zsmul, Category.comp_id]

@[reassoc]
lemma map_copiesInt (f : X ⟶ Y) (μ : Matrix n m ℤ) :
    (copies m).map f ≫ copiesInt Y μ = copiesInt X μ ≫ (copies n).map f := by
  apply sumIncl_ext; intro i; apply sumProj_ext; intro j
  change (_ ≫ sumMap _ ≫ _) ≫ _ = (_ ≫ _ ≫ sumMap _) ≫ _
  rw [Category.assoc, Category.assoc, sumIncl_map_assoc, copiesInt_entry,
    Preadditive.comp_zsmul, Category.comp_id]
  rw [Category.assoc, Category.assoc, map_sumProj, copiesInt_entry_assoc,
    Preadditive.zsmul_comp, Category.id_comp]

end Log.Raw
namespace P2.Realization
variable (R : Realization) [R.World] (x : ℝ)

/-- Scalar archimedean slot on a test axis. -/
abbrev arch (s t : ℝ) : RawOver (R.palette {realAxis x}) :=
  (Pane.band (.infinite ()) s t).obj (R.sWire (realAxis x))

/-- Amplified slot on a test axis. -/
abbrev archL (m : BSD.Shape) (s t : ℝ) : Raw R.A :=
  (Raw.copies m).obj (R.arch x s t).raw

/-- Cropping of amplified slots. -/
def cropL (m : BSD.Shape) (s t s' t' : ℝ) : R.archL x m s t ⟶ R.archL x m s' t' :=
  (Raw.copies m).map (Pane.crop (.infinite ()) (R.sWire (realAxis x)) s t s' t').raw

/-- Label matrix on amplified slots. -/
def archInt (s t : ℝ) {m n : BSD.Shape} (δ : Matrix n m ℤ) :
    R.archL x m s t ⟶ R.archL x n s t :=
  Raw.copiesInt _ δ

/-- Archimedean slots as a system. -/
@[instance_reducible]
def archBands (m : BSD.Shape) : CropSystem (Raw R.A) :=
  let k := Pane.bands (.infinite ()) (R.binary_sWire (realAxis x))
  let l := k.map (RawOver.forget _ ⋙ Raw.copies m)
  { l with piece := R.archL x m, crop := R.cropL x m }

variable {x} {S : Set ℝ} {m n k : BSD.Shape} {s t s' t' a b : ℝ}

omit [R.World] in
lemma live_of_mem (h : x ∈ S) : R.palette {realAxis x} ≤ R.live S :=
  R.palette.mono (Set.singleton_subset_iff.mpr (mem_physical.mpr h))

lemma arch_over (h : x ∈ S) : (R.arch x s t).raw.over (R.live S) :=
  fun i j => R.live_of_mem h ((R.arch x s t).raw_over i j)

lemma archL_over (h : x ∈ S) : (R.archL x m s t).over (R.live S) :=
  Raw.sum_over fun _ => R.arch_over h

lemma cropL_over (h : x ∈ S) : (R.cropL x m s t s' t').over (R.live S) :=
  Raw.sumMap_over fun _ i j => R.live_of_mem h
    ((Pane.crop (.infinite ()) (R.sWire (realAxis x)) s t s' t').raw_over i j)

lemma archInt_over (h : x ∈ S) (δ : Matrix n m ℤ) :
    (R.archInt x s t δ).over (R.live S) :=
  Raw.copiesInt_over δ (R.arch_over h)

open Set

@[simp]
lemma cropL_id : R.cropL x m s t s t = 𝟙 _ :=
  (R.archBands x m).crop_id ..

@[reassoc]
lemma cropL_comp (h : Ico s t ∩ Ico a b ⊆ Ico s' t') :
    R.cropL x m s t s' t' ≫ R.cropL x m s' t' a b = R.cropL x m s t a b :=
  (R.archBands x m).crop_comp h

@[reassoc]
lemma cropL_zero (h : Disjoint (Ico s t) (Ico a b)) :
    R.cropL x m s t a b = 0 :=
  (R.archBands x m).crop_zero h

lemma cropL_cut (h : s ≤ a) (j : a ≤ t) :
    R.cropL x m s t s a ≫ R.cropL x m s a s t +
      R.cropL x m s t a t ≫ R.cropL x m a t s t = 𝟙 _ :=
  (R.archBands x m).cut h j

lemma archL_isZero (h : t ≤ s) : IsZero (R.archL x m s t) :=
  (R.archBands x m).isZero h

@[reassoc]
lemma cropL_archInt (δ : Matrix n m ℤ) :
    R.cropL x m s t s' t' ≫ R.archInt x s' t' δ =
      R.archInt x s t δ ≫ R.cropL x n s t s' t' :=
  Raw.map_copiesInt _ δ

@[simp] lemma archInt_zero : R.archInt x s t (0 : Matrix n m ℤ) = 0 :=
  Raw.copiesInt_zero
@[simp] lemma archInt_one : R.archInt x s t (1 : Matrix n n ℤ) = 𝟙 _ :=
  Raw.copiesInt_one

lemma archInt_add (δ ε : Matrix n m ℤ) :
    R.archInt x s t (δ + ε) = R.archInt x s t δ + R.archInt x s t ε :=
  Raw.copiesInt_add ..

lemma archInt_mul (δ : Matrix k n ℤ) (ε : Matrix n m ℤ) :
    R.archInt x s t (δ * ε) = R.archInt x s t ε ≫ R.archInt x s t δ :=
  Raw.copiesInt_mul ..

end P2.Realization
end BSD

/-! ## Plot bounds -/
namespace BSD
open Log P3 P4 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound
variable {I : Type} {b : Budget I} {m n : I → BSD.Shape}

abbrev Log.Budget.HasRoom (b : Budget I) (m : I → BSD.Shape) :=
  b.Fits (fun i => .of (m i))

lemma Log.Budget.room (b : Budget I) (m : BSD.Shape) :
    b.HasRoom (fun _ => m) :=
  .const b _

variable {A : Type*} [Ring A] {X Y : I → Raw A} {L : Plot A}

lemma Log.Budget.HasRoom.copies (hm : b.HasRoom m)
    (h : b.Fits (fun i => (X i).shape)) :
    b.Fits (fun i => ((Raw.copies (m i)).obj (X i)).shape) :=
  hm.sigma (u := fun j => (X j.1).shape) (h.comp Sigma.fst)

namespace Log.Plot

private lemma copies_diag {A : Type*} [Zero A] {x y : Type} (m : BSD.Shape)
    (M : Matrix y x A) (i : Σ _ : m, y) (j : Σ _ : m, x) :
    Matrix.blockDiagonal' (fun _ => M) i j =
      if i.1 = j.1 then M i.2 j.2 else 0 := by
  rcases i with ⟨a,_⟩
  rcases j with ⟨b,_⟩
  by_cases h : a = b
  · subst b; simp
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ h, _root_.ite_eq_right h]

lemma good_copies (hm : b.HasRoom m) (f : ∀ i, X i ⟶ Y i)
    (hf : L.Good b (fun i => (f i).matrix)) :
    L.Good b (fun i => ((Raw.copies (m i)).map (f i)).matrix) := by
  apply Good.test (hm.copies hf.row) (hm.copies hf.col)
  intro J r u v
  refine (Tame.ite (fun j => (u j).1 = (v j).1)
    (hf.entry_reindex r .rfl (fun j => (u j).2) (fun j => (v j).2)) Tame.zero).congr ?_
  intro j; exact (copies_diag ..).symm

lemma good_copiesInt (hm : b.HasRoom m) (hn : b.HasRoom n)
    (hx : L.Good b (fun i => (X i).proj))
    (δ : ∀ i, Matrix (n i) (m i) ℤ) {c : I → ℝ}
    (hc : ScaledModerate b.v b.T c)
    (hd : ∀ i j k, |(δ i j k : ℝ)| ≤ c i) :
    L.Good b (fun i => (Raw.copiesInt (X i) (δ i)).matrix) := by
  apply Good.test (hn.copies hx.row) (hm.copies hx.col)
  intro J r u v
  have hz : L.Tame (b.comp r) (fun j => (δ (r j) (u j).1 (v j).1 : A)) :=
    Tame.intCast ((hc.comp r).of_le' fun _ => hd ..)
  refine (hz.mul (hx.entry_reindex r .rfl (fun j => (u j).2) (fun j => (v j).2))).congr ?_
  intro j
  rw [← zsmul_eq_mul]
  exact (Raw.copiesInt_matrix ..).symm

end Log.Plot

namespace P2.Realization
variable (R : Realization) [R.World] (x : I → ℝ) {s t s' t' : I → ℝ}

lemma good_arch
    (h : ScaledModerate b.v b.T (fun i => (t i - s i)⁺)) :
    R.plot.Good b (fun i => (R.arch (x i) (s i) (t i)).raw.proj) :=
  (R.tidy_sWire b (fun i => realAxis (x i))).id
    ((WidthOK.band_iff (v := fun _ => .infinite ())).mpr h)

lemma good_cropL (hm : b.HasRoom m)
    (h : ScaledModerate b.v b.T (fun i => (t i - s i)⁺))
    (h' : ScaledModerate b.v b.T (fun i => (t' i - s' i)⁺)) :
    R.plot.Good b (fun i => (R.cropL (x i) (m i) (s i) (t i) (s' i) (t' i)).matrix) :=
  Plot.good_copies hm (fun i => (Pane.crop (.infinite ())
    (R.sWire (realAxis (x i))) (s i) (t i) (s' i) (t' i)).raw)
    ((R.tidy_sWire b (fun i => realAxis (x i))).crop (v := fun _ => .infinite ())
      (WidthOK.band_iff.mpr h) (WidthOK.band_iff.mpr h'))

lemma good_archL (hm : b.HasRoom m)
    (h : ScaledModerate b.v b.T (fun i => (t i - s i)⁺)) :
    R.plot.Good b (fun i => (R.archL (x i) (m i) (s i) (t i)).proj) :=
  Plot.good_copies hm (fun i => 𝟙 (R.arch (x i) (s i) (t i)).raw) (R.good_arch x h)

lemma good_archInt' (hm : b.HasRoom m) (hn : b.HasRoom n)
    (h : ScaledModerate b.v b.T (fun i => (t i - s i)⁺))
    (δ : ∀ i, Matrix (n i) (m i) ℤ) {c : I → ℝ}
    (hc : ScaledModerate b.v b.T c)
    (hd : ∀ i j k, |(δ i j k : ℝ)| ≤ c i) :
    R.plot.Good b (fun i => (R.archInt (x i) (s i) (t i) (δ i)).matrix) :=
  Plot.good_copiesInt hm hn (R.good_arch x h) δ hc hd

lemma good_archInt {m n : BSD.Shape}
    (h : ScaledModerate b.v b.T (fun i => (t i - s i)⁺))
    (δ : Matrix n m ℤ) :
    R.plot.Good b (fun i => (R.archInt (x i) (s i) (t i) δ).matrix) := by
  obtain ⟨c,hc⟩ := (Set.finite_range (fun p : n × m => |(δ p.1 p.2 : ℝ)|)).bddAbove
  exact R.good_archInt' x (b.room _) (b.room _) h _ (.const _ _ c)
    (fun _ j k => hc ⟨(j,k),rfl⟩)

end P2.Realization
end BSD

end OAI.NumberTheory.BirchSwinnertonDyer
