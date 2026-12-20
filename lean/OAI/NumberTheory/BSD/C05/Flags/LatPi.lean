module

public import OAI.NumberTheory.BSD.C05.Flags.More

/-!
# More on flags in finite products
-/

public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness
open scoped unitInterval

variable {ι : Type*} [Fintype ι] {M : ι → Type*} [∀ i, RankLat (M i)]

namespace OAI.NumberTheory.ShaFiniteness.WProd

variable {w : ι → {r : ℝ // 0 < r}}

@[simp]
lemma get_anchor (s : ℝ) (i : ι) :
    get (anchor s : F (WProd M w)) i = anchor s :=
  (push_eval (L := M) (w := w) i).pushF_anchor _

lemma get_indic (x : WProd M w) (i : ι) :
    get (indic x) i = indic (x i) :=
  (push_eval (L := M) (w := w) i).pushF_ind x

@[simp]
lemma get_ind (x : WProd M w) (i : ι) :
    get (ind x : F (WProd M w)) i = ind (x i) :=
  get_indic x i

@[simp]
lemma get_clip (x : F (WProd M w)) (a b : ℝ) (i : ι) :
    get (clip x a b) i = clip (get x i) a b :=
  (push_eval (L := M) (w := w) i).pushF_clip x a b

lemma simple_iff {x : F (WProd M w)} :
    Simple x ↔ ∀ i, Simple (get x i) := by
  constructor
  · exact fun h i => h.pushF (push_eval (L := M) (w := w) i)
  · intro h
    apply ((Set.Finite.pi' fun i => (h i).finite).image mk).subset
    rintro _ ⟨t, rfl⟩
    exact ⟨fun i => cut x t i, fun i => ⟨t, cut_get x i t⟩, rfl⟩

lemma simple_join {x : ∀ i, F (M i)} :
    Simple (join (w := w) x) ↔ ∀ i, Simple (x i) := by
  rw [simple_iff, get_join]

lemma inCap_iff {x : F (WProd M w)} {a b : ℝ} :
    InCap a b x ↔ ∀ i, InCap a b (get x i) := by
  simp [InCap, le_get_iff, forall_and]

end OAI.NumberTheory.ShaFiniteness.WProd

namespace OAI.NumberTheory.BSD.LatPi

variable (x y : F (LatPi M))

lemma len_get : len x = ∑ i, len (WProd.get x i) := by
  simpa using WProd.len_get x

lemma gap_get : gap x y = ∑ i, gap (WProd.get x i) (WProd.get y i) := by
  simpa using WProd.gap_get x y

lemma call_get (s : ℝ) :
    call x y s = ∑ i, call (WProd.get x i) (WProd.get y i) s := by
  simpa using WProd.call_get x y s

lemma displ_get :
    displ x y = ∑ i, displ (WProd.get x i) (WProd.get y i) := by
  simpa using WProd.displ_get x y

lemma dist_sq_get : dist x y ^ 2 = ∑ i, dist (WProd.get x i) (WProd.get y i) ^ 2 := by
  simpa using WProd.dist_sq_get x y

lemma size_sq_get : size x ^ 2 = ∑ i, size (WProd.get x i) ^ 2 := by
  simpa using WProd.size_sq_get x

lemma pair_get : pair x y = ∑ i, pair (WProd.get x i) (WProd.get y i) := by
  simpa using WProd.pair_get x y

lemma d1_get : d1 x y = ∑ i, d1 (WProd.get x i) (WProd.get y i) := by
  rw [d1, gap_get, gap_get, ← Finset.sum_add_distrib]
  rfl

lemma push_eval (i : ι) : Push 1 (fun U : LatPi M => U i) := by
  simpa using WProd.push_eval (L := M) (w := fun _ => ⟨1, one_pos⟩) i

variable (s t : ι → ℝ)

lemma simple_central : Simple (central (M := M) s) := by
  rw [WProd.simple_iff]
  intro i
  rw [get_central]
  exact simple_anchor _

lemma cut_central (a : ℝ) (i : ι) :
    cut (central (M := M) s) a i = if a ≤ s i then ⊤ else ⊥ := by
  rw [← WProd.cut_get, get_central, cut_anchor]

lemma len_central : len (central (M := M) s) = ∑ i, total (M i) * s i := by
  rw [len_get]
  simp only [get_central, len_anchor, rate_F]

lemma size_central_sq :
    size (central (M := M) s) ^ 2 = ∑ i, total (M i) * s i ^ 2 := by
  rw [size_sq_get]
  simp only [get_central, size_sq_anchor, rate_F]

lemma pair_central :
    pair x (central s) = ∑ i, s i * len (WProd.get x i) := by
  rw [pair_get]
  simp only [get_central, pair_anchor]

lemma central_add :
    central (M := M) (s + t) = cadd (central s) (central t) := by
  exact WProd.get_ext fun i => by simp [cadd_anchor, shift_anchor]

lemma central_const (a : ℝ) : central (M := M) (fun _ => a) = anchor a :=
  WProd.get_ext fun _ => by simp

@[simp]
lemma central_zero : central (M := M) 0 = 0 :=
  (central_const 0).trans anchor_zero

lemma central_smul {a : ℝ} (ha : 0 ≤ a) :
    central (M := M) (a • s) = dil a (central s) :=
  WProd.get_ext fun _ => by simp [dil_anchor ha]

lemma continuous_central : Continuous (central (M := M)) :=
  WProd.continuous_join.comp (continuous_pi fun i =>
    continuous_anchor.comp (continuous_apply i))

@[simp]
lemma slide_zero_left : slide 0 x = x :=
  WProd.get_ext fun _ => by simp

@[simp]
lemma slide_zero : slide s 0 = central (M := M) s :=
  zero_cadd _

lemma slide_add : slide (s + t) x = slide t (slide s x) :=
  WProd.get_ext fun _ => by simp [shift_add]

lemma slide_const (a : ℝ) : slide (fun _ => a) x = shift x a :=
  WProd.get_ext fun _ => by simp

@[simp]
lemma slide_neg_slide : slide (-s) (slide s x) = x := by
  rw [← slide_add, add_neg_cancel, slide_zero_left]

@[simp]
lemma slide_slide_neg : slide s (slide (-s) x) = x := by
  rw [← slide_add, neg_add_cancel, slide_zero_left]

lemma len_slide : len (slide s x) = len x + len (central (M := M) s) :=
  len_cadd ..

lemma pair_slide_right :
    pair x (slide s y) = pair x y + pair x (central s) := by
  rw [pair_get, pair_get, pair_central, ← Finset.sum_add_distrib]
  simp only [get_slide, pair_shift_right]

lemma pair_slide_left :
    pair (slide s x) y = pair x y + pair (central s) y := by
  rw [pair_comm, pair_slide_right, pair_comm y, pair_comm y]

lemma dist_slide : dist (slide s x) (slide s y) = dist x y := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_sq_get, dist_sq_get]
  simp only [get_slide, dist_shift]

lemma gap_slide : gap (slide s x) (slide s y) = gap x y := by
  rw [gap_get, gap_get]
  simp only [get_slide, gap_shift]

lemma slide_le_slide_iff : slide s x ≤ slide s y ↔ x ≤ y := by
  rw [WProd.le_get_iff, WProd.le_get_iff]
  simp only [get_slide, shift_le_shift_iff]

lemma cadd_slide : cadd (slide s x) (slide t y) = slide (s+t) (cadd x y) :=
  WProd.get_ext fun _ => by simp [cadd_shift]

lemma cut_slide (a : ℝ) (i : ι) : cut (slide s x) a i = cut x (a - s i) i := by
  rw [← WProd.cut_get, get_slide, cut_shift, WProd.cut_get]

end OAI.NumberTheory.BSD.LatPi
