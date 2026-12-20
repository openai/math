module

public import OAI.NumberTheory.BSD.C02.PriceSpace.RowModel
public import OAI.NumberTheory.BSD.C02.MatMore

/-!
# Calculus on row models

An additive functor preserves direct sums. We record formulas for matrices
acting in the functor (`F.map`), then calculations on subgroups: image and
preimage, direct sum, grading and action of changes.

`pair`, `fst` etc. are in `RowModel` namespace and take `F` first.
In formulas using the abbreviations `F.inl`, `F.pr`, etc., one may unfold
them first (`rw` may miss the head through an abbreviation).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.RowModel

universe u
variable {I : Type u} {K : Type} [Field K] {a : Atmos I K}
variable (F : RowModel a) {A B C D : Row I}

/-! ## Elements -/

@[simp] theorem zero_map (x : F.V A) : F.map (0 : Mat a B A) x = 0 := by
  have h := F.add_map (0 : Mat a B A) 0 x
  rw [zero_add] at h
  exact (add_eq_left.mp h.symm)

theorem neg_map (f : Mat a B A) (x : F.V A) :
    F.map (-f) x = -F.map f x := by
  rw [eq_neg_iff_add_eq_zero, ← F.add_map, neg_add_cancel, F.zero_map]

theorem sub_map (f g : Mat a B A) (x : F.V A) :
    F.map (f - g) x = F.map f x - F.map g x := by
  rw [sub_eq_add_neg, F.add_map, F.neg_map, sub_eq_add_neg]

@[simp] theorem hom_inv_map (g : Change a A B) (y : F.V B) :
    F.map g.hom (F.map g.inv y) = y := by rw [← F.mul_map, g.hom_inv, F.one_map]

@[simp] theorem inv_hom_map (g : Change a A B) (x : F.V A) :
    F.map g.inv (F.map g.hom x) = x := by rw [← F.mul_map, g.inv_hom, F.one_map]

@[simp] theorem fst_inl (x : F.V A) : F.fst (B := B) (F.inl x) = x := by
  rw [← F.mul_map, Mat.fst_mul_inl, F.one_map]

@[simp] theorem fst_inr (y : F.V B) : F.fst (A := A) (F.inr y) = 0 := by
  rw [← F.mul_map, Mat.fst_mul_inr, F.zero_map]

@[simp] theorem snd_inl (x : F.V A) : F.snd (B := B) (F.inl x) = 0 := by
  rw [← F.mul_map, Mat.snd_mul_inl, F.zero_map]

@[simp] theorem snd_inr (y : F.V B) : F.snd (A := A) (F.inr y) = y := by
  rw [← F.mul_map, Mat.snd_mul_inr, F.one_map]

@[simp] theorem fst_pair (x : F.V A) (y : F.V B) :
    F.fst (F.pair x y) = x := by simp [pair]

@[simp] theorem snd_pair (x : F.V A) (y : F.V B) :
    F.snd (F.pair x y) = y := by simp [pair]

@[simp] theorem pair_fst_snd (z : F.V (A+B)) : F.pair (F.fst z) (F.snd z) = z := by
  rw [pair, ← F.mul_map, ← F.mul_map, ← F.add_map, Mat.inl_fst_add_inr_snd, F.one_map]

theorem pair_ext {z w : F.V (A+B)} (h : F.fst z = F.fst w) (k : F.snd z = F.snd w) : z = w := by
  rw [← F.pair_fst_snd z, h, k, F.pair_fst_snd]

theorem exists_pair (z : F.V (A+B)) : ∃ x y, F.pair x y = z :=
  ⟨_, _, F.pair_fst_snd z⟩

@[simp] theorem pair_zero_zero : F.pair (0 : F.V A) (0 : F.V B) = 0 := by simp [pair]

theorem pair_zero (x : F.V A) : F.pair x (0 : F.V B) = F.inl x := by simp [pair]

theorem zero_pair (y : F.V B) : F.pair (0 : F.V A) y = F.inr y := by simp [pair]

theorem pair_add (x x' : F.V A) (y y' : F.V B) :
    F.pair (x+x') (y+y') = F.pair x y + F.pair x' y' := by
  apply F.pair_ext <;> simp

theorem pair_neg (x : F.V A) (y : F.V B) :
    F.pair (-x) (-y) = -F.pair x y := by
  apply F.pair_ext <;> simp

theorem pair_sub (x x' : F.V A) (y y' : F.V B) :
    F.pair (x-x') (y-y') = F.pair x y - F.pair x' y' := by
  apply F.pair_ext <;> simp

theorem pair_eq_pair {x x' : F.V A} {y y' : F.V B} :
    F.pair x y = F.pair x' y' ↔ x = x' ∧ y = y' := by
  constructor
  · intro h
    simpa using And.intro (congrArg F.fst h) (congrArg F.snd h)
  · rintro ⟨rfl,rfl⟩; rfl

theorem pair_map (f : Mat a B A) (g : Mat a C A) (x : F.V A) :
    F.map (f.pair g) x = F.pair (F.map f x) (F.map g x) := by
  rw [Mat.pair_eq, F.add_map, F.mul_map, F.mul_map]; rfl

theorem copair_map (f : Mat a C A) (g : Mat a C B) (z : F.V (A+B)) :
    F.map (f.copair g) z = F.map f (F.fst z) + F.map g (F.snd z) := by
  rw [Mat.copair_eq, F.add_map, F.mul_map, F.mul_map]

theorem block_map (f : Mat a C A) (g : Mat a D B) (z : F.V (A+B)) :
    F.map (f.block g) z = F.pair (F.map f (F.fst z)) (F.map g (F.snd z)) := by
  rw [F.pair_map, F.copair_map f, F.copair_map 0 g, F.zero_map, F.zero_map, add_zero, zero_add]

theorem block_map_pair (f : Mat a C A) (g : Mat a D B) (x : F.V A) (y : F.V B) :
    F.map (f.block g) (F.pair x y) = F.pair (F.map f x) (F.map g y) := by
  rw [F.block_map, F.fst_pair, F.snd_pair]

theorem shear_map (m : Mat a A B) (z : F.V (A+B)) :
    F.map (Change.shear m).hom z =
      F.pair (F.fst z + F.map m (F.snd z)) (F.snd z) := by
  rw [Change.shear_hom, F.pair_map, F.copair_map, F.one_map]

theorem lower_map (m : Mat a B A) (z : F.V (A+B)) :
    F.map (Change.lower m).hom z =
      F.pair (F.fst z) (F.map m (F.fst z) + F.snd z) := by
  rw [Change.lower_hom, F.pair_map, F.copair_map m, F.one_map]

/-! ## Images, preimages -/

theorem map_mem {X : F.Sub A} {x : F.V A} (f : Mat a B A) (hx : x ∈ X) :
    F.map f x ∈ F.im f X := ⟨x, hx, rfl⟩

theorem im_le {f : Mat a B A} {X : F.Sub A} {Y : F.Sub B}
    (h : ∀ x ∈ X, F.map f x ∈ Y) : F.im f X ≤ Y := by
  rintro _ ⟨x,hx,rfl⟩; exact h x hx

theorem gc (f : Mat a B A) : GaloisConnection (F.im f) (F.pre f) := by
  intro X Y
  exact ⟨fun h _ hx => h (F.map_mem f hx), fun h => F.im_le (fun _ hx => h hx)⟩

theorem im_le_iff {f : Mat a B A} {X : F.Sub A} {Y : F.Sub B} :
    F.im f X ≤ Y ↔ X ≤ F.pre f Y := F.gc f X Y

theorem im_mono (f : Mat a B A) : Monotone (F.im f) := (F.gc f).monotone_l

theorem pre_mono (f : Mat a B A) : Monotone (F.pre f) := (F.gc f).monotone_u

theorem im_sup (f : Mat a B A) (X X' : F.Sub A) :
    F.im f (X ⊔ X') = F.im f X ⊔ F.im f X' := (F.gc f).l_sup

theorem pre_inf (f : Mat a B A) (Y Y' : F.Sub B) :
    F.pre f (Y ⊓ Y') = F.pre f Y ⊓ F.pre f Y' := rfl

@[simp] theorem im_one (X : F.Sub A) : F.im 1 X = X := by ext; simp

@[simp] theorem pre_one (X : F.Sub A) : F.pre 1 X = X := by ext; simp

theorem pre_mul (g : Mat a C B) (f : Mat a B A) (Z : F.Sub C) :
    F.pre (g*f) Z = F.pre f (F.pre g Z) := by ext; simp [F.mul_map]

theorem im_mul (g : Mat a C B) (f : Mat a B A) (X : F.Sub A) :
    F.im (g*f) X = F.im g (F.im f X) := by
  apply eq_of_forall_ge_iff
  intro Z
  rw [F.im_le_iff, F.im_le_iff, F.im_le_iff, F.pre_mul]

theorem im_add_le (f g : Mat a B A) (X : F.Sub A) :
    F.im (f+g) X ≤ F.im f X ⊔ F.im g X := by
  apply F.im_le
  intro x hx
  rw [F.add_map]
  exact AddSubgroup.add_mem_sup (F.map_mem f hx) (F.map_mem g hx)

/-- Image-preimage inequality for a commuting square. -/
theorem im_pre_le {p : Mat a B A} {j : Mat a C A} {q : Mat a D C} {k : Mat a D B}
    (h : k*p = q*j) (Z : F.Sub C) :
    F.im p (F.pre j Z) ≤ F.pre k (F.im q Z) := by
  rw [← F.im_le_iff, ← F.im_mul, h, F.im_mul]
  exact F.im_mono q (F.im_le_iff.mpr le_rfl)

/-! ## Change of rows -/

theorem act_mono (g : Change a A B) : Monotone (F.act g) := F.im_mono _

@[simp] theorem act_refl (X : F.Sub A) : F.act (.refl a A) X = X := F.im_one _

theorem act_trans (g : Change a A B) (h : Change a B C) (X : F.Sub A) :
    F.act (g.trans h) X = F.act h (F.act g X) := F.im_mul ..

@[simp] theorem act_symm (g : Change a A B) (Y : F.Sub B) :
    F.act g (F.act g.symm Y) = Y := by rw [← F.act_trans, g.symm_trans, F.act_refl]

@[simp] theorem symm_act (g : Change a A B) (X : F.Sub A) :
    F.act g.symm (F.act g X) = X := F.act_symm g.symm X

theorem mem_act_iff (g : Change a A B) (X : F.Sub A) (y : F.V B) :
    y ∈ F.act g X ↔ F.map g.inv y ∈ X := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    rwa [F.inv_hom_map]
  · intro h
    exact ⟨_, h, F.hom_inv_map ..⟩

theorem act_eq_pre (g : Change a A B) (X : F.Sub A) :
    F.act g X = F.pre g.inv X := by ext; exact F.mem_act_iff ..

theorem act_sup (g : Change a A B) (X X' : F.Sub A) :
    F.act g (X ⊔ X') = F.act g X ⊔ F.act g X' := F.im_sup ..

theorem act_inf (g : Change a A B) (X X' : F.Sub A) :
    F.act g (X ⊓ X') = F.act g X ⊓ F.act g X' := by simp only [F.act_eq_pre, F.pre_inf]

/-! ## Direct sum -/

theorem pair_mem_sum (X : F.Sub A) (Y : F.Sub B) (x : F.V A) (y : F.V B) :
    F.pair x y ∈ F.sum X Y ↔ x ∈ X ∧ y ∈ Y := by rw [F.mem_sum, F.fst_pair, F.snd_pair]

theorem sum_mono {X X' : F.Sub A} {Y Y' : F.Sub B} (h : X ≤ X') (k : Y ≤ Y') :
    F.sum X Y ≤ F.sum X' Y' := fun _ hz => ⟨h hz.1, k hz.2⟩

theorem sum_eq_sup (X : F.Sub A) (Y : F.Sub B) :
    F.sum X Y = F.im (Mat.inl a A B) X ⊔ F.im (Mat.inr a A B) Y := by
  apply le_antisymm
  · intro z hz
    rw [← F.pair_fst_snd z, pair]
    exact AddSubgroup.add_mem_sup (F.map_mem _ hz.1) (F.map_mem _ hz.2)
  · refine sup_le (F.im_le ?_) (F.im_le ?_)
    · intro x hx
      rw [F.mem_sum, F.fst_inl, F.snd_inl]
      exact ⟨hx, Y.zero_mem⟩
    · intro y hy
      rw [F.mem_sum, F.fst_inr, F.snd_inr]
      exact ⟨X.zero_mem, hy⟩

theorem sum_sup (X X' : F.Sub A) (Y Y' : F.Sub B) :
    F.sum (X ⊔ X') (Y ⊔ Y') = F.sum X Y ⊔ F.sum X' Y' := by
  simp only [F.sum_eq_sup, F.im_sup]
  exact sup_sup_sup_comm ..

theorem sum_inf (X X' : F.Sub A) (Y Y' : F.Sub B) :
    F.sum (X ⊓ X') (Y ⊓ Y') = F.sum X Y ⊓ F.sum X' Y' := by
  simp only [sum, F.pre_inf]
  exact inf_inf_inf_comm ..

theorem im_block (f : Mat a C A) (g : Mat a D B) (X : F.Sub A) (Y : F.Sub B) :
    F.im (f.block g) (F.sum X Y) = F.sum (F.im f X) (F.im g Y) := by
  simp only [F.sum_eq_sup, F.im_sup, ← F.im_mul, Mat.block_mul_inl, Mat.block_mul_inr]

theorem pre_block (f : Mat a C A) (g : Mat a D B) (X : F.Sub C) (Y : F.Sub D) :
    F.pre (f.block g) (F.sum X Y) = F.sum (F.pre f X) (F.pre g Y) := by
  simp only [sum, F.pre_inf, ← F.pre_mul, Mat.fst_mul_block, Mat.snd_mul_block]

theorem act_sum (g : Change a A C) (h : Change a B D) (X : F.Sub A) (Y : F.Sub B) :
    F.act (g.sum h) (F.sum X Y) = F.sum (F.act g X) (F.act h Y) := F.im_block ..

theorem im_copair (f : Mat a C A) (g : Mat a C B) (X : F.Sub A) (Y : F.Sub B) :
    F.im (f.copair g) (F.sum X Y) = F.im f X ⊔ F.im g Y := by
  simp only [F.sum_eq_sup, F.im_sup, ← F.im_mul, Mat.copair_mul_inl, Mat.copair_mul_inr]

theorem pre_pair (f : Mat a A C) (g : Mat a B C) (X : F.Sub A) (Y : F.Sub B) :
    F.pre (f.pair g) (F.sum X Y) = F.pre f X ⊓ F.pre g Y := by
  simp only [sum, F.pre_inf, ← F.pre_mul, Mat.fst_mul_pair, Mat.snd_mul_pair]

/-! ## Grading -/

theorem mem_pr (Z : F.Sub (A+B)) (x : F.V A) :
    x ∈ F.pr Z ↔ ∃ y, F.pair x y ∈ Z := by
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨F.snd z, by rwa [F.pair_fst_snd]⟩
  · rintro ⟨y,h⟩
    exact ⟨_, h, F.fst_pair ..⟩

theorem mem_res (Z : F.Sub (A+B)) (y : F.V B) :
    y ∈ F.res Z ↔ F.pair 0 y ∈ Z := by rw [F.zero_pair]; rfl

@[simp] theorem pr_sum (X : F.Sub A) (Y : F.Sub B) :
    F.pr (F.sum X Y) = X := by
  ext
  rw [F.mem_pr]
  simp only [F.pair_mem_sum]
  exact ⟨fun ⟨_,h,_⟩ => h, fun h => ⟨_, h, Y.zero_mem⟩⟩

@[simp] theorem res_sum (X : F.Sub A) (Y : F.Sub B) :
    F.res (F.sum X Y) = Y := by
  ext; rw [F.mem_res, F.pair_mem_sum, and_iff_right X.zero_mem]

theorem pr_act (g : Change a A C) (h : Change a B D) (Z : F.Sub (A+B)) :
    F.pr (F.act (g.sum h) Z) = F.act g (F.pr Z) := by
  unfold pr act
  rw [← F.im_mul, ← F.im_mul, Change.sum_hom, Mat.fst_mul_block]

theorem res_act (g : Change a A C) (h : Change a B D) (Z : F.Sub (A+B)) :
    F.res (F.act (g.sum h) Z) = F.act h (F.res Z) := by
  unfold res
  rw [F.act_eq_pre, F.act_eq_pre, ← F.pre_mul, ← F.pre_mul,
    Change.sum_inv, Mat.block_mul_inr]

theorem le_sum_pr (Z : F.Sub (A+B)) :
    Z ≤ F.sum (F.pr Z) (F.im (Mat.snd a A B) Z) :=
  fun _ h => ⟨F.map_mem _ h, F.map_mem _ h⟩

theorem sum_res_le (Z : F.Sub (A+B)) :
    F.sum (F.pre (Mat.inl a A B) Z) (F.res Z) ≤ Z := by
  rw [F.sum_eq_sup]
  exact sup_le (F.im_le_iff.mpr le_rfl) (F.im_le_iff.mpr le_rfl)

theorem res₁_le_pr (Z : F.Sub (A+B)) : F.pre (Mat.inl a A B) Z ≤ F.pr Z :=
  fun x hx => ⟨F.inl x, hx, F.fst_inl x⟩

theorem pr_shear (m : Mat a A B) (X : F.Sub A) (Y : F.Sub B) :
    F.pr (F.act (.shear m) (F.sum X Y)) = X ⊔ F.im m Y := by
  unfold pr act
  rw [← F.im_mul, Change.shear_hom, Mat.fst_mul_pair, F.im_copair, F.im_one]

theorem res_shear (m : Mat a A B) (X : F.Sub A) (Y : F.Sub B) :
    F.res (F.act (.shear m) (F.sum X Y)) = F.pre m X ⊓ Y := by
  ext y
  rw [F.mem_res, F.mem_act_iff, Change.shear_inv, F.pair_map, F.pair_mem_sum,
    F.copair_map, F.one_map, F.fst_pair, F.snd_pair, zero_add,
    F.neg_map, neg_mem_iff]
  rfl

theorem pr_lower (m : Mat a B A) (Z : F.Sub (A+B)) :
    F.pr (F.act (.lower m) Z) = F.pr Z := by
  unfold pr act
  rw [← F.im_mul, Change.lower_hom, Mat.fst_mul_pair]

theorem res_lower (m : Mat a B A) (Z : F.Sub (A+B)) :
    F.res (F.act (.lower m) Z) = F.res Z := by
  unfold res
  rw [F.act_eq_pre, ← F.pre_mul, Change.lower_inv, Mat.pair_mul,
    Mat.fst_mul_inr, Mat.copair_mul_inr]

/-! ## Stability -/

namespace Stable

variable {F}

theorem inf {X X' : F.Sub A} (h : F.Stable X) (k : F.Stable X') :
    F.Stable (X ⊓ X') := by
  intro c hc
  rw [F.im_le_iff, F.pre_inf]
  exact inf_le_inf (F.im_le_iff.mp (h hc)) (F.im_le_iff.mp (k hc))

theorem sup {X X' : F.Sub A} (h : F.Stable X) (k : F.Stable X') :
    F.Stable (X ⊔ X') := by
  intro c hc
  rw [F.im_sup]
  exact sup_le_sup (h hc) (k hc)

theorem im {X : F.Sub A} (h : F.Stable X) (f : Mat a B A) :
    F.Stable (F.im f X) := by
  intro c hc
  rw [← F.im_mul, Mat.scalar_mul_comm, F.im_mul]
  exact F.im_mono _ (h hc)

theorem pre {Y : F.Sub B} (h : F.Stable Y) (f : Mat a B A) :
    F.Stable (F.pre f Y) := by
  intro c hc
  rw [F.im_le_iff, ← F.pre_mul, ← Mat.scalar_mul_comm, F.pre_mul]
  exact F.pre_mono _ (F.im_le_iff.mp (h hc))

theorem sum {X : F.Sub A} {Y : F.Sub B} (h : F.Stable X) (k : F.Stable Y) :
    F.Stable (F.sum X Y) := inf (h.pre _) (k.pre _)

theorem bound {X : F.Sub A} (h : F.Stable X)
    {c : I → K} {d : I → Kˣ} {s t : ℝ}
    (hc : a.Weigh c s) (hd : a.Rate d t) (le : s ≤ t) :
    F.im (Mat.scalar A hc) X ≤ F.act (.scalar A hd) X := by
  rw [F.act_eq_pre, ← F.im_le_iff, ← F.im_mul, Change.scalar_inv, Mat.scalar_mul_scalar]
  have ht : -t + s ≤ 0 := by simpa using le
  have k := h ((hd.2.mul hc).mono ht)
  rwa [Mat.scalar_congr A _ (hd.2.mul hc) (fun _ => rfl)] at k

theorem scalar_mono {X : F.Sub A} (h : F.Stable X)
    {c d : I → Kˣ} {s t : ℝ}
    (hc : a.Rate c s) (hd : a.Rate d t) (le : s ≤ t) :
    F.act (.scalar A hc) X ≤ F.act (.scalar A hd) X :=
  h.bound hc.1 hd le

end Stable

/-! ## Coherence for sums -/

abbrev perm (e : Row.Iso A B) := F.act (.perm a e)

theorem mem_perm_of_eq (e : Row.Iso A B) (X : F.Sub A)
    {x : F.V A} {y : F.V B} (h : F.map (Mat.perm a e) x = y) :
    y ∈ F.perm e X ↔ x ∈ X := by
  subst y
  change F.map (Change.perm a e).hom x ∈ F.act _ X ↔ _
  rw [F.mem_act_iff, F.inv_hom_map]

theorem map_sumComm (x : F.V A) (y : F.V B) :
    F.map (Mat.perm a (Row.sumComm A B)) (F.pair x y) = F.pair y x := by
  have h₁ : Mat.fst a B A * Mat.perm a (Row.sumComm A B) = Mat.snd a A B := by
    ext i j (_|_) <;> rw [Mat.mul_perm_apply] <;> rfl
  have h₂ : Mat.snd a B A * Mat.perm a (Row.sumComm A B) = Mat.fst a A B := by
    ext i j (_|_) <;> rw [Mat.mul_perm_apply] <;> rfl
  apply F.pair_ext <;> rw [← F.mul_map]
  · rw [h₁, F.fst_pair, F.snd_pair]
  · rw [h₂, F.fst_pair, F.snd_pair]

theorem mem_sumComm (Z : F.Sub (A+B)) (y : F.V B) (x : F.V A) :
    F.pair y x ∈ F.perm (Row.sumComm A B) Z ↔ F.pair x y ∈ Z :=
  F.mem_perm_of_eq _ _ (F.map_sumComm x y)

theorem sum_comm (X : F.Sub A) (Y : F.Sub B) :
    F.perm (Row.sumComm A B) (F.sum X Y) = F.sum Y X := by
  ext z
  obtain ⟨y,x,rfl⟩ := F.exists_pair z
  rw [F.mem_sumComm, F.pair_mem_sum, F.pair_mem_sum, and_comm]

theorem pr_sumComm (Z : F.Sub (A+B)) :
    F.pr (F.perm (Row.sumComm A B) Z) = F.im (Mat.snd a A B) Z := by
  ext y
  simp only [F.mem_pr, F.mem_sumComm, F.mem_im]
  constructor
  · rintro ⟨x,h⟩; exact ⟨_, h, F.snd_pair ..⟩
  · rintro ⟨z,hz,rfl⟩
    exact ⟨F.fst z, by rwa [F.pair_fst_snd]⟩

theorem res_sumComm (Z : F.Sub (A+B)) :
    F.res (F.perm (Row.sumComm A B) Z) = F.pre (Mat.inl a A B) Z := by
  ext x
  rw [F.mem_res, F.mem_sumComm, F.pair_zero]; rfl

theorem map_sumAssoc (x : F.V A) (y : F.V B) (z : F.V C) :
    F.map (Mat.perm a (Row.sumAssoc A B C)) (F.pair (F.pair x y) z) =
      F.pair x (F.pair y z) := by
  have h₁ : Mat.fst a A (B+C) * Mat.perm a (Row.sumAssoc A B C) =
      Mat.fst a A B * Mat.fst a (A+B) C := by
    rw [Mat.mul_fst]
    ext i j ((_|_)|_) <;> rw [Mat.mul_perm_apply] <;> rfl
  have h₂ : Mat.fst a B C * Mat.snd a A (B+C) * Mat.perm a (Row.sumAssoc A B C) =
      Mat.snd a A B * Mat.fst a (A+B) C := by
    rw [Mat.mul_snd, Mat.mul_fst]
    ext i j ((_|_)|_) <;> rw [Mat.mul_perm_apply] <;> rfl
  have h₃ : Mat.snd a B C * Mat.snd a A (B+C) * Mat.perm a (Row.sumAssoc A B C) =
      Mat.snd a (A+B) C := by
    rw [Mat.mul_snd]
    ext i j ((_|_)|_) <;> rw [Mat.mul_perm_apply] <;> rfl
  apply F.pair_ext
  · rw [← F.mul_map, h₁, F.mul_map]; simp
  · rw [F.snd_pair]
    apply F.pair_ext <;> rw [← F.mul_map, ← F.mul_map]
    · rw [h₂, F.mul_map]; simp
    · rw [h₃]; simp

theorem mem_sumAssoc (X : F.Sub (A+B+C)) (x : F.V A) (y : F.V B) (z : F.V C) :
    F.pair x (F.pair y z) ∈ F.perm (Row.sumAssoc A B C) X ↔ F.pair (F.pair x y) z ∈ X :=
  F.mem_perm_of_eq _ _ (F.map_sumAssoc x y z)

theorem sum_assoc (X : F.Sub A) (Y : F.Sub B) (Z : F.Sub C) :
    F.perm (Row.sumAssoc A B C) (F.sum (F.sum X Y) Z) = F.sum X (F.sum Y Z) := by
  ext t
  obtain ⟨x,w,rfl⟩ := F.exists_pair t
  obtain ⟨y,z,rfl⟩ := F.exists_pair w
  rw [F.mem_sumAssoc]
  simp only [F.pair_mem_sum, and_assoc]

theorem pr_pr (X : F.Sub (A+B+C)) :
    F.pr (F.pr X) = F.pr (F.perm (Row.sumAssoc A B C) X) := by
  ext
  simp only [F.mem_pr]
  constructor
  · rintro ⟨y,z,h⟩
    exact ⟨F.pair y z, by rwa [F.mem_sumAssoc]⟩
  · rintro ⟨w,h⟩
    obtain ⟨y,z,rfl⟩ := F.exists_pair w
    exact ⟨y, z, (F.mem_sumAssoc ..).mp h⟩

theorem res_pr (X : F.Sub (A+B+C)) :
    F.res (F.pr X) = F.pr (F.res (F.perm (Row.sumAssoc A B C) X)) := by
  ext
  simp only [F.mem_pr, F.mem_res, F.mem_sumAssoc]

theorem res_res (X : F.Sub (A+B+C)) :
    F.res X = F.res (F.res (F.perm (Row.sumAssoc A B C) X)) := by
  ext
  simp only [F.mem_res, F.mem_sumAssoc, F.pair_zero_zero]

/-- Four-block shuffle. -/
abbrev _root_.OAI.NumberTheory.BSD.C02.Row.sumSum (A B C D : Row I) :
    Row.Iso (A+B+(C+D)) (A+C+(B+D)) :=
  fun _ => Equiv.sumSumSumComm _ _ _ _

theorem _root_.OAI.NumberTheory.BSD.C02.Mat.fst_sumSum :
    Mat.fst a (A+C) (B+D) * Mat.perm a (Row.sumSum A B C D) =
      (Mat.fst a A B).block (Mat.fst a C D) := by
  -- compare the two projections to A and C separately
  apply Mat.pair_ext
  · rw [← Mat.mul_assoc, Mat.fst_mul_block, Mat.mul_fst, Mat.mul_fst]
    ext i j ((_|_)|(_|_)) <;> rw [Mat.mul_perm_apply] <;> rfl
  · rw [← Mat.mul_assoc, Mat.snd_mul_block, Mat.mul_fst, Mat.mul_snd]
    ext i j ((_|_)|(_|_)) <;> rw [Mat.mul_perm_apply] <;> rfl

theorem _root_.OAI.NumberTheory.BSD.C02.Mat.snd_sumSum :
    Mat.snd a (A+C) (B+D) * Mat.perm a (Row.sumSum A B C D) =
      (Mat.snd a A B).block (Mat.snd a C D) := by
  apply Mat.pair_ext
  · rw [← Mat.mul_assoc, Mat.fst_mul_block, Mat.mul_snd, Mat.mul_fst]
    ext i j ((_|_)|(_|_)) <;> rw [Mat.mul_perm_apply] <;> rfl
  · rw [← Mat.mul_assoc, Mat.snd_mul_block, Mat.mul_snd, Mat.mul_snd]
    ext i j ((_|_)|(_|_)) <;> rw [Mat.mul_perm_apply] <;> rfl

theorem map_sumSum (x : F.V A) (y : F.V B) (z : F.V C) (t : F.V D) :
    F.map (Mat.perm a (Row.sumSum A B C D)) (F.pair (F.pair x y) (F.pair z t)) =
      F.pair (F.pair x z) (F.pair y t) := by
  apply F.pair_ext
  · rw [← F.mul_map, Mat.fst_sumSum, F.block_map_pair]; simp
  · rw [← F.mul_map, Mat.snd_sumSum, F.block_map_pair]; simp

theorem mem_sumSum (X : F.Sub (A+B+(C+D))) (x : F.V A) (y : F.V B) (z : F.V C) (t : F.V D) :
    F.pair (F.pair x z) (F.pair y t) ∈ F.perm (Row.sumSum A B C D) X ↔
      F.pair (F.pair x y) (F.pair z t) ∈ X :=
  F.mem_perm_of_eq _ _ (F.map_sumSum ..)

theorem pr_sumSum (X : F.Sub (A+B)) (Y : F.Sub (C+D)) :
    F.pr (F.perm (Row.sumSum A B C D) (F.sum X Y)) = F.sum (F.pr X) (F.pr Y) := by
  unfold perm act pr
  rw [← F.im_mul, Change.perm_hom, Mat.fst_sumSum, F.im_block]

theorem res_sumSum (X : F.Sub (A+B)) (Y : F.Sub (C+D)) :
    F.res (F.perm (Row.sumSum A B C D) (F.sum X Y)) = F.sum (F.res X) (F.res Y) := by
  ext z
  obtain ⟨b,d,rfl⟩ := F.exists_pair z
  rw [F.mem_res, ← F.pair_zero_zero, F.mem_sumSum, F.pair_mem_sum, F.pair_mem_sum,
    F.mem_res, F.mem_res]

theorem sum_sumSum (X : F.Sub A) (Y : F.Sub B) (Z : F.Sub C) (T : F.Sub D) :
    F.perm (Row.sumSum A B C D) (F.sum (F.sum X Y) (F.sum Z T)) =
      F.sum (F.sum X Z) (F.sum Y T) := by
  ext w
  obtain ⟨u,v,rfl⟩ := F.exists_pair w
  obtain ⟨x,z,rfl⟩ := F.exists_pair u
  obtain ⟨y,t,rfl⟩ := F.exists_pair v
  rw [F.mem_sumSum]
  simp only [F.pair_mem_sum]
  exact and_and_and_comm

end OAI.NumberTheory.BSD.C02.RowModel
