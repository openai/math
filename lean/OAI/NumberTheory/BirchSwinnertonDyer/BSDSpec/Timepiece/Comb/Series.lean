module
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.End
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Calculus
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FM.Basic

/-!
Laurent series on elements (`FM.El`) with a common lower bound across cells.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb
open Function
open scoped Classical

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat FM
universe v u

variable {I J K : Type} {C : Type u} [Category.{v} C] [Abelian C] {X : C}

/-- Arrays supported in a lower-bounded orthant. -/
structure Series (I : Type) (X : C) where
  coeff : Cell I → El X
  orthant : ∃ b, ∀ i, coeff i ≠ 0 → b ≤ i

namespace Series

instance : CoeFun (Series I X) (fun _ => Cell I → El X) := ⟨coeff⟩

@[ext] lemma ext {x y : Series I X} (h : ∀ i, x i = y i) : x = y := by
  cases x
  cases y
  congr
  exact funext h

lemma coeff_injective : Injective (coeff : Series I X → _) :=
  fun _ _ h => ext (congrFun h)

/-- Cell-support lower bound. -/
def Above (x : Series I X) (b : Cell I) : Prop := ∀ i, x i ≠ 0 → b ≤ i

lemma exists_above (x : Series I X) : ∃ b, x.Above b := x.orthant


lemma Above.mono {x : Series I X} {b c : Cell I} (h : x.Above b) (hc : c ≤ b) : x.Above c :=
  fun _ hi => hc.trans (h _ hi)

lemma Above.eq_zero {x : Series I X} {b i : Cell I} (h : x.Above b) (hi : ¬ b ≤ i) :
    x i = 0 := not_ne_iff.mp (mt (h i) hi)

lemma exists_above₂ (x y : Series I X) : ∃ b, x.Above b ∧ y.Above b :=
  let ⟨b, hb⟩ := x.exists_above
  let ⟨c, hc⟩ := y.exists_above
  ⟨b ⊓ c, hb.mono inf_le_left, hc.mono inf_le_right⟩

def zip (f : Cell I → El X → El X → El X) (h : ∀ i, f i 0 0 = 0)
    (x y : Series I X) : Series I X where
  coeff i := f i (x i) (y i)
  orthant := by
    obtain ⟨b, hx, hy⟩ := exists_above₂ x y
    refine ⟨b, fun i hi => ?_⟩
    by_contra h'
    exact hi (by rw [hx.eq_zero h', hy.eq_zero h', h])

instance : Zero (Series I X) where
  zero := ⟨0, 0, by simp⟩
instance : Add (Series I X) := ⟨zip (fun _ => (· + ·)) (by simp)⟩
instance : Sub (Series I X) := ⟨zip (fun _ => (· - ·)) (by simp)⟩
instance : Neg (Series I X) := ⟨fun x => zip (fun _ a _ => -a) (by simp) x x⟩

instance : SMul ℕ (Series I X) := ⟨fun r x => zip (fun _ a _ => r • a) (by simp) x x⟩
instance : SMul ℤ (Series I X) := ⟨fun r x => zip (fun _ a _ => r • a) (by simp) x x⟩
instance : SMul (R C) (Series I X) := ⟨fun r x => zip (fun _ a _ => r • a) (by simp) x x⟩

instance : AddCommGroup (Series I X) :=
  coeff_injective.addCommGroup coeff rfl (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

instance : Module (R C) (Series I X) :=
  Injective.module (R C) (M := Cell I → El X) ⟨⟨coeff, rfl⟩, fun _ _ => rfl⟩
    coeff_injective (fun _ _ => rfl)

@[simp] lemma zero_apply (i) : (0 : Series I X) i = 0 := rfl
@[simp] lemma add_apply (x y : Series I X) (i) : (x + y) i = x i + y i := rfl
@[simp] lemma neg_apply (x : Series I X) (i) : (-x) i = -(x i) := rfl
@[simp] lemma sub_apply (x y : Series I X) (i) : (x - y) i = x i - y i := rfl
@[simp] lemma nsmul_apply (r : ℕ) (x : Series I X) (i) : (r • x) i = r • x i := rfl
@[simp] lemma zsmul_apply (r : ℤ) (x : Series I X) (i) : (r • x) i = r • x i := rfl
@[simp] lemma smul_apply (r : R C) (x : Series I X) (i) : (r • x) i = r • x i := rfl

/-- Evaluation at a cell. -/
def eval (i : Cell I) : Series I X →ₗ[R C] El X where
  toFun x := x i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma eval_apply (i) (x : Series I X) : eval i x = x i := rfl

@[simp] lemma sum_apply {ι : Type*} (s : Finset ι) (f : ι → Series I X) (i) :
    (∑ j ∈ s, f j) i = ∑ j ∈ s, f j i := map_sum (eval i) ..

/-- Insertion at a cell. -/
def single (j : Cell I) : El X →ₗ[R C] Series I X where
  toFun a :=
    { coeff := fun i => if i = j then a else 0
      orthant := ⟨j, by intro i; split <;> simp_all⟩ }
  map_add' x y := ext (fun i => by
    simp only [add_apply]
    by_cases i = j <;> simp_all)
  map_smul' r x := ext (fun i => by
    simp only [smul_apply]
    by_cases i = j <;> simp_all)

lemma single_apply (j : Cell I) (a : El X) (i) :
    single j a i = if i = j then a else 0 := rfl

@[simp] lemma single_same (j : Cell I) (a : El X) : single j a j = a := by
  simp [single_apply]

@[simp] lemma single_of_ne {i j : Cell I} (h : i ≠ j) (a : El X) : single j a i = 0 :=
  _root_.ite_eq_right h

lemma above_single {b j : Cell I} (h : b ≤ j) (a : El X) : (single j a).Above b := by
  intro i
  by_cases hi : i = j
  · subst i; exact fun _ => h
  · simp [hi]


@[simp] lemma above_zero (b) : (0 : Series I X).Above b := by intro i; simp

variable {x y : Series I X} {b : Cell I}

lemma Above.add (hx : x.Above b) (hy : y.Above b) : (x + y).Above b := by
  intro i hi
  by_contra hn
  exact hi (by simp [hx.eq_zero hn, hy.eq_zero hn])

lemma Above.neg (hx : x.Above b) : (-x).Above b := fun i hi => hx i (by simpa using hi)

lemma Above.sub (hx : x.Above b) (hy : y.Above b) : (x - y).Above b := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

lemma above_sum {ι : Type*} {s : Finset ι} {f : ι → Series I X}
    (h : ∀ i ∈ s, (f i).Above b) : (∑ i ∈ s, f i).Above b := by
  intro i hi
  by_contra hn
  exact hi (by rw [sum_apply]; exact Finset.sum_eq_zero (fun _ hj => (h _ hj).eq_zero hn))

end Series

/-! ### Laurent matrix action -/

namespace LM
open OAI.NumberTheory.BirchSwinnertonDyer
attribute [-simp] CategoryTheory.End.one_def CategoryTheory.End.mul_def

variable (M N : LM I (End X)) (x y : Series I X)

private lemma live {a : End X} {z : El X} (h : ap a.coeHom z ≠ 0) : a ≠ 0 ∧ z ≠ 0 := by
  constructor <;> rintro rfl <;> simp at h

lemma act_finite (i) :
    HasFiniteSupport (fun j => ap (M.entry i j).coeHom (x j)) := by
  obtain ⟨b, hb⟩ := x.orthant
  exact (M.row i b).subset (fun j h => ⟨hb _ (live h).2, (live h).1⟩)

/-- Action by row-finite sums on the input orthant; output again lower bounded. -/
def act : Series I X →ₗ[R C] Series I X where
  toFun x :=
    { coeff := fun i => ∑ᶠ j, ap (M.entry i j).coeHom (x j)
      orthant := by
        obtain ⟨b, hb⟩ := x.orthant
        obtain ⟨c, hc⟩ := M.orthant b
        refine ⟨c, fun i hi => ?_⟩
        obtain ⟨j, hj⟩ := finsum_witness hi
        exact hc _ _ (hb _ (live hj).2) (live hj).1 }
  map_add' x y := by
    ext i
    simp only [Series.add_apply, map_add]
    exact finsum_add_distrib (M.act_finite ..) (M.act_finite ..)
  map_smul' r x := by
    ext i
    simp only [Series.smul_apply, map_smul]
    exact (smul_finsum' _ (M.act_finite ..)).symm


lemma act_apply (i) : M.act x i = ∑ᶠ j, ap (M.entry i j).coeHom (x j) := rfl

@[simp] lemma act_single (j) (a : El X) (i) :
    M.act (Series.single j a) i = ap (M.entry i j).coeHom a := by
  rw [act_apply, finsum_eq_single _ j]
  · simp
  · intro k hk; simp [hk]

lemma act_ext {M N : LM I (End X)} (h : ∀ x, M.act x = N.act x) : M = N := by
  ext i j
  apply End.coeHom_injective
  apply ap_ext
  intro a
  rw [← act_single, h, act_single]

lemma act_injective : Injective (act (I := I) (X := X)) :=
  fun _ _ h => act_ext (fun _ => by rw [h])

@[simp] lemma act_diagonal (f : Cell I → End X) (i) :
    (diagonal f).act x i = ap (f i).coeHom (x i) := by
  rw [act_apply, finsum_eq_single _ i]
  · simp
  · intro k hk; simp [entry_diagonal, Ne.symm hk]

@[simp] lemma act_zero : (0 : LM I (End X)).act x = 0 := by ext; simp [act_apply]

@[simp] lemma act_one : (1 : LM I (End X)).act x = x := by
  rw [← map_one (diagonal (A := End X) (I := I))]
  ext
  rw [act_diagonal]
  simp

@[simp] lemma act_add : (M + N).act x = M.act x + N.act x := by
  ext i
  simp only [act_apply, entry_add, End.coeHom_add, ap_add, Series.add_apply]
  exact finsum_add_distrib (M.act_finite ..) (N.act_finite ..)

private lemma ap_finsum {ι : Type*} {f : ι → End X} (hf : HasFiniteSupport f) (z : El X) :
    ap (∑ᶠ i, f i).coeHom z = ∑ᶠ i, ap (f i).coeHom z := by
  let φ : End X →+ El X :=
    { toFun := fun a => ap a.coeHom z
      map_zero' := by simp
      map_add' := by intros; simp }
  exact map_finsum φ hf

@[simp] lemma act_mul : (M * N).act x = M.act (N.act x) := by
  ext i
  simp only [act_apply, entry_mul, ap_finsum (M.mul_finite ..),
    End.coeHom_mul, ap_comp, map_finsum _ (N.act_finite ..)]
  obtain ⟨b, hb⟩ := x.orthant
  symm
  apply M.proper.swap N.proper i b
  intro j k h
  exact ⟨(live h).1, (live (live h).2).1, hb _ (live (live h).2).2⟩

/-- Action as a ring homomorphism. -/
def action : LM I (End X) →+* Module.End (R C) (Series I X) where
  toFun := act
  map_zero' := LinearMap.ext act_zero
  map_one' := LinearMap.ext act_one
  map_add' M N := LinearMap.ext (M.act_add N)
  map_mul' M N := LinearMap.ext (M.act_mul N)

lemma action_apply : action M = M.act := rfl

def actAdd (x : Series I X) : LM I (End X) →+ Series I X where
  toFun M := M.act x
  map_zero' := act_zero _
  map_add' _ _ := act_add ..


@[simp] lemma actAdd_apply : actAdd x M = M.act x := rfl

@[simp] lemma act_neg : (-M).act x = -(M.act x) := map_neg (actAdd x) M
@[simp] lemma act_sub : (M - N).act x = M.act x - N.act x := map_sub (actAdd x) M N
@[simp] lemma act_nsmul (n : ℕ) : (n • M).act x = n • M.act x := map_nsmul (actAdd x) n M
@[simp] lemma act_zsmul (n : ℤ) : (n • M).act x = n • M.act x := map_zsmul (actAdd x) n M
@[simp] lemma act_sum {ι : Type*} (s : Finset ι) (f : ι → LM I (End X)) :
    (∑ i ∈ s, f i).act x = ∑ i ∈ s, (f i).act x := map_sum (actAdd x) ..

lemma act_congr {M N : LM I (End X)} (h : M = N) (x : Series I X) :
    M.act x = N.act x := by rw [h]

end LM

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb
