module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Kit
public import OAI.NumberTheory.Langlands.AcBasic
public import Mathlib.Algebra.BigOperators.Finprod

/-!
# Basic kit and vertical score bounds
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

open scoped Ac NNReal

/-! ## Basic kit properties -/

namespace Kit

variable {C : Ac.{0}} [Tensor C] {k : Kit C}
variable {W X Y Z : C}

lemma fits.mono {s t} (h : k.fits X s) (hst : s ≤ t) : k.fits X t :=
  k.fits_mono h hst

lemma fits.bip {s} (hx : k.fits X s) (hy : k.fits Y s) : k.fits (bip X Y) s :=
  k.fits_bip hx hy

lemma fits.tensor {s t} (hx : k.fits X s) (hy : k.fits Y t) : k.fits (X ⊗ₒ Y) (s+t) :=
  k.fits_tensor hx hy

lemma fits.good {s} (h : k.fits X s) : k.good X := ⟨_, h⟩

lemma good.nonneg (h : k.good X) : ∃ t : ℝ, 0 ≤ t ∧ k.fits X t :=
  let ⟨s, hs⟩ := h
  ⟨_, le_max_left 0 s, hs.mono (le_max_right ..)⟩

lemma good_zero (k : Kit C) : k.good 0 := k.fits_zero.good
lemma good_unit (k : Kit C) : k.good (tUnit C) := k.fits_unit.good

lemma good.bip (hx : k.good X) (hy : k.good Y) : k.good (bip X Y) :=
  let ⟨s, hs⟩ := hx
  let ⟨t, ht⟩ := hy
  ((hs.mono (le_max_left s t)).bip (ht.mono (le_max_right ..))).good

lemma good.tensor (hx : k.good X) (hy : k.good Y) : k.good (X ⊗ₒ Y) := by
  obtain ⟨_,h⟩ := hx
  obtain ⟨_,g⟩ := hy
  exact (h.tensor g).good

variable {a b : k.Cap} {f : Mor X Y} {ι : Type*}

lemma Free.add {g} (h : k.Free f) (h' : k.Free g) : k.Free (f+g) :=
  k.free_add h h'

lemma Free.neg (h : k.Free f) : k.Free (-f) :=
  k.free_div (-1) (by simp) _ (by simpa using h)

lemma Free.sub {g} (h : k.Free f) (h' : k.Free g) : k.Free (f-g) := by
  rw [sub_eq_add_neg]; exact h.add h'.neg

lemma Free.seq {g : Mor Y Z} (h : k.Free f) (h' : k.Free g) : k.Free (f ≫ₐ g) :=
  k.free_seq h h'

lemma Free.tensor {g : Mor W Z} (h : k.Free f) (h' : k.Free g) : k.Free (f ⊗ₐ g) :=
  k.free_tensor h h'

lemma Free.wl (h : k.Free f) (Z) : k.Free (Z ◁ₐ f) :=
  (k.free_id _).tensor h

lemma Free.wr (h : k.Free f) (Z) : k.Free (f ▷ₐ Z) :=
  h.tensor (k.free_id _)

lemma free_sum (k : Kit C) {s : Finset ι} {f : ι → Mor X Y}
    (h : ∀ i ∈ s, k.Free (f i)) : k.Free (∑ i ∈ s, f i) :=
  Finset.sum_induction f _ (fun _ _ => Free.add) (k.free_zero ..) h

lemma free_finsum (k : Kit C) [Finite ι] {f : ι → Mor X Y}
    (h : ∀ i, k.Free (f i)) : k.Free (∑ᶠ i, f i) := by
  let := Fintype.ofFinite ι
  rw [finsum_eq_sum_of_fintype]
  exact k.free_sum fun i _ => h i

lemma Free.pays (h : k.Free f) (a) : k.Pays a f := k.pays_free _ h

lemma pays_zero (k : Kit C) (a X Y) : k.Pays a (0 : Mor X Y) :=
  (k.free_zero ..).pays _

lemma Pays.add {g} (h : k.Pays a f) (h' : k.Pays a g) : k.Pays a (f+g) :=
  k.pays_add h h'

lemma Pays.seq {g : Mor Y Z} (h : k.Pays a f) (h' : k.Pays b g) :
    k.Pays (a+b) (f ≫ₐ g) :=
  k.pays_seq h h'

lemma Pays.post {g : Mor Y Z} (h : k.Pays a f) (h' : k.Free g) : k.Pays a (f ≫ₐ g) := by
  simpa using h.seq (h'.pays 0)

lemma Pays.pre {g : Mor Z X} (h : k.Pays a f) (h' : k.Free g) : k.Pays a (g ≫ₐ f) := by
  simpa using (h'.pays 0).seq h

lemma Pays.neg (h : k.Pays a f) : k.Pays a (-f) := by
  simpa using h.post (k.free_id Y).neg

lemma Pays.sub {g} (h : k.Pays a f) (h' : k.Pays a g) : k.Pays a (f-g) := by
  rw [sub_eq_add_neg]; exact h.add h'.neg

lemma Pays.left (h : k.Pays a f) (b) : k.Pays (a+b) f := by
  simpa using h.seq ((k.free_id Y).pays b)

lemma Pays.right (h : k.Pays b f) (a) : k.Pays (a+b) f := by
  rw [add_comm]; exact h.left _

lemma Pays.tensor {g : Mor W Z} (h : k.Pays a f) (h' : k.Pays b g) :
    k.Pays (a+b) (f ⊗ₐ g) :=
  k.pays_tensor h h'

lemma Pays.wl (h : k.Pays a f) (Z) : k.Pays a (Z ◁ₐ f) := by
  simpa using ((k.free_id Z).pays 0).tensor h

lemma Pays.wr (h : k.Pays a f) (Z) : k.Pays a (f ▷ₐ Z) := by
  simpa using h.tensor ((k.free_id Z).pays 0)

lemma pays_sum (k : Kit C) {a : k.Cap} {s : Finset ι} {f : ι → Mor X Y}
    (h : ∀ i ∈ s, k.Pays a (f i)) : k.Pays a (∑ i ∈ s, f i) :=
  Finset.sum_induction f _ (fun _ _ => Pays.add) (k.pays_zero ..) h

lemma pays_finsum (k : Kit C) [Finite ι] {a : k.Cap} {f : ι → Mor X Y}
    (h : ∀ i, k.Pays a (f i)) : k.Pays a (∑ᶠ i, f i) := by
  let := Fintype.ofFinite ι
  rw [finsum_eq_sum_of_fintype]
  exact k.pays_sum fun i _ => h i

lemma pays_all (k : Kit C) [Finite ι] {X Y : ι → C} (f : ∀ i, Mor (X i) (Y i)) :
    ∃ a, ∀ i, k.Pays a (f i) := by
  classical
  let := Fintype.ofFinite ι
  choose c hc using fun i => k.exists_pays (f i)
  refine ⟨∑ i, c i, fun i => ?_⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  exact (hc i).left _

end Kit

/-! ## Band and validity for vertical scores -/

namespace Dress

variable {C : Ac.{0}} [Tensor C] {k : Kit C}
variable {X : C} {A B : Dress C}

lemma valid_one (k : Kit C) : Valid k .one := trivial

lemma valid_leaf (h : k.good X) (c) : Valid k (.leaf X c) := h

lemma Valid.pair (h : A.Valid k) (h' : B.Valid k) : (A.pair B).Valid k := ⟨h,h'⟩

lemma Valid.good (h : A.Valid k) : k.good A.obj := by
  induction A using Dress.ind with
  | one => exact k.good_unit
  | leaf => exact h
  | pair _ _ a b => exact (a h.1).tensor (b h.2)

lemma band_one (k : Kit C) : Band k .one 0 := (le_refl (0:ℝ))

lemma band_leaf {s : ℝ} (hs : 0 ≤ s) (h : k.fits X s) (c) :
    Band k (.leaf X c) (c * s : ℝ) :=
  ⟨_, hs, h, le_rfl⟩

lemma band_leaf_zero (h : k.good X) : Band k (.leaf X 0) 0 := by
  obtain ⟨s,hs,h⟩ := h.nonneg
  simpa using band_leaf hs h 0

variable {a b : ℝ}

lemma Band.mono (h : A.Band k a) (hab : a ≤ b) : A.Band k b := by
  cases A using Dress.ind with
  | one => exact le_trans h hab
  | leaf =>
    obtain ⟨s,hs,hx,u⟩ := h
    exact ⟨s,hs,hx,u.trans hab⟩
  | pair =>
    obtain ⟨x,y,hx,hy,u⟩ := h
    exact ⟨x,y,hx,hy,u.trans hab⟩

lemma Band.pair (h : A.Band k a) (h' : B.Band k b) : (A.pair B).Band k (a+b) :=
  ⟨_, _, h, h', le_rfl⟩

lemma Band.nonneg (h : A.Band k a) : 0 ≤ a := by
  induction A using Dress.ind generalizing a with
  | one => exact h
  | leaf =>
    obtain ⟨s,hs,_,w⟩ := h
    exact le_trans (mul_nonneg (by simp) hs) w
  | pair _ _ i j =>
    obtain ⟨_,_,hx,hy,w⟩ := h
    exact le_trans (add_nonneg (i hx) (j hy)) w

lemma Valid.band (h : A.Valid k) : ∃ a, A.Band k a := by
  induction A using Dress.ind with
  | one => exact ⟨_,band_one k⟩
  | leaf _ c =>
    obtain ⟨s,hs,h⟩ := h.good.nonneg
    exact ⟨_, band_leaf hs h c⟩
  | pair _ _ i j =>
    obtain ⟨a,ha⟩ := i h.1
    obtain ⟨b,hb⟩ := j h.2
    exact ⟨_,ha.pair hb⟩

lemma Band.valid (h : A.Band k a) : A.Valid k := by
  induction A using Dress.ind generalizing a with
  | one => exact valid_one k
  | leaf =>
    obtain ⟨_,_,hx,_⟩ := h
    exact hx.good
  | pair _ _ i j =>
    obtain ⟨_,_,hx,hy,_⟩ := h
    exact (i hx).pair (j hy)

end Dress

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
