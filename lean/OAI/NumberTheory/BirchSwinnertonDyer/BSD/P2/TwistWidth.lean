module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.TwistRestrict
import Mathlib.Algebra.Group.Support

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
open scoped Classical


variable {I J K P S : Type*} [AddCommGroup S] [PartialOrder S] [SeamFlip S]
variable [AddCommGroup P] [PartialOrder P]

namespace SeamTuple

open Function

/-- Local finiteness of a seam family. -/
def RowFinite (s : SeamTuple I S) : Prop := ∀ i, (support (s i)).Finite

variable {s t : SeamTuple I S}
theorem rowFinite_of_finite [Finite I] (s : SeamTuple I S) : s.RowFinite :=
  fun _ => Set.toFinite _

@[simp] theorem rowFinite_zero : RowFinite (0 : SeamTuple I S) := by
  intro i
  change (support (0 : I → S)).Finite
  simp

@[simp] theorem rowFinite_pair (i j : I) (x : S) : (pair i j x).RowFinite := by
  intro k
  refine ((Set.finite_singleton j).insert i).subset ?_
  intro l
  contrapose
  simp [pair_apply]
  intro h h'
  simp [h,h']

theorem RowFinite.add (hs : s.RowFinite) (ht : t.RowFinite) : (s+t).RowFinite :=
  fun i => ((hs i).union (ht i)).subset (support_add _ _)

theorem RowFinite.neg (hs : s.RowFinite) : (-s).RowFinite := by
  intro i
  change (support (-s i)).Finite
  simpa using hs i

theorem RowFinite.sub (hs : s.RowFinite) (ht : t.RowFinite) : (s-t).RowFinite := by
  simpa [sub_eq_add_neg] using hs.add ht.neg

theorem RowFinite.sum (u : Finset K) (x : K → SeamTuple I S)
    (h : ∀ i ∈ u, (x i).RowFinite) : (∑ i ∈ u, x i).RowFinite := by
  induction u using Finset.induction with
  | empty => simp
  | insert _ _ hi ih =>
    simp only [Finset.forall_mem_insert] at h
    rw [Finset.sum_insert hi]
    exact h.1.add (ih h.2)

theorem RowFinite.restrict (hs : s.RowFinite) (f : J ↪ I) : (s.restrict f).RowFinite :=
  fun _ => (hs _).preimage f.injective.injOn
theorem RowFinite.extend (hs : s.RowFinite) (f : I ↪ J) : (s.extend f).RowFinite := by
  intro j
  by_cases hj : j ∈ Set.range f
  · rcases hj with ⟨i,rfl⟩
    refine ((hs i).image f).subset ?_
    intro k hk
    by_cases h : k ∈ Set.range f
    · rcases h with ⟨_,rfl⟩
      exact ⟨_,by simpa using hk,rfl⟩
    · simp [h] at hk
  · have : s.extend f j = 0 := funext (extend_eq_zero_left _ _ hj)
    simp [this]

@[simp] theorem rowFinite_extend_iff (f : I ↪ J) :
    (s.extend f).RowFinite ↔ s.RowFinite :=
  ⟨fun h => by simpa using h.restrict f, fun h => h.extend _⟩

theorem RowFinite.interval {x : SeamTuple I S} (hs : s.RowFinite) (ht : t.RowFinite)
    (h : s ≤ x) (h' : x ≤ t) : x.RowFinite := by
  intro i
  refine ((hs i).union (ht i)).subset ?_
  intro j
  contrapose
  simp
  intro h₁ h₂
  exact le_antisymm ((h' i j).trans h₂.le) (h₁.ge.trans (h i j))

variable {W : Type*} [AddCommGroup W] [PartialOrder W] [Mass S W]

theorem RowFinite.mass_finite (hs : s.RowFinite) (i) : HasFiniteSupport (fun j => mass (s i j)) :=
  (hs i).subset (by intro j; contrapose; simp; intro h; simp [h])

theorem offset_eq_sum [Fintype I] (s : SeamTuple I S) (i) :
    s.offset i = ∑ j, mass (s i j) := finsum_eq_sum_of_fintype _
@[simp] theorem offset_zero : offset (0 : SeamTuple I S) = 0 := by
  ext; simp [offset]

@[simp] theorem offset_neg (s : SeamTuple I S) : (-s).offset = -s.offset := by
  ext; simp [offset,finsum_neg_distrib]

theorem offset_add_of_rowFinite (hs : s.RowFinite) (ht : t.RowFinite) :
    (s+t).offset = s.offset + t.offset := by
  ext i
  simpa [offset] using finsum_add_distrib (hs.mass_finite i) (ht.mass_finite i)

@[simp] theorem offset_add [Finite I] (s t : SeamTuple I S) :
    (s+t).offset = s.offset + t.offset :=
  offset_add_of_rowFinite (rowFinite_of_finite _) (rowFinite_of_finite _)

theorem offset_sub_of_rowFinite (hs : s.RowFinite) (ht : t.RowFinite) :
    (s-t).offset = s.offset - t.offset := by
  rw [sub_eq_add_neg, offset_add_of_rowFinite hs ht.neg, offset_neg, sub_eq_add_neg]

@[simp] theorem offset_sub [Finite I] (s t : SeamTuple I S) :
    (s-t).offset = s.offset - t.offset :=
  offset_sub_of_rowFinite (rowFinite_of_finite _) (rowFinite_of_finite _)

theorem offset_sum_of_rowFinite (u : Finset K) (x : K → SeamTuple I S)
    (h : ∀ i ∈ u, (x i).RowFinite) :
    (∑ i ∈ u, x i).offset = ∑ i ∈ u, (x i).offset := by
  ext i
  simp only [offset,sum_apply,map_sum,Finset.sum_apply]
  exact finsum_sum_comm _ _ (fun j hj => (h j hj).mass_finite i)
@[simp] theorem offset_sum [Finite I] (u : Finset K) (x : K → SeamTuple I S) :
    (∑ i ∈ u, x i).offset = ∑ i ∈ u, (x i).offset :=
  offset_sum_of_rowFinite _ _ (fun _ _ => rowFinite_of_finite _)

variable {i j k : I}

theorem offset_congr (h : ∀ j, s i j = t i j) : s.offset i = t.offset i := by
  simp [offset,h]

theorem offset_eq_zero (h : ∀ j, s i j = 0) : s.offset i = 0 := by
  simpa using offset_congr (t := 0) h

@[simp] theorem offset_pair_left (h : i ≠ j) (x : S) :
    (pair i j x).offset i = mass x := by
  unfold offset
  rw [finsum_eq_single _ j]
  · simp [h]
  · intro k hk
    simp [pair_apply,h,hk]

@[simp] theorem offset_pair_right (h : i ≠ j) (x : S) :
    (pair i j x).offset j = mass (rev x) := by
  rw [← pair_rev, offset_pair_left h.symm]

@[simp] theorem offset_pair_outside (hi : k ≠ i) (hj : k ≠ j) (x : S) :
    (pair i j x).offset k = 0 :=
  offset_eq_zero (by simp [pair_apply, hi, hj])

theorem offset_pair (h : i ≠ j) (x : S) (k) [DecidableEq I] :
    (pair i j x).offset k = if k = i then mass x else if k = j then mass (rev x) else 0 := by
  split_ifs with h₁ h₂
  · subst k; simp [h]
  · subst k; simp [h]
  · simp [h₁,h₂]

theorem offset_restrict (s : SeamTuple I S) (f : J ↪ I) (j) :

    (s.restrict f).offset j = ∑ᶠ i ∈ Set.range f, mass (s (f j) i) :=
  by symm; rw [finsum_mem_range f.injective]; rfl

theorem offset_restrict_of_zero (f : J ↪ I) (j) (h : ∀ k ∉ Set.range f, s (f j) k = 0) :
    (s.restrict f).offset j = s.offset (f j) := by
  rw [offset_restrict,offset,finsum_mem_def]
  apply finsum_congr
  intro k
  by_cases hk : k ∈ Set.range f
  · simp [hk]
  · simp [hk, h _ hk]

@[simp] theorem offset_extend (s : SeamTuple I S) (f : I ↪ J) (i) :
    (s.extend f).offset (f i) = s.offset i := by
  rw [← offset_restrict_of_zero _ _ (fun _ hk => extend_eq_zero_right _ _ _ hk),
    restrict_extend]

@[simp] theorem offset_extend_outside (s : SeamTuple I S) (f : I ↪ J)
    {j} (hj : j ∉ Set.range f) : (s.extend f).offset j = 0 :=
  offset_eq_zero (extend_eq_zero_left _ _ hj)

variable [IsOrderedAddMonoid W]

theorem offset_nonneg (h : 0 ≤ s) : 0 ≤ s.offset :=
  fun _ => finsum_nonneg (fun _ => map_nonneg _ (h _ _))

theorem mass_le_offset (hs : s.RowFinite) (h : 0 ≤ s) (i j) : mass (s i j) ≤ s.offset i :=
  single_le_finsum _ (hs.mass_finite i) (fun _ => map_nonneg _ (h _ _))

theorem offset_le (hs : s.RowFinite) (ht : t.RowFinite) (h : s ≤ t) : s.offset ≤ t.offset :=
  fun _ => _root_.finsum_le_finsum (hs.mass_finite _) (ht.mass_finite _)
    (fun _ => mass.monotone' (h _ _))
theorem offset_mono [Finite I] : Monotone (offset : SeamTuple I S → I → W) :=
  fun _ _ => offset_le (rowFinite_of_finite _) (rowFinite_of_finite _)

def offsetHom [Finite I] : SeamTuple I S →+o (I → W) where
  toFun := offset
  map_zero' := offset_zero
  map_add' := offset_add
  monotone' := offset_mono

@[simp] theorem offsetHom_apply [Finite I] (s : SeamTuple I S) :
    offsetHom s = s.offset := rfl

end SeamTuple

namespace Twist

variable {D E : Twist I P S}

theorem rowFinite_of_support (h : D.support.Finite) : D.seam.RowFinite := by
  intro i
  refine h.subset ?_
  intro j
  contrapose
  simpa using D.seam_eq_zero_right i

variable {W : Type*} [AddCommGroup W] [PartialOrder W] [Mass S W] [Mass P W]

theorem width_def (D : Twist I P S) (i) :
    D.width i = mass (D.pole i) + D.seam.offset i := rfl

@[simp] theorem width_zero : width (0 : Twist I P S) = 0 := by ext; simp [width]

@[simp] theorem width_neg (D : Twist I P S) : (-D).width = -D.width := by
  ext; simp [width,add_comm]

theorem width_add_of_rowFinite (hD : D.seam.RowFinite) (hE : E.seam.RowFinite) :
    (D + E).width = D.width + E.width := by
  ext
  simp [width,SeamTuple.offset_add_of_rowFinite hD hE,add_add_add_comm]

@[simp] theorem width_add [Finite I] (D E : Twist I P S) :
    (D + E).width = D.width + E.width :=
  width_add_of_rowFinite (SeamTuple.rowFinite_of_finite _) (SeamTuple.rowFinite_of_finite _)
theorem width_sub_of_rowFinite (hD : D.seam.RowFinite) (hE : E.seam.RowFinite) :
    (D - E).width = D.width - E.width := by
  have h : (-E).seam.RowFinite := hE.neg
  rw [sub_eq_add_neg,width_add_of_rowFinite hD h,width_neg,sub_eq_add_neg]

@[simp] theorem width_sub [Finite I] (D E : Twist I P S) :
    (D - E).width = D.width - E.width :=
  width_sub_of_rowFinite (SeamTuple.rowFinite_of_finite _) (SeamTuple.rowFinite_of_finite _)

theorem width_sum_of_rowFinite (u : Finset K) (x : K → Twist I P S)
    (h : ∀ i ∈ u, (x i).seam.RowFinite) :
    (∑ i ∈ u, x i).width = ∑ i ∈ u, (x i).width := by
  ext
  simp [width,SeamTuple.offset_sum_of_rowFinite _ _ h,Finset.sum_add_distrib]

@[simp] theorem width_sum [Finite I] (u : Finset K) (x : K → Twist I P S) :
    (∑ i ∈ u, x i).width = ∑ i ∈ u, (x i).width :=
  width_sum_of_rowFinite _ _ (fun _ _ => SeamTuple.rowFinite_of_finite _)

variable {i j k : I}

theorem width_congr (hp : D.pole i = E.pole i) (hs : ∀ j, D.seam i j = E.seam i j) :
    D.width i = E.width i := by rw [width,width,hp,SeamTuple.offset_congr hs]

theorem width_eq_zero (h : i ∉ D.support) : D.width i = 0 := by
  simpa using width_congr (E := 0) (D.pole_eq_zero h) (D.seam_eq_zero_left h)
@[simp] theorem width_rectangle (p : I → P) (i) :
    (rectangle (S := S) p).width i = mass (p i) := by simp [width]

theorem width_add_rectangle (D : Twist I P S) (p : I → P) (i) :
    (D + rectangle p).width i = D.width i + mass (p i) := by
  simp [width,add_right_comm]

@[simp] theorem width_unary_eq (i : I) (p : P) :
    (unary (S := S) i p).width i = mass p := by simp [width]

@[simp] theorem width_unary_ne (h : j ≠ i) (p : P) :
    (unary (S := S) i p).width j = 0 := by simp [width,h]

theorem width_unary (i : I) (p : P) (j) [DecidableEq I] :
    (unary (S := S) i p).width j = if j = i then mass p else 0 := by
  by_cases h : j = i <;> simp [h]

@[simp] theorem width_pair_left (h : i ≠ j) (x : S) :
    (pair (P := P) i j x).width i = mass x := by simp [width,h]

@[simp] theorem width_pair_right (h : i ≠ j) (x : S) :
    (pair (P := P) i j x).width j = mass (rev x) := by simp [width,h]

@[simp] theorem width_pair_outside (hi : k ≠ i) (hj : k ≠ j) (x : S) :
    (pair (P := P) i j x).width k = 0 := by simp [width,hi,hj]

theorem width_pair (h : i ≠ j) (x : S) (k) [DecidableEq I] :
    (pair (P := P) i j x).width k =
      if k = i then mass x else if k = j then mass (rev x) else 0 := by
  simp [width, SeamTuple.offset_pair h]

theorem width_restrict_of_zero (f : J ↪ I) (j) (h : ∀ k ∉ Set.range f, D.seam (f j) k = 0) :
    (D.restrict f).width j = D.width (f j) := by
  simp [width, SeamTuple.offset_restrict_of_zero f j h]

@[simp] theorem width_extend (D : Twist I P S) (f : I ↪ J) (i) :
    (D.extend f).width (f i) = D.width i := by simp [width]

@[simp] theorem width_extend_outside (D : Twist I P S) (f : I ↪ J)
    {j} (hj : j ∉ Set.range f) : (D.extend f).width j = 0 := by simp [width,hj]

variable [IsOrderedAddMonoid W]

theorem width_nonneg (h : 0 ≤ D) : 0 ≤ D.width :=
  fun _ => add_nonneg (map_nonneg _ (h.1 _)) (SeamTuple.offset_nonneg h.2 _)

theorem width_le (hD : D.seam.RowFinite) (hE : E.seam.RowFinite) (h : D ≤ E) :
    D.width ≤ E.width :=
  fun _ => add_le_add (mass.monotone' (h.1 _)) (SeamTuple.offset_le hD hE h.2 _)

theorem width_mono [Finite I] : Monotone (width : Twist I P S → I → W) :=
  fun _ _ => width_le (SeamTuple.rowFinite_of_finite _) (SeamTuple.rowFinite_of_finite _)

def widthHom [Finite I] : Twist I P S →+o (I → W) where
  toFun := width
  map_zero' := width_zero
  map_add' := width_add
  monotone' := width_mono

@[simp] theorem widthHom_apply [Finite I] (D : Twist I P S) :
    widthHom D = D.width := rfl

end Twist
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
