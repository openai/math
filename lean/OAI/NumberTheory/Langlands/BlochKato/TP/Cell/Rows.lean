module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Cell.Slice
public import OAI.NumberTheory.Langlands.BlochKato.TP.Cell.Detect

/-!
# Totalization by rows
-/

@[expose] public section

noncomputable section

open Function

namespace OAI.NumberTheory.Langlands.BlochKato.TP
namespace Cell

variable {R : Type} [Ring R] {ι : Type}

open DC Finset

variable [LinearOrder ι]

/-! Shuffle signs. -/

def shuffle (σ s : Finset ι) : ℤ := ∏ i ∈ σ, sign s i

theorem sign_union (σ s : Finset ι) (h : Disjoint σ s) (i) :
    sign (σ ∪ s) i = sign σ i * sign s i := by
  unfold sign
  rw [filter_union, card_union_of_disjoint (h.mono (filter_subset ..) (filter_subset ..)),
    Nat.cast_add, alt_add]

@[simp] theorem sign_mul_self (s : Finset ι) (i) : sign s i * sign s i = 1 :=
  alt_mul_self _

@[simp] theorem shuffle_mul_self (σ s : Finset ι) : shuffle σ s * shuffle σ s = 1 := by
  simp [shuffle, ← prod_mul_distrib]

@[simp] theorem shuffle_shuffle {A : Type} [AddCommGroup A] (σ s : Finset ι) (x : A) :
    shuffle σ s • shuffle σ s • x = x := by rw [← mul_smul]; simp

@[simp] theorem shuffle_empty (s : Finset ι) : shuffle ∅ s = 1 := by simp [shuffle]

@[simp] theorem shuffle_singleton (i : ι) (s) : shuffle {i} s = sign s i := by simp [shuffle]

variable {σ s : Finset ι}

theorem shuffle_outer (h : Disjoint σ s) {i} (hi : i ∈ σ) :
    sign σ i * shuffle (σ.erase i) s = shuffle σ s * sign (σ ∪ s) i := by
  have e : shuffle (σ.erase i) s = shuffle σ s * sign s i := by
    rw [shuffle, shuffle, ← prod_erase_mul _ _ hi, mul_assoc, sign_mul_self, mul_one]
  rw [sign_union _ _ h, e, mul_left_comm]

theorem shuffle_inner (h : Disjoint σ s) {j} (hj : j ∈ s) :
    alt #σ * (sign s j * shuffle σ (s.erase j)) = shuffle σ s * sign (σ ∪ s) j := by
  have e : alt #σ * shuffle σ (s.erase j) = shuffle σ s * sign σ j := by
    rw [alt_natCast, ← prod_const, shuffle, ← prod_mul_distrib,
      shuffle, show sign σ j = (-1 : ℤ) ^ #{i ∈ σ | i < j} from alt_natCast _,
      ← prod_const, prod_filter, ← prod_mul_distrib]
    apply prod_congr rfl
    intro i hi
    rcases lt_or_gt_of_ne (show i ≠ j from fun eq ↦ disjoint_left.mp h (eq ▸ hi) hj)
      with hij | hij
    · simp [sign_erase_of_ge hij.le, hij]
    · simp [sign_erase_of_lt hj hij, not_lt.mpr hij.le]
  rw [mul_left_comm, e, sign_union _ _ h, mul_comm, mul_assoc]

/-! Outer diagram and comparison map. -/

@[instance_reducible] def rows (C : Cell R ι) (a : Set ι) : Cell R ι where
  live σ := (σ : Set ι) ⊆ aᶜ
  X σ _ := (C.row σ a).total
  res b _ _ := (C.rowArr b a).total
  convex := @convex_within _ aᶜ
  res_self σ _ x := by rw [rowArr_self, id_total]; rfl
  res_res b b' _ _ _ x := by
    rw [← C.rowArr_comp b b', Hom.comp_total]; rfl

@[simp] theorem rows_live (C : Cell R ι) (a σ) :
    (C.rows a).live σ ↔ (σ : Set ι) ⊆ aᶜ := .rfl

omit [LinearOrder ι] in
theorem out_disjoint {a : Set ι} (hσ : (σ : Set ι) ⊆ aᶜ) (hs : (s : Set ι) ⊆ a) :
    Disjoint σ s :=
  disjoint_left.mpr fun _ h k ↦ hσ h (hs k)

variable {C D : Cell R ι}

def Hom.rows (f : C ⟶c D) (a : Set ι) : C.rows a ⟶c D.rows a :=
  Hom.mkCompat _ _ (compatible_of_same (fun _ ↦ Iff.rfl))
    (fun σ _ _ ↦ (f.row σ a).total)
    (fun b _ _ _ _ x ↦
      have e := congrArg Hom.total (f.row_natural b a)
      by
        rw [Hom.comp_total, Hom.comp_total] at e
        exact congrArg (fun g ↦ g.f x) e)

theorem Hom.rows_app (f : C ⟶c D) (a σ h k) :
    (f.rows a).app σ h k = (f.row σ a).total := by rw [rows, mkCompat_app]

variable (C) (a : Set ι)

def toRowsF : C.total →ₗ[R] (C.rows a).total :=
  LinearMap.pi fun σ ↦ LinearMap.pi fun _ ↦ LinearMap.pi fun s ↦
    shuffle σ s • (C.rowAt σ a s).f.comp (LinearMap.proj (σ ∪ s))

theorem toRowsF_apply (x σ h s) :
    C.toRowsF a x σ ⟨h⟩ s = shuffle σ s • (C.rowAt σ a s).f (x (σ ∪ s)) := rfl

/-! Compatibility with the horizontal differential. -/

def faceTerm (x : C.cochains) (t : Finset ι) (i : ι) : C.full t :=
  sign t i • (C.arr (erase_subset i t)).f (x (t.erase i))

theorem hor_eq (x : C.cochains) (t) :
    C.hor x t = ∑ i ∈ t, C.faceTerm x t i := hor_apply ..

theorem rows_face_outer (x : C.cochains) (hσ : (C.rows a).live σ)
    (hs : (s : Set ι) ⊆ a) (i) (hi : i ∈ σ) :
    (C.rows a).faceTerm (C.toRowsF a x) σ i ⟨hσ⟩ s =
      shuffle σ s • (C.rowAt σ a s).f (C.faceTerm x (σ ∪ s) i) := by
  have h := out_disjoint hσ hs
  have he : (C.rows a).live (σ.erase i) := anti_within aᶜ (erase_subset ..) hσ
  rw [faceTerm, Pi.smul_apply, (C.rows a).arr_f _ he, Pi.smul_apply]
  change sign σ i • ((C.rowArr (erase_subset i σ) a).map s).f
    (C.toRowsF a x (σ.erase i) ⟨he⟩ s) = _
  have e : σ.erase i ∪ s = (σ ∪ s).erase i := by
    rw [erase_union_distrib, erase_eq_of_notMem (disjoint_left.mp h hi)]
  rw [toRowsF_apply, map_zsmul, rowArr_map, faceTerm, map_zsmul, ← mul_smul,
    shuffle_outer h hi, mul_smul, C.arr_congr e _ (erase_subset i _) x]

theorem rows_face_inner (x : C.cochains) (hσ : (C.rows a).live σ)
    (hs : (s : Set ι) ⊆ a) (i) (hi : i ∈ s) :
    alt #σ • (C.row σ a).faceTerm (C.toRowsF a x σ ⟨hσ⟩) s i =
      shuffle σ s • (C.rowAt σ a s).f (C.faceTerm x (σ ∪ s) i) := by
  have h := out_disjoint hσ hs
  have e : σ ∪ s.erase i = (σ ∪ s).erase i := by
    rw [erase_union_distrib, erase_eq_of_notMem (disjoint_left.mp h.symm hi)]
  rw [faceTerm, toRowsF_apply, map_zsmul, rowAt_arr, faceTerm, map_zsmul,
    ← mul_smul (sign s i), ← mul_smul, shuffle_inner h hi, mul_smul,
    C.arr_congr e _ (erase_subset i _) x]

theorem rows_hor (x : C.cochains) (hσ : (C.rows a).live σ)
    (hs : (s : Set ι) ⊆ a) :
    (C.rows a).hor (C.toRowsF a x) σ ⟨hσ⟩ s +
      alt #σ • (C.row σ a).hor (C.toRowsF a x σ ⟨hσ⟩) s =
      shuffle σ s • (C.rowAt σ a s).f (C.hor x (σ ∪ s)) := by
  rw [hor_eq, hor_eq, hor_eq, sum_apply, sum_apply, smul_sum, map_sum, smul_sum,
    sum_union (out_disjoint hσ hs)]
  exact congrArg₂ (· + ·) (sum_congr rfl (C.rows_face_outer a x hσ hs))
    (sum_congr rfl (C.rows_face_inner a x hσ hs))

theorem row_dead (σ) (hs : ¬(s : Set ι) ⊆ a) : Subsingleton ((C.row σ a).full s) :=
  (C.row σ a).dead fun h ↦ hs h.2

/-- Shuffle cochains to rows. -/
def toRows : C.total ⟶d (C.rows a).total where
  f := C.toRowsF a
  d_f x := by
    funext σ ⟨hσ⟩ s
    by_cases hs : (s : Set ι) ⊆ a
    swap
    · exact (C.row_dead a _ hs).elim ..
    rw [total_d, Pi.add_apply, Pi.smul_apply, pi_d, Pi.add_apply, Pi.smul_apply, toRowsF_apply]
    change _ + alt #σ • (C.row σ a).total.d _ s = _
    rw [(C.row σ a).total_d, smul_add, ← add_assoc, rows_hor _ _ _ _ hs]
    rw [toRowsF_apply, map_zsmul, DC.Hom.d_f, C.total_d, map_add, smul_add, map_zsmul,
      card_union_of_disjoint (out_disjoint hσ hs), Nat.cast_add, alt_add,
      ← mul_smul (alt _), smul_comm _ (shuffle σ s)]
  p_f i x := by
    funext σ ⟨hσ⟩ s
    by_cases hs : (s : Set ι) ⊆ a
    · change ((C.row σ a).full s).p (i - #σ - #s) (C.toRowsF a x σ ⟨hσ⟩ s) = _
      rw [toRowsF_apply, map_zsmul, DC.Hom.p_f, toRowsF_apply, C.total_p,
        card_union_of_disjoint (out_disjoint hσ hs), Nat.cast_add, sub_add_eq_sub_sub]
    · exact (C.row_dead a _ hs).elim ..

theorem toRows_f (x σ h s) :
    (C.toRows a).f x σ ⟨h⟩ s = shuffle σ s • (C.rowAt σ a s).f (x (σ ∪ s)) := rfl

theorem split_union (t : Finset ι) :
    ∃ σ s : Finset ι, (σ : Set ι) ⊆ aᶜ ∧ (s : Set ι) ⊆ a ∧ σ ∪ s = t := by
  classical
  refine ⟨{i ∈ t | i ∉ a}, {i ∈ t | i ∈ a}, fun _ h ↦ (mem_filter.mp h).2,
    fun _ h ↦ (mem_filter.mp h).2, ?_⟩
  ext i; by_cases h : i ∈ a <;> simp [h]

theorem split_unique (hσ : (σ : Set ι) ⊆ aᶜ) (hs : (s : Set ι) ⊆ a)
    {τ t : Finset ι} (hτ : (τ : Set ι) ⊆ aᶜ) (ht : (t : Set ι) ⊆ a)
    (e : σ ∪ s = τ ∪ t) : σ = τ ∧ s = t := by
  constructor <;> ext i <;> have hi : i ∈ σ ∨ i ∈ s ↔ i ∈ τ ∨ i ∈ t := by
    rw [← mem_union, ← mem_union, e]
  · exact ⟨fun h ↦ (hi.mp (.inl h)).resolve_right (fun k ↦ hσ h (ht k)),
      fun h ↦ (hi.mpr (.inl h)).resolve_right (fun k ↦ hτ h (hs k))⟩
  · exact ⟨fun h ↦ (hi.mp (.inr h)).resolve_left (fun k ↦ hτ k (hs h)),
      fun h ↦ (hi.mpr (.inr h)).resolve_left (fun k ↦ hσ k (ht h))⟩

theorem toRows_bijective : Bijective (C.toRows a).f := by
  constructor
  · intro x y e
    funext t
    obtain ⟨σ, s, hσ, hs, rfl⟩ := split_union a t
    apply (C.rowAt_bijective σ a hs).1
    rw [← shuffle_shuffle σ s ((C.rowAt σ a s).f (x _)), ← C.toRows_f a x σ hσ s, e,
      toRows_f, shuffle_shuffle]
  · intro y
    have aux (t : Finset ι) :
        ∃ x : C.full t, ∀ σ (hσ : (C.rows a).live σ) (s : Finset ι) (e : t = σ ∪ s),
          shuffle σ s • (C.rowAt σ a s).f ((C.arr e.le).f x) = y σ ⟨hσ⟩ s := by
      obtain ⟨σ, s, hσ, hs, rfl⟩ := split_union a t
      obtain ⟨x, hx⟩ := C.rowAt_surjective σ a s (shuffle σ s • y σ ⟨hσ⟩ s)
      refine ⟨x, fun τ hτ t e ↦ ?_⟩
      by_cases ht : (t : Set ι) ⊆ a
      · obtain ⟨rfl, rfl⟩ := split_unique a hσ hs hτ ht e
        rw [arr_self, hx, shuffle_shuffle]
      · exact (C.row_dead a _ ht).elim ..
    choose x hx using aux
    refine ⟨x, ?_⟩
    funext σ ⟨hσ⟩ s
    rw [toRows_f, ← hx _ σ hσ s rfl, arr_self]

theorem toRows_quasi : (C.toRows a).Quasi :=
  (C.toRows a).quasi_of_bijective (C.toRows_bijective a)

/-- Row criterion, even for infinite cubes and unbounded internal complexes. -/
theorem total_van_of_row (i : ℤ)
    (h : ∀ σ : Finset ι, (σ : Set ι) ⊆ aᶜ → (C.row σ a).total.Van (i - #σ)) :
    C.total.Van i :=
  ((C.toRows_quasi a).van i).mpr ((C.rows a).total_van i h)

variable {C a}

namespace Hom

theorem toRows_natural (f : C ⟶c D) (a) (x) :
    (f.rows a).total.f ((C.toRows a).f x) = (D.toRows a).f (f.total.f x) := by
  funext σ ⟨hσ⟩ s
  rw [(f.rows a).total_live _ _ hσ, rows_app, total_f, toRows_f, toRows_f,
    map_zsmul, row_map, total_f]

theorem total_cone_van_of_row (f : C ⟶c D) (a) (i : ℤ)
    (h : ∀ σ : Finset ι, (σ : Set ι) ⊆ aᶜ → (f.row σ a).total.cone.Van (i - #σ)) :
    f.total.cone.Van i := by
  rw [f.total.cone_van_congr _ _ _ (f.toRows_natural a) (C.toRows_quasi a) (D.toRows_quasi a)]
  apply (f.rows a).total_cone_van_of_same (fun _ ↦ Iff.rfl)
  intro σ hσ _
  rw [rows_app]
  exact h σ hσ

theorem total_through_of_row (f : C ⟶c D) (a) (i : ℤ)
    (h : ∀ σ : Finset ι, (σ : Set ι) ⊆ aᶜ → (f.row σ a).total.Through (i - #σ)) :
    f.total.Through i := by
  simp only [DC.Hom.through_iff] at *
  exact fun _ hj ↦ f.total_cone_van_of_row a _ (fun σ hσ ↦ h σ hσ _ (by omega))

theorem total_quasi_of_row (f : C ⟶c D) (a)
    (h : ∀ σ : Finset ι, (σ : Set ι) ⊆ aᶜ → (f.row σ a).total.Quasi) :
    f.total.Quasi := by
  simp only [DC.Hom.quasi_iff] at *
  exact fun _ ↦ f.total_cone_van_of_row a _ (fun σ hσ ↦ h σ hσ _)

end Hom

end Cell
end OAI.NumberTheory.Langlands.BlochKato.TP
