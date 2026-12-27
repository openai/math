module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jets.Theatre
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Sheet.SheetBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Rank

/-!
# Simultaneous slot reads

A finite family of reads is jointly surjective as soon as its kernel
has the smallest possible size. Here we give a few subobject consequences,
avoiding explicit biproducts. Application to simultaneous slot reads
when the issuing wire is wide enough.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jets

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open BSD.P2 BSD.SharedCat
open Subobject

universe v u
variable {C : Type u} [Category.{v} C] [Abelian C] [Length C]
variable [Length.Complete C]
variable {X Y : C} {ι : Type*} {A B : ι → C}

/-- Impose simultaneous constraints along a family of arrows. -/
@[expose] def impose (f : ∀ i, X ⟶ A i) (U : ∀ i, Subobject (A i)) : Subobject X :=
  ⨅ i, (U i).pull (f i)

variable {f : ∀ i, X ⟶ A i} {g : ∀ i, Y ⟶ B i}
variable {U V : ∀ i, Subobject (A i)}

theorem le_impose {S : Subobject X} :
    S ≤ impose f U ↔ ∀ i, S.push (f i) ≤ U i := by
  simp only [impose, le_iInf_iff, push_le_iff_le_pull]

theorem impose_mono (f : ∀ i, X ⟶ A i) (le : ∀ i, U i ≤ V i) :
    impose f U ≤ impose f V := iInf_mono fun i => pull_mono _ (le i)

section
variable (f U V)

theorem impose_top : impose f (fun _ => ⊤) = ⊤ := top_unique (le_impose.mpr fun _ => le_top)

theorem impose_bot : impose f (fun _ => ⊥) = ⨅ i, kernelSubobject (f i) :=
  iInf_congr fun _ => pull_bot _

theorem impose_inf : impose f (fun i => U i ⊓ V i) = impose f U ⊓ impose f V := by
  simp only [impose, pull_inf, iInf_inf_eq]

theorem impose_iInf {κ : Sort*} (W : κ → ∀ i, Subobject (A i)) :
    impose f (fun i => ⨅ j, W j i) = ⨅ j, impose f (W j) := by
  simp only [impose, pull_iInf]; exact iInf_comm

end

theorem pull_impose (F : X ⟶ Y) (G : ∀ i, A i ⟶ B i) (sq : ∀ i, F ≫ g i = f i ≫ G i) (W) :
    (impose g W).pull F = impose f (fun i => (W i).pull (G i)) := by
  simp only [impose, pull_iInf, ← pull_comp, sq]

variable [Fintype ι]

theorem impose_bound (f : ∀ i, X ⟶ A i) (U V) :
    dirDist (impose f U) (impose f V) ≤ ∑ i, dirDist (U i) (V i) := by
  have h := dirDist_finset_inf_le Finset.univ
    (fun i => (U i).pull (f i)) (fun i => (V i).pull (f i))
  simp [Finset.inf_eq_iInf] at h
  exact h.trans (Finset.sum_le_sum fun i _ => dirDist_pull_le ..)

/-- Independent reads. -/
@[expose] def Survey (f : ∀ i, X ⟶ A i) : Prop :=
  len X - size (⨅ i, kernelSubobject (f i)) = ∑ i, len (A i)

/-- Reads give a full decomposition. -/
structure Partition (f : ∀ i, X ⟶ A i) : Prop where
  survey : Survey f
  full : len X = ∑ i, len (A i)

theorem Survey.impose_size (h : Survey f) (U) :
    len X - size (impose f U) = ∑ i, (len (A i) - size (U i)) := by
  have h₁ := impose_bound f (fun _ => ⊤) U
  have h₂ := (size_sub_le_dirDist ..).trans (impose_bound f U (fun _ => ⊥))
  rw [impose_bot] at h₂
  simp only [impose_top, dirDist_top_left, size_top] at h₁
  simp only [dirDist_bot] at h₂
  unfold Survey at h
  rw [Finset.sum_sub_distrib] at h₁ ⊢
  linarith

theorem Partition.impose_size (h : Partition f) (U) :
    size (impose f U) = ∑ i, size (U i) := by
  have H := h.survey.impose_size U
  rwa [h.full, Finset.sum_sub_distrib, sub_right_inj] at H

theorem Partition.impose_bot (h : Partition f) : impose f (fun _ => ⊥) = ⊥ :=
  (eq_of_le_of_size_eq bot_le (by simp [h.impose_size])).symm

theorem Survey.impose_sup (h : Survey f) (U V) :
    impose f (fun i => U i ⊔ V i) = impose f U ⊔ impose f V := by
  refine (eq_of_le_of_size_eq
    (sup_le (impose_mono f fun _ => le_sup_left) (impose_mono f fun _ => le_sup_right)) ?_).symm
  have m := size_inf_add_size_sup (impose f U) (impose f V)
  rw [← impose_inf] at m
  have w := Finset.sum_congr (s₁ := Finset.univ) rfl
    (fun i _ => size_inf_add_size_sup (U i) (V i))
  have s := h.impose_size
  simp only [Finset.sum_add_distrib] at w
  simp only [Finset.sum_sub_distrib] at s
  linarith [s U, s V, s (fun i => U i ⊓ V i), s (fun i => U i ⊔ V i)]

theorem Partition.push_impose (h : Partition f) (k : Partition g) (F : X ⟶ Y)
    (G : ∀ i, A i ⟶ B i) (sq : ∀ i, F ≫ g i = f i ≫ G i) (U) :
    (impose f U).push F = impose g (fun i => (U i).push (G i)) := by
  have ker := pull_impose F G sq (fun _ => ⊥)
  simp only [k.impose_bot, pull_bot] at ker
  apply eq_of_le_of_size_eq
  · rw [push_le_iff_le_pull, pull_impose F G sq]
    exact impose_mono f fun _ => push_le_iff_le_pull.mp le_rfl
  · have e := size_inf_add_size_push F (impose f U)
    rw [ker, ← impose_inf, h.impose_size, h.impose_size] at e
    rw [k.impose_size]
    exact add_left_cancel (e.trans (by
      rw [← Finset.sum_add_distrib]; simp only [size_inf_add_size_push]))

/-! ## Simultaneous reads -/

namespace Theatre

variable {P : ProCompletion C} (T : Theatre P) {S : ι → Sector} {p : Pole} {h : ι → ℝ}

omit [Length.Complete C] [Fintype ι] in
private theorem inf_cut {u : ι → Pole}
    (hu : ∀ i, 0 ≤ u i) (hd : Pairwise (fun i j => apart (u i) (u j))) (s : Finset ι) :
    s.inf (fun i => T.W.cut (sub_le_self p (hu i))) =
      T.W.cut (sub_le_self p (Finset.sum_nonneg (s := s) fun i _ => hu i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.inf_empty, ← T.W.cut_refl p]
    exact T.W.cut_congr _ _ (by simp)
  | @insert i s hi ih =>
    rw [Finset.inf_insert, ih, Sheet.meet]
    apply T.W.cut_congr
    rw [Finset.sum_insert hi]
    ext x
    simp only [Pole.inf_apply, Pole.sub_apply, Pole.add_apply]
    by_cases hx : u i x = 0
    · rw [hx, sub_zero, zero_add]
      exact inf_eq_right.mpr (sub_le_self _ (Finset.sum_nonneg (s := s) (fun j _ => hu j) x))
    have hsum : (∑ j ∈ s, u j) x = 0 := by
      rw [Pole.sum_apply]
      exact Finset.sum_eq_zero fun j hj =>
        (hd (ne_of_mem_of_not_mem hj hi).symm x).resolve_left hx
    rw [hsum, sub_zero, add_zero]
    exact inf_eq_left.mpr (sub_le_self _ (hu i x))

theorem iInf_kernel_read (ha : Pairwise (fun i j => apart (S i).pole (S j).pole))
    (hp : ∀ i, (S i).At p (h i)) (d : ι → ℝ) :
    (⨅ i, kernelSubobject (T.read (S i) (h i) (d i) p)) =
      T.W.cut (sub_le_self p (Finset.sum_nonneg (s := Finset.univ)
        fun i _ => (S i).depth_nonneg (d i))) := by
  have hd : Pairwise fun i j => apart ((d i)⁺ • (S i).pole) ((d j)⁺ • (S j).pole) := by
    intro i j ne x
    rcases ha ne x with e|e
    · left; simp [e]
    · right; simp [e]
  rw [← T.inf_cut (fun i => (S i).depth_nonneg (d i)) hd]
  simp only [Finset.inf_eq_iInf, Finset.mem_univ, iInf_true]
  exact iInf_congr fun i => T.kernel_read (hp i) _

theorem survey_read (ha : Pairwise (fun i j => apart (S i).pole (S j).pole))
    (hp : ∀ i, (S i).At p (h i)) {d : ι → ℝ}
    (hw : ∑ i, (d i)⁺ * (S i).width ≤ p.width) :
    Survey (fun i => T.read (S i) (h i) (d i) p) := by
  have hpw := (Finset.sum_nonneg fun i _ => mul_nonneg (posPart_nonneg _) (S i).width_nonneg).trans hw
  rw [Survey, T.iInf_kernel_read ha hp, Sheet.size_cut, len_obj, len_obj,
    posPart_eq_self.mpr hpw]
  simp only [Pole.width_sub, Pole.width_sum, Pole.width_smul]
  rw [posPart_eq_self.mpr (sub_nonneg.mpr hw), ← sub_mul, sub_sub_cancel, Finset.sum_mul]
  simp [Run.len_slot, run_weight, mul_assoc, posPart_def]

theorem partition_read (ha : Pairwise (fun i j => apart (S i).pole (S j).pole))
    (hp : ∀ i, (S i).At p (h i)) {d : ι → ℝ}
    (hw : ∑ i, (d i)⁺ * (S i).width = p.width) :
    Partition (fun i => T.read (S i) (h i) (d i) p) where
  survey := T.survey_read ha hp hw.le
  full := by
    have nn : 0 ≤ ∑ i, (d i)⁺ * (S i).width :=
      Finset.sum_nonneg fun i _ => mul_nonneg (posPart_nonneg _) (S i).width_nonneg
    rw [T.len_obj, ← hw, posPart_eq_self.mpr nn, Finset.sum_mul]
    simp [Run.len_slot, run_weight, mul_assoc, posPart_def]

end Theatre
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jets
