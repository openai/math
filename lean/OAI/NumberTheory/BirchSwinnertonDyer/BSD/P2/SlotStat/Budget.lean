module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Twist.Wide
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SlotDefs
public import Mathlib.Basic.Real.Basic
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.Linarith

/-!
# Strict budget extension
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SlotStat

open BSD.SharedCat Twist Finset Filter
open SeamTuple (due)
open scoped Classical

variable {I P S : Type*} [Fintype I]
  [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Mass P ℝ]
  [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Mass S ℝ]
  [SeamFlip S] [Apart S] [Nulls S]
variable {t v : Finset I} {D E : Twist I P S}

local notation "T" => Twist I P S

-- Uniform blocks of assumptions in this proof.

def Slack (d : SeamTuple I S) (t : Finset I) (w : I → ℝ) : Prop :=
  ∃ c, d.Bill t c ∧ ∀ i ∈ t, due t c i < w i

def Room (D : T) (t : Finset I) : Prop :=
  Slack D.seam t D.width

theorem Slack.fits {I S : Type*} [Fintype I]
    [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Mass S ℝ]
    [SeamFlip S] [Apart S] [Nulls S] {t : Finset I}
    {d : SeamTuple I S} {w} (h : Slack d t w) : d.Fits t w :=
  let ⟨_,hc,h⟩ := h
  hc.fits_of_le fun _ hi => (h _ hi).le

theorem Room.big {I P S : Type*} [Fintype I]
    [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Mass P ℝ]
    [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Mass S ℝ]
    [SeamFlip S] [Apart S] [Nulls S] {t : Finset I} {D : Twist I P S}
    (h : Room D t) : D.BigOn t 0 := by
  simpa [Twist.BigOn] using Slack.fits h

theorem Room.of_null {I P S : Type*} [Fintype I]
    [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Mass P ℝ]
    [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Mass S ℝ]
    [SeamFlip S] [Apart S] [Nulls S] {t : Finset I} {D : Twist I P S}
    (hn : ∀ i ∈ t, ∀ j ∈ t, D.seam i j ∈ nulls S)
    (hw : ∀ i ∈ t, 0 < D.width i) : Room D t :=
  ⟨0,.of_null hn,fun i hi => by simpa using hw i hi⟩

@[simp] theorem Room.empty : Room D ∅ := .of_null (by simp) (by simp)

theorem Room.add {I P S : Type*} [Fintype I]
    [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Mass P ℝ]
    [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Mass S ℝ]
    [SeamFlip S] [Apart S] [Nulls S] {t : Finset I} {D E : Twist I P S}
    (h : Room D t) (he : ∀ i ∈ t, i ∉ E.support) :
    Room (D + E) t := by
  obtain ⟨_,hc,h⟩ := h
  exact ⟨_,hc.congr (fun i hi _ _ => by simp [seam_eq_zero_left _ (he i hi)]),
    fun i hi => by simpa [width_eq_zero (he i hi)] using h i hi⟩

variable [SeamSite S]

variable (S) in
/-- Arbitrarily small allowances at the first endpoint. -/
def Cheap : Prop :=
  ∀ (x : S) {e : ℝ}, 0 < e → ∃ a b, Allowance x a b ∧ a ≤ e

/-- Extend a budget with slack on t to t∪v. -/
theorem Slack.expand {d : SeamTuple I S} {w : I → ℝ} (h : Slack d t w)
    (hc : Cheap S) (v : Finset I) :
    ∃ B : I → ℝ, ∀ w' : I → ℝ,
      (∀ i ∈ t, w i ≤ w' i) → (∀ i ∈ v, B i < w' i) → Slack d (t ∪ v) w' := by
  obtain ⟨c,hb,h⟩ := h
  let u := (t ∪ v) \ t
  have npos : 0 < (u.card : ℝ) + 1 := by positivity
  let fee (i : I) := (w i - due t c i) / ((u.card : ℝ) + 1)
  have hp (i) (hi : i ∈ t) : 0 < fee i := div_pos (sub_pos.mpr (h i hi)) npos
  obtain ⟨c',hb',-,hle⟩ := hb.enlarge (c' := fun i _ => fee i)
    (V := (↑(t ∪ v : Finset I))) subset_union_left (Set.toFinite _)
    (fun i hi _ _ => hc _ (hp i hi))
  refine ⟨due (↑(t ∪ v : Finset I)) c',fun w' ht hv => ⟨_,hb',fun i hi => ?_⟩⟩
  rcases mem_union.mp hi with hit|hiv
  · refine lt_of_lt_of_le ?_ (ht i hit)
    refine lt_of_le_of_lt (hle i hit) ?_
    rw [← coe_sdiff, SeamTuple.due_finset u, sum_const, nsmul_eq_mul]
    have : fee i * ((u.card : ℝ) + 1) = w i - due t c i := div_mul_cancel₀ _ npos.ne'
    linarith [hp i hit]
  · exact hv i hiv

/-- Gaining enough for v and no loss on t. -/
def Clears (t v : Finset I) (M : ℝ) (δ : I → ℝ) : Prop :=
  (∀ i ∈ t, 0 ≤ δ i) ∧ (∀ i ∈ v, M ≤ δ i)

def Paid (t v : Finset I) (M : ℝ) (D : T) : Prop :=
  ∀ δ : I → ℝ, Clears t v M δ → Slack D.seam (t ∪ v) (D.width + δ)

theorem Room.paid {I P S : Type*} [Fintype I]
    [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Mass P ℝ]
    [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Mass S ℝ]
    [SeamFlip S] [Apart S] [Nulls S] {t : Finset I} {D : Twist I P S}
    [SeamSite S]
    (h : Room D t) (hc : Cheap S) (v : Finset I) :
    ∀ᶠ M in atTop, Paid t v M D := by
  obtain ⟨B,hB⟩ := Slack.expand h hc v
  have : ∀ᶠ M in atTop, ∀ i, B i - D.width i < M :=
    eventually_all.mpr fun _ => eventually_gt_atTop _
  filter_upwards [this] with M hM δ ht
  exact hB _ (fun i hi => le_add_of_nonneg_right (ht.1 i hi))
    (fun i hi => sub_lt_iff_lt_add'.mp ((hM i).trans_le (ht.2 i hi)))

/-- Every cut away from t. -/
def Avoids (ps : List (Cut T)) (t : Finset I) : Prop :=
  ∀ A ∈ ps, ∀ i ∈ t, i ∉ A.val.support

variable {ps : List (Cut (Twist I P S))}

theorem Room.corners {I P S : Type*} [Fintype I]
    [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Mass P ℝ]
    [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Mass S ℝ]
    [SeamFlip S] [Apart S] [Nulls S] {t : Finset I} {D : Twist I P S}
    [SeamSite S] {ps : List (Cut (Twist I P S))}
    (h : Room D t) (hp : Avoids ps t) :
    Corners ps D (Room · t) := by
  induction ps generalizing D with
  | nil => simpa
  | cons A ps ih =>
    simp only [Avoids, List.forall_mem_cons] at hp
    refine (Corners.cons _).mpr ⟨ih h hp.2, ih ?_ hp.2⟩
    rw [sub_eq_add_neg]
    exact h.add (by simpa using hp.1)

theorem Room.neg_corners {I P S : Type*} [Fintype I]
    [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Mass P ℝ]
    [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Mass S ℝ]
    [SeamFlip S] [Apart S] [Nulls S] {t : Finset I} {D : Twist I P S}
    [SeamSite S] {ps : List (Cut (Twist I P S))}
    (h : Room (-D) t) (hp : Avoids ps t) :
    Corners ps D (fun E => Room (-E) t) := by
  induction ps generalizing D with
  | nil => simpa
  | cons A ps ih =>
    simp only [Avoids,List.forall_mem_cons] at hp
    refine (Corners.cons _).mpr ⟨ih h hp.2, ih ?_ hp.2⟩
    rw [neg_sub,sub_eq_add_neg,add_comm]
    exact h.add hp.1

theorem Room.upper (h : Room D t) (hp : Avoids ps t)
    (hc : Cheap S) (v : Finset I) :
    ∀ᶠ M in atTop, Corners ps D (Paid t v M) :=
  ((h.corners hp).mono (fun _ h' => h'.paid hc v)).eventually

theorem Room.lower (h : Room (-D) t) (hp : Avoids ps t)
    (hc : Cheap S) (v : Finset I) :
    ∀ᶠ M in atTop, Corners ps D (fun E => Paid t v M (-E)) :=
  ((h.neg_corners hp).mono (fun _ h' => h'.paid hc v)).eventually

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SlotStat
