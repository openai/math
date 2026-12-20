module
public import OAI.NumberTheory.BSD.RADCOM.C07.B.Test
public import OAI.NumberTheory.BSD.RADCOM.Cat.Meets
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Cross
import OAI.NumberTheory.BSD.RADCOM.Cat.Meets.Tensor

/-!
# Horizontal test cuts

Also includes residuation for `Ob.cross`: to show a lower bound on
a cross, one can equivalently test either factor against an auxiliary
lower bound. Convenient for expanding nested meets against crosses.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Ob

open Set

variable {C : Sheet} {Λ ι : Type*}


section
variable [C.Length] [C.Complete] [C.Tensor] [C.Rectangle] [C.ProductLength] [C.PureRects]
  {X Y : C.Ob} {U V z : C.Cut}

/-- Residuation for the left factor. -/
theorem exists_le_cross_left (hz : z ≤ (X * Y).full) (hv : V ≤ Y.full) :
    ∃ x ≤ X.full, ∀ ⦃U⦄, U ≤ X.full → (z ≤ X.cross Y U V ↔ x ≤ U) := by
  let S := {U : C.Cut // U ≤ X.full ∧ z ≤ X.cross Y U V}
  refine ⟨meets X.full (fun i : S => i.val), meets_le_self .., fun U hu => ⟨?_, ?_⟩⟩
  · intro h
    exact meets_le _ _ (⟨U, hu, h⟩ : S)
  · intro h
    apply le_trans _ (cross_mono _ _ h le_rfl)
    rw [cross_meets_left le_rfl (fun i => i.property.1) hv, cross_full_left _ hv]
    exact le_meets hz (fun i => i.property.2)

/-- Residuation for the right factor. -/
theorem exists_le_cross_right (hz : z ≤ (X * Y).full) (hu : U ≤ X.full) :
    ∃ y ≤ Y.full, ∀ ⦃V⦄, V ≤ Y.full → (z ≤ X.cross Y U V ↔ y ≤ V) := by
  let S := {V : C.Cut // V ≤ Y.full ∧ z ≤ X.cross Y U V}
  refine ⟨meets Y.full (fun i : S => i.val), meets_le_self .., fun V hv => ⟨?_, ?_⟩⟩
  · intro h
    exact meets_le _ _ (⟨V, hv, h⟩ : S)
  · intro h
    apply le_trans _ (cross_mono _ _ le_rfl h)
    rw [cross_meets_right hu le_rfl (fun i => i.property.1), cross_full_right hu]
    exact le_meets hz (fun i => i.property.2)

end

variable [C.Length] [C.Complete] (X : C.Ob) (p : ℕ → Λ → ℝ → C.Cut) (Z : Finset ℕ) (g : ℕ → Λ)

theorem horizontal_bound (e : ℝ) : X.horizontal p Z g e ≤ X.full := by
  unfold horizontal
  exact csInf_le (by bddDefault) (mem_insert _ _)

theorem horizontal_le {e} {d : ℕ → ℝ} (hd : ∀ i ∈ Z, 0 ≤ d i) (h : ∑ i ∈ Z, d i ≤ e) :
    X.horizontal p Z g e ≤ fjoin ⊥ Z (fun i => p i (g i) (d i)) := by
  unfold horizontal
  exact csInf_le (by bddDefault) (Or.inr ⟨d, ⟨hd,h⟩, rfl⟩)

variable {X p Z g} in
theorem le_horizontal {e} {x : C.Cut} (hx : x ≤ X.full)
    (h : ∀ d : ℕ → ℝ, (∀ i ∈ Z, 0 ≤ d i) → ∑ i ∈ Z, d i ≤ e →
      x ≤ fjoin ⊥ Z (fun i => p i (g i) (d i))) :
    x ≤ X.horizontal p Z g e := by
  refine le_csInf (insert_nonempty ..) ?_
  rintro _ (rfl | ⟨d, ⟨hd, he⟩, rfl⟩)
  · exact hx
  · exact h d hd he

theorem horizontal_antitone : Antitone (X.horizontal p Z g) :=
  fun _ _ h => le_horizontal (horizontal_bound ..) fun _ hd he =>
    horizontal_le _ _ _ _ hd (he.trans h)

variable {X p Z} in
theorem horizontal_nonpos {e} (he : e ≤ 0) (hne : Z.Nonempty)
    (hz : ∀ i ∈ Z, ∀ l, p i l 0 = X.full) :
    X.horizontal p Z g e = X.full := by
  refine le_antisymm (horizontal_bound ..) <| le_horizontal le_rfl fun d hd h => ?_
  obtain ⟨i, hi⟩ := hne
  have : d i = 0 := le_antisymm
    ((Finset.single_le_sum hd hi).trans (h.trans he)) (hd i hi)
  exact le_trans (by rw [this, hz i hi]) (le_fjoin _ _ hi)

theorem horizontal_empty (e : ℝ) :
    X.horizontal p ∅ g e = if 0 ≤ e then ⊥ else X.full := by
  split_ifs with he
  · exact eq_bot_iff.mpr (horizontal_le _ _ ∅ _ (d := fun _ => 0)
      (by simp) (by simpa using he))
  · refine le_antisymm (horizontal_bound ..) (le_horizontal le_rfl fun _ _ h => ?_)
    rw [Finset.sum_empty] at h
    exact (he h).elim

variable [C.Tensor] [C.Rectangle] (M : C.Ob) (s : Finset ι) (τ : ι → ℕ → Λ) (K : ι → C.Cut)

omit [C.Length] [C.Complete] in
theorem horizontalTest_bound (e : ℝ) :
    X.horizontalTest p Z M s τ K e ≤ (X*M).full :=
  fmeet_le_self _ _ _

theorem horizontalTest_antitone :
    Antitone (X.horizontalTest p Z M s τ K) :=
  fun _ _ h => fmeet_mono le_rfl fun _ _ =>
    cross_mono _ _ (horizontal_antitone _ _ _ _ h) le_rfl

variable {X p Z M s K} in
theorem horizontalTest_nonpos {e} (he : e ≤ 0) (hne : Z.Nonempty)
    (hz : ∀ i ∈ Z, ∀ l, p i l 0 = X.full) (hk : ∀ i ∈ s, K i ≤ M.full) :
    X.horizontalTest p Z M s τ K e = (X*M).full := by
  refine le_antisymm (horizontalTest_bound ..) <| le_fmeet le_rfl fun i hi => ?_
  rw [horizontal_nonpos _ he hne hz, cross_full_left _ (hk i hi)]

theorem horizontalTest_unit (a : ι) (e : ℝ) :
    X.horizontalTest p Z 1 {a} τ (fun _ => ⊥) e = X.horizontal p Z (τ a) e := by
  rw [horizontalTest, fmeet_singleton, cross_unit_right, mul_one,
    inf_eq_left.mpr (horizontal_bound ..)]

variable {s} in
theorem horizontalTest_le {i : ι} (hi : i ∈ s)
    {e} {d : ℕ → ℝ} (hd : ∀ j ∈ Z, 0 ≤ d j) (h : ∑ j ∈ Z, d j ≤ e) :
    X.horizontalTest p Z M s τ K e ≤ X.cross M
      (fjoin ⊥ Z fun j => p j (τ i j) (d j)) (K i) :=
  fmeet_le_of_le hi (cross_mono _ _ (horizontal_le _ _ _ _ hd h) le_rfl)

variable {X p Z M s τ K} in
theorem le_horizontalTest [C.ProductLength] [C.PureRects]
    (hp : ∀ j ∈ Z, ∀ l b, p j l b ≤ X.full)
    (hk : ∀ i ∈ s, K i ≤ M.full)
    {e} {z : C.Cut} (hz : z ≤ (X*M).full)
    (h : ∀ i ∈ s, ∀ d : ℕ → ℝ, (∀ j ∈ Z, 0 ≤ d j) → ∑ j ∈ Z, d j ≤ e →
      z ≤ X.cross M (fjoin ⊥ Z fun j => p j (τ i j) (d j)) (K i)) :
    z ≤ X.horizontalTest p Z M s τ K e := by
  refine le_fmeet hz fun i hi => ?_
  obtain ⟨x, hx, hx'⟩ := exists_le_cross_left hz (hk i hi)
  rw [hx' (horizontal_bound ..)]
  refine le_horizontal hx fun d hd he => (hx' ?_).mp (h i hi d hd he)
  exact fjoin_le bot_le fun _ hj => hp _ hj _ _

-- Factoring off a unary axis

variable {X p Z g}

theorem horizontal_insert [C.ProductLength] [C.PureRects]
    {Y : C.Ob} {l : ℝ → C.Cut} {q : ℕ → Λ → ℝ → C.Cut}
    {i : ℕ} (hi : i ∉ Z)
    (hl : ∀ b, l b ≤ X.full)
    (hq : ∀ j ∈ Z, ∀ b, q j (g j) b ≤ Y.full)
    (left : ∀ b, p i (g i) b = l b * Y.full)
    (right : ∀ j ∈ Z, ∀ b, p j (g j) b = X.full * q j (g j) b)
    (e : ℝ) :
    (X*Y).horizontal p (insert i Z) g e =
      meets (X*Y).full (fun b : Ici (0 : ℝ) =>
        X.cross Y (l b) (Y.horizontal q Z g (e-b))) := by
  have split (d : ℕ → ℝ) :
      fjoin ⊥ (insert i Z) (fun j => p j (g j) (d j)) =
      X.cross Y (l (d i)) (fjoin ⊥ Z fun j => q j (g j) (d j)) := by
    rw [fjoin_insert, left, cross, fjoin_bot, fjoin_bot, Cut.mul_finset_sup]
    congr 1
    exact Finset.sup_congr rfl fun _ hj => right _ hj _
  apply le_antisymm
  · have h := horizontal_bound (X*Y) p (insert i Z) g e
    refine le_meets h fun b => ?_
    obtain ⟨y, hy, hy'⟩ := exists_le_cross_right h (hl b)
    rw [hy' (horizontal_bound ..)]
    refine le_horizontal hy fun d hd he => (hy' (fjoin_le bot_le fun _ hj => hq _ hj _)).mp ?_
    let d' : ℕ → ℝ := Function.update d i b
    have di : d' i = b := Function.update_self ..
    have dj (j) (hj : j ∈ Z) : d' j = d j := Function.update_of_ne (ne_of_mem_of_not_mem hj hi) ..
    have hd' (j) (hj : j ∈ insert i Z) : 0 ≤ d' j := by
      rcases Finset.mem_insert.mp hj with rfl | hj
      · rw [di]
        exact b.property
      rw [dj _ hj]
      exact hd _ hj
    have he' : ∑ j ∈ insert i Z, d' j ≤ e := by
      rw [Finset.sum_insert hi, di, Finset.sum_congr rfl dj]
      exact le_sub_iff_add_le'.mp he
    refine (horizontal_le _ _ _ _ hd' he').trans ?_
    rw [split, di]
    exact le_of_eq (congrArg _ (fjoin_congr fun _ hj => by rw [dj _ hj]))
  · refine le_horizontal (meets_le_self ..) fun d hd he => ?_
    rw [Finset.sum_insert hi] at he
    rw [split]
    exact le_trans (meets_le _ _ ⟨d i, hd _ (Finset.mem_insert_self ..)⟩)
      (cross_mono _ _ le_rfl (horizontal_le _ _ _ _
        (fun _ hj => hd _ (Finset.mem_insert_of_mem hj))
        (le_sub_iff_add_le'.mpr he)))

end OAI.NumberTheory.BSD.RADCOM.Sheet.Ob
