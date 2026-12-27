module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Selvage.Frame

/-!
# Detection by grids; diagonal bound for losses; section cost
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter
open scoped ENNReal

namespace BSD.P3.Selvage
open P2 SharedCat
open scoped Cut

variable {I P : Type*} [Fintype I] [LinearOrder I]
  [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P] [Apart P] [Mass P ℝ]
  [Controls P] [HasOrdinary P] [RefinesPole P]
  {A : Type*} [Category* A] [Abelian A] [LengthInf A]

local notation "T" => Twist I P Seam


section Detection

variable {s : Finset I} {X Y : Sh I (Twist I P Seam) A} {D D' d : Twist I P Seam}
variable {p : I → Cut P} {xs ys : List I} {i j : I}

/-- Grid gate masses meet the two-axis lower-inertia threshold, weakly. -/
def Large (s : Finset I) (D : T) (p : I → Cut P) : Prop :=
  D.seam.Fits s (fun i => mass (p i).val - D.width i)


structure Ready (s : Finset I) (xs : List I) : Prop where
  nodup : xs.Nodup
  sub : xs.toFinset ⊆ s

abbrev holes (s : Finset I) (xs : List I) := s \ xs.toFinset

theorem Ready.nil
    {I : Type*} [Fintype I] [LinearOrder I]
    {s : Finset I} : Ready s [] := ⟨by simp, by simp⟩

theorem Ready.cons
    {I : Type*} [Fintype I] [LinearOrder I]
    {s : Finset I} {xs : List I} {i : I}
    (h : Ready s xs) (hi : i ∈ holes s xs) : Ready s (i :: xs) := by
  have ⟨hi,hni⟩ := Finset.mem_sdiff.mp hi
  refine ⟨List.nodup_cons.mpr ⟨by simpa using hni, h.nodup⟩, ?_⟩
  simp [Finset.insert_subset_iff, h.sub, hi]

@[simp] theorem holes_cons
    {I : Type*} [Fintype I] [LinearOrder I]
    {s : Finset I} {xs : List I} {i : I} : holes s (i :: xs) = (holes s xs).erase i := by
  rw [holes, List.toFinset_cons, Finset.sdiff_insert]

@[elab_as_elim]
theorem Ready.induction {motive : (xs : List I) → Ready s xs → Prop}
    (step : ∀ xs (h : Ready s xs),
      (∀ i (hi : i ∈ holes s xs), motive (i::xs) (h.cons hi)) → motive xs h)
    (xs) (h : Ready s xs) : motive xs h :=
  step xs h fun _ hi => induction step _ (h.cons hi)
termination_by (holes s xs).card
decreasing_by rw [holes_cons]; exact Finset.card_erase_lt_of_mem hi

/-- Restriction to full. -/
abbrev face (X : Sh I T A) (D : T) (p : I → Cut P) (h : Ready s xs) :
    box X D p xs ⟶ full s X D p :=
  gridRes X D (gates p xs) (gates p s.toList) (List.map_subset _ (fun _ hi =>
    Finset.mem_toList.mpr (h.sub (List.mem_toFinset.mpr hi))))


abbrev stair (X : Sh I T A) (D : T) (p : I → Cut P) (h : xs ⊆ ys) :
    box X D p xs ⟶ box X D p ys :=
  gridRes X D (gates p xs) (gates p ys) (List.map_subset _ h)

abbrev step (X : Sh I T A) (D : T) (p : I → Cut P) (xs : List I) (i) :
    box X D p xs ⟶ box X D p (i::xs) :=
  stair X D p (by simp)

theorem step_face
    {I P : Type*} [Fintype I] [LinearOrder I]
    [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P] [Apart P] [Mass P ℝ]
    [Controls P] [HasOrdinary P] [RefinesPole P]
    {A : Type*} [Category* A] [Abelian A] [LengthInf A]
    {s : Finset I} {X : Sh I (Twist I P Seam) A} {D : Twist I P Seam} {p : I → Cut P} {xs : List I}
    {i : I}
    (r : Ready s xs) (hi : i ∈ holes s xs) :
    step X D p xs i ≫ face X D p (r.cons hi) = face X D p r := by
  unfold step stair face; rw [gridRes_trans]

theorem face_top
    {I P : Type*} [Fintype I] [LinearOrder I]
    [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P] [Apart P] [Mass P ℝ]
    [Controls P] [HasOrdinary P] [RefinesPole P]
    {A : Type*} [Category* A] [Abelian A] [LengthInf A]
    {s : Finset I} {X : Sh I (Twist I P Seam) A} {D : Twist I P Seam} {p : I → Cut P} {xs : List I}
    (r : Ready s xs) (top : holes s xs = ∅) :
    IsIso (face X D p r) := by
  have h : s.toList ⊆ xs := fun _ hj => List.mem_toFinset.mp
    ((Finset.sdiff_eq_empty_iff_subset.mp top) (Finset.mem_toList.mp hj))
  exact ⟨stair X D p h, (gridRes_trans ..).trans (gridRes_self ..),
    (gridRes_trans ..).trans (gridRes_self ..)⟩

theorem Large.le
    {I P : Type*} [Fintype I] [LinearOrder I]
    [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P] [Apart P] [Mass P ℝ]
    [Controls P] [HasOrdinary P] [RefinesPole P]
    {s : Finset I} {D : Twist I P Seam} {p : I → Cut P} {i : I}
    (hp : Large s D p) (hi : i ∈ s) :
    D.width i ≤ mass (p i).val := by
  unfold Large at hp
  have t := hp.nonneg (i:=i) hi
  exact sub_nonneg.mp t

theorem step_eq
    {I P : Type*} [Fintype I] [LinearOrder I]
    [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P] [Apart P] [Mass P ℝ]
    [Controls P] [HasOrdinary P] [RefinesPole P]
    {A : Type*} [Category* A] [Abelian A] [LengthInf A]
    {X : Sh I (Twist I P Seam) A} {D : Twist I P Seam} {p : I → Cut P} {xs : List I} {i : I} :
    step X D p xs i =
      (Γmap (QSlot.π (QSlot X (gates p xs)) [unaryCut i (p i)])).app D :=
  gridRes_cons ..

variable (w : Wallet s X)
include w

omit w in
theorem Ready.regular
    {I P : Type*} [Fintype I] [LinearOrder I]
    [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P] [Apart P] [Mass P ℝ]
    [Controls P] [HasOrdinary P] [RefinesPole P]
    {A : Type*} [Category* A] [Abelian A] [LengthInf A]
    {s : Finset I} {X : Sh I (Twist I P Seam) A} {p : I → Cut P} {xs : List I} (w : Wallet s X)
    (r : Ready s xs) : QSlot.Regular X (gates p xs) :=
  w.regular _ r.nodup r.sub

theorem Ready.head (r : Ready s xs) (hi : i ∈ holes s xs) :
    QSlot.Reg (QSlot X (gates p xs)) (unaryCut i (p i)) :=
  QSlot.Regular.head ((r.cons hi).regular w)

theorem Wallet.zero_box (r : Ready s xs) (hi : i ∈ holes s xs) (hd : D.width i ≤ 0) :
    IsZero (box X D p xs) := by
  apply (r.regular w).Γ_zero_iff.mpr
  simpa using w.lower p r.nodup r.sub (Finset.singleton_subset_iff.mpr hi)
    (D := D) (by simpa)

theorem Wallet.mono_face (hp : Large s D p) (r : Ready s xs) :
    Mono (face X D p r) := by
  induction xs, r using Ready.induction with
  | step xs r ih =>
    by_cases ht : holes s xs = ∅
    · have := face_top (X := X) (D := D) (p := p) r ht; infer_instance
    obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr ht
    have : Mono (step X D p xs i) := by
      rw [step_eq]
      apply (r.head w hi).mono_sections
      apply w.zero_box r hi
      change (D - Twist.unary i (p i).val).width i ≤ 0
      simpa [Twist.width_unary] using hp.le (Finset.sdiff_subset hi)
    have := ih i hi
    rw [← step_face r hi]
    infer_instance

omit w in
theorem Ready.pair (r : Ready s xs)
    (hi : i ∈ holes s xs) (hj : j ∈ holes s xs) (hn : i ≠ j) :
    Ready s (i::j::xs) :=
  (r.cons hj).cons (by simp [hn,hi])

theorem Wallet.square (hp : Large s D p) (r : Ready s xs)
    (hi : i ∈ holes s xs) (hj : j ∈ holes s xs) (hn : i ≠ j) :
    IsPullback (step X D p xs i) (step X D p xs j)
      (stair X D p (by simp)) (step X D p (j::xs) i) := by
  let U : Finset I := {i,j}
  have hu : U ⊆ holes s xs := Finset.insert_subset hi (Finset.singleton_subset_iff.mpr hj)
  let E : T := D - (Twist.unary i (p i).val + Twist.unary j (p j).val)
  have h : (-E).BigOn U 0 := by
    rw [Twist.BigOn, show (-E).seam = -D.seam by simp [E]]
    unfold Large at hp
    apply (hp.neg.subset (show (U : Set I) ⊆ s from fun _ hx =>
      Finset.sdiff_subset (hu hx))).mono
    simp [E, U, Twist.width_unary, hn, Ne.symm hn]
  refine gridRes_pullback (p := unaryCut i (p i)) (q := unaryCut j (p j))
    ((r.pair hi hj hn).regular w) ?_
  have k : (U.card : ℤ) = 2 := by simp [U, hn]
  exact k ▸ w.lower p r.nodup r.sub hu h

omit w in
theorem stair_face
    {I P : Type*} [Fintype I] [LinearOrder I]
    [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P] [Apart P] [Mass P ℝ]
    [Controls P] [HasOrdinary P] [RefinesPole P]
    {A : Type*} [Category* A] [Abelian A] [LengthInf A]
    {s : Finset I} {X : Sh I (Twist I P Seam) A} {D : Twist I P Seam} {p : I → Cut P}
    {xs ys : List I}
    (r : Ready s xs) (r' : Ready s ys) (h : xs ⊆ ys) :
    stair X D p h ≫ face X D p r' = face X D p r := by
  unfold stair face; rw [gridRes_trans]

abbrev door (s : Finset I) (i : I) : List I := (s.erase i).toList

omit w in
theorem Ready.door
    {I : Type*} [Fintype I] [LinearOrder I]
    {s : Finset I} {i : I} : Ready s (door s i) :=
  ⟨Finset.nodup_toList _, by rw [Finset.toList_toFinset]; exact Finset.erase_subset ..⟩

/-- Detection by a grid (stated when all doors lift, even if `xs` already includes
some axes). Unique lifts by `mono_face`. -/
theorem Wallet.detect (hp : Large s D p) {Z : A} (z : Z ⟶ full s X D p)
    (hz : ∀ i ∈ s, ∃ y : Z ⟶ box X D p (door s i), y ≫ face X D p .door = z)
    (r : Ready s xs) :
    ∃ y, y ≫ face X D p r = z := by
  induction xs, r using Ready.induction with
  | step xs r ih =>
    by_cases ht : holes s xs = ∅
    · have := face_top (X := X) (D := D) (p := p) r ht
      exact ⟨z ≫ inv (face X D p r), by simp⟩
    obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr ht
    by_cases h : door s i ⊆ xs
    · obtain ⟨y,hy⟩ := hz i (Finset.sdiff_subset hi)
      exact ⟨y ≫ stair X D p h, by rw [Category.assoc, stair_face .door,hy]⟩
    have : ∃ j ∈ holes s xs, i ≠ j := by
      by_contra! hn
      apply h
      intro j hj
      obtain ⟨hne, hj⟩ := Finset.mem_erase.mp (Finset.mem_toList.mp hj)
      by_contra he
      exact hne (hn j (Finset.mem_sdiff.mpr ⟨hj, by simpa⟩)).symm
    obtain ⟨j,hj,hne⟩ := this
    obtain ⟨a,ha⟩ := ih i hi
    obtain ⟨b,hb⟩ := ih j hj
    let r' := r.pair hi hj hne
    have := w.mono_face hp r'
    obtain ⟨y,hy,-⟩ := (w.square hp r hi hj hne).exists_lift a b (by
      rw [← cancel_mono (face X D p r'), Category.assoc, Category.assoc,
        stair_face (r.cons hi), step, stair_face (r.cons hj), ha,hb])
    exact ⟨y, by rw [← step_face r hi, ← Category.assoc, hy,ha]⟩

omit w


variable (f : Sat X Y d) (h : D + d ≤ D')

variable (p)

abbrev cross (xs : List I) : box X D p xs ⟶ box Y D' p xs :=
  (sections I A).map ((f.qslot (gates p xs)).app D D' h)

set_option backward.isDefEq.respectTransparency false in
theorem cross_nil
    {I P : Type*} [Fintype I] [LinearOrder I]
    [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P] [Apart P] [Mass P ℝ]
    [Controls P] [HasOrdinary P] [RefinesPole P]
    {A : Type*} [Category* A] [Abelian A] [LengthInf A]
    {X Y : Sh I (Twist I P Seam) A} {D D' d : Twist I P Seam} (p : I → Cut P) (f : Sat X Y d)
    (h : D + d ≤ D') : cross p f h [] = (sections I A).map (f.app D D' h) := by
  have k := f.π_qslot [] D D' h
  rw [QSlot.π_nil, QSlot.π_nil, NatTrans.id_app, NatTrans.id_app,
    Category.id_comp, Category.comp_id] at k
  exact congrArg (sections I A).map k

theorem cross_stair
    {I P : Type*} [Fintype I] [LinearOrder I]
    [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P] [Apart P] [Mass P ℝ]
    [Controls P] [HasOrdinary P] [RefinesPole P]
    {A : Type*} [Category* A] [Abelian A] [LengthInf A]
    {X Y : Sh I (Twist I P Seam) A} {D D' d : Twist I P Seam} (p : I → Cut P) {xs ys : List I}
    (f : Sat X Y d) (h : D + d ≤ D')
    (g : xs ⊆ ys) :
    cross p f h xs ≫ stair Y D' p g = stair X D p g ≫ cross p f h ys := by
  change (sections I A).map _ ≫ (sections I A).map ((QSlot.res ..).app D') =
    (sections I A).map ((QSlot.res ..).app D) ≫ (sections I A).map _
  rw [← Functor.map_comp, ← Functor.map_comp, f.res_qslot]

theorem cross_face (r : Ready s xs) :
    cross p f h xs ≫ face Y D' p r = face X D p r ≫ cross p f h s.toList :=
  cross_stair p f h (fun _ hi => Finset.mem_toList.mpr (r.sub (List.mem_toFinset.mpr hi)))

def diagonal (s : Finset I) : cokernel (cross p f h []) ⟶
    ⨁ (fun i : s => cokernel (cross p f h (door s i))) :=
  biproduct.lift (fun _ => cokernel.map _ _ _ _ (cross_stair p f h (List.nil_subset _)))

variable {p}
include w

theorem Wallet.mono_cross (a : Large s D p)
    (k : IsIso (cross p f h s.toList)) (r : Ready s xs) :
    Mono (cross p f h xs) := by
  have := w.mono_face a r
  refine @mono_of_mono _ _ _ _ _ _ (face Y D' p r) ?_
  rw [cross_face]; infer_instance

theorem Wallet.mono_diagonal (w' : Wallet s Y) (a : Large s D p) (b : Large s D' p)
    (k : IsIso (cross p f h s.toList)) :
    Mono (diagonal p f h s) := by
  apply Preadditive.mono_of_cancel_zero
  intro Z x hx
  obtain ⟨Z',t,epi,y,hy⟩ := surjective_up_to_refinements_of_epi (cokernel.π _) x
  let z := y ≫ face Y D' p (Ready.nil (s := s)) ≫ inv (cross p f h s.toList)
  have hz : z ≫ cross p f h s.toList = y ≫ face Y D' p .nil := by simp [z]
  have lifts (i) (hi : i ∈ s) :
      ∃ u : Z' ⟶ box X D p (door s i), u ≫ face X D p .door = z := by
    have k0 : (t ≫ x) ≫ diagonal p f h s ≫ biproduct.π _ ⟨i,hi⟩ = 0 := by
      rw [Category.assoc, ← Category.assoc x, hx, zero_comp, comp_zero]
    rw [hy, diagonal, biproduct.lift_π, Category.assoc, cokernel.map, cokernel.π_desc,
      ← Category.assoc] at k0
    have := w.mono_cross f h a k (Ready.door (i := i))
    refine ⟨(IsSES.cokernel (cross p f h (door s i))).lift _ k0, ?_⟩
    rw [← cancel_mono (cross p f h s.toList), hz, Category.assoc,
      ← cross_face, IsSES.lift_f_assoc, Category.assoc, stair_face .nil]
  obtain ⟨u,hu⟩ := w.detect a z lifts .nil
  have := w'.mono_face b .nil
  have ey : u ≫ cross p f h [] = y := by
    rw [← cancel_mono (face Y D' p (Ready.nil (s := s))), Category.assoc,
      cross_face, ← Category.assoc, hu, hz]
  rw [← cancel_epi t, hy, ← ey, Category.assoc, cokernel.condition, comp_zero, comp_zero]


/-- On a face with null internal seams and nonnegative hole widths, pinning its
holes at their exact widths identifies sections with those on the full grid. -/
theorem Wallet.tight (r : Ready s xs)
    (hn : ∀ i ∈ holes s xs, ∀ j ∈ holes s xs, D.seam i j ∈ nulls Seam)
    (hw : ∀ i ∈ holes s xs, D.width i = mass (p i).val) :
    IsIso (face X D p r) := by
  induction xs, r using Ready.induction with
  | step xs r ih =>
    by_cases ht : holes s xs = ∅
    · exact face_top r ht
    obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr ht
    have hsub : holes s (i::xs) ⊆ holes s xs := by
      rw [holes_cons]; exact Finset.erase_subset ..
    have := ih i hi (fun _ hk _ hj => hn _ (hsub hk) _ (hsub hj))
      (fun _ hj => hw _ (hsub hj))
    rw [← step_face r hi]
    have : IsIso (step X D p xs i) := by
      rw [step_eq]
      apply (r.head w hi).iso_sections
      · apply w.zero_box r hi
        change (D - Twist.unary i (p i).val).width i ≤ 0
        simp [hw i hi]
      · refine (Kle_iff _ 0).mp ((r.regular w).isLE (w.upper p r.nodup r.sub ?_)) 1
          (by decide)
        change (D - Twist.unary i (p i).val).BigOn (holes s xs) 0
        apply Twist.BigOn.of_null
        · simpa using hn
        · intro j hj
          simp [Twist.width_unary, hw j hj]
          split
          · subst j; exact le_rfl
          · exact map_nonneg _ (p j).property
    infer_instance

end Detection

/-! ### Account -/

variable {s : Finset I} {B : ℝ} {w w' : I → ℝ}

section

variable {X Y : Sh I (Twist I P Seam) A} {D D' d : Twist I P Seam}

theorem Budget.mono
    {I P : Type*} [Fintype I] [LinearOrder I]
    [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P] [Apart P] [Mass P ℝ]
    [Controls P] [HasOrdinary P] [RefinesPole P]
    {s : Finset I} {B : ℝ} {w : I → ℝ} {D : Twist I P Seam}
    (b : Budget s D w B) {C} (h : B ≤ C) : Budget s D w C where
  width := b.width
  bound i hi := (b.bound i hi).trans h
  fits := b.fits.mono (fun _ _ => h)

/-- One twist incurs some finite budget. -/
theorem exists_budget
    {I P : Type*} [Fintype I] [LinearOrder I]
    [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P] [Apart P] [Mass P ℝ]
    [Controls P] [HasOrdinary P] [RefinesPole P]
    (s : Finset I) (D : Twist I P Seam) :
    ∃ B, 1 ≤ B ∧ Budget s D D.width B := by
  obtain ⟨a,ha⟩ := D.seam.exists_fits
  obtain ⟨B,hB⟩ := Finite.exists_le (fun i => max |D.width i| (a i))
  exact ⟨max B 1, le_max_right ..,
    ⟨fun _ _ => rfl,
      fun i _ => (le_max_left ..).trans ((hB i).trans (le_max_left ..)),
      (ha.subset (Set.subset_univ _)).mono
        (fun i _ => (le_max_right ..).trans ((hB i).trans (le_max_left ..)))⟩⟩

theorem Budget.large (b : Budget s D w B) {M : Cut ℝ} (m : 2 * B ≤ M.val) (n : ℕ) :
    Large s D (fleet P n (fun _ => M)) := by
  apply b.fits.mono
  intro i hi
  rw [mass_fleet, b.width i hi]
  linarith [(le_abs_self (w i)).trans (b.bound i hi)]

theorem Wallet.mono (wx : Wallet s X)
    (f : Sat X Y d) (h : D + d ≤ D') (hc : Clear s f h) :
    Mono ((sections I A).map (f.app D D' h)) := by
  obtain ⟨B,hB,b⟩ := exists_budget s D
  let M : Cut ℝ := ⟨2 * B, by linarith⟩
  unfold Clear at hc
  obtain ⟨n,hn⟩ := hc.exists
  have k := wx.mono_cross f h (b.large (M := M) le_rfl n) (hn _) .nil
  rw [cross_nil] at k
  exact k

theorem Wallet.mono_inc (wx : Wallet s X)
    (hD : D ⟶ D') (ht : Touch s (D'-D)) : Mono ((Γ X).map hD) :=
  wx.mono (D := D) (D' := D') (Sat.id X) (by simpa using hD.le) (wx.clear_inc ht _)

end

variable {J : Type*} [Fintype J] {X Y : J → Sh I (Twist I P Seam) A}
  {D D' δ : J → Twist I P Seam} {c : ℝ}


/-- Rectangle price evaluated along a possibly varying family. -/
theorem Ledger.rectangle (h : Ledger s X D c)
    (hn : ∀ j, ∀ i ∈ s, ∀ k ∈ s, (D j).seam i k ∈ nulls Seam)
    (hw : ∀ j, ∀ i ∈ s, (D j).width i = w i) (h0 : ∀ i ∈ s, 0 ≤ w i) :
    ∑ j, elen ((Γ (X j)).obj (D j)) = ENNReal.ofReal (c * ∏ i ∈ s, w i) := by
  obtain ⟨n,hp⟩ := h.price.exists
  let m : I → Cut ℝ := fun i => ⟨max 0 (w i), le_max_left ..⟩
  have e (i) (hi : i ∈ s) : (m i).val = w i := max_eq_right (h0 i hi)
  rw [← Finset.prod_congr rfl e, ← hp m]
  refine Finset.sum_congr rfl fun j _ => ?_
  have : IsIso (face (X j) (D j) (fleet P n m) (Ready.nil (s := s))) := by
    apply (h.wallet j).tight
    · simpa [holes] using hn j
    · simp only [holes, List.toFinset_nil, Finset.sdiff_empty, mass_fleet]
      intro i hi
      rw [hw j i hi, e i hi]
  exact @elen_of_isIso _ _ _ _ _ _ _ this

theorem holes_door
    {I : Type*} [Fintype I] [LinearOrder I]
    {s : Finset I}
    {i} (hi : i ∈ s) : holes s (door s i) = {i} := by
  ext
  simp [holes,door]
  grind

/-- Sum of one-free-axis lengths at the fresh tuples. -/
theorem Ledger.doors (h : Ledger s X D c)
    (hw : ∀ j, ∀ i ∈ s, (D j).width i = w i) :
    ∀ᶠ n : ℕ in atTop, ∀ (M : Cut ℝ), ∀ i ∈ s,
      ∑ j, elen (box (X j) (D j) (fleet P n (fun _ => M)) (door s i)) =
        ENNReal.ofReal (c * M.val ^ (s.erase i).card * max 0 (w i)) := by
  filter_upwards [h.price] with n hp M i hi
  rcases le_total (w i) 0 with hi0|hi0
  · rw [max_eq_left hi0, mul_zero, ENNReal.ofReal_zero]
    refine Finset.sum_eq_zero fun j _ => elen_eq_zero.mpr ?_
    exact (h.wallet j).zero_box .door (i := i) (by simp [holes_door hi]) (by rwa [hw j i hi])
  rw [max_eq_right hi0]
  let m : I → Cut ℝ := fun k => if k = i then ⟨w i,hi0⟩ else M
  have mi : (m i).val = w i := by simp [m]; rfl
  have e : (∏ k ∈ s, (m k).val) = M.val ^ (s.erase i).card * w i := by
    rw [← s.prod_erase_mul _ hi, mi, ← Finset.prod_const]
    congr 1
    exact Finset.prod_congr rfl fun k hk => by simp [m,(Finset.mem_erase.mp hk).1]
  rw [mul_assoc, ← e, ← hp m]
  refine Finset.sum_congr rfl fun j _ => ?_
  have gates_eq : gates (fleet P n (fun _ => M)) (door s i) = gates (fleet P n m) (door s i) :=
    List.map_congr_left fun k hk => by
      simp [fleet, m, (Finset.mem_erase.mp (Finset.mem_toList.mp hk)).1]
  rw [box, gates_eq]
  have : IsIso (face (X j) (D j) (fleet P n m) (Ready.door (s := s) (i := i))) := by
    apply (h.wallet j).tight
    · simp [holes_door hi]
    · simp [holes_door hi, hw j i hi]
      exact mi.symm
  exact @elen_of_isIso _ _ _ _ _ _ _ this

private theorem door_loss {U V : J → A} (g : ∀ j, U j ⟶ V j) (hg : ∀ j, Mono (g j))
    {a a' K K' : ℝ} (hK : 0 ≤ K) (hK' : K ≤ K')
    (hu : ∑ j, elen (U j) = ENNReal.ofReal (K * max 0 a))
    (hv : ∑ j, elen (V j) = ENNReal.ofReal (K * max 0 a')) :
    ∑ j, elen (cokernel (g j)) ≤ ENNReal.ofReal (K' * |a'-a|) := by
  rw [← ENNReal.add_le_add_iff_left (show ∑ j, elen (U j) ≠ ∞ by simp [hu])]
  calc
    _ = ∑ j, elen (V j) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => elen_add_elen_cokernel (g j)
    _ ≤ _ := by
      rw [hu, hv]
      refine le_trans (ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_add_le
      have k : max 0 a' ≤ max 0 a + |a'-a| :=
        max_le (by positivity) (by linarith [le_max_right 0 a, le_abs_self (a'-a)])
      apply (mul_le_mul_of_nonneg_left k hK).trans
      rw [mul_add]
      gcongr

/-- Section cokernel charge. -/
theorem Ledger.cost (h : Ledger s Y D' c) (ws : ∀ j, Wallet s (X j)) (hB : 1 ≤ B)
    (b : ∀ j, Budget s (D j) w B) (b' : ∀ j, Budget s (D' j) w' B)
    (f : ∀ j, Sat (X j) (Y j) (δ j)) (g : ∀ j, D j + δ j ≤ D' j)
    (hc : ∀ j, Clear s (f j) (g j)) :
    ∑ j, elen (cokernel ((sections I A).map ((f j).app (D j) (D' j) (g j)))) ≤
      ENNReal.ofReal (c * (2*B)^s.card * ∑ i ∈ s, |w' i-w i|) := by
  have source := h.lift ws f g hc
  unfold Clear at hc
  obtain ⟨n,hk,hx,hy⟩ := ((eventually_all.mpr hc).and
    ((source.doors (fun j => (b j).width)).and (h.doors (fun j => (b' j).width)))).exists
  let M : Cut ℝ := ⟨2*B, by linarith⟩
  let p : I → Cut P := fleet P n (fun _ => M)
  have a j : Large s (D j) p := (b j).large le_rfl n
  have a' j : Large s (D' j) p := (b' j).large le_rfl n
  have k j : IsIso (cross p (f j) (g j) s.toList) := hk j _
  have hM : 1 ≤ M.val := show 1 ≤ 2*B by linarith
  have := h.nonneg
  calc
    _ ≤ ∑ j, ∑ i ∈ s, elen (cokernel (cross p (f j) (g j) (door s i))) := by
      refine Finset.sum_le_sum fun j _ => ?_
      have := (ws j).mono_diagonal (f j) (g j) (h.wallet j) (a j) (a' j) (k j)
      have z := elen_le_of_mono (diagonal p (f j) (g j) s)
      rw [cross_nil, elen_biproduct] at z
      rw [← Finset.sum_attach]
      exact z
    _ ≤ _ := by
      rw [Finset.sum_comm, Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (by
        intro i _
        have : 0 ≤ B := by linarith
        positivity)]
      refine Finset.sum_le_sum fun i hi => door_loss _
        (fun j => (ws j).mono_cross (f j) (g j) (a j) (k j) .door)
          ?_ ?_ (hx M i hi) (hy M i hi)
      · exact mul_nonneg h.nonneg (pow_nonneg M.property _)
      · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hM Finset.card_erase_le) h.nonneg

end BSD.P3.Selvage

end OAI.NumberTheory.BirchSwinnertonDyer
