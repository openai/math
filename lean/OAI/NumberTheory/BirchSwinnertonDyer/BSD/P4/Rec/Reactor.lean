module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rec.Slots
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.RingTheory.Nilpotent.Basic


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits
open BSD.P3.Paired

namespace BSD.P4.Rec

variable {C : Type*} [Category C] [Preadditive C]
  {D : Type*} [Category D] [Preadditive D]


/-- The paired terms of residue truncations at any level. Level is log-frequency.
At `base` and below, only Lie (lane 0) remains.
`move` is projection to a smaller stage, or inclusion to a larger stage. -/
structure Stack (C : Type*) [Category C] [Preadditive C] where
  base : ℝ
  gain : ℝ
  gain_nonneg : 0 ≤ gain
  J : C
  slot : ℝ → Slots C
  move (s t : ℝ) : ∀ n, (slot s).lane n ⟶ (slot t).lane n
  move_id s n : move s s n = 𝟙 _
  move_comp {s t u : ℝ} (h : min s u ≤ t) n : move s t n ≫ move t u n = move s u n
  neg s {n} : n < 0 → IsZero ((slot s).lane n)
  low {s} : s ≤ base → ∀ {n}, 0 < n → IsZero ((slot s).lane n)
  lie (s : ℝ) : J ≅ (slot s).lane 0
  lie_move s t : (lie s).hom ≫ move s t 0 = (lie t).hom

namespace Stack
variable (R : Stack C)

attribute [reassoc] move_comp
attribute [simp] move_id
attribute [reassoc (attr := simp)] lie_move

def slide (s t : ℝ) (i : ℤ) : (R.slot s).term i ⟶ (R.slot t).term i :=
  (R.slot s).dia (R.slot t) (R.move s t) i

@[simp]
lemma slide_id (s : ℝ) (i : ℤ) : R.slide s s i = 𝟙 _ := by
  rw [slide, funext (R.move_id s)]
  exact Slots.dia_id ..

@[reassoc]
lemma slide_comp {s t u : ℝ} (h : min s u ≤ t) (i : ℤ) :
    R.slide s t i ≫ R.slide t u i = R.slide s u i := by
  simp [slide, Slots.dia_dia, R.move_comp h]

@[reassoc]
lemma move_ret {s t : ℝ} (h : s ≤ t) (n : ℤ) :
    R.move s t n ≫ R.move t s n = 𝟙 _ := by rw [R.move_comp (by simpa), move_id]

@[reassoc]
lemma slide_ret {s t : ℝ} (h : s ≤ t) (i : ℤ) :
    R.slide s t i ≫ R.slide t s i = 𝟙 _ := by
  rw [R.slide_comp (by simpa), slide_id]

@[reassoc (attr := simp)]
lemma move_lie (s t : ℝ) : R.move s t 0 ≫ (R.lie t).inv = (R.lie s).inv := by
  rw [← cancel_epi (R.lie s).hom]
  simp

def lieπ (s : ℝ) : (R.slot s).term 1 ⟶ R.J := πecho (R.slot s).sum 0 ≫ (R.lie s).inv

@[reassoc (attr := simp)]
lemma slide_lieπ (s t : ℝ) : R.slide s t 1 ≫ R.lieπ t = R.lieπ s := by
  unfold slide lieπ
  erw [Slots.dia_πecho_assoc (i := 0), move_lie]

lemma term_neg (s : ℝ) {i : ℤ} (h : i < 0) : IsZero ((R.slot s).term i) :=
  (R.slot s).term_zero i (R.neg _ (by omega)) (R.neg _ h)

@[reassoc]
lemma slide_d0 (s t : ℝ) (i : ℤ) :
    R.slide s t i ≫ (R.slot t).d0 i = (R.slot s).d0 i ≫ R.slide s t (i + 1) :=
  Slots.d0_dia ..

@[instance_reducible, simps -isSimp]
def image (F : C ⥤ D) [F.Additive] : Stack D where
  base := R.base
  gain := R.gain
  gain_nonneg := R.gain_nonneg
  J := F.obj R.J
  slot s := (R.slot s).image F
  move s t n := F.map (R.move s t n)
  move_id _ _ := by simp [Slots.image]
  move_comp h _ := by rw [← F.map_comp, R.move_comp h]
  neg s _ h := F.map_isZero (R.neg s h)
  low h _ hn := F.map_isZero (R.low h hn)
  lie s := F.mapIso (R.lie s)
  lie_move _ _ := by simp [← F.map_comp]

lemma map_slide (F : C ⥤ D) [F.Additive] (s t : ℝ) (i : ℤ) :
    F.map (R.slide s t i) = (R.image F).slide s t i :=
  Slots.map_dia ..

lemma map_lieπ (F : C ⥤ D) [F.Additive] (s : ℝ) :
    F.map (R.lieπ s) = (R.image F).lieπ s := by
  erw [lieπ, F.map_comp, image_πecho]
  rfl

end Stack

structure Reactor (R : Stack C) where
  d (s : ℝ) (i : ℤ) : (R.slot s).term i ⟶ (R.slot s).term (i + 1)
  sq s i : d s i ≫ d s (i + 1) = 0
  pad s : d s 0 = 0
  trunc {s t} (h : s ≤ t) i :
    d t i ≫ R.slide t s (i + 1) = R.slide t s i ≫ d s i
  reach {s t u} (hs : R.base ≤ s) (h : s + R.gain ≤ t) (h' : t ≤ u) i :
    R.slide s u i ≫ d u i = R.slide s t i ≫ d t i ≫ R.slide t u (i + 1)
  gap {s t} (h : s ≤ t) (h' : t ≤ s + 8) i :
    (𝟙 _ - R.slide t s i ≫ R.slide s t i) ≫ (d t i - (R.slot t).d0 i) = 0
  zeta (s : ℝ) : R.J ⟶ (R.slot s).term 1
  zeta_lieπ s : zeta s ≫ R.lieπ s = 𝟙 _
  zeta_d s : zeta s ≫ d s 1 = 0

namespace Reactor

attribute [reassoc (attr := simp)] sq zeta_lieπ zeta_d
attribute [reassoc] trunc reach gap

variable {R : Stack C} (r : Reactor R)

@[instance_reducible]
def pair (s : ℝ) : Pair C ℤ :=
  (R.slot s).pair (r.d s) (r.sq s)

lemma pair_d (s : ℝ) (i : ℤ) :
    (r.pair s).blocks.d (R.slot s).sum i = r.d s i :=
  Slots.pair_d ..

def truncHom {s t} (h : s ≤ t) : r.pair t ⟶ r.pair s where
  f := R.move t s
  comm := by
    rw [inter_iff _ _ _ (R.slot t).sum (R.slot s).sum]
    intro i
    rw [pair_d, pair_d]
    exact (r.trunc h i).symm

def image (F : C ⥤ D) [F.Additive] : Reactor (R.image F) where
  d s i := F.map (r.d s i)
  sq s i := by simpa only [F.map_comp, F.map_zero] using! congrArg F.map (r.sq s i)
  pad s := by simpa only [F.map_comp, F.map_zero] using! congrArg F.map (r.pad s)
  trunc h i := by simpa [Stack.map_slide] using! congrArg F.map (r.trunc h i)
  reach hs h h' i := by
    simpa [Stack.map_slide] using! congrArg F.map (r.reach hs h h' i)
  gap h h' i := by
    simpa only [F.map_comp, F.map_zero, F.map_sub, F.map_id,
      Stack.map_slide, Slots.map_d0] using! congrArg F.map (r.gap h h' i)
  zeta s := F.map (r.zeta s)
  zeta_lieπ s := by simpa only [F.map_comp, F.map_id, Stack.map_lieπ] using! congrArg F.map (r.zeta_lieπ s)
  zeta_d s := by simpa only [F.map_comp, F.map_zero] using! congrArg F.map (r.zeta_d s)

lemma map_blocks (F : C ⥤ D) [F.Additive] (s : ℝ) :
    (r.pair s).blocks.map F = ((r.image F).pair s).blocks :=
  Blocks.map_ofD ..

/-- Differential from the stage at `s` to the truncation at `t`. Represents
the differential completely when `t` is large enough. -/
def jump (s t : ℝ) (i : ℤ) : (R.slot s).term i ⟶ (R.slot t).term (i + 1) :=
  R.slide s t i ≫ r.d t i

@[simp] lemma jump_self (s : ℝ) (i : ℤ) : r.jump s s i = r.d s i := by simp [jump]

@[reassoc]
lemma slide_jump {s t u : ℝ} (h : min s u ≤ t) (i : ℤ) :
    R.slide s t i ≫ r.jump t u i = r.jump s u i :=
  R.slide_comp_assoc h ..

@[reassoc]
lemma jump_down (s : ℝ) {t u} (h : t ≤ u) (i : ℤ) :
    r.jump s u i ≫ R.slide u t (i + 1) = r.jump s t i := by
  unfold jump
  rw [Category.assoc, trunc _ h, Stack.slide_comp_assoc]
  exact (min_le_right ..).trans h

@[reassoc]
lemma jump_up {s t u} (hs : R.base ≤ s) (h : s + R.gain ≤ t) (h' : t ≤ u) (i : ℤ) :
    r.jump s t i ≫ R.slide t u (i + 1) = r.jump s u i := by
  simpa [jump] using (r.reach hs h h' i).symm

@[reassoc]
lemma jump_slide {s t} (hs : R.base ≤ s) (h : s + R.gain ≤ t) (u : ℝ) (i : ℤ) :
    r.jump s t i ≫ R.slide t u (i + 1) = r.jump s u i :=
  (le_total u t).elim (fun h' ↦ r.jump_down s h' i) (fun h' ↦ r.jump_up hs h h' i)

@[reassoc]
lemma jump_jump {s t} (hs : R.base ≤ s) (h : s + R.gain ≤ t) (u : ℝ) (i : ℤ) :
    r.jump s t i ≫ r.jump t u (i + 1) = 0 := by
  change r.jump s t i ≫ R.slide t u _ ≫ _ = 0
  rw [jump_slide_assoc _ hs h]
  simp [jump]

lemma map_jump (F : C ⥤ D) [F.Additive] (s t : ℝ) (i : ℤ) :
    F.map (r.jump s t i) = (r.image F).jump s t i := by
  rw [jump, F.map_comp, Stack.map_slide]
  rfl

/-- Inputs vanishing through level `s` have perturbation vanishing eight units further. -/
lemma gap_zero {s t u} (h : s ≤ t) (h' : t ≤ s + 8) (htu : t ≤ u)
    {i : ℤ} {A : C} (x : A ⟶ (R.slot u).term i) (hx : x ≫ R.slide u s i = 0) :
    x ≫ (r.d u i - (R.slot u).d0 i) ≫ R.slide u t (i + 1) = 0 := by
  have he : x ≫ R.slide u t i ≫ (𝟙 _ - R.slide t s i ≫ R.slide s t i)
      = x ≫ R.slide u t i := by
    simp [R.slide_comp_assoc ((min_le_right ..).trans h), reassoc_of% hx]
  rw [Preadditive.sub_comp, trunc _ htu, ← Stack.slide_d0, ← Preadditive.comp_sub,
    ← Category.assoc, ← he]
  rw [Category.assoc, Category.assoc, gap _ h h', comp_zero, comp_zero]

/-- One minus the pivot. -/
def turn (s : ℝ) (n : ℤ) : End ((R.slot s).lane n) :=
  𝟙 _ - (r.pair s).blocks.p n

lemma turn_eq (s : ℝ) (n : ℤ) :
    (r.turn s n).asHom =
      - (((R.slot s).sum n).inr ≫ (r.d s n - (R.slot s).d0 n) ≫ πecho (R.slot s).sum n) := by
  change 𝟙 ((R.slot s).lane n) - ((R.slot s).sum n).inr ≫ r.d s n ≫ _ = _
  simp [Slots.d0_eq]

lemma turn_gap_zero {s t u} (h : s ≤ t) (h' : t ≤ s + 8) (htu : t ≤ u)
    {n : ℤ} {A : C} (x : A ⟶ (R.slot u).lane n) (hx : x ≫ R.move u s n = 0) :
    x ≫ (r.turn u n).asHom ≫ R.move u t n = 0 := by
  have he := r.gap_zero h h' htu (x ≫ ((R.slot u).sum n).inr)
    (by simp [Stack.slide, reassoc_of% hx])
  rw [turn_eq, Preadditive.neg_comp, Preadditive.comp_neg, neg_eq_zero]
  simpa only [Category.assoc, Stack.slide, Slots.dia_πecho, zero_comp]
    using he =≫ πecho _ n

lemma turn_pow (u : ℝ) {n : ℤ} (hn : 0 < n) (k : ℕ) (h : u ≤ R.base + k) :
    r.turn u n ^ k = 0 := by
  suffices ∀ t ≤ u, t ≤ R.base + k → (r.turn u n ^ k) ≫ R.move u t n = 0 by
    simpa using! this u le_rfl h
  clear h
  induction k with
  | zero =>
    intro t _ ht
    simp at ht
    exact (R.low ht hn).eq_of_tgt ..
  | succ k ih =>
    intro t htu ht
    have h : t - 1 ≤ t := sub_le_self _ zero_le_one
    rw [pow_succ', End.mul_def, Category.assoc]
    apply r.turn_gap_zero h (by rw [← sub_le_iff_le_add]; exact sub_le_sub_left (by norm_num) _) htu
    apply ih _ (h.trans htu)
    rw [sub_le_iff_le_add, add_assoc]
    simpa using ht

lemma isIso_p (u : ℝ) {n : ℤ} (hn : 0 < n) : IsIso ((r.pair u).blocks.p n) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (u - R.base)
  have e : IsNilpotent (r.turn u n) :=
    ⟨k, r.turn_pow u hn k (by simpa only [sub_le_iff_le_add'] using hk.le)⟩
  have h := (isUnit_iff_isIso _).mp e.isUnit_one_sub
  change IsIso (𝟙 ((r.pair u).R n) - (𝟙 ((r.pair u).R n) - (r.pair u).blocks.p n)) at h
  simpa using h

lemma cycle_zero {s : ℝ} {A : C} (x : A ⟶ (R.slot s).term 1)
    (hx : x ≫ r.d s 1 = 0) (hl : x ≫ R.lieπ s = 0) : x = 0 := by
  have hle : x ≫ πecho (R.slot s).sum 0 = 0 := by
    erw [← cancel_mono (R.lie s).inv, Category.assoc, zero_comp]
    exact hl
  let y := x ≫ ((R.slot s).sum 1).snd
  have h : x = y ≫ ((R.slot s).sum 1).inr := by
    erw [← Category.comp_id x, ← echo_total (R.slot s).sum 0, Preadditive.comp_add,
      ← Category.assoc, hle, zero_comp, zero_add, ← Category.assoc]
    rfl
  have hz : y = 0 := by
    have := r.isIso_p s zero_lt_one
    erw [← cancel_mono ((r.pair s).blocks.p 1), zero_comp]
    change y ≫ ((R.slot s).sum 1).inr ≫ r.d s 1 ≫ _ = 0
    rw [← Category.assoc, ← h, ← Category.assoc, hx, zero_comp]
  rw [h, hz, zero_comp]

lemma cycle_eq {s : ℝ} {A : C} (x : A ⟶ (R.slot s).term 1)
    (hx : x ≫ r.d s 1 = 0) :
    x = x ≫ R.lieπ s ≫ r.zeta s :=
  sub_eq_zero.mp <| r.cycle_zero _ (by rw [Preadditive.sub_comp, hx, Category.assoc,
    Category.assoc, zeta_d, comp_zero, comp_zero, sub_self]) (by simp)

@[reassoc]
lemma zeta_slide {s t} (h : s ≤ t) : r.zeta t ≫ R.slide t s 1 = r.zeta s := by
  rw [r.cycle_eq (r.zeta t ≫ _)]
  · simp
  · rw [Category.assoc, ← trunc _ h, zeta_d_assoc, zero_comp]

end Reactor

end BSD.P4.Rec

end OAI.NumberTheory.BirchSwinnertonDyer
