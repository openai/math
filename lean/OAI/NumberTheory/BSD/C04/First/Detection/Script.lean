module
public import OAI.NumberTheory.BSD.C04.First.Detection.Arrays
public import OAI.NumberTheory.BSD.C04.Down.Grid
public import OAI.NumberTheory.BSD.C04.Slot.Parts

@[expose] public section
noncomputable section
set_option autoImplicit false

open Filter OAI.NumberTheory.RankCircuits.EC
open scoped Topology

namespace OAI.NumberTheory.BSD.C04.First
open Label

variable {ι : Type} {B : Box}

/-- Partition the band and possibly extend thickness. -/
structure Spread (B : Box) where
  bands : Finset Band
  parts : Band.Parts bands B.band.lo B.band.hi
  H : ℝ
  thick : B.h ≤ H

theorem L_one (j : ℕ) : 1 ≤ (L j : ℝ) := by exact_mod_cast L_pos j

theorem tendsto_real_L : Tendsto (fun j => (L j : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp L_tendsto

namespace Spread

theorem pos (s : Spread B) : 0 < s.H := B.pos.trans_le s.thick

def box (s : Spread B) (J : Band) : Box := ⟨J, s.H, s.pos⟩

theorem h_box (s : Spread B) (J : Band) : (s.box J).h = s.H := rfl

def Fits (s : Spread B) (w : ℝ) : Prop := ∀ J ∈ s.bands, (s.box J).m ≤ w

theorem Fits.mono {s : Spread B} {w w' : ℝ} (h : s.Fits w) (hw : w ≤ w') :
    s.Fits w' := fun _ hj => (h _ hj).trans hw

def same (B : Box) : Spread B :=
  ⟨{B.band}, Band.Parts.singleton _, B.h, le_rfl⟩

theorem same_fits {w} (h : B.m ≤ w) : (same B).Fits w := by
  intro J hJ
  obtain rfl : J = B.band := Finset.mem_singleton.mp hJ
  exact h

theorem exists_tall (B : Box) (j : ℕ) :
    ∃ s : Spread B, s.H = L j * B.h ∧ s.Fits (B.m / L j) := by
  have h := L_one j
  have hH : B.h ≤ L j * B.h := le_mul_of_one_le_left B.pos.le h
  have hL := zero_lt_one.trans_le h
  have hH' := B.pos.trans_le hH
  obtain ⟨bands, hb, he⟩ := Band.exists_parts_small B.band.lt.le
    (div_pos (div_pos B.m_pos hL) hH')
  exact ⟨⟨bands, hb, L j * B.h, hH⟩, rfl,
    fun J hJ => (le_div_iff₀' hH').mp (he J hJ)⟩

/-- Extend thickness by L and repartition into boxes of mass at most
the original mass divided by L. -/
def tall (B : Box) (j : ℕ) : Spread B := (exists_tall B j).choose

theorem tall_H (B : Box) (j : ℕ) : (tall B j).H = L j * B.h :=
  (exists_tall B j).choose_spec.1

theorem tall_fits (B : Box) (j : ℕ) : (tall B j).Fits (B.m / L j) :=
  (exists_tall B j).choose_spec.2

theorem tall_fits_full {w} (h : B.m ≤ w) (j : ℕ) : (tall B j).Fits w :=
  (tall_fits B j).mono ((div_le_self B.m_pos.le (L_one j)).trans h)

theorem eventually_tall_fits (B : Box) {w : ℝ} (hw : 0 < w) :
    ∀ᶠ j in atTop, (tall B j).Fits w := by
  have h := tendsto_const_nhds (x := B.m) |>.div_atTop tendsto_real_L
  filter_upwards [h.eventually (gt_mem_nhds hw)] with j hj
  exact (tall_fits B j).mono (le_of_lt hj)

end Spread

/-- Instructions to place strict-level tests at all the listed full
points in every box of a spread. -/
structure Script (ι : Type) (B : Box) where
  spread : Spread B
  points : Finset (ι → Pt)
  d : (ι → Pt) → ℝ
  β : ι → ℝ

variable [Fintype ι] {pr : Set Nat.Primes}

/-- Weighted order. -/
def wt (β y : ι → ℝ) : ℝ := ∑ i, β i * y i

theorem wt_nonneg {β y : ι → ℝ} (hb : ∀ i, 0 < β i) (hy : 0 ≤ y) :
    0 ≤ wt β y :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hb i).le (hy i)

namespace Script

structure Pos (s : Script ι B) : Prop where
  d (x) : 0 < s.d x
  beta (i) : 0 < s.β i

def score (s : Script ι B) (x : ι → Pt) (z : Age ι) : ℝ :=
  s.d x * (1 - z.1 / s.spread.H) - wt s.β z.2

/-- At a given age, a strict test is a weighted-order test at this threshold. -/
def order (s : Script ι B) (x : ι → Pt) (e u : ℝ) : ℝ :=
  s.d x * (1 - u / s.spread.H) - e

/-- Down-set giving a strict level test. -/
def test (s : Script ι B) (x : ι → Pt) (e : ℝ) : LowerSet (Age ι) :=
  Age.above (s.score x) e

variable {s : Script ι B}

theorem Pos.score_anti (h : s.Pos) (x) : Antitone (s.score x) :=
  fun _ _ hz => sub_le_sub
    (mul_le_mul_of_nonneg_left
      (sub_le_sub_left (div_le_div_of_nonneg_right hz.1 s.spread.pos.le) _)
      (h.d x).le)
    (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hz.2 i) (h.beta i).le)

theorem Pos.mem (h : s.Pos) {x e u y} :
    (u,y) ∈ s.test x e ↔ wt s.β y < s.order x e u := by
  rw [test, Age.mem_above (h.score_anti x), score, order]
  exact lt_sub_comm

omit [Fintype ι] in
theorem Pos.order_le (h : s.Pos) (x e) {u} (hu : 0 ≤ u) :
    s.order x e u ≤ s.d x - e :=
  sub_le_sub_right (mul_le_of_le_one_right (h.d x).le
    (sub_le_self _ (div_nonneg hu s.spread.pos.le))) _

theorem Pos.notMem (h : s.Pos) {x e u y} (he : s.d x ≤ e) (hu : 0 ≤ u) (hy : 0 ≤ y) :
    (u,y) ∉ s.test x e := by
  rw [h.mem]
  exact ((h.order_le x e hu).trans ((sub_nonpos.mpr he).trans (wt_nonneg h.beta hy))).not_gt

/-- Numerical conditions for an upper bound on a projection. The target test D
is strong enough to imply vanishing through weighted order r. A wall bonus,
discounted by an epsilon, brings the order up to at least the source-test threshold.

The source and target box here have the extended thickness of the spread. -/
def Upper (s : Script ι B) (ξ : TIndex ι pr) (j : ℕ) (e : ℝ) (D : LowerSet (Age ι)) : Prop :=
  ∃ lo hi ε : ℝ, 0 < lo ∧ lo ≤ hi ∧ 0 < ε ∧
  (∀ i, lo ≤ s.β i) ∧ (∀ i, s.β i ≤ hi) ∧
  ∀ u : ℝ, 0 < u → ∃ r : ℝ,
    (∀ y : ι → ℝ, 0 ≤ y → wt s.β y < r → (u,y) ∈ D) ∧
    (∀ x ∈ s.points, s.order x e u ≤ r + lo * bill ξ j x / (L j : ℝ)^2 - ε)

/-- Numerical conditions for a lower bound on a projection. Vanishing through
weighted order r is enough to cover the target test, clipped to grid prefixes.
At all source points, a bill payment with epsilon slack is affordable on top
of this order.

The target test is only needed up to the **original** box thickness. -/
def Lower (s : Script ι B) (ξ : TIndex ι pr) (j : ℕ) (e : ℝ) (D : LowerSet (Age ι))
    (S : Finset ι) (a : ι → ℝ) (m : ℕ) : Prop :=
  ∃ lo hi ε : ℝ, 0 < lo ∧ lo ≤ hi ∧ 0 < ε ∧
  (∀ i, lo ≤ s.β i) ∧ (∀ i, s.β i ≤ hi) ∧
  ∀ u ∈ Set.Ioo 0 B.h, ∃ r : ℝ,
    (∀ y : ι → ℝ, (u,y) ∈ D → (u,y) ∈ Age.gridClip (S : Set ι) a m → wt s.β y < r) ∧
    (∀ x ∈ s.points, r + hi * bill ξ j x / (L j : ℝ)^2 + ε ≤ s.order x e u)

end Script

section
variable [DecidableEq ι]

/-- On the free axes, the grid prefixes at m labels charge at most 1/m of
the full-width price. -/
theorem wt_le_clip {S : Finset ι} {a β : ι → ℝ} {m : ℕ}
    (hb : ∀ i, 0 < β i) {u y} (h : (u,y) ∈ Age.gridClip (S : Set ι) a m) :
    wt β y ≤ (∑ i ∈ S, β i * y i) + (∑ i ∈ Sᶜ, β i * a i) / m := by
  rw [wt, ← Finset.sum_add_sum_compl S, Finset.sum_div]
  exact add_le_add le_rfl <| Finset.sum_le_sum fun i hi => by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left
      (Age.mem_gridClip.mp h i (Finset.mem_compl.mp hi)).le (hb i).le

end

/-! ## Profile detection -/

/-- Partial profile strict level. -/
def partialTest (h : ℝ) (β : ι → ℝ) (S : Finset ι) (e : ℝ) : LowerSet (Age ι) :=
  Age.above (profileScore h ((S : Set ι).indicator β)) e

theorem mem_partialTest {h e : ℝ} {S : Finset ι} {β : ι → ℝ}
    (hb : ∀ i, 0 < β i) (he : 0 ≤ e) {x} :
    x ∈ partialTest h β S e ↔ (∑ i ∈ S, β i * x.2 i) < h - x.1 - e := by
  rw [partialTest, Age.mem_above (profileScore_antitone ..),
    profileScore, lt_max_iff, or_iff_left he.not_gt, lt_sub_comm]
  apply iff_of_eq
  apply congrArg (· < h - x.1 - e)
  symm
  classical
  refine Finset.sum_subset_zero_on_sdiff (Finset.subset_univ S) ?_ ?_
  · intro i hi
    rw [Set.indicator_of_notMem (show i ∉ (S : Set ι) from (Finset.mem_sdiff.mp hi).2)]
    simp
  · intro i hi
    rw [Set.indicator_of_mem (show i ∈ (S : Set ι) from hi), max_eq_left (hb i).le]

theorem partialTest_dep {h e : ℝ} {β : ι → ℝ} (S : Finset ι)
    (hb : ∀ i, 0 < β i) (he : 0 ≤ e) :
    Age.DependsOn (partialTest h β S e) S := by
  intro x y hxy h'
  rw [mem_partialTest hb he, mem_partialTest hb he, hxy,
    Finset.sum_congr (s₁ := S) rfl (fun i hi => congrArg (β i * ·) (h' i hi))]
  exact id

namespace Script

def profile (B : Box) (p : Finset (ι → Pt)) (β : ι → ℝ) : Script ι B where
  spread := .same _
  points := p
  d _ := B.h
  β := β

variable {β : ι → ℝ} {p : Finset (ι → Pt)} {ξ : TIndex ι pr}

omit [Fintype ι] in
theorem profile_pos (hb : ∀ i, 0 < β i) : (profile B p β).Pos :=
  ⟨fun _ => B.pos, hb⟩

omit [Fintype ι] in
theorem profile_order (B : Box) (p : Finset (ι → Pt)) (β : ι → ℝ) (x e u) :
    (profile B p β).order x e u = B.h - u - e := by
  change B.h * (1 - u / B.h) - e = _
  rw [mul_sub, mul_one, mul_div_cancel₀ _ B.pos.ne']

private theorem bounds (hb : ∀ i, 0 < β i) :
    ∃ lo hi, 0 < lo ∧ lo ≤ hi ∧ (∀ i, lo ≤ β i) ∧ (∀ i, β i ≤ hi) := by
  rcases isEmpty_or_nonempty ι with h | h
  · exact ⟨1, 1, one_pos, le_rfl, isEmptyElim, isEmptyElim⟩
  obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ β Finset.univ_nonempty
  obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ β Finset.univ_nonempty
  exact ⟨β i, β k, hb i, hi _ (Finset.mem_univ _),
    fun r => hi r (Finset.mem_univ _), fun r => hk r (Finset.mem_univ _)⟩

/-- Projecting the full profile test: upper bound by the partial
profile test, at any strictly lower nonnegative level. -/
theorem profile_upper (hb : ∀ i, 0 < β i) (hξ : 0 ≤ ξ)
    {e e'} (he' : 0 ≤ e') (he : e' < e)
    (S : Finset ι) (j : ℕ) :
    (profile B p β).Upper ξ j e (partialTest B.h β S e') := by
  obtain ⟨lo, hi, h₁, h₂, h₃, h₄⟩ := bounds hb
  refine ⟨lo, hi, e - e', h₁, h₂, sub_pos.mpr he, h₃, h₄,
    fun u _ => ⟨B.h - u - e', ?_, ?_⟩⟩
  · intro y hy hwt
    refine (mem_partialTest hb he').mpr (lt_of_le_of_lt ?_ hwt)
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun i _ _ => mul_nonneg (hb i).le (hy i))
  · intro x _
    rw [profile_order]
    have : 0 ≤ lo * bill ξ j x / (L j : ℝ)^2 :=
      div_nonneg (mul_nonneg h₁.le (bill_nonneg hξ ..)) (sq_nonneg _)
    linarith only [this]

private theorem eventually_add_lt (A C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, A / (L j : ℝ)^3 + C / (L j : ℝ)^2 < ε := by
  have h (t : ℝ) (n : ℕ) (hn : n ≠ 0) :
      Tendsto (fun j => t / (L j : ℝ)^n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop hn).comp tendsto_real_L)
  exact ((h A 3 (by decide)).add (h C 2 (by decide))).eventually
    (gt_mem_nhds (by simpa using hε))

/-- Eventually a lower bound covering the partial profile test,
at any strictly higher level. Uniform in point sets. -/
theorem eventually_profile_lower (B : Box) (hb : ∀ i, 0 < β i) (hξ : 0 ≤ ξ)
    {e e'} (he' : 0 ≤ e') (he : e < e') (S : Finset ι) (a : ι → ℝ) :
    ∀ᶠ j in atTop, ∀ p, (profile B p β).Lower
      ξ j e (partialTest B.h β S e') S a (L j ^ 3) := by
  classical
  obtain ⟨lo, hi, h₁, h₂, h₃, h₄⟩ := bounds hb
  obtain ⟨C, -, hC⟩ := bill_bounded hξ
  let R := ∑ i ∈ Sᶜ, β i * a i
  have he0 := half_pos (sub_pos.mpr he)
  filter_upwards [eventually_add_lt R (hi * C) he0] with j hj p
  refine ⟨lo, hi, _, h₁, h₂, he0, h₃, h₄, fun u _ =>
    ⟨B.h - u - e' + R / (L j : ℝ)^3, ?_, ?_⟩⟩
  · intro y hy hc
    refine (wt_le_clip hb hc).trans_lt ?_
    rw [Nat.cast_pow]
    exact add_lt_add_left ((mem_partialTest hb he').mp hy) _
  · intro x _
    rw [profile_order]
    have h : R / (L j : ℝ)^3 + hi * bill ξ j x / (L j : ℝ)^2 < (e' - e) / 2 :=
      lt_of_le_of_lt (add_le_add le_rfl (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hC j x) (h₁.le.trans h₂)) (sq_nonneg _))) hj
    linarith only [h]

end Script

/-! ## Wall detection -/

/-- Test patch: marked simplex at depth T/L². -/
def patchTest (S : Finset ι) (j : ℕ) (T : ℝ) : LowerSet (Age ι) where
  carrier := {x | ∑ i ∈ S, x.2 i < T / (L j : ℝ)^2}
  lower' := fun _ _ h hx =>
    (Finset.sum_le_sum fun i _ => h.2 i).trans_lt hx

omit [Fintype ι] in
theorem patchTest_mem {S : Finset ι} {j : ℕ} {T : ℝ} {x : Age ι} :
    x ∈ patchTest S j T ↔ ∑ i ∈ S, x.2 i < T / (L j : ℝ)^2 :=
  Iff.rfl

omit [Fintype ι] in
theorem patchTest_mono (S : Finset ι) (j : ℕ) : Monotone (patchTest S j) :=
  fun _ _ h _ hx => (patchTest_mem.mp hx).trans_le
    (div_le_div_of_nonneg_right h (sq_nonneg _))

omit [Fintype ι] in
theorem patchTest_dep (S : Finset ι) (j : ℕ) (T : ℝ) :
    Age.DependsOn (patchTest S j T) S := by
  intro x y _ h
  rw [patchTest_mem, patchTest_mem, Finset.sum_congr (s₁ := S) rfl h]
  exact id

omit [Fintype ι] in
theorem patchTest_singleton (i : ι) (j : ℕ) (T : ℝ) :
    patchTest {i} j T = Age.yPrefix i (T / (L j : ℝ)^2) :=
  SetLike.ext fun x => by rw [patchTest_mem, Finset.sum_singleton, Age.mem_yPrefix]

omit [Fintype ι] in
theorem patchTest_prefix {S : Finset ι} {a : ι → ℝ} {h : ℝ} {x : Age ι}
    (hx : x ∈ ageBox h a) {j T} (hp : x ∈ patchTest S j T)
    (i) (hi : i ∈ S) :
    x ∈ Age.yPrefix i (T / (L j : ℝ)^2) :=
  (Finset.single_le_sum (fun r _ => ((mem_ageBox.mp hx).2 r).1.le) hi).trans_lt
    (patchTest_mem.mp hp)

theorem patchTest_volume {S : Finset ι} (hS : S.card ≤ 2)
    {a : ι → ℝ} {h : ℝ} (hh : 0 < h) (ha : ∀ i, 0 < a i)
    (j : ℕ) {T : ℝ} (ht : 0 < T) (hta : ∀ i ∈ S, T ≤ a i) :
    ((L j : ℝ)^2)^S.card * (ageMeasure h a).real (patchTest S j T) =
      T^S.card / S.card.factorial / (∏ i ∈ S, a i) := by
  have r := one_le_pow₀ (n := 2) (L_one j)
  have r' := zero_lt_one.trans_le r
  rw [show (patchTest S j T : Set (Age ι)) = {x | ∑ i ∈ S, x.2 i < _} from rfl,
    ageMeasure_sum_le_two hh ha S hS (div_pos ht r')
      (fun i hi => (div_le_self ht.le r).trans (hta i hi)),
    ← mul_div_assoc, ← mul_div_assoc, ← mul_pow, mul_div_cancel₀ _ r'.ne']

namespace Script

/-- At a given index, detect thickness T over any bills already incurred. -/
def patch (B : Box) (ξ : TIndex ι pr) (j : ℕ) (T : ℝ) (p : Finset (ι → Pt)) :
    Script ι B where
  spread := .tall B j
  points := p
  d x := T + bill ξ j x
  β _ := (L j : ℝ)^2

variable {ξ : TIndex ι pr} {j : ℕ} {p : Finset (ι → Pt)} {T : ℝ}

theorem patch_pos (hξ : 0 ≤ ξ) (ht : 0 < T) :
    (patch B ξ j T p).Pos :=
  ⟨fun x => add_pos_of_pos_of_nonneg ht (bill_nonneg hξ j x),
    fun _ => pow_pos (zero_lt_one.trans_le (L_one j)) 2⟩

/-- Upper bound by the empty test under projection at another index, provided
its bills cover our charges (the original bills plus T). -/
theorem patch_upper (hξ : 0 ≤ ξ) (ht : 0 < T)
    (ξ' : TIndex ι pr) (h : ∀ x ∈ p, T + bill ξ j x ≤ bill ξ' j x)
    {e : ℝ} (he : 0 < e) :
    (patch B ξ j T p).Upper ξ' j e ⊥ := by
  have hs := patch_pos (B := B) (j := j) (p := p) hξ ht
  have hl := pow_pos (zero_lt_one.trans_le (L_one j)) 2
  refine ⟨_, _, e, hl, le_rfl, he, fun _ => le_rfl, fun _ => le_rfl,
    fun u hu => ⟨0, fun y hy hwt => ((wt_nonneg hs.beta hy).not_gt hwt).elim, fun x hx => ?_⟩⟩
  rw [mul_div_cancel_left₀ _ hl.ne', zero_add]
  exact (hs.order_le x e hu.le).trans (by gcongr; exact h x hx)

/-- Eventually the smaller target patch test is covered with **fixed positive**
slack in the level. This uses only original box ages and grid prefixes.

Tradeoffs:
* marked simplex at T'/L² scaled by L² costs T';
* grid prefixes at L³ labels then cost the sum of free axis lengths over L;
* the payable bill has coefficient exactly 1;
* the discount for positive age, relative to the thickness extended by L,
  costs at most the charge divided by L. Charges are uniformly bounded.
-/
theorem eventually_patch_lower (B : Box) (hξ : 0 ≤ ξ) (ht : 0 < T)
    {T' : ℝ} (hlt : T' < T)
    (S : Finset ι) (a : ι → ℝ) :
    ∃ e : ℝ, 0 < e ∧ ∀ᶠ j in atTop, ∀ p, (patch B ξ j T p).Lower
      ξ j e (patchTest S j T') S a (L j ^ 3) := by
  classical
  obtain ⟨C, -, hC⟩ := bill_bounded hξ
  let e := (T - T') / 3
  have he : 0 < e := div_pos (sub_pos.mpr hlt) (by norm_num)
  let R := ∑ i ∈ Sᶜ, a i
  have ev : ∀ᶠ j in atTop, (R + (T+C)) / L j < e :=
    (tendsto_const_nhds.div_atTop tendsto_real_L).eventually (gt_mem_nhds he)
  refine ⟨e, he, ?_⟩
  filter_upwards [ev] with j hj p
  have hl := zero_lt_one.trans_le (L_one j)
  have hl' := pow_pos hl 2
  refine ⟨_, _, e, hl', le_rfl, he, fun _ => le_rfl, fun _ => le_rfl,
    fun u hu => ⟨T' + R / L j, ?_, ?_⟩⟩
  · intro y hy hc
    change wt (fun _ => (L j : ℝ)^2) y < _
    refine (wt_le_clip (β := fun _ => (L j : ℝ)^2) (fun _ => hl') hc).trans_lt ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    apply add_lt_add_of_lt_of_le
    · exact (lt_div_iff₀' hl').mp (patchTest_mem.mp hy)
    · rw [Nat.cast_pow, pow_succ (L j : ℝ) 2, mul_div_mul_left _ _ hl'.ne']
  · intro x _
    have fee : (T + bill ξ j x) * (u / ((L j : ℝ) * B.h)) ≤ (T+C) / L j := by
      rw [div_mul_eq_div_div_swap, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right
        ((mul_le_of_le_one_right (add_nonneg ht.le (bill_nonneg hξ ..))
          ((div_le_one B.pos).mpr hu.2.le)).trans (add_le_add le_rfl (hC j x))) hl.le
    rw [add_div] at hj
    rw [mul_div_cancel_left₀ _ hl'.ne']
    change _ ≤ (T + bill ξ j x) * (1 - u / (Spread.tall B j).H) - e
    rw [Spread.tall_H]
    linarith only [hj, fee, show e = (T-T')/3 from rfl]

end Script

end OAI.NumberTheory.BSD.C04.First
