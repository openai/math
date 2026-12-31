module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Core.CoreIncidence
import Mathlib.Analysis.Normed.Module.HahnBanach
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Core.Common

/-!
# Dispersion gain by encounter geometry

Proof of `IncidenceAPI`; compare ADS (dispersion-gain argument).

We will apply a small covering argument to multilinear interactions,
keeping finer information than an absolute estimate on each entry.
From the Fourier estimates we have an estimate of the sum on each
rectangle in the input label spaces, bounded in terms of mass. We seek
a gain if one coordinate is dispersed, exploiting incidence constraints
on significant entries.

We remove families of subrectangles using Cauchy-Schwarz and
counting projection multiplicities. Each rectangle is specified by
a record; membership is by a test in each coordinate. We call such
a rule a stencil. We verify that we can indeed cover significant
entries in this way, using encounter geometry of points and lines.

Proof elements:

* `Overlap.sum_load`, `Overlap.restricted`: mass counting via
  multiplicity of projected rectangles.
* `Packed.clean`, `Packed.pair`: rectangular estimates after
  wiping (zeroing out) a stencil; gain if the hits satisfy
  a small-mass pair constraint. These use sparse projection to
  each side of a partition of the slots.
* In the incidence problem a failure of gain means a table with
  large total and satisfying the rectangular estimates.
  `Failure.clean`, `Failure.miss`: if certain sparse stencils have
  hits restricted to crowding pairs (that is, the lines in two
  specified slots have to come close to each other), then after
  wiping such stencils the table must still have live (non-negligible)
  entries.
* `Wins` states that such a failure is impossible provided live
  entries are supported on tags making contact: the lines/points
  must meet approximately in spacetime and, in case of three lines,
  two velocities must be close.
* `of_wins`: reduction of the incidence lemma for multilinear
  forms to `Wins`.
* Second part: covering live entries.
  `Blueprint` uses limited discrepancy of integer codes to verify
  the multiplicity bounds.
  Two types of stencil (`Near`, `Far`): first cover entries involving
  near-parallel pairs of trajectories. After wiping these, if
  arity three there must be a point slot. Cover the remaining
  live entries by a stencil built on transverse separation.
  Conclude `wins`.

Compared to the manuscript we keep an incidence and clustering
strategy but do parallel clustering around a full trajectory
(not just a direction) and early. This helps avoid both internal
physical-space cutoffs and outlier cases.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Core.Incidence

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
open scoped Ultra.Grow
section

open Finset
open scoped Real Classical

/-! ## Arrays -/

section

abbrev Board (A : Type) := A → Shards

variable {A I : Type}

namespace Board

abbrev Move (S : Board A) := (a : A) → (S a).ι
abbrev Rect (S : Board A) := (a : A) → Finset (S a).ι
abbrev Table (S : Board A) := S.Move → ℂ

def full (S : Board A) : S.Rect := fun a => (S a).ids
def labels (S : Board A) (x : S.Move) : A → Tag := fun a => (S a).tag (x a)

end Board

/-- Test given a record. -/
abbrev Stencil (A I : Type) := I → A → Tag → Prop

def Hit (t : Stencil A I) (i : I) (l : A → Tag) : Prop :=
  ∀ a, t i a (l a)

variable {S : Board A}

def bill (s : Shards) (l : Finset s.ι) : ℝ := ∑ i ∈ l, |s.mass i|

theorem bill_nonneg (s : Shards) (l : Finset s.ι) : 0 ≤ bill s l :=
  sum_nonneg fun _ _ => abs_nonneg _

def load (B : S.Rect) (u : Finset A) : ℝ :=
  ∏ a ∈ u, bill (S a) (B a)

theorem load_nonneg (B : S.Rect) (u : Finset A) : 0 ≤ load B u :=
  prod_nonneg fun _ _ => bill_nonneg ..

theorem load_insert {a : A} {u : Finset A} (ha : a ∉ u) (B : S.Rect) :
    load B (insert a u) = bill (S a) (B a) * load B u :=
  prod_insert ha

/-- Finite family of rectangles has common labels on the coordinates `u`. -/
def Shared (B : I → S.Rect) (u : Finset A) (s : Finset I) : Prop :=
  ∀ a ∈ u, ∃ x, ∀ i ∈ s, x ∈ B i a

/-- Multiplicity bound for projection to `u`. -/
def Overlap (B : I → S.Rect) (u : Finset A) (s : Finset I) (K : ℝ) : Prop :=
  ∀ t ⊆ s, Shared B u t → (#t : ℝ) ≤ K

/-! ## Mass counting -/

section

variable {B : I → S.Rect} {u : Finset A} {s : Finset I} {K : ℝ} {a : A}

/-- Sections keeping the rectangles meeting the label `x`. -/
def pass (s : Finset I) (B : I → S.Rect) (a : A) (x : (S a).ι) : Finset I :=
  s.filter (fun i => x ∈ B i a)

theorem Overlap.pass (h : Overlap B (insert a u) s K) (x : (S a).ι) :
    Overlap B u (pass s B a x) K := by
  intro t ht hu
  apply h t (Subset.trans ht (filter_subset ..))
  intro b hb
  rcases mem_insert.mp hb with rfl|hb
  · exact ⟨x, fun i hi => (mem_filter.mp (ht hi)).2⟩
  · exact hu b hb

/-- Fubini at a slot. -/
theorem load_step (ha : a ∉ u) {l : Finset (S a).ι}
    (hl : ∀ i ∈ s, B i a ⊆ l)
    (h : ∀ x ∈ l, ∑ i ∈ pass s B a x, load (B i) u ≤ K) :
    ∑ i ∈ s, load (B i) (insert a u) ≤ bill (S a) l * K := by
  simp only [load_insert ha, bill, sum_mul]
  calc
    _ = ∑ i ∈ s, ∑ x ∈ l, if x ∈ B i a then |(S a).mass x| * load (B i) u else 0 := by
      apply sum_congr rfl
      intro i hi
      have e : l.filter (· ∈ B i a) = B i a := by
        ext
        exact mem_filter.trans (and_iff_right_of_imp (fun hx => hl i hi hx))
      rw [← sum_filter, e]
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum
      intro x hx
      rw [← sum_filter, ← mul_sum]
      exact mul_le_mul_of_nonneg_left (h x hx) (abs_nonneg _)

/-- Bounded overlap on projection implies a corresponding mass estimate. -/
theorem Overlap.sum_load {R : S.Rect} (h : Overlap B u s K)
    (hr : ∀ i ∈ s, ∀ a ∈ u, B i a ⊆ R a) :
    ∑ i ∈ s, load (B i) u ≤ load R u * K := by
  induction u using Finset.induction_on generalizing s with
  | empty =>
    have h0 := h _ Subset.rfl (by simp [Shared])
    simpa [load] using h0
  | @insert a u ha ih =>
    rw [load_insert ha, mul_assoc]
    apply load_step ha (fun i hi => hr i hi _ (mem_insert_self ..))
    exact fun x _ => ih (h.pass x) (fun i hi b hb =>
      hr i (mem_filter.mp hi).1 _ (mem_insert.mpr (.inr hb)))

/-- Variant for a pair of slots, the second with a gain:
for each label of the first slot, rectangles through this label
are restricted in the second slot, to labels of total mass ≤ m. -/
theorem Overlap.restricted {d : A} (h : Overlap B {a, d} s K) (hK : 0 ≤ K) (had : a ≠ d)
    {l : Finset (S a).ι} {m : ℝ}
    (hl : ∀ i ∈ s, B i a ⊆ l)
    (hm : ∀ x ∈ l, ∃ L, bill (S d) L ≤ m ∧ ∀ i ∈ s, x ∈ B i a → B i d ⊆ L) :
    ∑ i ∈ s, load (B i) {a, d} ≤ bill (S a) l * (m * K) := by
  apply load_step (mt mem_singleton.mp had) hl
  intro x hx
  obtain ⟨L, hm, hL⟩ := hm x hx
  let R : S.Rect := Function.update S.full d L
  refine ((h.pass x).sum_load (R := R) ?_).trans ?_
  · intro i hi d' hd'
    rw [mem_singleton.mp hd', show R d = L by simp [R]]
    exact hL i (mem_filter.mp hi).1 (mem_filter.mp hi).2
  · exact mul_le_mul_of_nonneg_right (by simpa [load, R]) hK

end

/-! ## Rectangles described by tests -/

variable [Fintype A]

def inside (B : S.Rect) : Finset S.Move := Fintype.piFinset B

theorem mem_inside {B : S.Rect} {x : S.Move} :
    x ∈ inside B ↔ ∀ a, x a ∈ B a := Fintype.mem_piFinset

def score (f : S.Table) (B : S.Rect) : ℂ := ∑ x ∈ inside B, f x

def wipe (f : S.Table) (t : Stencil A I) : S.Table :=
  fun x => if ∃ i, Hit t i (S.labels x) then 0 else f x

/-- Subrectangle matching a record. -/
def select (R : S.Rect) (t : Stencil A I) (i : I) : S.Rect :=
  fun a => (R a).filter (fun x => t i a ((S a).tag x))

omit [Fintype A] in
theorem select_le (R : S.Rect) (t : Stencil A I) (i : I) :
    select R t i ≤ R := fun _ => filter_subset ..

def Exclusive (R : S.Rect) (t : Stencil A I) : Prop :=
  ∀ x ∈ inside R, ∀ i j, Hit t i (S.labels x) → Hit t j (S.labels x) → i = j

/-- Multiplicity control, formulated for convenient application:
families of records where any two have hits sharing labels on `u`
have at most K elements. -/
def Sparse (R : S.Rect) (t : Stencil A I) (u : Finset A) (K : ℝ) : Prop :=
  ∀ s : Finset I, (∀ i ∈ s, ∀ j ∈ s,
    ∃ x ∈ inside R, ∃ y ∈ inside R,
      Hit t i (S.labels x) ∧ Hit t j (S.labels y) ∧
      ∀ a ∈ u, S.labels x a = S.labels y a) → (#s : ℝ) ≤ K

variable {R B : S.Rect} {t : Stencil A I} {f : S.Table} {u : Finset A} {K : ℝ}

theorem inside_mono (h : B ≤ R) : inside B ⊆ inside R :=
  fun _ hx => mem_inside.mpr (fun a => h a (mem_inside.mp hx a))

theorem mem_select {i : I} {x : S.Move} :
    x ∈ inside (select R t i) ↔ x ∈ inside R ∧ Hit t i (S.labels x) := by
  simp only [mem_inside, select, mem_filter, forall_and, Hit, Board.labels]

theorem Exclusive.sub (h : Exclusive R t) (hB : B ≤ R) : Exclusive B t :=
  fun x hx => h x (inside_mono hB hx)

theorem Sparse.sub (h : Sparse R t u K) (hB : B ≤ R) : Sparse B t u K := by
  intro s hs
  apply h
  intro i hi j hj
  obtain ⟨x, hx, y, hy, he⟩ := hs i hi j hj
  exact ⟨x, inside_mono hB hx, y, inside_mono hB hy, he⟩

def Occupied (R : S.Rect) (t : Stencil A I) (i : I) : Prop :=
  (inside (select R t i)).Nonempty

theorem Exclusive.finite (h : Exclusive R t) : {i | Occupied R t i}.Finite := by
  let w (x : S.Move) := {i | Hit t i (S.labels x)}
  have hw (x) (hx : x ∈ inside R) : (w x).Finite :=
    Set.Subsingleton.finite (fun _ hi _ hj => h _ hx _ _ hi hj)
  apply ((inside R).finite_toSet.biUnion hw).subset
  rintro i ⟨x, hx⟩
  exact Set.mem_iUnion₂.mpr ⟨x, (mem_select.mp hx).1, (mem_select.mp hx).2⟩

/-- Complete fixed entries on a set of slots to a full hit. -/
theorem Occupied.complete {i : I} (h : Occupied R t i) (g : S.Move)
    (hg : ∀ a ∈ u, g a ∈ select R t i a) :
    ∃ x ∈ inside R, Hit t i (S.labels x) ∧ ∀ a ∈ u, x a = g a := by
  obtain ⟨y, hy⟩ := h
  let x : S.Move := fun a => if a ∈ u then g a else y a
  have hx : x ∈ inside (select R t i) := by
    refine mem_inside.mpr fun a => ?_
    unfold x
    split
    · exact hg a ‹_›
    · exact mem_inside.mp hy a
  exact ⟨x, (mem_select.mp hx).1, (mem_select.mp hx).2, fun a ha => ite_eq_left ha⟩

theorem Sparse.overlap (h : Sparse R t u K) {s : Finset I} (hs : ∀ i ∈ s, Occupied R t i) :
    Overlap (select R t) u s K := by
  intro q hq h0
  choose x hx using h0
  let g : S.Move := fun a => if ha : a ∈ u then x a ha else (S a).inh.default
  have hit (i : I) (hi : i ∈ q) := (hs _ (hq hi)).complete (u := u) g
    (fun a ha => by simpa only [g, dite_eq_left ha] using hx a ha i hi)
  apply h
  intro i hi j hj
  obtain ⟨y, hy, ey, gy⟩ := hit i hi
  obtain ⟨z, hz, ez, gz⟩ := hit j hj
  exact ⟨y, hy, z, hz, ey, ez, fun a ha =>
    congrArg (S a).tag ((gy a ha).trans (gz a ha).symm)⟩

theorem Exclusive.wipe_eq (h : Exclusive R t) (f : S.Table) :
    score f R - score (wipe f t) R = ∑ i ∈ h.finite.toFinset, score f (select R t i) := by
  calc
    _ = ∑ x ∈ inside R, ∑ i ∈ h.finite.toFinset,
        if Hit t i (S.labels x) then f x else 0 := by
      rw [score, score, ← sum_sub_distrib]
      apply sum_congr rfl
      intro x hx
      rw [wipe]
      split
      · next hh =>
          obtain ⟨i, hi⟩ := hh
          have ho : Occupied R t i := ⟨x, mem_select.mpr ⟨hx, hi⟩⟩
          rw [sum_eq_single_of_mem i (h.finite.mem_toFinset.mpr ho)
              (fun j _ hji => ite_eq_right (fun hj => hji (h x hx j i hj hi))),
            sub_zero, ite_eq_left hi]
      · next hh =>
          rw [sub_self]
          exact (sum_eq_zero (fun i _ => ite_eq_right (fun hi => hh ⟨i, hi⟩))).symm
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      have e : (inside R).filter (fun x => Hit t i (S.labels x)) =
          inside (select R t i) := by
        ext
        exact mem_filter.trans mem_select.symm
      rw [← sum_filter, e, score]

/-! ## Cauchy-Schwarz -/

/-- Rectangular estimate. -/
def Packed (R : S.Rect) (f : S.Table) (L : ℝ) : Prop :=
  ∀ B ≤ R, ‖score f B‖ ≤ L * √(load B univ)

variable {L : ℝ}

theorem Packed.sub (h : Packed R f L) (hB : B ≤ R) : Packed B f L :=
  fun _ hn => h _ (hn.trans hB)

theorem load_compl (R : S.Rect) (u : Finset A) :
    load R u * load R uᶜ = load R univ :=
  prod_mul_prod_compl ..

theorem Packed.cs (hf : Packed R f L) (hL : 0 ≤ L) (h : Exclusive R t)
    (hu : Sparse R t uᶜ K)
    {m : ℝ} (hm : ∑ i ∈ h.finite.toFinset, load (select R t i) u ≤ m) :
    ‖score f R - score (wipe f t) R‖ ≤ L * (√m * √(load R uᶜ * K)) := by
  let s := h.finite.toFinset
  have ov : Overlap (select R t) uᶜ s K :=
    hu.overlap (fun _ hi => h.finite.mem_toFinset.mp hi)
  have hc := ov.sum_load (fun i _ a _ => select_le R t i a)
  rw [h.wipe_eq]
  calc
    _ ≤ ∑ i ∈ s, L * (√(load (select R t i) u) * √(load (select R t i) uᶜ)) := by
      apply (norm_sum_le ..).trans
      apply sum_le_sum
      intro i _
      rw [← Real.sqrt_mul (load_nonneg ..), load_compl]
      exact hf _ (select_le _ _ _)
    _ ≤ _ := by
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ hL
      apply (Real.sum_sqrt_mul_sqrt_le _ (fun _ => load_nonneg ..)
        (fun _ => load_nonneg ..)).trans
      exact mul_le_mul (Real.sqrt_le_sqrt hm) (Real.sqrt_le_sqrt hc)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

theorem Packed.clean (hf : Packed R f L) (hL : 0 ≤ L) (hK : 0 ≤ K)
    (h : Exclusive R t) (hu : Sparse R t u K) (hv : Sparse R t uᶜ K) :
    Packed R (wipe f t) (L * (1 + K)) := by
  intro B hB
  have ov := (hu.sub hB).overlap (fun i => (h.sub hB).finite.mem_toFinset.mp)
  have hc := (hf.sub hB).cs hL (h.sub hB) (hv.sub hB)
    (ov.sum_load (fun i _ a _ => select_le B t i a))
  rw [← Real.sqrt_mul (mul_nonneg (load_nonneg ..) hK), mul_mul_mul_comm,
      load_compl, Real.sqrt_mul (load_nonneg ..), Real.sqrt_mul_self hK] at hc
  calc
    _ ≤ ‖score f B‖ + ‖score f B - score (wipe f t) B‖ :=
      by rw [norm_sub_rev]; exact norm_le_norm_add_norm_sub' ..
    _ ≤ _ := (add_le_add (hf _ hB) hc).trans_eq (by ring)

/-- Score estimate with gain if hits require slot `d` to satisfy
a constraint determined by the label in another slot `a`. -/
theorem Packed.pair (hf : Packed R f L) (hL : 0 ≤ L) (hK : 0 ≤ K)
    (h : Exclusive R t) {a d : A} (had : a ≠ d)
    (hu : Sparse R t {a, d} K) (hv : Sparse R t {a, d}ᶜ K)
    {m : ℝ} (hm : ∀ b ∈ R a, ∃ D, bill (S d) D ≤ m ∧
      ∀ x ∈ inside R, x a = b → ∀ i, Hit t i (S.labels x) → x d ∈ D) :
    ‖score f R - score (wipe f t) R‖ ≤
      L * (√(bill (S a) (R a) * (m * K)) * √(load R {a, d}ᶜ * K)) := by
  apply hf.cs hL h hv
  have ov := hu.overlap (fun i => h.finite.mem_toFinset.mp)
  apply ov.restricted hK had (fun i _ => select_le R t i a)
  intro b hb
  obtain ⟨D, hd, hc⟩ := hm b hb
  refine ⟨D, hd, ?_⟩
  intro i hi hb' e he
  let g : S.Move := Function.update (Function.update
    (fun q => (S q).inh.default) d e) a b
  have ga : g a = b := Function.update_self ..
  have gd : g d = e := by simp [g, had.symm]
  have hg : ∀ q ∈ ({a, d} : Finset A), g q ∈ select R t i q := by
    simpa [ga, gd] using (And.intro hb' he)
  have ho : Occupied R t i := h.finite.mem_toFinset.mp hi
  obtain ⟨x, hx, ht, hxe⟩ := ho.complete g hg
  rw [← gd, ← hxe d (by simp)]
  exact hc x hx ((hxe a (by simp)).trans ga) i ht

end

/-! ## Budgets -/

open Ultra RM Years

variable [Request] [Design]

def discount [Moment] : ℝ := N ^ (-100 * nullGain)
def shrunk [Moment] (δ : ℝ) : ℝ := N ^ (-δ / 10^9)
def width [Moment] (δ : ℝ) : ℝ := N ^ (-2 * δ)

/-- Velocity bin size. -/
def gauge [Moment] : ℝ := N ^ (-3 * cross₂)

/-- Time bin size. -/
def step [Moment] : ℝ := N ^ (-3 * cross₁)

variable [Scene]

section
open scoped Ultra.Auction
attribute [local price_def] discount shrunk width gauge step
open scoped Years.TimePrice RM.BudgetPrice SessionPrice

theorem discount_scale : discount ≐[coarse] 1 := by price []

/-- Budget of close-pair removal. -/
theorem close_scale :
    Ev (0 < gauge ∧ 0 < width cross₂ ∧ 0 < shrunk cross₂) ∧
    (gauge ≺ width cross₂) ∧ (gauge ≺ 1) ∧
    (√(shrunk cross₂) ≲[faint] discount) := by
  price []

/-- Budget of straight-line encounters. -/
theorem far_scale :
    Ev (0 < step ∧ 0 < width cross₁ ∧ 0 < shrunk cross₁) ∧
    (step ≺ width cross₁) ∧ (step ≺ 1) ∧
    (√(shrunk cross₁) ≲[faint] discount * gauge ^ 100) := by
  price []

theorem pitch_gauge :
    (pitch ≺ gauge * step) ∧
    (N ^ (-dFlat / 1000) ≺ gauge) := by price []

end

variable {A I : Type} {S : Hy (Board A)}

abbrev Moves (S : Hy (Board A)) := [UIdx] → S.Move
abbrev Region (S : Hy (Board A)) := [UIdx] → S.Rect
abbrev Entries (S : Hy (Board A)) := [UIdx] → S.Table

/-- A board with a single slot d marked for dispersion. -/
structure Game (S : Hy (Board A)) (d : A) : Prop where
  count (a : A) : ↑(#(S a).ids) ≲[coarse] 1
  wallet (a : A) : bill (S a) (S a).ids ≲[faint] 1
  sound : Ev (∀ a, ∀ j ∈ (S a).ids, ((S a).tag j).sound)
  spread (δ : ℝ) (hδ : δ = cross₁ ∨ δ = cross₂) (test : Hy Tag) (ht : Ev test.sound) :
    bill (S d) ((S d).ids.filter (fun j => Crowds δ test ((S d).tag j))) ≲[faint] shrunk δ

variable [Fintype A]

/-- The score is too large. -/
def HighScore (P : Hy ℝ) (R : Region S) (f : Entries S) : Prop :=
  ¬ ‖score f R‖ ≲[faint] discount * P

/-- Rectangular estimates hold, but the score is still too large. -/
structure Failure (P : Hy ℝ) (R : Region S) (f : Entries S) : Prop where
  lower : 1 ≲[coarse] P
  subset : Ev (R ≤ S.full)
  packed : ∃ L : Hy ℝ, L ≲[faint] P ∧ Ev (0 ≤ L ∧ Packed R f L)
  high : HighScore P R f

structure Live (R : Region S) (f : Entries S) (x : Moves S) : Prop where
  inside : Ev (x ∈ inside R)
  loud : ¬ ‖f x‖ ≺[coarse] 1

variable {d : A} {R B : Region S} {f : Entries S} {P : Hy ℝ} {t : Hy (Stencil A I)}
  {x : Moves S}

omit [Request] [Design] [Scene] [Fintype A] in
theorem bill_mono {s : Shards} {l m : Finset s.ι} (h : l ⊆ m) : bill s l ≤ bill s m :=
  sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => abs_nonneg _)

omit [Fintype A] in
theorem Game.mass (g : Game S d) (h : Ev (R ≤ S.full)) (a : A) :
    bill (S a) (R a) ≲[faint] 1 := by
  have le : Ev (0 ≤ bill (S a) (R a) ∧ bill (S a) (R a) ≤ bill (S a) (S a).ids) :=
    h.mono fun v => ⟨bill_nonneg .., bill_mono (v a)⟩
  ugrow [le, g.wallet a]

omit [Request] [Design] [Scene] [Fintype A] in
theorem prod_cost (b : Budget) (v : Hy (A → ℝ)) (h : ∀ a : A, v a ≲[b] 1) (u : Finset A) :
    (∏ a ∈ u, v a) ≲[b] 1 := by
  induction u using Finset.induction_on with
  | empty => simp; ugrow []
  | @insert a u ha ih =>
    simp only [prod_insert ha]
    ugrow [h a, ih]

omit [Fintype A] in
theorem Game.load_cost (g : Game S d) (h : Ev (R ≤ S.full)) (u : Finset A) :
    load R u ≲[faint] 1 := prod_cost _ (fun a => bill (S a) (R a)) (g.mass h) u

theorem Game.count_inside (g : Game S d) (h : Ev (R ≤ S.full)) :
    ↑(#(inside R)) ≲[coarse] 1 := by
  simp only [inside, Fintype.card_piFinset, Nat.cast_prod]
  apply prod_cost
  intro a
  have hb : Ev (0 ≤ (#(R a) : ℝ) ∧ (#(R a) : ℝ) ≤ (#(S a).ids : ℝ)) :=
    h.mono fun v => ⟨Nat.cast_nonneg _, Nat.cast_le.mpr (card_le_card (v a))⟩
  ugrow [hb, g.count a]

theorem HighScore.live (hs : HighScore P R f) (g : Game S d)
    (hp : 1 ≲[coarse] P) (h : Ev (R ≤ S.full)) :
    ∃ x : Moves S, Live R f x := by
  unfold HighScore at hs
  have hb : 1 ≲[coarse] ‖score f R‖ := by ugrow [hp, hs, discount_scale, faint_coarse]
  have nz : Ev (0 < ‖score f R‖) := by ugrow [hb]
  have hex : Ev (∃ x ∈ inside R, ‖score f R‖ ≤ #(inside R) * ‖f x‖) := by
    filter_upwards [nz] with _ v
    have hne : (inside R).Nonempty := by
      by_contra! he
      simp [score, he] at v
    obtain ⟨x, hx, hx'⟩ := exists_max_image (inside R) (fun x => ‖f x‖) hne
    refine ⟨x, hx, ?_⟩
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact norm_sum_le_of_le _ hx'
  let : ∀ [UIdx], Nonempty S.Move := fun {_} => ⟨fun a => (S a).inh.default⟩
  obtain ⟨x, hx⟩ := ev_exists'.mp hex
  exact ⟨x, hx.left, by ugrow [hb, hx.right, g.count_inside h]⟩

theorem Failure.live (h : Failure P R f) (g : Game S d) : ∃ x : Moves S, Live R f x :=
  h.high.live g h.lower h.subset

theorem Live.mono (h : Live B f x) (hs : Ev (B ≤ R)) : Live R f x :=
  ⟨(hs.and h.inside).mono (fun v => inside_mono v.1 v.2), h.loud⟩

theorem Live.miss (h : Live R (wipe f t) x) : Ev (¬ ∃ i, Hit t i (S.labels x)) := by
  have nz : Ev (0 < ‖wipe f t x‖) := by ugrow [h.loud]
  filter_upwards [nz] with _ v
  intro hx
  rw [wipe, ite_eq_left hx, norm_zero] at v
  exact lt_irrefl _ v

theorem Live.raw (h : Live R (wipe f t) x) : Live R f x := by
  have e : Ev (‖wipe f t x‖ = ‖f x‖) := by
    filter_upwards [h.miss] with _ v
    rw [wipe, ite_eq_right v]
  exact ⟨h.inside, by ugrow [e, h.loud]⟩

/-! ## Reduction to fixed kinds (line or point) -/

section
omit [Request] [Design] [Scene]
variable {S : Board A}
def kind (k : A → Bool) (R : S.Rect) : S.Rect :=
  fun a => (R a).filter (fun j => ((S a).tag j).line = k a)

theorem score_kind (R : S.Rect) (f : S.Table) :
    score f R = ∑ k : A → Bool, score f (kind k R) := by
  let p (x : S.Move) (a : A) := (S.labels x a).line
  have e (k) : inside (kind k R) = (inside R).filter (fun x => p x = k) := by
    ext x
    simp only [kind, mem_inside, mem_filter, forall_and, funext_iff]
    rfl
  simp only [score, e, sum_filter]
  rw [sum_comm]
  exact sum_congr rfl (by simp)

end

def Fixed (R : Region S) (k : A → Bool) : Prop :=
  Ev (∀ a, ∀ j ∈ R a, ((S a).tag j).line = k a)

omit [Request] [Design] [Scene] in
theorem Fixed.at_slot {k : A → Bool} (h : Fixed R k) (hx : Ev (x ∈ inside R)) (a : A) :
    Ev ((S.labels x a).line = k a) :=
  (Ev.and h hx).mono fun v => v.1 _ _ (mem_inside.mp v.2 a)

theorem Failure.fix_kind (h : Failure P R f) :
    ∃ B : Region S, Ev (B ≤ R) ∧ Failure P B f ∧ ∃ k, Fixed B k := by
  have ex : ∃ k : A → Bool, HighScore P (kind k R) f := by
    by_contra he
    have hk (k : A → Bool) : ‖score f (kind k R)‖ ≲[faint] discount * P :=
      of_not_not (fun hn => he ⟨k, hn⟩)
    have hb (s : Finset (A → Bool)) :
        (∑ k ∈ s, ‖score f (kind k R)‖) ≲[faint] discount * P := by
      induction s using Finset.induction_on with
      | empty => simp; ugrow []
      | @insert k s hs ih => simp only [sum_insert hs]; exact (hk k).add ih
    apply h.high
    have le : Ev (‖score f R‖ ≤ ∑ k : A → Bool, ‖score f (kind k R)‖) :=
      .of_forall (by intro; rw [score_kind R f]; exact norm_sum_le ..)
    ugrow [hb univ, le]
  obtain ⟨k, hk⟩ := ex
  obtain ⟨L, hL, hf⟩ := h.packed
  have sub : Ev (kind k R ≤ R) := .of_forall (by intro; exact fun _ => filter_subset ..)
  refine ⟨kind k R, sub, ⟨h.lower, ?_, ⟨L, hL, ?_⟩, hk⟩, k, ?_⟩
  · exact (sub.and h.subset).mono fun v => v.1.trans v.2
  · exact (sub.and hf).mono fun v => ⟨v.2.1, v.2.2.sub v.1⟩
  · exact Ev.of_forall (fun _ _ hj => (mem_filter.mp hj).2)

/-- Points in the dispersed slot can be ignored. -/
theorem Failure.line {k : A → Bool} (h : Failure P R f) (g : Game S d) (hk : Fixed R k) :
    k d = true := by
  by_contra hn
  obtain ⟨x, hx⟩ := h.live g
  have ht : Ev (S.labels x d).sound := by
    filter_upwards [g.sound, hx.inside, h.subset] with _ hs hx hr
    exact hs _ _ (hr d (mem_inside.mp hx d))
  have hb : bill (S d) (R d) ≲[faint] shrunk cross₂ := by
    apply Budget.Bound.trans _ (g.spread cross₂ (.inr rfl) _ ht)
    have le : Ev (0 ≤ bill (S d) (R d) ∧ bill (S d) (R d) ≤
        bill (S d) ((S d).ids.filter (fun j => Crowds cross₂ (S.labels x d) ((S d).tag j)))) := by
      filter_upwards [h.subset, hk] with _ hr hk
      refine ⟨bill_nonneg .., bill_mono (fun j hj => mem_filter.mpr ⟨hr d hj, ?_⟩)⟩
      exact fun hw => (hn ((hk d j hj).symm.trans hw)).elim
    ugrow [le]
  obtain ⟨L, hL, hf⟩ := h.packed
  let u := univ.erase d
  have le : Ev (‖score f R‖ ≤ L * √(bill (S d) (R d) * load R u)) := by
    filter_upwards [hf] with _ hf
    rw [← load_insert (show d ∉ u by simp [u]),
      show insert d u = univ by exact insert_erase (mem_univ _)]
    exact hf.2 _ le_rfl
  apply h.high
  ugrow [le, g.load_cost h.subset u, hL, hb, close_scale]

/-! ## Wiping a stencil -/

def settled (R : Region S) (t : Hy (Stencil A I)) (a d : A) (δ : ℝ) : Prop :=
  Ev (∀ x ∈ inside R, ∀ i, Hit t i (S.labels x) →
    Crowds δ (S.labels x a) (S.labels x d))

theorem Game.settle (g : Game S d) {a : A} {δ : ℝ} (hδ : δ = cross₁ ∨ δ = cross₂)
    (hr : Ev (R ≤ S.full)) (hc : settled R t a d δ) :
    ∃ m : Hy ℝ, m ≲[faint] shrunk δ ∧
      Ev (∀ b ∈ R a, ∃ D, bill (S d) D ≤ m ∧
        ∀ y ∈ inside R, y a = b → ∀ i, Hit t i (S.labels y) → y d ∈ D) := by
  let : Nonempty Tag := ⟨⟨0,0,0,false⟩⟩
  obtain ⟨L, hL, -, hf⟩ := faint.uniform Tag.sound
    (fun v => bill (S d) ((S d).ids.filter (fun j => Crowds δ v ((S d).tag j))))
    (fun _ => shrunk δ) (g.spread δ hδ)
  have hb : L ≲[faint] 1 := faint.bound_one.mpr hL
  refine ⟨L * |shrunk δ|, by ugrow [hb], ?_⟩
  filter_upwards [hf, g.sound, hr, hc] with _ hf hs hr hc b hb
  refine ⟨_, le_of_abs_le (hf _ (hs a b (hr a hb))), ?_⟩
  rintro y hy rfl i hi
  exact mem_filter.mpr ⟨hr d (mem_inside.mp hy d), hc y hy i hi⟩

/-- A stencil with suitable sparsity. `δ` is one of the crossing exponents,
`K` a multiplicity bound. -/
structure Light (R : Region S) (d : A) (δ : ℝ) (K : Hy ℝ) (t : Hy (Stencil A I)) : Prop where
  exclusive : Ev (Exclusive R t)
  nonneg : Ev (0 ≤ K)
  pair : ∃ a, a ≠ d ∧ settled R t a d δ ∧
    Ev (Sparse R t {a, d} K) ∧ Ev (Sparse R t {a, d}ᶜ K)

variable {K : Hy ℝ} {δ : ℝ}

theorem Failure.wipe_high (h : Failure P R f) (g : Game S d) (ht : Light R d δ K t)
    (hδ : δ = cross₁ ∨ δ = cross₂) (hk : K * √(shrunk δ) ≲[faint] discount) :
    HighScore P R (wipe f t) := by
  obtain ⟨a, had, he, hu, hv⟩ := ht.pair
  obtain ⟨m, hm, hm'⟩ := g.settle hδ h.subset he
  obtain ⟨L, hL, hf⟩ := h.packed
  have hp : Ev (‖score f R - score (wipe f t) R‖ ≤
      L * (√(bill (S a) (R a) * (m * K)) * √(load R {a, d}ᶜ * K))) := by
    filter_upwards [ht.exclusive, hu, hv, ht.nonneg, hf, hm'] with _ he hu hv hk hf hm
    exact hf.2.pair hf.1 hk he had hu hv hm
  have hs : Ev (0 < shrunk δ) := by
    rcases hδ with hd|hd
    · exact hd ▸ (far_scale.1.mono (fun v => v.2.2))
    · exact hd ▸ (close_scale.1.mono (fun v => v.2.2))
  intro hn
  apply h.high
  have tri : Ev (‖score f R‖ ≤ ‖score (wipe f t) R‖ + ‖score f R - score (wipe f t) R‖) :=
    .of_forall (norm_le_norm_add_norm_sub' ..)
  ugrow [hn, tri, hp, hs, hk, hm, hL, g.mass h.subset a, g.load_cost h.subset {a, d}ᶜ]

theorem Failure.clean (h : Failure P R f) (g : Game S d) (ht : Light R d cross₂ K t)
    (hk : K ≲[faint] 1) :
    Failure P R (wipe f t) := by
  refine ⟨h.lower, h.subset, ?_, h.wipe_high g ht (.inr rfl) (by ugrow [hk, close_scale])⟩
  obtain ⟨L, hL, hf⟩ := h.packed
  refine ⟨L * (1 + K), by ugrow [hL, hk], ?_⟩
  obtain ⟨_, _, _, hu, hv⟩ := ht.pair
  filter_upwards [ht.exclusive, hu, hv, hf, ht.nonneg] with _ he hu hv hf hk
  exact ⟨mul_nonneg hf.1 (add_nonneg zero_le_one hk), hf.2.clean hf.1 hk he hu hv⟩

/-- There must be a significant entry where the stencil misses. -/
theorem Failure.miss (h : Failure P R f) (g : Game S d) (ht : Light R d cross₁ K t)
    (hk : K ≲[faint] gauge⁻¹ ^ 100) :
    ∃ x : Moves S, Live R f x ∧ Ev (¬ ∃ i, Hit t i (S.labels x)) := by
  have hs := h.wipe_high g ht (.inl rfl) (by ugrow [hk, close_scale, far_scale])
  obtain ⟨x, hx⟩ := hs.live g h.lower h.subset
  exact ⟨x, hx.raw, hx.miss⟩

/-! ## Coding for the multiplicity bounds -/

section

variable {J : Type} [Fintype J]

omit [Request] [Design] [Scene] in
theorem code_count (code : I → J → ℤ) (hc : Function.Injective code)
    (s : Finset I) {D : ℝ} (hd : 0 ≤ D)
    (h : ∀ i ∈ s, ∀ j ∈ s, ‖code i - code j‖ ≤ D) :
    (#s : ℝ) ≤ (2 * D + 1) ^ Fintype.card J := by
  rcases s.eq_empty_or_nonempty with rfl|⟨k, hk⟩
  · rw [card_empty, Nat.cast_zero]; positivity
  have inj : Function.Injective (fun i => code i - code k) :=
    fun i j hij => hc (sub_left_inj.mp hij)
  have hs : s.image (fun i => code i - code k) ⊆
      Fintype.piFinset (fun _ : J => Icc (-⌊D⌋) ⌊D⌋) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    apply Fintype.mem_piFinset.mpr
    intro j
    rw [mem_Icc, ← abs_le, Int.le_floor, Int.cast_abs, ← Int.norm_eq_abs]
    exact (norm_le_pi_norm ..).trans (h i hi k hk)
  have hn := card_le_card hs
  rw [card_image_of_injective _ inj, Fintype.card_piFinset, prod_const, card_univ,
    Int.card_Icc] at hn
  have hn' := (Nat.cast_le (α := ℝ)).mpr hn
  rw [Nat.cast_pow] at hn'
  refine hn'.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ _)
  have hz := Int.floor_nonneg.mpr hd
  rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
  push_cast
  linarith [Int.floor_le D]

end

/-! ## Expansion into shards

Here is the reduction to incidence geometry. To prove the gain
for multilinear forms, it remains to exclude high-scoring boards
when live moves are supported on tuples of tags meeting the geometric
criterion `Contact`.
-/

def ClosePair (l : Hy (A → Tag)) : Prop :=
  ∃ a b : A, a ≠ b ∧ dist (l a).v (l b).v ≺ gauge

structure Contact (l : Hy (A → Tag)) : Prop where
  meet : ∃ u : Hy (V 4), ∀ a : A, Follows (l a) u
  pair : Fintype.card A = 3 → (∀ a : A, Line (l a)) → ClosePair l

def Wins (A : Type) [Fintype A] : Prop :=
  ∀ {S : Hy (Board A)} {P : Hy ℝ} {d : A} {f : Entries S},
    Game S d → Failure P S.full f →
    (∀ x : Moves S, Live S.full f x → Contact (S.labels x)) → False

section

omit [Request] [Design] [Scene]

abbrev Test (A : Type) := (A → Clip) → ℂ

def Adds (t : Test A) : Prop :=
  ∀ [DecidableEq A] (m : A → Clip) (a : A) (x y : Clip),
    t (Function.update m a (x+y)) = t (Function.update m a x) + t (Function.update m a y)

def plays (S : Board A) (t : Test A) : S.Table :=
  fun x => t fun a => (S a).clip (x a)

theorem expand {S : Board A} {t : Test A} (ht : Adds t) (R : S.Rect) :
    score (plays S t) R = t (fun a => (S a).batch (R a)) := by
  let L : MultilinearMap ℕ (fun _ : A => Clip) ℂ :=
    { toFun := t
      map_update_add' := ht
      map_update_smul' := fun m a n x =>
        map_nsmul (AddMonoidHom.mk' (fun y => t (Function.update m a y)) (ht m a)) n x }
  exact (L.map_sum_finset (fun a => (S a).clip) R).symm

end

variable {C : Hy Cell} {p : Hy (A → ℝ)} {clips : Hy (A → Clip)} {test : Hy (Test A)}

theorem bill_eq {s : Hy Shards} {x : Hy Clip} {q : Hy ℝ}
    (hs : Painted C q x s) :
    Ev (∀ l ⊆ s.ids, bill s l = s.massOn l) := by
  filter_upwards [hs.nonneg] with _ h
  exact fun l hl => sum_congr rfl (fun i hi => abs_of_nonneg (h i (hl hi)))

theorem painted_game
    (hs : ∀ a : A, Painted C (p a) (clips a) (S a)) (hd : Spread C (S d)) :
    Game S d where
  count a := (hs a).card
  wallet a := by
    have e := (bill_eq (hs a)).mono fun v => v _ Subset.rfl
    ugrow [e, (hs a).mass]
  sound := by
    apply Filter.eventually_all.mpr
    intro a
    let : ∀ [UIdx], Nonempty (S a).ι := fun {_} => ⟨(S a).inh.default⟩
    exact ev_forall'.mpr fun j => ev_imp.mpr fun hj => ((hs a).pin j hj).sound
  spread δ hδ l hl := by
    let s : Shards.Portion (S d) :=
      (S d).ids.filter (fun j => Crowds δ l ((S d).tag j))
    have e : Ev (bill (S d) s = (S d).massOn s) :=
      (bill_eq (hs d)).mono fun v => v _ (filter_subset ..)
    have pr : (S d).massOn s ≲[faint] shrunk δ :=
      hd.line δ hδ l hl s (.of_forall
        ⟨filter_subset .., fun _ hj => (mem_filter.mp hj).2⟩)
    change bill (S d) s ≲[faint] shrunk δ
    ugrow [e, pr]

omit [Fintype A] in
theorem prod_budget {v w : Hy (A → ℝ)} (h : ∀ a : A, v a ≲[faint] w a)
    (s : Finset A) : (∏ a ∈ s, v a) ≲[faint] ∏ a ∈ s, w a := by
  induction s using Finset.induction_on with
  | empty => simp; ugrow []
  | @insert a s ha ih => simp only [prod_insert ha]; ugrow [h a, ih]

theorem played_bound
    (hs : ∀ a : A, Painted C (p a) (clips a) (S a))
    (ha : Ev (Adds test))
    (hb : ∀ y : Hy (A → Clip), ‖test y‖ ≲[faint] P * ∏ a, fare C.R (p a) (y a)) :
    ∃ L : Hy ℝ, L ≲[faint] P ∧ Ev (0 ≤ L ∧ Packed S.full (plays S test) L) := by
  have bound (B : Region S) (hn : Ev (B ≤ S.full)) :
      ‖score (plays S test) B‖ ≲[faint] P * √(load B univ) := by
    let y : Hy (A → Clip) := fun a => (S a).batch (B a)
    have eq : Ev (‖score (plays S test) B‖ = ‖test y‖) :=
      ha.mono fun v => congrArg _ (expand v _)
    have ey : (∏ a, fare C.R (p a) (y a)) ≲[faint] √(load B univ) := by
      simp only [load, Real.sqrt_prod _ (fun _ _ => bill_nonneg ..)]
      apply prod_budget
      intro a
      have hBa : Ev (B a ⊆ (S a).ids) := hn.mono fun v => v a
      have e := ((bill_eq (hs a)).and hBa).mono fun v => congrArg Real.sqrt (v.1 _ v.2)
      have price : fare C.R (p a) (y a) ≲[faint] √((S a).massOn (B a)) :=
        (hs a).price (B a) hBa
      ugrow [e, price]
    ugrow [eq, ey, hb y]
  obtain ⟨D, hD, hpos, hf⟩ := faint.uniform (· ≤ S.full)
    (fun B => ‖score (plays S test) B‖)
    (fun B => P * √(load B univ)) bound
  have hD' : D ≲[faint] 1 := faint.bound_one.mpr hD
  refine ⟨D * |P|, by ugrow [hD'], ?_⟩
  filter_upwards [hf, hpos] with _ hf hd
  refine ⟨by positivity, ?_⟩
  intro B hn
  have hz := le_of_abs_le (hf B hn)
  rwa [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), ← mul_assoc] at hz

theorem Wins.gain (hw : Wins A)
    (hp : 1 ≲[coarse] P)
    (ha : Ev (Adds test))
    (hb : ∀ y : Hy (A → Clip), ‖test y‖ ≲[faint] P * ∏ a, fare C.R (p a) (y a))
    (hc : ∀ (l : Hy (A → Tag)) (y : Hy (A → Clip)),
      (∀ a : A, Pin C (p a) (l a) (y a)) → ¬ ‖test y‖ ≺[coarse] 1 → Contact l)
    (hi : ∀ a : A, Issued C (p a) (clips a) (a = d)) :
    ‖test clips‖ ≲[faint] P * discount := by
  choose shard hpa hsp using hi
  let S : Hy (Board A) := fun a => shard a
  have hs (a : A) : Painted C (p a) (clips a) (S a) := hpa a
  have game : Game S d := painted_game hs (hsp d rfl)
  have me (x : Moves S) (hx : Live S.full (plays S test) x) : Contact (S.labels x) :=
    hc (S.labels x) (fun a => (S a).clip (x a))
      (fun a => (hs a).pin _ (hx.inside.mono fun v => mem_inside.mp v a))
      hx.loud
  have hz : ‖score (plays S test) S.full‖ ≲[faint] discount * P := by
    by_contra h
    exact hw game ⟨hp, .of_forall le_rfl, played_bound hs ha hb, h⟩ me
  have ht : Ev (∀ a, clips a = (S a).batch (S a).ids) :=
    Filter.eventually_all.mpr (fun a => (hs a).total)
  have he : Ev (‖score (plays S test) S.full‖ = ‖test clips‖) := by
    filter_upwards [ht, ha] with _ ht ha
    rw [expand ha, funext ht]
    rfl
  ugrow [he, hz]

omit [Fintype A] in
theorem issued_axis {q : Hy ℝ} {x : Hy Clip} {g : Prop}
    (hx : Issued C q x g) (a : A) (h : a = d → g) : Issued C q x (a = d) := by
  obtain ⟨s, hs, he⟩ := hx
  exact ⟨s, hs, fun e => he (h e)⟩

theorem close_of_resonant {l : Hy (Fin 3 → Tag)}
    (h : resonant (l 0).v (l 1).v (l 2).v) :
    ClosePair l := by
  have good (a b : Fin 3) (hne : a ≠ b)
      (hb : Ev (dist (l a).v (l b).v ≤ N ^ (-dFlat/1000))) : ClosePair l := by
    have n : Ev (0 ≤ dist (l a).v (l b).v) := .of_forall dist_nonneg
    refine ⟨a, b, hne, ?_⟩
    ugrow [hb, n, pitch_gauge]
  simp only [resonant, min_le_iff, ev_or] at h
  rcases h with h|h|h
  · exact good _ _ (by decide) h
  · exact good _ _ (by decide) h
  · exact good _ _ (by decide) h

theorem of_wins (h₃ : Wins (Fin 3)) (h₄ : Wins (Fin 4)) : IncidenceAPI where
  gain_three {C p q r P f x y z gx gy gz} hf hx hy hz hg := by
    let flag : Fin 3 → Prop := ![gx, gy, gz]
    obtain ⟨d, hd⟩ : ∃ d, flag d := by
      rcases hg with h|h|h
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
      · exact ⟨2, h⟩
    let ps : Hy (Fin 3 → ℝ) := ![p, q, r]
    let xs : Hy (Fin 3 → Clip) := ![x, y, z]
    let test : Hy (Test (Fin 3)) := fun m => f (m 0) (m 1) (m 2)
    refine h₃.gain (test := test) (p := ps) (clips := xs) (d := d) (C := C) hf.lower ?_ ?_ ?_ ?_
    · filter_upwards [hf.add] with _ ha
      let clean : DecidableEq (Fin 3) := inferInstance
      intro inst m a b c
      rw [Subsingleton.elim inst clean]
      fin_cases a
      · exact ha.one ..
      · exact ha.two ..
      · exact ha.three ..
    · intro m
      simpa only [Fin.prod_univ_three, ← mul_assoc] using! hf.bound (m 0) (m 1) (m 2)
    · intro l m hp hne
      have loc := hf.region (a := l 0) (hp 0) (hp 1) (hp 2) hne
      obtain ⟨⟨u, hu, hv, hw⟩, hr⟩ := loc
      refine ⟨⟨u, ?_⟩, ?_⟩
      · intro a
        fin_cases a <;> assumption
      · exact fun _ hl => close_of_resonant (hr (hl _) (hl _) (hl _))
    · intro a
      have hh : a = d → flag a := by rintro rfl; exact hd
      fin_cases a
      · exact issued_axis hx _ hh
      · exact issued_axis hy _ hh
      · exact issued_axis hz _ hh
  gain_four {C p q r s P f x y z w gx gy gz gw} hf hx hy hz hw hg := by
    let flag : Fin 4 → Prop := ![gx, gy, gz, gw]
    obtain ⟨d, hd⟩ : ∃ d, flag d := by
      rcases hg with h|h|h|h
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
      · exact ⟨2, h⟩
      · exact ⟨3, h⟩
    let ps : Hy (Fin 4 → ℝ) := ![p, q, r, s]
    let xs : Hy (Fin 4 → Clip) := ![x, y, z, w]
    let test : Hy (Test (Fin 4)) := fun m => f (m 0) (m 1) (m 2) (m 3)
    refine h₄.gain (test := test) (p := ps) (clips := xs) (d := d) (C := C) hf.lower ?_ ?_ ?_ ?_
    · filter_upwards [hf.add] with _ ha
      let clean : DecidableEq (Fin 4) := inferInstance
      intro inst m a b c
      rw [Subsingleton.elim inst clean]
      fin_cases a
      · exact ha.one ..
      · exact ha.two ..
      · exact ha.three ..
      · exact ha.four ..
    · intro m
      simpa only [Fin.prod_univ_four, ← mul_assoc] using! hf.bound (m 0) (m 1) (m 2) (m 3)
    · intro l m hp hne
      have loc := hf.region (a := l 0) (hp 0) (hp 1) (hp 2) (hp 3) hne
      obtain ⟨u, hu, hv, hw, ha⟩ := loc
      refine ⟨⟨u, ?_⟩, ?_⟩
      · intro a
        fin_cases a <;> assumption
      · exact fun he => by simp at he
    · intro a
      have hh : a = d → flag a := by rintro rfl; exact hd
      fin_cases a
      · exact issued_axis hx _ hh
      · exact issued_axis hy _ hh
      · exact issued_axis hz _ hh
      · exact issued_axis hw _ hh

end

open Finset Micro Ultra RM Years
open scoped FastInstances FastInstances.Normed

/-!
## Covering live entries

Scales η (`gauge`) and τ (`step`) are small, but large compared to
the tolerance in meeting position and time; in particular we can
work with meeting errors ητ.

* Near: remove encounters involving any pair with velocities
  within 20η. We'll cluster two slots against a model trajectory;
  two slots on one side of our Cauchy-Schwarz (always including
  the dispersed slot `d`) are forced to pass within O(η) of each
  other. Thus a gain from the second dispersion scale.
* Far: remove remaining encounters. Velocity bins at scale η,
  time bins at τ. With transverse velocities the trajectory tubes of
  radius τ have short intersection (two trajectories can share
  few boxes), and we exploit encounters within O(τ), gaining from
  the first dispersion scale. The stricter dispersion gain covers
  potential losses polynomial in η⁻¹.

Outside true encounters the rectangles must still obey the right
multiplicity bounds; thus a care point for transverse velocities.
We need to select a time of encounter in such a way that

* each tuple, even without a strong meeting condition,
  can be in at most one of the rectangles;
* the information needed in the record (so that time consistency
  is testable by separate tests) does not cost too much multiplicity.

Our solution is to include the positions (rounded at scale ητ)
of one trajectory at the two endpoints of the candidate bin.
So another trajectory can test whether a crossing in a projection
occurs exactly on this bin. Transversality ensures monotonicity
in the projection, despite the rounding.
-/

/-! ## Grids -/

variable {A : Type}

structure Setting (η τ : ℝ) : Prop where
  ηpos : 0 < η
  ηle : η ≤ 1
  τpos : 0 < τ
  τle : τ ≤ 0.000001

variable {η τ : ℝ}

theorem Setting.product (h : Setting η τ) : 0 < η * τ := mul_pos h.ηpos h.τpos

theorem Setting.fine (h : Setting η τ) : η * τ ≤ τ :=
  mul_le_of_le_one_left h.τpos.le h.ηle

theorem grid_close {w : ℝ} (hw : 0 < w) (x : ℝ) :
    |⌊x / w⌋ * w - x| ≤ w := by
  have l := (le_div_iff₀ hw).mp (Int.floor_le (x / w))
  have u := (div_lt_iff₀ hw).mp (Int.lt_floor_add_one (x / w))
  apply abs_le.mpr
  constructor <;> linarith

abbrev Grid := Fin 3 → ℤ

def bin (w : ℝ) (x : V 3) : Grid := fun i => ⌊x i / w⌋

def node (w : ℝ) (q : Grid) : V 3 := fun i => (q i : ℝ) * w

theorem bin_close {w : ℝ} (hw : 0 < w) (x : V 3) :
    dist (node w (bin w x)) x ≤ w := by
  exact (dist_pi_le_iff hw.le).mpr fun i => grid_close hw (x i)

theorem node_diam {w D : ℝ} {p q : Grid} (hw : 0 < w)
    (h : dist (node w p) (node w q) ≤ D * w) (i : Fin 3) :
    ‖p i - q i‖ ≤ D := by
  apply le_of_mul_le_mul_right _ hw
  refine le_trans ?_ h
  rw [Int.norm_eq_abs, Int.cast_sub, ← abs_of_pos hw, ← abs_mul,
      abs_of_pos hw, sub_mul]
  exact dist_le_pi_dist (node w p) (node w q) i

/-! ## Tag configurations -/

/-- All tags sound and meeting near a common point at this time. -/
structure Gather (η τ : ℝ) (l : A → Tag) (t : ℝ) : Prop where
  sound (a : A) : (l a).sound
  time : |t| ≤ 0.0001
  point (a : A) : (l a).line = false → |t - (l a).t| ≤ η * τ
  pair (a b : A) : dist ((l a).atTime t) ((l b).atTime t) ≤ η * τ

def Apart (η : ℝ) (l : A → Tag) : Prop :=
  ∀ a b : A, a ≠ b → 20 * η ≤ dist (l a).v (l b).v

def Pass (r : ℝ) (x y : Tag) : Prop :=
  ∃ t : ℝ, |t| ≤ 0.00011 ∧ dist (x.atTime t) (y.atTime t) ≤ r

theorem Pass.symm {r : ℝ} {x y : Tag} (h : Pass r x y) : Pass r y x :=
  h.imp fun _ v => ⟨v.1, (dist_comm ..).trans_le v.2⟩

variable {d a b c : A} {l l' : A → Tag} {k : A → Bool}

/-- Hit with kind information. -/
structure Valid {I : Type} (k : A → Bool) (s : Stencil A I)
    (i : I) (l : A → Tag) : Prop where
  sound (a : A) : (l a).sound
  line (a : A) : (l a).line = k a
  test : Hit s i l

/-- Standard geometry for a multiplicity certificate. -/
structure Blueprint {J : Type} [Fintype J] (k : A → Bool) (d a : A)
    (r D : ℝ) (s : Stencil A (J → ℤ)) : Prop where
  nonneg : 0 ≤ D
  unique {i j l} : Valid k s i l → Valid k s j l → i = j
  pass {i l} : Valid k s i l → Pass r (l a) (l d)
  diam {i j l l'} : Valid k s i l → Valid k s j l' →
    ((l a = l' a ∧ l d = l' d) ∨
      ∀ b : A, b ≠ a → b ≠ d → l b = l' b) →
    ‖i - j‖ ≤ D

/-! ## Parallel encounters -/

namespace Near

abbrev Axes := Fin 3 ⊕ Fin 3

abbrev Record := Axes → ℤ

def line (η : ℝ) (i : Record) : Tag where
  q := node η (i ∘ Sum.inl)
  v := node η (i ∘ Sum.inr)
  t := 0
  line := true

def record (η : ℝ) (x : Tag) : Record :=
  Sum.elim (bin η x.q) (bin η x.v)

/-- A record describes an approximate trajectory. Slot `b` determines
the record. All trajectories should pass near the record trajectory,
and slot `c` should parallel it. -/
def stencil (η : ℝ) (b c : A) : Stencil A Record :=
  fun i e x =>
    (e = b → i = record η x) ∧
    Pass (3 * η) (line η i) x ∧
    (e = c → dist (line η i).q x.q ≤ 30 * η ∧ dist (line η i).v x.v ≤ 30 * η)

theorem record_follows (h : 0 < η) (x : Tag) {t : ℝ} (ht : |t| ≤ 0.00011) :
    dist ((line η (record η x)).atTime t) (x.atTime t) ≤ 2 * η := by
  refine (dist_add_add_le ..).trans ?_
  rw [dist_smul₀, Real.norm_eq_abs, two_mul]
  exact add_le_add (bin_close h _) ((mul_le_of_le_one_left dist_nonneg
    (ht.trans (by norm_num))).trans (bin_close h _))

theorem cover (h : Setting η τ) {t : ℝ} (g : Gather η τ l t)
    (hbc : dist (l b).v (l c).v ≤ 20 * η) :
    ∃ i, Hit (stencil η b c) i l := by
  let i := record η (l b)
  have ht : |t| ≤ 0.00011 := g.time.trans (by norm_num)
  have hp (e) : dist ((line η i).atTime t) ((l e).atTime t) ≤ 3 * η := by
    refine ((dist_triangle ..).trans (add_le_add (record_follows h.ηpos (l b) ht)
      (g.pair b e))).trans ?_
    linarith only [mul_le_of_le_one_right h.ηpos.le (h.τle.trans (by norm_num : (0.000001:ℝ) ≤ 1))]
  refine ⟨i, fun e => ⟨by rintro rfl; rfl, ⟨t, ht, hp e⟩, ?_⟩⟩
  intro he
  subst e
  have hv : dist (line η i).v (l c).v ≤ η + 20 * η :=
    (dist_triangle ..).trans (add_le_add (bin_close h.ηpos _) hbc)
  refine ⟨?_, by linarith only [hv, h.ηpos]⟩
  have eq (x : Tag) : x.q = x.atTime t - t • x.v := (add_sub_cancel_right ..).symm
  rw [eq (line η i), eq (l c)]
  refine (dist_sub_sub_le ..).trans ?_
  rw [dist_smul₀, Real.norm_eq_abs]
  exact (add_le_add (hp c) ((mul_le_of_le_one_left dist_nonneg
    (ht.trans (by norm_num : (0.00011:ℝ) ≤ 1))).trans hv)).trans (by linarith only [h.ηpos])

theorem blueprint (h : 0 < η) (hb : b = a ∨ b = d) (hca : c ≠ a) (hcd : c ≠ d) :
    Blueprint k d a (5 * η) 60 (stencil η b c) where
  nonneg := by norm_num
  unique hi hj := ((hi.test b).1 rfl).trans ((hj.test b).1 rfl).symm
  pass {i l} hi := by
    have p (e) : Pass (5 * η) (l b) (l e) := by
      obtain ⟨t, ht, hp⟩ := (hi.test e).2.1
      rw [(hi.test b).1 rfl] at hp
      refine ⟨t, ht, ?_⟩
      exact ((dist_triangle_left ..).trans
        (add_le_add (record_follows h _ ht) hp)).trans_eq (by ring)
    rcases hb with rfl|rfl
    · exact p _
    · exact (p _).symm
  diam {i j l l'} hi hj hs := by
    rcases hs with hs|hs
    · have eq : l b = l' b := by rcases hb with rfl|rfl; exact hs.1; exact hs.2
      rw [(hi.test b).1 rfl, (hj.test b).1 rfl, eq, sub_self, norm_zero]
      norm_num
    have vi := (hi.test c).2.2 rfl
    have vj := (hj.test c).2.2 rfl
    rw [hs c hca hcd] at vi
    have close {x y z : V 3} (hi : dist x z ≤ 30 * η) (hj : dist y z ≤ 30 * η) :
        dist x y ≤ 60 * η :=
      ((dist_triangle_right ..).trans (add_le_add hi hj)).trans_eq (by ring)
    apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
    rintro (n|n)
    · exact node_diam h (close vi.1 vj.1) n
    · exact node_diam h (close vi.2 vj.2) n

end Near

/-! ## Transverse encounters -/

namespace Far

/-! ### Crossing times

Given a pair of trajectories, we pick a direction of separation
and analyze the sign of the gap in that direction, sampled at
times jτ and with one position rounded to a grid. This will permit
identifying the time of an encounter using very little information.
-/

def dual (v : V 3) : V 3 →L[ℝ] ℝ := (exists_dual_vector'' ℝ v).choose

theorem dual_le (v x y : V 3) : |dual v x - dual v y| ≤ dist x y := by
  rw [← map_sub, dist_eq_norm]
  exact ((dual v).le_opNorm _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (exists_dual_vector'' ℝ v).choose_spec.1)

theorem dual_axis (x y : V 3) :
    dual (x-y) x - dual (x-y) y = dist x y := by
  rw [← map_sub, dist_eq_norm]
  exact (exists_dual_vector'' ℝ (x-y)).choose_spec.2

def time (τ : ℝ) (j : ℤ) : ℝ := j * τ

def round (w : ℝ) (x : V 3) : V 3 := node w (bin w x)

def tone (η τ : ℝ) (v : V 3) (x y : Tag) (s : ℝ) : ℝ :=
  dual v (round (η*τ) (x.atTime s)) - dual v (y.atTime s)

def Rise (τ : ℝ) (f : ℝ → ℝ) (j : ℤ) : Prop :=
  f (time τ j) ≤ 0 ∧ 0 < f (time τ (j+1))

variable {x y : Tag} {v : V 3} {s t : ℝ}

def Rises (τ h : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ s t, τ ≤ t - s → f s + h < f t

theorem Rises.unique {f : ℝ → ℝ} {i j : ℤ} {h : ℝ}
    (r : Rises τ h f) (hh : 0 ≤ h)
    (hi : Rise τ f i) (hj : Rise τ f j) : i = j := by
  have m : StrictMono (fun k => f (time τ k)) := by
    apply strictMono_int_of_lt_succ
    intro k
    exact (le_add_of_nonneg_right hh).trans_lt (r _ _ (by
      unfold time
      push_cast
      linarith only))
  apply le_antisymm
  · by_contra! lt
    exact (hj.2.trans_le (m.monotone (show j+1 ≤ i by omega))).not_ge hi.1
  · by_contra! lt
    exact (hi.2.trans_le (m.monotone (show i+1 ≤ j by omega))).not_ge hj.1

theorem Rises.near {f : ℝ → ℝ} {h : ℝ}
    (r : Rises τ h f) (hτ : 0 < τ) (ht : |f t| ≤ h) :
    ∃ j, Rise τ f j ∧ |time τ j - t| ≤ 2 * τ := by
  have lo (s) (hs : τ ≤ t - s) : f s ≤ 0 := by
    linarith only [r _ _ hs, (abs_le.mp ht).2]
  have hi {s} (hs : f s ≤ 0) : s < t + τ := by
    by_contra! hn
    linarith only [r t s (by linarith only [hn]), hs, (abs_le.mp ht).1]
  have bdd : ∃ b, ∀ i, f (time τ i) ≤ 0 → i ≤ b :=
    ⟨⌊(t + τ) / τ⌋, fun _ hb => Int.le_floor.mpr ((le_div_iff₀ hτ).mpr (hi hb).le)⟩
  have nz : ∃ i, f (time τ i) ≤ 0 := by
    refine ⟨⌊(t - τ) / τ⌋, lo _ ?_⟩
    unfold time
    linarith only [(le_div_iff₀ hτ).mp (Int.floor_le ((t - τ) / τ))]
  obtain ⟨j, hj, hmax⟩ := Int.exists_greatest_of_bdd bdd nz
  have gt : 0 < f (time τ (j+1)) := lt_of_not_ge fun hn => by have := hmax _ hn; omega
  have lt : t - time τ (j+1) < τ := lt_of_not_ge fun hn => gt.not_ge (lo _ hn)
  rw [show time τ (j+1) = time τ j + τ by unfold time; push_cast; ring] at lt
  exact ⟨_, ⟨hj, gt⟩, abs_le.mpr (by constructor <;> linarith [hi hj])⟩

theorem tone_small (h : Setting η τ) (ht : dist (x.atTime t) (y.atTime t) ≤ η * τ) :
    |tone η τ v x y t| ≤ 2 * (η * τ) := by
  rw [two_mul]
  exact (dual_le ..).trans ((dist_triangle ..).trans (add_le_add (bin_close h.product _) ht))

def Separation (η : ℝ) (x y : Tag) : Prop :=
  10 * η ≤ dist (round η x.v) (round η y.v)

def ray (η : ℝ) (x y : Tag) := round η x.v - round η y.v

theorem Separation.velocity (hs : Separation η x y) (h : 0 < η) :
    8 * η ≤ dual (ray η x y) x.v - dual (ray η x y) y.v := by
  have e (z : Tag) : |dual (ray η x y) (round η z.v) - dual (ray η x y) z.v| ≤ η :=
    (dual_le ..).trans (bin_close h _)
  unfold Separation at hs
  rw [← dual_axis] at hs
  change 10 * η ≤ dual (ray η x y) _ - dual (ray η x y) _ at hs
  linarith only [hs, (abs_le.mp (e x)).2, (abs_le.mp (e y)).1]

theorem Separation.rises (hs : Separation η x y) (h : Setting η τ) :
    Rises τ (2 * (η * τ)) (tone η τ (ray η x y) x y) := by
  let D := dual (ray η x y)
  have e (s) : |D (round (η*τ) (x.atTime s)) - D (x.atTime s)| ≤ η*τ :=
    (dual_le ..).trans (bin_close h.product _)
  have motion (z : Tag) (s t) : D (z.atTime t) - D (z.atTime s) = (t - s) * D z.v := by
    simp [Tag.atTime, sub_mul]
  intro s t hts
  have inc : τ * (8*η) ≤ (t - s) * (D x.v - D y.v) :=
    mul_le_mul hts (hs.velocity h.ηpos) (by have := h.ηpos; positivity) (h.τpos.le.trans hts)
  unfold tone
  change D _ - D _ + _ < D _ - D _
  linarith only [motion x s t, motion y s t, inc, h.product,
    (abs_le.mp (e s)).2, (abs_le.mp (e t)).1]

/-- Separation bounds the amount of time two tags can spend together. -/
theorem Separation.duration (hp : Separation η x y) (h : 0 < η) {M : ℝ}
    (hs : dist (x.atTime s) (y.atTime s) ≤ M)
    (ht : dist (x.atTime t) (y.atTime t) ≤ M) :
    η * |s - t| ≤ M := by
  have v : 8 * η ≤ dist x.v y.v :=
    (hp.velocity h).trans ((le_abs_self _).trans (dual_le ..))
  have hi : |s - t| * (8 * η) ≤ M + M := by
    refine (mul_le_mul_of_nonneg_left v (abs_nonneg _)).trans ?_
    have e (z : Tag) : (s - t) • z.v = z.atTime s - z.atTime t := by
      simp [sub_smul, Tag.atTime]
    rw [← Real.norm_eq_abs, ← dist_smul₀, e, e]
    exact (dist_sub_sub_le ..).trans (add_le_add hs ht)
  linarith only [hi, dist_nonneg.trans hs]

theorem separation_of (h : 0 < η) (hd : 20 * η ≤ dist x.v y.v) :
    Separation η x y := by
  have h₁ : dist (round η x.v) x.v ≤ η := bin_close h _
  have h₂ : dist (round η y.v) y.v ≤ η := bin_close h _
  unfold Separation
  linarith [dist_triangle4_left (round η x.v) (round η y.v) x.v y.v]

/-! ### Far stencil -/

abbrev Axes (A : Type) := Unit ⊕ (A × Fin 3) ⊕ (Bool × Fin 3)
abbrev Record (A : Type) := Axes A → ℤ

namespace Record

def tick (i : Record A) : ℤ := i (.inl ())
def atTick (i : Record A) (τ : ℝ) : ℝ := time τ i.tick
def speeds (i : Record A) (b : A) : Grid := fun n => i (.inr (.inl (b,n)))
def marks (i : Record A) (b : Bool) : Grid := fun n => i (.inr (.inr (b,n)))
def velocity (i : Record A) (η : ℝ) (b : A) : V 3 := node η (i.speeds b)
def spot (i : Record A) (η τ : ℝ) (b : Bool) : V 3 := node (η*τ) (i.marks b)

end Record

def sample (τ : ℝ) (j : ℤ) (b : Bool) := if b then time τ (j+1) else time τ j

def level (i : Record A) (η τ : ℝ) (d a : A) (x : Tag) (b : Bool) : ℝ :=
  let D := dual (i.velocity η d - i.velocity η a)
  D (i.spot η τ b) - D (x.atTime (sample τ i.tick b))

def record (η τ : ℝ) (d : A) (l : A → Tag) (j : ℤ) : Record A :=
  Sum.elim (fun _ => j) (Sum.elim
    (fun p => bin η (l p.1).v p.2)
    (fun p => bin (η*τ) ((l d).atTime (sample τ j p.1)) p.2))

/-- All tags meet up to order τ near both marks;
velocities recorded and separated. In slot `d`, require the marks
to be its rounded positions. In slot `a`, require the crossing sign test. -/
structure stencil (η τ : ℝ) (d a : A) (i : Record A) (e : A) (x : Tag) : Prop where
  time : |i.atTick τ| ≤ 0.00011
  point : x.line = false → |i.atTick τ - x.t| ≤ 10 * τ
  near (b : Bool) : dist (i.spot η τ b) (x.atTime (i.atTick τ)) ≤ 10 * τ
  speed : i.speeds e = bin η x.v
  apart (c : A) : e ≠ c → 10 * η ≤ dist (i.velocity η e) (i.velocity η c)
  mark (he : e = d) (b : Bool) :
    i.marks b = bin (η*τ) (x.atTime (sample τ i.tick b))
  crossing : e = a → level i η τ d a x false ≤ 0 ∧ 0 < level i η τ d a x true

theorem cover (h : Setting η τ) (hne : d ≠ a)
    (g : Gather η τ l t) (hp : Apart η l) :
    ∃ i, Hit (stencil η τ d a) i l := by
  have sep (b c : A) (hbc : b ≠ c) : Separation η (l b) (l c) :=
    separation_of h.ηpos (hp b c hbc)
  obtain ⟨j, hj, ht⟩ := ((sep d a hne).rises h).near h.τpos (tone_small h (g.pair d a))
  refine ⟨record η τ d l j, fun e => ⟨?_, ?_, ?_, rfl, sep e, ?_, ?_⟩⟩
  · change |time τ j| ≤ _
    linarith only [abs_sub_abs_le_abs_sub (time τ j) t, g.time, ht, h.τle]
  · intro hpt
    change |time τ j - _| ≤ _
    linarith only [abs_sub_le (time τ j) t (l e).t, g.point e hpt, ht, h.fine, h.τpos]
  · intro b
    have hm : |sample τ j b - t| ≤ 3 * τ := by
      cases b
      · exact ht.trans (by linarith only [h.τpos])
      · change |time τ (j+1) - t| ≤ _
        rw [show time τ (j+1) = time τ j + τ by unfold time; push_cast; ring]
        apply abs_le.mpr
        constructor <;> linarith only [abs_le.mp ht, h.τpos]
    have hh := (dist_triangle4_right ..).trans (add_le_add (add_le_add
      ((Tag.time_lip (g.sound d) _ _).trans hm)
      ((Tag.time_lip (g.sound e) _ _).trans ht)) (g.pair d e))
    exact ((dist_triangle ..).trans (add_le_add (bin_close h.product _) hh)).trans
      (by linarith only [h.fine, h.τpos])
  · rintro rfl b
    rfl
  · rintro rfl
    exact hj

variable {i j : Record A}

theorem recipe (hi : Hit (stencil η τ d a) i l) : i = record η τ d l i.tick := by
  funext ax
  rcases ax with _|(⟨e,n⟩|⟨b,n⟩)
  · rfl
  · exact congrFun (hi e).speed n
  · exact congrFun ((hi d).mark rfl b) n

theorem separated (hi : Hit (stencil η τ d a) i l)
    (hne : b ≠ c) : Separation η (l b) (l c) := by
  have h := (hi b).apart c hne
  rw [recipe hi] at h
  exact h

theorem crosses (hi : Hit (stencil η τ d a) i l) :
    Rise τ (tone η τ (ray η (l d) (l a)) (l d) (l a)) i.tick := by
  have h := (hi a).crossing rfl
  rw [recipe hi] at h
  exact h

theorem unique (h : Setting η τ) (hne : d ≠ a)
    (hi : Hit (stencil η τ d a) i l)
    (hj : Hit (stencil η τ d a) j l) : i = j := by
  have e := ((separated hi hne).rises h).unique (by linarith only [h.product])
    (crosses hi) (crosses hj)
  exact (recipe hi).trans ((congrArg _ e).trans (recipe hj).symm)

/-! ### Diameter -/

theorem pair (hi : Hit (stencil η τ d a) i l) (b c) :
    dist ((l b).atTime (i.atTick τ)) ((l c).atTime (i.atTick τ)) ≤ 20 * τ :=
  ((dist_triangle_left ..).trans (add_le_add ((hi b).near false)
    ((hi c).near false))).trans_eq (by ring)

abbrev Fit (k : A → Bool) (η τ : ℝ) (d a : A) := Valid k (stencil η τ d a)

theorem vel_bound (h : Setting η τ) (hi : Fit k η τ d a i l) (e) :
    ‖i.velocity η e‖ ≤ 2 := by
  have hb := ((bin_close h.ηpos (l e).v).trans h.ηle)
  rw [← (hi.test e).speed] at hb
  change dist (i.velocity η e) _ ≤ _ at hb
  have hv : ‖(l e).v‖ ≤ 1/2 := (norm_le_rad _).trans (hi.sound e)
  linarith only [norm_sub_norm_le (i.velocity η e) (l e).v, dist_eq_norm (i.velocity η e) (l e).v,
    hv, hb]

theorem duration (h : Setting η τ)
    (hi : Fit k η τ d a i l) (hj : Fit k η τ d a j l')
    (hb : l b = l' b) (hs : k b = false ∨ ∃ c, b ≠ c ∧ l c = l' c) :
    η * |i.atTick τ - j.atTick τ| ≤ 20 * τ := by
  rcases hs with hk|⟨c, hbc, hc⟩
  · refine (mul_le_of_le_one_left (abs_nonneg _) h.ηle).trans ?_
    have ui := (hi.test b).point ((hi.line b).trans hk)
    have uj := (hj.test b).point ((hj.line b).trans hk)
    rw [hb] at ui
    apply abs_le.mpr
    constructor <;> linarith only [abs_le.mp ui, abs_le.mp uj]
  · exact (separated hi.test hbc).duration h.ηpos (pair hi.test b c)
      (by rw [hb, hc]; exact pair hj.test b c)

def diameter (η : ℝ) := 40 / η ^ 2

theorem diam [Fintype A] (h : Setting η τ)
    (hi : Fit k η τ d a i l) (hj : Fit k η τ d a j l')
    (hb : l b = l' b) (hs : k b = false ∨ ∃ c, b ≠ c ∧ l c = l' c) :
    ‖i - j‖ ≤ diameter η := by
  have ht := duration h hi hj hb hs
  have he : η * (diameter η * η) = 40 := by
    have := h.ηpos
    unfold diameter
    field_simp
  have hn : 0 ≤ diameter η := by unfold diameter; positivity
  have hd : 40 ≤ diameter η * η :=
    he ▸ mul_le_of_le_one_left (mul_nonneg hn h.ηpos.le) h.ηle
  apply (pi_norm_le_iff_of_nonneg hn).mpr
  rintro (_|(⟨e, n⟩|⟨s, n⟩))
  · change ‖i.tick - j.tick‖ ≤ _
    apply le_of_mul_le_mul_left _ h.ηpos
    apply le_of_mul_le_mul_right _ h.τpos
    rw [Int.norm_eq_abs, Int.cast_sub, mul_assoc,
      show |(i.tick : ℝ) - j.tick| * τ = |i.atTick τ - j.atTick τ| by
        unfold Record.atTick time; rw [← sub_mul, abs_mul, abs_of_pos h.τpos]]
    exact ht.trans (mul_le_mul_of_nonneg_right (by linarith only [hd]) h.τpos.le)
  · have di : dist (i.velocity η e) (j.velocity η e) ≤ diameter η * η :=
      ((dist_le_norm_add_norm ..).trans (add_le_add (vel_bound h hi e)
        (vel_bound h hj e))).trans (by linarith only [hd])
    exact node_diam h.ηpos di n
  · have di : dist (i.spot η τ s) (j.spot η τ s) ≤ diameter η * (η*τ) := by
      have ui := (hi.test b).near s
      rw [hb] at ui
      refine ((dist_triangle4_right ..).trans
        (add_le_add (add_le_add ui ((hj.test b).near s))
          (Tag.time_lip (hj.sound b) _ _))).trans ?_
      apply le_of_mul_le_mul_left _ h.ηpos
      linarith only [congrArg (· * τ) he, h.fine, ht]
    exact node_diam h.product di n

/-- The complement of the pair records either a point or two tags. -/
def Anchor (k : A → Bool) (d a : A) : Prop :=
  ∃ b, b ≠ a ∧ b ≠ d ∧ (k b = false ∨ ∃ c, c ≠ b ∧ c ≠ a ∧ c ≠ d)

theorem blueprint [Fintype A] (h : Setting η τ) (hne : a ≠ d) (ha : Anchor k d a) :
    Blueprint k d a (20 * τ) (diameter η) (stencil η τ d a) where
  nonneg := by unfold diameter; positivity
  unique hi hj := unique h hne.symm hi.test hj.test
  pass hi := ⟨_, (hi.test a).time, pair hi.test a d⟩
  diam hi hj hs := by
    rcases hs with hs|hs
    · exact diam h hi hj hs.1 (.inr ⟨d, hne, hs.2⟩)
    · obtain ⟨b, hba, hbd, hb⟩ := ha
      refine diam h hi hj (hs b hba hbd) ?_
      rcases hb with hk|⟨c, hcb, hca, hcd⟩
      · exact .inl hk
      · exact .inr ⟨c, hcb.symm, hs c hca hcd⟩

end Far

/-! ## Certificates -/

open scoped Classical

variable [Fintype A] [Request] [Design] [Scene]
  {P : Hy ℝ} {S : Hy (Board A)} {R : Region S} {f : Entries S}

theorem light_of_blueprint {J : Type} [Fintype J]
    {s : Hy (Stencil A (J → ℤ))} {r D : Hy ℝ} {δ : ℝ}
    (g : Game S d) (hr : Ev (R ≤ S.full)) (hk : Fixed R k) (hne : a ≠ d)
    (h : Ev (Blueprint k d a r D s))
    (hw : Ev (r ≤ width δ)) :
    Light R d δ ((2 * D + 1) ^ Fintype.card J) s := by
  have valid : Ev (∀ x ∈ inside R, ∀ i, Hit s i (S.labels x) →
      Valid k s i (S.labels x)) := by
    filter_upwards [g.sound, hr, hk] with _ hs hr hk x hx i hi
    have hx' := mem_inside.mp hx
    exact ⟨fun b => hs b _ (hr b (hx' b)), fun b => hk b _ (hx' b), hi⟩
  have sp {u : Finset A} (hu : u = {a, d} ∨ u = {a, d}ᶜ) :
      Ev (Sparse R s u ((2 * D + 1) ^ Fintype.card J)) := by
    filter_upwards [valid, h] with _ v h t ht
    apply code_count id Function.injective_id _ h.nonneg
    intro i hi j hj
    obtain ⟨x, hx, y, hy, hi, hj, he⟩ := ht i hi j hj
    refine h.diam (v x hx i hi) (v y hy j hj) ?_
    rcases hu with rfl|rfl
    · exact .inl ⟨he _ (by simp), he _ (by simp)⟩
    · exact .inr fun b ha hd => he _ (by simp [ha, hd])
  refine ⟨?_, ?_, ⟨a, hne, ?_, sp (.inl rfl), sp (.inr rfl)⟩⟩
  · filter_upwards [valid, h] with _ v h x hx i j hi hj
    exact h.unique (v x hx i hi) (v x hx j hj)
  · filter_upwards [h] with _ h
    have := h.nonneg
    positivity
  · filter_upwards [valid, h, hw] with _ v h hw x hx i hi _
    obtain ⟨t, ht, hp⟩ := h.pass (v x hx i hi)
    exact ⟨t, ht, hp.trans hw⟩

theorem setting : Ev (Setting gauge step) := by
  have h : Ev (0 < gauge ∧ gauge ≤ 1 ∧ 0 < step ∧ step ≤ 0.000001) :=
    by ugrow [close_scale, far_scale]
  exact h.mono fun v => ⟨v.1, v.2.1, v.2.2.1, v.2.2.2⟩

theorem Contact.gather {l : Hy (A → Tag)} (h : Contact l)
    (hl : Line (l d)) (hs : Ev (∀ a, (l a).sound)) :
    Ev (∃ t, Gather gauge step l t) := by
  obtain ⟨u, hu⟩ := h.meet
  have hg : Ev (∀ a, (l a).gap u ≤ gauge*step / 2) := by
    apply Filter.eventually_all.mpr
    intro a
    change Ev ((l a).gap u ≤ gauge*step / 2)
    ugrow [(hu a).near ((hu d).limited hl), pitch_gauge, close_scale, far_scale]
  obtain ⟨t, ht, he⟩ := (hu d).time hl
  filter_upwards [hg, he, hs, setting] with _ hg he hs h
  unfold Tag.gap at hg
  have hp (a) : dist ((l a).atTime (u 0)) (space u) ≤ gauge*step / 2 := by
    refine le_trans ?_ (hg a)
    exact le_add_of_nonneg_right (by split <;> positivity)
  refine ⟨u 0, hs, he.trans ht.le, ?_, ?_⟩
  · intro a ha
    have ht := hg a
    simp only [ha, Bool.false_eq_true, ↓reduceIte] at ht
    exact ((le_add_of_nonneg_left dist_nonneg).trans ht).trans
      (by linarith only [h.product])
  · exact fun a b =>
      ((dist_triangle_right ..).trans (add_le_add (hp a) (hp b))).trans_eq (by ring)

/-! ## Wiping parallel encounters -/

omit [Request] [Design] [Scene] in
theorem third (hn : 3 ≤ Fintype.card A) (b c : A) : ∃ a, a ≠ b ∧ a ≠ c := by
  have h : #({b, c} : Finset A) ≤ 2 := by
    simpa using card_insert_le b ({c} : Finset A)
  have h' : #({b, c} : Finset A) < Fintype.card A := by omega
  obtain ⟨a, ha⟩ := exists_mem_notMem_of_card_lt_card
    (show #({b, c} : Finset A) < #univ by simpa using h')
  exact ⟨a, by simpa using ha.2⟩

theorem Failure.wipe_near
    (hn : 3 ≤ Fintype.card A)
    (h : Failure P R f) (g : Game S d) (hk : Fixed R k) (hbc : b ≠ c) (hcd : c ≠ d) :
    Failure P R (wipe f (Near.stencil gauge b c)) := by
  have ex : ∃ a, a ≠ d ∧ (b = a ∨ b = d) ∧ c ≠ a := by
    by_cases hb : b = d
    · obtain ⟨a, ha, hc⟩ := third hn d c
      exact ⟨a, ha, .inr hb, hc.symm⟩
    · exact ⟨b, hb, .inl rfl, hbc.symm⟩
  obtain ⟨a, hne, hb, hc⟩ := ex
  have bp : Ev (Blueprint k d a (5 * gauge) 60 (Near.stencil gauge b c)) :=
    setting.mono fun v => Near.blueprint v.ηpos hb hc hcd
  refine h.clean g (light_of_blueprint g h.subset hk hne bp ?_) ?_
  · ugrow [close_scale]
  · exact Budget.Bound.const _

/-- Remove all parallel encounters. -/
theorem Failure.clear
    (hn : 3 ≤ Fintype.card A)
    (h : Failure P R f) (g : Game S d) (hk : Fixed R k) :
    ∃ f' : Entries S, Failure P R f' ∧
      ∀ x : Moves S, Live R f' x →
        Live R f x ∧
        Ev (∀ t, Gather gauge step (S.labels x) t → Apart gauge (S.labels x)) := by
  have aux (w : Finset (A × A)) (hw : ∀ p ∈ w, p.1 ≠ p.2 ∧ p.2 ≠ d) :
      ∃ f' : Entries S, Failure P R f' ∧
        ∀ x : Moves S, Live R f' x →
          Live R f x ∧ Ev (∀ p ∈ w, ¬ ∃ i, Hit (Near.stencil gauge p.1 p.2) i (S.labels x)) := by
    induction w using Finset.induction_on with
    | empty =>
      exact ⟨f, h, fun _ hx => ⟨hx, Ev.of_forall (by simp)⟩⟩
    | @insert p w _ ih =>
      obtain ⟨f', hf', he⟩ := ih (fun _ hp => hw _ (mem_insert_of_mem hp))
      obtain ⟨hbc, hcd⟩ := hw p (mem_insert_self ..)
      refine ⟨_, hf'.wipe_near hn g hk hbc hcd, ?_⟩
      intro x hx
      obtain ⟨hx₀, hm⟩ := he x hx.raw
      exact ⟨hx₀, (hx.miss.and hm).mono fun v => (forall_mem_insert ..).mpr v⟩
  let w : Finset (A × A) := univ.filter (fun p => p.1 ≠ p.2 ∧ p.2 ≠ d)
  obtain ⟨f', hf', he⟩ := aux w (fun _ hp => (mem_filter.mp hp).2)
  refine ⟨f', hf', fun x hx => ⟨(he x hx).1, ?_⟩⟩
  filter_upwards [(he x hx).2, setting] with _ hm hs t ht
  have sep {b c} (hbc : b ≠ c) (hcd : c ≠ d) :
      20 * gauge ≤ dist (S.labels x b).v (S.labels x c).v := by
    by_contra! hn
    exact hm (b,c) (mem_filter.mpr ⟨mem_univ _, hbc, hcd⟩) (Near.cover hs ht hn.le)
  intro b c hbc
  by_cases hcd : c = d
  · rw [dist_comm]; exact sep hbc.symm (hbc.trans_eq hcd)
  · exact sep hbc hcd

/-! ## Final wipe -/

omit [Request] [Design] [Scene] in
theorem anchor_exists (hn : 3 ≤ Fintype.card A) (hd : k d = true)
    (hp : Fintype.card A = 3 → ¬ ∀ b, k b = true) :
    ∃ a, a ≠ d ∧ Far.Anchor k d a := by
  by_cases he : Fintype.card A = 3
  · specialize hp he
    push Not at hp
    obtain ⟨b, hb⟩ := hp
    obtain ⟨a, ha, hab⟩ := third hn d b
    exact ⟨a, ha, b, hab.symm, by rintro rfl; exact hb hd, .inl (by simpa using hb)⟩
  obtain ⟨a, ha, _⟩ := third hn d d
  obtain ⟨b, hba, hbd⟩ := third hn a d
  have h : #({b, a, d} : Finset A) < #(univ : Finset A) := by
    simp [hba, hbd, ha]
    omega
  obtain ⟨c, _, hc⟩ := exists_mem_notMem_of_card_lt_card h
  exact ⟨a, ha, b, hba, hbd, .inr ⟨c, by simpa using hc⟩⟩

omit [Fintype A] in
theorem apart_not_close {l : Hy (A → Tag)} (h : Ev (Apart gauge l)) :
    ¬ ClosePair l := by
  rintro ⟨b, c, hbc, hb⟩
  have le := h.mono fun v => v b c hbc
  exact (show ¬ dist (l b).v (l c).v ≺ gauge by ugrow [le, close_scale]) hb

theorem diameter_cost (hn : Fintype.card A = 3 ∨ Fintype.card A = 4) :
    (2 * Far.diameter gauge + 1) ^ Fintype.card (Far.Axes A) ≲[faint] gauge⁻¹ ^ 100 := by
  rcases hn with h|h <;> norm_num [Far.diameter, Far.Axes, h] <;>
    ugrow [close_scale]

theorem wins (hn : Fintype.card A = 3 ∨ Fintype.card A = 4) : Wins A := by
  intro S P d f g h hc
  have h₃ : 3 ≤ Fintype.card A := by omega
  obtain ⟨R, hr, hf, k, hk⟩ := h.fix_kind
  have hd := hf.line g hk
  obtain ⟨f', hf', raw⟩ := hf.clear h₃ g hk
  have meet (x : Moves S) (hx : Live R f' x) :
      Contact (S.labels x) ∧
      Ev (Apart gauge (S.labels x) ∧ ∃ t, Gather gauge step (S.labels x) t) := by
    have hh := hc x ((raw x hx).1.mono hr)
    have hl : Line (S.labels x d) := (hk.at_slot hx.inside d).mono fun v => v.trans hd
    have hs : Ev (∀ a, (S.labels x a).sound) := by
      filter_upwards [hx.inside, hr, g.sound] with _ hx hr hs a
      exact hs a _ (hr _ (mem_inside.mp hx a))
    refine ⟨hh, ?_⟩
    filter_upwards [(raw x hx).2, hh.gather hl hs] with _ he hg
    obtain ⟨t, ht⟩ := hg
    exact ⟨he t ht, t, ht⟩
  have hp (hcard : Fintype.card A = 3) (hline : ∀ b, k b = true) : False := by
    obtain ⟨x, hx⟩ := hf'.live g
    obtain ⟨cm, h⟩ := meet x hx
    exact apart_not_close h.left (cm.pair hcard
      (fun b => (hk.at_slot hx.inside b).mono fun v => v.trans (hline b)))
  obtain ⟨a, hne, ha⟩ := anchor_exists h₃ hd hp
  have bp : Ev (Blueprint k d a (20 * step) (Far.diameter gauge)
      (Far.stencil gauge step d a)) :=
    setting.mono fun v => Far.blueprint v hne ha
  obtain ⟨x, hx, he⟩ := hf'.miss g
    (light_of_blueprint g hr hk hne bp (by ugrow [far_scale])) (diameter_cost hn)
  obtain ⟨_, hs, hex, hap, t, ht⟩ := (setting.and (he.and (meet x hx).2)).exists
  exact hex (Far.cover hs hne.symm ht hap)

public section

/-- The core multilinear incidence lemma. -/
theorem gain : IncidenceAPI :=
  of_wins (wins (by simp)) (wins (by simp))

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Null.Core.Incidence.gain

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Core.Incidence
