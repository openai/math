module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.RectSector
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.P4

variable {ι : Type*} {I J K : Finset ι} {i j : ι}
variable {x y : ι → ℝ} {s t u : Set (ι → ℝ)} {a ε δ : ℝ}

namespace Time

/-- The closed slab about a wall. -/
def slab (i j : ι) (a ε : ℝ) : Set (ι → ℝ) :=
  {x | x i - x j ∈ Set.Icc (a-ε) (a+ε)}

/-- Open ball in all differences. -/
def ball (I : Finset ι) (x : ι → ℝ) (δ : ℝ) : Set (ι → ℝ) :=
  {y | ∀ i ∈ I, ∀ j ∈ I, |(y i - y j) - (x i - x j)| < δ}

theorem mem_ball (h : 0 < δ) : x ∈ ball I x δ :=
  fun _ _ _ _ => by rwa [sub_self, abs_zero]

theorem ball_mono (h : I ⊆ J) (k : ε ≤ δ) :
    ball J x ε ⊆ ball I x δ :=
  fun _ e _ hi _ hj => lt_of_lt_of_le (e _ (h hi) _ (h hj)) k

theorem isOpen_ball : IsOpen (ball I x δ) := by
  simp only [ball, _root_.Set.ofPred_forall]
  exact isOpen_biInter_finset fun _ _ => isOpen_biInter_finset fun _ _ =>
    isOpen_lt (by fun_prop) continuous_const

/-- The sector indicator is constant on some neighbourhood of `x` in the differences. -/
def Decided (I : Finset ι) (s : Set (ι → ℝ)) (x : ι → ℝ) : Prop :=
  ∃ ε > 0, ∀ y ∈ ball I x ε, (y ∈ s ↔ x ∈ s)

lemma Decided.compl (h : Decided I s x) : Decided I sᶜ x := by
  obtain ⟨_, pos, w⟩ := h
  exact ⟨_, pos, fun _ hy => not_congr (w _ hy)⟩

lemma Decided.inter (hs : Decided I s x) (ht : Decided I t x) :
    Decided I (s ∩ t) x := by
  obtain ⟨ε, ep, es⟩ := hs
  obtain ⟨δ, dp, dt⟩ := ht
  exact ⟨min ε δ, lt_min ep dp, fun _ hy =>
    and_congr (es _ (ball_mono Finset.Subset.rfl (min_le_left ..) hy))
      (dt _ (ball_mono Finset.Subset.rfl (min_le_right ..) hy))⟩

lemma decided_off (hi : i ∈ I) (hj : j ∈ I) (h : x i - x j ≠ a) :
    Decided I {y | y i - y j ≤ a} x := by
  rcases lt_or_gt_of_ne h with h | h
  · refine ⟨_, sub_pos.mpr h, fun y hy => iff_of_true ?_ h.le⟩
    exact ((sub_lt_sub_iff_right _).mp (abs_lt.mp (hy _ hi _ hj)).2).le
  · refine ⟨_, sub_pos.mpr h, fun y hy => iff_of_false ?_ h.not_ge⟩
    have w := (abs_lt.mp (hy _ hi _ hj)).1
    rw [neg_sub, sub_lt_sub_iff_right] at w
    exact w.not_ge

end Time
open Time

theorem RectSector.slab (hi : i ∈ I) (hj : j ∈ I) (a ε : ℝ) :
    RectSector I (slab i j a ε) :=
  RectSector.Icc hi hj ..

theorem IsSector.slab (hi : i ∈ I) (hj : j ∈ I) (a ε : ℝ) :
    IsSector I (slab i j a ε) :=
  (RectSector.slab hi hj a ε).isSector

theorem RectSector.ball : RectSector I (ball I x δ) := by
  have e (t a : ℝ) : |t - a| < δ ↔ t ∈ Set.Ioo (a-δ) (a+δ) := by
    simp only [abs_lt, Set.mem_Ioo]
    constructor <;> rintro ⟨_, _⟩ <;> constructor <;> linarith
  simp only [Time.ball, e, _root_.Set.ofPred_forall]
  exact .biInter fun _ hi => .biInter fun _ hj => .Ioo hi hj ..

theorem IsSector.ball : IsSector I (ball I x δ) := RectSector.ball.isSector

namespace SectorProj

variable {C : Type*} [Category* C] [Preadditive C]
variable {X Y : C} (P : SectorProj I X) (Q : SectorProj J Y)

/-- Cancellation: maps from `X` into `Y` carried by arbitrarily small slabs are zero. -/
def FreeFrom (X : C) : Prop :=
  ∀ ⦃i⦄, i ∈ J → ∀ ⦃j⦄, j ∈ J → i ≠ j → ∀ a (f : X ⟶ Y),
    (∀ ε > 0, f ≫ Q.cut (slab i j a ε) = f) → f = 0

def Free : Prop := ∀ ⦃X⦄, Q.FreeFrom X

/-- Compact support, allowing non-canonical representatives because times are
really only taken modulo translation and the face can omit some axes. -/
def Tight : Prop := ∃ S, IsCompact S ∧ Q.SupportedOn S

/-- A set of points on which local vanishing detects vanishing. -/
def Detects (X : C) (u : Set (ι → ℝ)) : Prop :=
  ∀ (f : X ⟶ Y), (∀ x ∈ u, ∃ δ > 0, f ≫ Q.cut (ball J x δ) = 0) → f = 0

lemma comp_cut_compl_eq_zero_iff (f : X ⟶ Y) (hs : IsSector J s) :
    f ≫ Q.cut sᶜ = 0 ↔ f ≫ Q.cut s = f := by
  rw [Q.compl hs, Q.univ, Preadditive.comp_sub, Category.comp_id,
      sub_eq_zero, eq_comm]

lemma comp_cut_biUnion_eq_zero {α : Type*} {A : Finset α} {S : α → Set (ι → ℝ)}
    (f : X ⟶ Y) (hs : ∀ a ∈ A, IsSector J (S a))
    (h : ∀ a ∈ A, f ≫ Q.cut (S a) = 0) :
    f ≫ Q.cut (⋃ a ∈ A, S a) = 0 := by
  classical
  induction A using Finset.induction_on with
  | empty => simp [Q.empty]
  | insert a A _ ih =>
    rw [Finset.set_biUnion_insert]
    have hs' := fun i hi => hs i (Finset.mem_insert_of_mem hi)
    have ha := hs a (by simp)
    have ht := IsSector.biUnion hs'
    rw [← Q.split (ha.union ht) ha, Set.union_inter_cancel_left,
        Preadditive.comp_add, h a (by simp), zero_add,
        Set.union_sdiff_left]
    rw [show (⋃ b ∈ A, S b) \ S a = _ ∩ (S a)ᶜ from rfl,
        Q.inter ht ha.compl, ← Category.assoc, ih hs', Limits.zero_comp]
    exact fun i hi => h i (Finset.mem_insert_of_mem hi)

variable {Q}

lemma Detects.mono (h : Q.Detects X s) (k : s ⊆ t) : Q.Detects X t :=
  fun f w => h f fun x hx => w x (k hx)

lemma detects_compact (hu : Q.SupportedOn u) (hc : IsCompact u) :
    Q.Detects X u := by
  intro f h
  choose δ pos van using fun x : u => h x x.property
  let S (x : u) := ball J x (δ x)
  obtain ⟨A, ha⟩ := hc.elim_finite_subcover S (fun _ => isOpen_ball)
    (fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball (pos _)⟩)
  have hs : ∀ a ∈ A, IsSector J (S a) := fun _ _ => .ball
  have e := Q.comp_cut_biUnion_eq_zero f hs (fun a _ => van a)
  rwa [hu.cover (.biUnion hs) ha, Q.univ, Category.comp_id] at e

lemma Tight.detects (h : Q.Tight) : Q.Detects X Set.univ := by
  obtain ⟨u, hc, hu⟩ := h
  exact (detects_compact hu hc).mono (Set.subset_univ _)

lemma Detects.off (hu : Q.Detects X u) (free : Q.FreeFrom X)
    (hi : i ∈ J) (hj : j ∈ J) (ne : i ≠ j) (a : ℝ) :
    Q.Detects X (u ∩ {x | x i - x j ≠ a}) := by
  intro f v
  apply free hi hj ne a
  intro ε pos
  have hs := IsSector.slab hi hj a ε
  apply (Q.comp_cut_compl_eq_zero_iff f hs).mp
  apply hu
  intro x hx
  by_cases hw : x i - x j ≠ a
  · obtain ⟨δ, dp, z⟩ := v x ⟨hx, hw⟩
    refine ⟨δ, dp, ?_⟩
    rw [Category.assoc, Q.commute hs.compl .ball, ← Category.assoc, z, Limits.zero_comp]
  · rw [not_ne_iff] at hw
    refine ⟨ε, pos, ?_⟩
    rw [Category.assoc, Q.comp_of_disjoint hs.compl .ball, Limits.comp_zero]
    exact Set.disjoint_left.mpr fun y ny hy => ny (by
      obtain ⟨l,r⟩ := abs_lt.mp (hy _ hi _ hj)
      show _ ∧ _
      constructor <;> linarith)

lemma Detects.decided (hu : Q.Detects X u) (free : Q.FreeFrom X)
    (hk : K ⊆ J) (hs : IsSector K s) :
    Q.Detects X (u ∩ {x | Decided K s x}) := by
  induction hs generalizing u with
  | empty => exact hu.mono fun x hx =>
      ⟨hx, 1, zero_lt_one, fun _ _ => Iff.rfl⟩
  | @le i j hi hj a =>
    by_cases e : i = j
    · exact hu.mono fun x hx =>
        ⟨hx, 1, zero_lt_one, fun _ _ => by simp [e]⟩
    · exact (hu.off free (hk hi) (hk hj) e a).mono fun x hx =>
        ⟨hx.1, decided_off hi hj hx.2⟩
  | compl _ ih =>
    exact (ih hu).mono fun x hx => ⟨hx.1, Decided.compl hx.2⟩
  | inter _ _ ih kh =>
    exact (kh (ih hu)).mono fun x hx => ⟨hx.1.1, Decided.inter hx.1.2 hx.2⟩

lemma Tight.decided (h : Q.Tight) (free : Q.FreeFrom X) (hk : K ⊆ J)
    (hs : IsSector K s) :
    Q.Detects X {x | Decided K s x} := by
  simpa using h.detects.decided free hk hs

variable (Q)

/-- An output near a given point only depends on the input near there
on the retained variables `K`. Sufficient test in applications: the
composite of `f` with restriction to a target clip (preserving windows
throughout the `δ`-ball) factors through restriction to a source clip
supported in that `ε`-ball. See `locality_test`. -/
def Local (K : Finset ι) (f : X ⟶ Y) : Prop :=
  ∀ x ε, 0 < ε → ∃ δ > 0,
    P.cut (ball K x ε) ≫ f ≫ Q.cut (ball J x δ) = f ≫ Q.cut (ball J x δ)

/-- Algebra for the sufficient test of locality. Use `b` = target restriction,
`c` = clip inverse on δ-ball. -/
lemma locality_test {U V : C} {f : X ⟶ Y} (a : X ⟶ U) (b : Y ⟶ V)
    (c : V ⟶ Y) (g : U ⟶ V)
    (hp : P.cut s ≫ a = a) (hq : b ≫ c = Q.cut t) (h : f ≫ b = a ≫ g) :
    P.cut s ≫ f ≫ Q.cut t = f ≫ Q.cut t := by
  rw [← hq, ← Category.assoc f, h, Category.assoc, ← Category.assoc, hp]

/-- A map-locality principle on retained variables. -/
lemma locality (tight : Q.Tight) (free : Q.FreeFrom X)
    (hi : K ⊆ I) (hj : K ⊆ J) {f : X ⟶ Y}
    (loc : P.Local Q K f) (hs : IsSector K s) :
    P.cut s ≫ f = f ≫ Q.cut s := by
  rw [← sub_eq_zero]
  apply tight.decided free hj hs
  rintro x ⟨ε, pos, w⟩
  obtain ⟨δ, dp, h⟩ := loc x ε pos
  let B := ball K x ε
  let D := ball J x (min δ ε)
  have sb : IsSector I B := IsSector.ball.mono hi
  have sd : IsSector J D := .ball
  have sub : D ⊆ B := ball_mono hj (min_le_right ..)
  have l : P.cut B ≫ f ≫ Q.cut D = f ≫ Q.cut D := by
    have r := congrArg (· ≫ Q.cut D) h
    simp only [Category.assoc, Q.comp_of_superset sd .ball
      (ball_mono Finset.Subset.rfl (min_le_left ..))] at r
    exact r
  refine ⟨min δ ε, lt_min dp pos, ?_⟩
  rw [Preadditive.sub_comp, sub_eq_zero, Category.assoc, Category.assoc]
  rw [← l, ← Category.assoc (P.cut s)]
  by_cases hx : x ∈ s
  · have e : B ⊆ s := fun _ hy => (w _ hy).mpr hx
    rw [P.comp_of_superset sb (hs.mono hi) e,
        Q.comp_of_superset sd (hs.mono hj) (sub.trans e), l]
  · have e : Disjoint s B :=
      Set.disjoint_left.mpr fun _ hy hb => hx ((w _ hb).mp hy)
    rw [P.comp_of_disjoint (hs.mono hi) sb e,
        Q.comp_of_disjoint (hs.mono hj) sd (e.mono_right sub),
        Limits.zero_comp, Limits.comp_zero]

variable {Q}

lemma tight_bounded (hu : Q.SupportedOn u) (r : ι)
    (h : ∀ i ∈ J, ∃ B, ∀ x ∈ u, |x i - x r| ≤ B) : Q.Tight := by
  classical
  let b (i : ι) := if hi : i ∈ J then (h i hi).choose else 0
  refine ⟨Set.univ.pi (fun i => Set.Icc (-(b i)) (b i)),
    isCompact_univ_pi fun _ => isCompact_Icc, ?_⟩
  intro s hs hd
  apply hu hs
  refine Set.disjoint_left.mpr ?_
  intro x xs xu
  let y (i : ι) := if i ∈ J then x i - x r else 0
  have e : ∀ i ∈ J, ∀ j ∈ J, x i - x j = y i - y j :=
    fun i hi j hj => by simp [y, hi, hj]
  apply Set.disjoint_left.mp hd ((hs.congr_mem e).mp xs)
  intro i _
  by_cases hi : i ∈ J
  · simpa only [b, y, hi, Set.mem_Icc, dite_true, ite_true] using
      abs_le.mp ((h i hi).choose_spec x xu)
  · simp [y, b, hi]

end SectorProj
end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer
