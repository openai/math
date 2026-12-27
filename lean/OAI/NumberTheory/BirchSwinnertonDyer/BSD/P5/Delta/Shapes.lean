module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Calendar
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Geometry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sector
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Awning
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Bounds


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P5.Delta
noncomputable section

open P3.Stars

variable {ι : Type}

/-- Setup for opening a good prime. All axes in a subset, a distinguished
spare axis `o`, period `l`, and a short-star width bound `span`. -/
structure Schedule (ι : Type) extends Calendar ι where
  axes : Set ι
  has : o ∈ axes
  another : ∃ i ∈ axes, i ≠ o
  span : ℝ
  roomy : 1 ≤ span
  margin : span ≤ l - 2 / 1000

def Schedule.regularAxes (k : Schedule ι) : Set ι := k.axes \ {k.o}

/-- A box. Pin duration on axis `i` is reference width + `d i`. Placement
always a member (to be specified separately). -/
structure Desk (k : Schedule ι) where
  face : Finset ι
  live : (face : Set ι) ⊆ k.axes
  has : k.o ∈ face
  d : ι → ℕ

namespace Desk

variable {k : Schedule ι} {B D E : Desk k}

structure Allows (B D : Desk k) : Prop where
  sub : B.face ⊆ D.face
  le ⦃i⦄ : i ∈ B.face → D.d i ≤ B.d i

/-- Activate and/or shorten. -/
instance : Preorder (Desk k) where
  le := Allows
  le_refl _ := ⟨Finset.Subset.rfl, fun _ _ => le_rfl⟩
  le_trans _ _ _ h h' := ⟨h.sub.trans h'.sub, fun _ hi => (h'.le (h.sub hi)).trans (h.le hi)⟩

/-- The restriction just activates critical pins. -/
structure Critical (B D : Desk k) : Prop where
  sub : B.face ⊆ D.face
  eq ⦃i⦄ : i ∈ B.face → B.d i = D.d i
  zero ⦃i⦄ : i ∈ D.face → i ∉ B.face → D.d i = 0

lemma Critical.le (h : B.Critical D) : B ≤ D :=
  ⟨h.sub, fun _ hi => (h.eq hi).symm.le⟩

lemma grow (B : Desk k) :
    ∃ D : Desk k, B.Critical D ∧ ∃ i ∈ D.face, i ≠ k.o := by
  classical
  obtain ⟨i, hi, ne⟩ := k.another
  let D : Desk k := {
    face := insert i B.face
    live := by simpa using Set.insert_subset_iff.mpr ⟨hi, B.live⟩
    has := Finset.mem_insert_of_mem B.has
    d j := if j ∈ B.face then B.d j else 0
  }
  exact ⟨D, ⟨Finset.subset_insert .., fun _ hj => (_root_.ite_eq_left hj).symm, fun _ _ h => _root_.ite_eq_right h⟩,
    i, Finset.mem_insert_self .., ne⟩

/-- Critical desk at o. -/
def reference (k : Schedule ι) : Desk k where
  face := {k.o}
  live := by simpa using k.has
  has := Finset.mem_singleton_self _
  d _ := 0

def deepen (B : Desk k) (n : ℕ) : Desk k :=
  { B with d i := max (B.d i) n }

lemma deepen_le (B : Desk k) (n : ℕ) : B.deepen n ≤ B :=
  ⟨Finset.Subset.rfl, fun _ _ => le_max_left ..⟩

end Desk

/-- A pinned star. `n` represents a prefix of depth n+1 at the root. -/
structure Venue (k : Schedule ι) extends Aster ι Unit where
  live : (face : Set ι) ⊆ k.axes
  n : ℕ

namespace Venue

variable {k : Schedule ι}

def repin (S : Venue k) (n : ℕ) : Venue k := { S with n }

def Short (S : Venue k) : Prop := ∀ i, S.Leaf i → ShortWind k.span (S.wind i)

/-- Root shrink, even on long stars. -/
structure Shrink (S T : Venue k) : Prop where
  root : S.root = T.root
  face : S.face = T.face
  wind (i) : S.Leaf i → T.wind i ≤ S.wind i
  n : S.n = T.n

lemma Shrink.le {S T : Venue k} (h : S.Shrink T) : S.toAster ≤ T.toAster :=
  Aster.le_root h.face.subset h.root h.wind

/-- Change of venue (without condition on depths). -/
structure Turn (S T : Venue k) : Prop where
  source : S.Short
  target : T.Short
  kin : k.o ∈ S.face ↔ k.o ∈ T.face
  le : S.toAster ≤ T.toAster

lemma Turn.sub {S T : Venue k} (h : S.Turn T) : S.face ⊆ T.face :=
  h.le.1

variable [DecidableEq ι]

/-- A desk can project to a venue if it has the right face
and is deep enough. -/
structure Ready (B : Desk k) (S : Venue k) (threshold : ℕ) : Prop where
  face : B.face = k.active S.face
  high ⦃i⦄ : i ∈ S.face → threshold ≤ B.d i

lemma Ready.root {B : Desk k} {S : Venue k} {n} (h : Ready B S n) :
    S.root ∈ B.face := by
  rw [h.face]; exact k.active_sub S.root_mem

lemma ready_deepen {B : Desk k} {S : Venue k} (h : B.face = k.active S.face)
    {m n} (e : m ≤ n) : Ready (B.deepen n) S m :=
  ⟨h, fun _ _ => e.trans (le_max_right ..)⟩

lemma exists_ready (S : Venue k) (n) : ∃ B : Desk k, Ready B S n := by
  exact ⟨⟨_, fun _ hi => (k.active_iff.mp hi).elim
    (fun e => e.symm ▸ k.has) (fun h => S.live h), k.active_o, fun _ => n⟩, rfl,
    fun _ _ => le_rfl⟩

/-- Venue thick enough to see this desk on the given event.
`R` bounds the absolute value of lifted times on which we rely;
`N` is the sufficient thickness threshold at `R`. -/
structure Heavy (S : Venue k) (B : Desk k) (U : Set k.Sky) (R : ℝ) (N : ℕ) : Prop where
  face : B.face = k.active S.face
  crit : k.o ∉ S.face → B.d k.o = 0
  pin : N ≤ S.n
  thick (r) : r ∈ U → ∀ i, S.Leaf i →
    ∃ t : ℝ, |t| ≤ R ∧ (∃ h : ℤ, t = (r i : ℝ) - r S.root + h * k.l) ∧ N < S.wind i () t

lemma Heavy.root {S : Venue k} {B : Desk k} {U R N} (h : S.Heavy B U R N) :
    S.root ∈ B.face := by
  rw [h.face]; exact k.active_sub S.root_mem

end Venue

namespace Calendar

variable {k : Calendar ι} {I J : Finset ι} {U V : Set k.Sky}

/-- An event on the indicated coordinates. -/
structure On (k : Calendar ι) (I : Finset ι) (U : Set k.Sky) : Prop where
  meas : MeasurableSet U
  iff ⦃r s : k.Sky⦄ : (∀ i ∈ I, r i = s i) → (r ∈ U ↔ s ∈ U)

lemma On.mono (h : k.On I U) (e : I ⊆ J) : k.On J U :=
  ⟨h.meas, fun _ _ f => h.iff (fun _ hi => f _ (e hi))⟩

lemma On.inter (h : k.On I U) (g : k.On I V) : k.On I (U ∩ V) :=
  ⟨h.meas.inter g.meas, fun _ _ f => and_congr (h.iff f) (g.iff f)⟩

lemma On.compl (h : k.On I U) : k.On I Uᶜ :=
  ⟨h.meas.compl, fun _ _ f => not_congr (h.iff f)⟩

lemma On.univ : k.On I Set.univ := ⟨.univ, fun _ _ _ => Iff.rfl⟩

lemma On.empty : k.On I ∅ := ⟨.empty, fun _ _ _ => Iff.rfl⟩

lemma on_theta (k : Calendar ι) (ho : k.o ∈ I) {i : ι} (hi : i ∈ I)
    {s : Set ℝ} (hs : MeasurableSet s) : k.On I (k.theta i ⁻¹' s) := by
  refine ⟨k.measurable_theta i hs, fun _ _ f => ?_⟩
  simp only [Set.mem_preimage, k.theta_congr (f _ ho) (f _ hi)]

lemma on_offset (k : Calendar ι) (ho : k.o ∈ I) {i : ι} (hi : i ∈ I)
    (m : ℤ) : k.On I {r | k.offset i r = m} := by
  refine ⟨measurableSet_eq_fun (k.measurable_offset i) measurable_const, fun _ _ f => ?_⟩
  simp only [_root_.Set.mem_ofPred, k.offset_congr (f _ ho) (f _ hi)]

variable [DecidableEq ι]

lemma active_of_mem (k : Calendar ι) (ho : k.o ∈ I) : k.active I = I :=
  Finset.insert_eq_of_mem ho

lemma on_region (k : Calendar ι) (c : k.Cell I) : k.On (k.active I) (k.region c) := by
  refine ⟨k.measurable_region c, fun _ _ f => ?_⟩
  simp only [region, _root_.Set.mem_ofPred, k.cell_congr f]

lemma on_region' (k : Calendar ι) (ho : k.o ∈ I) (c : k.Cell I) : k.On I (k.region c) :=
  (k.on_region c).mono (k.active_of_mem ho).subset

end Calendar

end
end BSD.P5.Delta

/-!
## Lifts on a short star

Each star supported on matches; at most one lift relative to center on
each small cell; spoke sectors give measurable relative events.
-/

namespace BSD.P5.Delta
noncomputable section

open P3.Stars P4

variable {ι : Type}
namespace Schedule

variable {k : Schedule ι} {A B : Aster ι Unit} {m n : ι → ℤ} {r s : k.Sky}

/-- The winding along all spokes given by lifted times is a match. -/
def Meets (k : Schedule ι) (A : Aster ι Unit) (m : ι → ℤ) (r : k.Sky) : Prop :=
  ∀ i, A.Leaf i → 0 < A.wind i () (k.time m r i - k.time m r A.root)

def matchesOf (k : Schedule ι) (A : Aster ι Unit) : Set k.Sky :=
  {r | ∃ m, k.Meets A m r}

lemma Meets.mask (h : k.Meets B m r) : ∃ x ∈ B.mask, x.t = k.time m r := by
  open Filter Topology in
  have : ∀ᶠ a : ℝ in 𝓝[>] 0, (⟨k.time m r, fun _ => a, fun _ => ()⟩ : Box ι Unit) ∈ B.mask := by
    let t := k.time m r
    have b : ∀ᶠ a : ℝ in 𝓝 0, ∀ i ∈ B.face, i ≠ B.root →
        a + Real.exp (t B.root - t i) * a < B.wind i () (t i - t B.root) := by
      rw [eventually_all_finset]
      intro i hi
      rw [eventually_imp_distrib_left]
      intro ne
      exact (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simpa using h i ⟨hi, ne⟩)
    filter_upwards [self_mem_nhdsWithin, b.filter_mono nhdsWithin_le_nhds] with a ha g
    exact ⟨fun _ _ => ha, fun i hi => g i hi.1 hi.2⟩
  obtain ⟨a, ha⟩ := this.exists
  exact ⟨_,ha,rfl⟩

lemma Meets.of_le (h : k.Meets B m r) (e : A ≤ B) : k.Meets A m r := by
  obtain ⟨x,hx,tx⟩ := h.mask
  intro i hi
  rw [← tx]
  exact Aster.wind_pos_of_mem (e.2 hx) hi

lemma mem_matchesOf_iff :
    r ∈ k.matchesOf A ↔
      ∀ i, A.Leaf i → ∃ h : ℤ, 0 < A.wind i () ((r i : ℝ) - r A.root + h * k.l) := by
  classical
  constructor
  · rintro ⟨m, hm⟩ i hi
    exact ⟨_, k.sub_time_abs m r i A.root ▸ hm i hi⟩
  intro h
  choose! z hz using h
  let m : ι → ℤ := fun i => if i = A.root then 0 else z i - k.offset i r + k.offset A.root r
  refine ⟨m, fun i hi => ?_⟩
  have : k.winding m r i A.root = z i := by
    simp only [Calendar.winding, m, _root_.ite_eq_right hi.2, ↓reduceIte]; omega
  rw [k.sub_time_abs, this]
  exact hz i hi

abbrev Short (k : Schedule ι) (A : Aster ι Unit) : Prop :=
  ∀ i, A.Leaf i → ShortWind k.span (A.wind i)

/-- All matches on this event use this lift modulo simultaneous translation.
This includes empty cells. -/
def Reads (k : Schedule ι) (A : Aster ι Unit) (U : Set k.Sky) (m : ι → ℤ) : Prop :=
  ∀ ⦃r n⦄, r ∈ U → k.Meets A n r →
    ∀ ⦃i⦄, i ∈ A.face → n i - n A.root = m i - m A.root

variable {c : k.Cell A.face}

lemma Short.reads (hs : k.Short A) (hr : r ∈ k.region c) (h : k.Meets A m r) :
    k.Reads A (k.region c) m := by
  classical
  intro s n he g i hi
  by_cases root : i = A.root
  · simp [root]
  apply k.unique_time he hr (k.active_sub hi) (k.active_sub A.root_mem)
  obtain ⟨a,b,lt,pos⟩ := hs i ⟨hi, root⟩
  obtain ⟨ha,hb⟩ := pos () _ (h i ⟨hi, root⟩)
  obtain ⟨ga,gb⟩ := pos () _ (g i ⟨hi, root⟩)
  rw [abs_le]; constructor <;> linarith [k.margin]

/-- There is at least one match on this event. -/
def Hits (k : Schedule ι) (A : Aster ι Unit) (U : Set k.Sky) : Prop :=
  ∃ r ∈ U, r ∈ k.matchesOf A

variable {U : Set k.Sky}

lemma Reads.meets (hm : k.Reads A U m) (hr : r ∈ U) (h : r ∈ k.matchesOf A) :
    k.Meets A m r := by
  obtain ⟨n,g⟩ := h
  intro i hi
  have e : k.time m r i - k.time m r A.root = k.time n r i - k.time n r A.root := by
    rw [k.sub_time, k.sub_time, hm hr g hi.1]
  exact e.symm ▸ g i hi

lemma Reads.uniq (hm : k.Reads A U m) (hn : k.Reads A U n) (hh : k.Hits A U)
    {i} (hi : i ∈ A.face) : n i - n A.root = m i - m A.root := by
  obtain ⟨_,hr,h⟩ := hh
  exact hm hr (hn.meets hr h) hi

lemma Reads.diff (hm : k.Reads A U m) (hr : r ∈ U) (h : k.Meets A n r)
    {i j} (hi : i ∈ A.face) (hj : j ∈ A.face) : n i - n j = m i - m j := by
  have := hm hr h hi; have := hm hr h hj; omega

/-- Representative lift on a cell, on cells where it is unique up to translation. -/
def liftOf (k : Schedule ι) (A : Aster ι Unit) (c : k.Cell A.face) : ι → ℤ :=
  Classical.epsilon (k.Reads A (k.region c))

lemma Short.reads_lift (hs : k.Short A) (c : k.Cell A.face) :
    k.Reads A (k.region c) (k.liftOf A c) := by
  by_cases hh : k.Hits A (k.region c)
  · apply Classical.epsilon_spec
    obtain ⟨r, hr, m, h⟩ := hh
    exact ⟨m, hs.reads hr h⟩
  · exact fun r n hr g => False.elim (hh ⟨r, hr, n, g⟩)

/-- Selected lifted time at each phase. -/
def selected (k : Schedule ι) (A : Aster ι Unit) (r : k.Sky) : ι → ℝ :=
  k.time (k.liftOf A (k.cell A.face r)) r

lemma selected_diff (hs : k.Short A) (h : k.Meets A m r)
    {i j} (hi : i ∈ A.face) (hj : j ∈ A.face) :
    k.selected A r i - k.selected A r j = k.time m r i - k.time m r j := by
  rw [selected, k.sub_time, k.sub_time, (hs.reads_lift _).diff rfl h hi hj]

lemma measurable_selected (i : ι) :
    Measurable (fun r => k.selected A r i) := by
  intro s hs
  have e : (fun r => k.selected A r i) ⁻¹' s =
      ⋃ c, k.region c ∩ (fun r => k.time (k.liftOf A c) r i) ⁻¹' s := by
    ext r; simp [Calendar.region, selected]
  rw [e]
  exact .iUnion fun c => (k.measurable_region c).inter (k.measurable_time _ i hs)

variable {σ : Set (ι → ℝ)}

lemma selected_mem (hs : k.Short A) (h : k.Meets A m r) (g : IsSector A.face σ) :
    k.selected A r ∈ σ ↔ k.time m r ∈ σ :=
  g.congr_mem (fun _ hi _ hj => selected_diff hs h hi hj)

lemma measurable_preimage_selected (k : Schedule ι) (g : IsSector A.face σ) :
    MeasurableSet (k.selected A ⁻¹' σ) := by
  induction g with
  | le => exact measurableSet_le ((measurable_selected _).sub (measurable_selected _)) measurable_const
  | empty => exact .empty
  | inter _ _ hi hj => exact hi.inter hj
  | compl _ hi => exact hi.compl

lemma on_selected [DecidableEq ι] (k : Schedule ι) (g : IsSector A.face σ) :
    k.On (k.active A.face) (k.selected A ⁻¹' σ) := by
  refine ⟨measurable_preimage_selected k g, fun r s e => g.congr_mem (fun i hi j hj => ?_)⟩
  rw [selected, selected, k.sub_time, k.sub_time, k.cell_congr e,
    k.theta_congr (e _ k.active_o) (e _ (k.active_sub hi)),
    k.theta_congr (e _ k.active_o) (e _ (k.active_sub hj))]

end Schedule

end
end BSD.P5.Delta

/-!
## Large and small bumps covering lifted cells

On a cell and lift, a small bump of sufficient height yields redundancy
for any box stage; all phases in the cell match. Conversely finitely many
stars of small spans meeting the same cell with this lift are dominated
by one short star. Quantified as eventual domination by a large bump.
-/

namespace BSD.P5.Delta
noncomputable section

open P3.Stars Filter

variable {ι : Type}

def Tiny (A : Aster ι Unit) : Prop :=
  ∀ i, A.Leaf i → ShortWind (1/20) (A.wind i)

lemma Tiny.short {A : Aster ι Unit} (h : Tiny A) (k : Schedule ι) : k.Short A :=
  fun i hi => (h i hi).mono ((by norm_num : (1:ℝ)/20 ≤ 1).trans k.roomy)

/-- Data for a bump about a lifted cell. -/
structure Slope (k : Schedule ι) where
  face : Finset ι
  live : (face : Set ι) ⊆ k.axes
  c : k.Cell face
  m : ι → ℤ
  i : ι
  mem : i ∈ face

namespace Slope

def radius (big : Bool) : ℝ := if big then 1/4 else 1/100

lemma lower (big) : 1/100 ≤ radius big := by cases big <;> norm_num [radius]

def mountain (big : Bool) (t : ℝ) (n : ℕ) : Awning where
  lo := t - radius big
  hi := t + radius big
  height := n+1
  lt := by linarith [lower big]
  pos := by positivity
  rim := 1/100
  rim_pos := by norm_num

lemma high (big : Bool) {x t : ℝ} (n) (h : |x - t| ≤ radius big) :
    (mountain big t n).window x = n+1 :=
  (mountain big t n).core (by
    rw [abs_le] at h
    change t - _ ≤ x ∧ x ≤ t + _
    constructor <;> linarith)

variable [DecidableEq ι] {k : Schedule ι} (x : Slope k)

abbrev diff (j : ι) := k.center x.c x.m j - k.center x.c x.m x.i

def hill (big : Bool) (n : ℕ) : Aster ι Unit where
  face := x.face
  root := x.i
  root_mem := x.mem
  wind j := if j ∈ x.face then (fun _ => (mountain big (x.diff j) n).window) else (fun _ => 0)

def venue (big : Bool) (n : ℕ) (depth : ℕ) : Venue k :=
  ⟨x.hill big n, x.live, depth⟩

lemma hill_wind (big n) {j} (h : j ∈ x.face) :
    (x.hill big n).wind j = fun _ => (mountain big (x.diff j) n).window :=
  _root_.ite_eq_left h

lemma hill_zero (big n) {j} (h : j ∉ x.face) :
    (x.hill big n).wind j = fun _ => 0 :=
  _root_.ite_eq_right h

lemma tiny (n) : Tiny (x.hill false n) := by
  intro j h
  rw [x.hill_wind _ _ h.1]
  exact (mountain false _ n).short _ (by
    change (_ + 1/100) - (_ - 1/100) + 2 * (1/100) < 1/20
    linarith)

lemma short (big n) : k.Short (x.hill big n) := by
  cases big
  · exact (x.tiny n).short k
  intro j h
  rw [x.hill_wind _ _ h.1]
  exact (mountain true _ n).short _ (by
    change (_ + 1/4) - (_ - 1/4) + 2 * (1/100) < k.span
    linarith [k.roomy])

lemma height (big n) {r} (hr : r ∈ k.region x.c) {j} (hj : j ∈ x.face) :
    (x.hill big n).wind j () (k.time x.m r j - k.time x.m r x.i) = n+1 := by
  rw [x.hill_wind _ _ hj]
  exact high big n ((k.sub_time_close hr (k.active_sub hj) (k.active_sub x.mem) x.m).le.trans
    (le_trans (by norm_num) (lower big)))

lemma meets (big n) {r} (hr : r ∈ k.region x.c) :
    k.Meets (x.hill big n) x.m r :=
  fun _ hj => lt_of_lt_of_eq (by positivity) (x.height big n hr hj.1).symm

lemma reads (big n) : k.Reads (x.hill big n) (k.region x.c) x.m :=
  fun _ _ hr => (x.short big n).reads hr (x.meets big n hr) hr

lemma bound : ∃ R : ℝ, ∀ j ∈ x.face, ∀ r ∈ k.region x.c,
    |k.time x.m r j - k.time x.m r x.i| ≤ R := by
  obtain ⟨C,hC⟩ := (x.face.finite_toSet.image (fun j => |x.diff j|)).bddAbove
  refine ⟨1/1000 + C, fun j hj r hr => ?_⟩
  have h := k.sub_time_close hr (k.active_sub hj) (k.active_sub x.mem) x.m
  rw [← sub_add_cancel (k.time x.m r j - _) (x.diff j)]
  exact (abs_add_le ..).trans (add_le_add h.le (hC ⟨j,hj,rfl⟩))

lemma exists_heavy (big : Bool) (B : Desk k) (e : B.face = k.active x.face)
    (ho : k.o ∉ x.face → B.d k.o = 0) (w : ℝ → ℕ) :
    ∃ R n, (x.venue big n n).Heavy B (k.region x.c) R (w R) := by
  obtain ⟨R,hR⟩ := x.bound
  refine ⟨R, w R, e, ho, le_rfl, fun r hr j hj => ⟨_, hR j hj.1 r hr,
    ⟨_, k.sub_time_abs ..⟩, ?_⟩⟩
  exact lt_of_lt_of_eq (lt_add_one _) (x.height big _ hr hj.1).symm

lemma eventually_le_of_meets (A : Aster ι Unit) (e : x.face ⊆ A.face) (h : Tiny A)
    {r} (hr : r ∈ k.region x.c) (hm : k.Meets A x.m r) :
    ∀ᶠ n in atTop, x.hill true n ≤ A := by
  obtain ⟨y,hy,ty⟩ := hm.mask
  have hv : (⟨Set.univ, Palette.mono _⟩ : Base ι Unit).Valid A :=
    ⟨Set.subset_univ _, fun j => ⟨A.wind j (), rfl⟩⟩
  obtain ⟨R,bnd⟩ := hv.eventually_bounded.exists
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (R + Real.exp R * R))]
    with n hn
  refine ⟨e, fun b hb => ⟨Box.Pos.sub hb.1 e, fun j hj => ?_⟩⟩
  have w := A.fine (by norm_num) h b hb y hy j (e hj.1) x.i (e x.mem)
  rw [ty] at w
  have close : |(b.t j - b.t x.i) - x.diff j| ≤ radius true :=
    (abs_sub_le ..).trans ((add_lt_add w
      (k.sub_time_close hr (k.active_sub hj.1) (k.active_sub x.mem) x.m)).le.trans
      (by norm_num [radius]))
  rw [x.hill_wind _ _ hj.1]
  change b.a j + Real.exp (b.t x.i - b.t j) * b.a x.i < (mountain _ _ _).window (b.t j - b.t x.i)
  rw [high _ _ close]
  obtain ⟨tight,low⟩ := bnd b hb
  have delay := (abs_le.mp (tight _ (e x.mem) _ (e hj.1))).2
  refine lt_of_le_of_lt (le_trans ?_ hn) (lt_add_one _)
  exact add_le_add (low _ (e hj.1) _ (e x.mem) hj.2)
    (mul_le_mul (Real.exp_le_exp.mpr delay) (low _ (e x.mem) _ (e hj.1) hj.2.symm)
      (hb.1 _ (e x.mem)).le (Real.exp_pos _).le)

lemma eventually_le (A : Aster ι Unit) (e : x.face ⊆ A.face) (h : Tiny A)
    (hm : k.Reads A (k.region x.c) x.m) (hh : k.Hits A (k.region x.c)) :
    ∀ᶠ n in atTop, x.hill true n ≤ A := by
  obtain ⟨r,hr,hg⟩ := hh
  exact x.eventually_le_of_meets A e h hr (hm.meets hr hg)

end Slope

end
end BSD.P5.Delta

end OAI.NumberTheory.BirchSwinnertonDyer
