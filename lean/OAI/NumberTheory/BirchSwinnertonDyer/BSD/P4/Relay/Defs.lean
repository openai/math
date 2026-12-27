module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sector
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.CubeFunctor
public import Mathlib.Data.Finset.Range
public import Mathlib.Algebra.Order.Sub.Basic


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.P4.Relay

abbrev Face := Finset ℕ
abbrev Times := ℕ → ℝ

/-- The face `[n]` (`0`-based indices). -/
def initial (n : ℤ) : Face := Finset.range n.toNat

@[simp] lemma mem_initial {n : ℤ} {i : ℕ} : i ∈ initial n ↔ (i : ℤ) < n := by
  simp only [initial, Finset.mem_range]; omega

@[simp] lemma initial_card (n : ℤ) : (initial n).card = n.toNat := Finset.card_range _


open SharedCat
variable {i j k r : ℕ} {I J K L : Face} {t u v : Times}

lemma initial_mono : Monotone initial := by
  intro n m le _ hi
  exact mem_initial.mpr ((mem_initial.mp hi).trans_le le)

/-- Add a vertex past the end. -/
lemma initial_add (i : ℕ) : Adds i (initial i) (initial (i+1)) where
  notMem := by simp
  mem_iff := by simp only [mem_initial]; omega

lemma initial_empty {n : ℤ} (h : n ≤ 0) : initial n = ∅ := by
  simp [initial, Int.toNat_of_nonpos h]

/-- Removal window and horizon, all specified in time units. -/
structure Scale where
  lo : ℝ
  hi : ℝ
  horizon : ℝ
  pos : 0 < lo
  lo_le_hi : lo ≤ hi
  hi_le : hi ≤ horizon

lemma Scale.lo_le (b : Scale) : b.lo ≤ b.horizon := b.lo_le_hi.trans b.hi_le
lemma Scale.horizon_pos (b : Scale) : 0 < b.horizon := b.pos.trans_le b.lo_le

/-- Face with distinguished root, indexing its chamber. -/
@[ext] structure Room where
  I : Face
  r : ℕ
  mem : r ∈ I

/-- Root ordering at given times, weak inequality with ties by vertex order. -/
def earlier (t : Times) (i j : ℕ) : Prop :=
  t i < t j ∨ (t i = t j ∧ i ≤ j)

@[refl] lemma earlier.refl (t : Times) (i : ℕ) : earlier t i i :=
  .inr ⟨rfl, le_rfl⟩

lemma earlier.le (h : earlier t i j) : t i ≤ t j :=
  h.elim (fun e => e.le) (fun e => e.1.le)


lemma earlier.trans (h : earlier t i j) (h' : earlier t j k) : earlier t i k := by
  rcases h with h | ⟨eq, le⟩
  · exact .inl (h.trans_le h'.le)
  rcases h' with h' | ⟨eq', le'⟩
  · exact .inl (eq.trans_lt h')
  · exact .inr ⟨eq.trans eq', le.trans le'⟩

lemma earlier.antisymm (h : earlier t i j) (h' : earlier t j i) : i = j := by
  have eq := h.le.antisymm h'.le
  exact (h.resolve_left (not_lt_of_ge eq.ge)).2.antisymm
    (h'.resolve_left (not_lt_of_ge eq.le)).2

lemma earlier.total (t : Times) (i j : ℕ) : earlier t i j ∨ earlier t j i := by
  rcases lt_trichotomy (t i) (t j) with lt | eq | gt
  · exact .inl (.inl lt)
  · exact (le_total i j).imp (fun le => .inr ⟨eq, le⟩) (fun le => .inr ⟨eq.symm, le⟩)
  · exact .inr (.inl gt)

lemma earlier_iff_le (h : i ≤ j) : earlier t i j ↔ t i ≤ t j :=
  ⟨earlier.le, fun e => e.lt_or_eq.imp id (fun eq => ⟨eq, h⟩)⟩

lemma earlier_iff_lt (h : j < i) : earlier t i j ↔ t i < t j :=
  ⟨fun e => e.resolve_right (fun ⟨_, le⟩ => not_le_of_gt h le), Or.inl⟩

lemma sector_earlier (hi : i ∈ I) (hj : j ∈ I) : IsSector I {t | earlier t i j} := by
  rcases le_or_gt i j with le|gt
  · simpa only [earlier_iff_le le, sub_nonpos] using IsSector.le hi hj 0
  · simpa only [earlier_iff_lt gt, sub_neg] using IsSector.lt hi hj 0

/-- Chamber times (irrespective of any horizon). -/
def chamber (I : Face) (r : ℕ) : Set Times :=
  {t | r ∈ I ∧ ∀ i ∈ I, earlier t r i}

lemma sector_chamber (I : Face) (r : ℕ) : IsSector I (chamber I r) := by
  by_cases h : r ∈ I
  · rw [show chamber I r = ⋂ i ∈ I, {t | earlier t r i} by ext; simp [chamber, h]]
    exact .biInter fun _ hi => sector_earlier h hi
  · rw [show chamber I r = ∅ by ext; simp [chamber, h]]
    exact .empty

lemma chamber_unique (h : t ∈ chamber I i) (h' : t ∈ chamber I j) : i = j :=
  (h.2 j h'.1).antisymm (h'.2 i h.1)

lemma chamber_restrict (h : t ∈ chamber J i) (sub : I ⊆ J) (hi : i ∈ I) :
    t ∈ chamber I i :=
  ⟨hi, fun _ hj => h.2 _ (sub hj)⟩


lemma chamber_add (h : t ∈ chamber I i) (e : Adds j I J) (h' : earlier t i j) :
    t ∈ chamber J i :=
  ⟨e.subset h.1, fun _ hk =>
    (e.mem_iff.mp hk).elim (fun eq => eq.symm ▸ h') (h.2 _)⟩

lemma chamber_add' (h : t ∈ chamber I i) (e : Adds j I J) (h' : earlier t j i) :
    t ∈ chamber J j := by
  refine ⟨e.mem, fun _ hk => ?_⟩
  rcases e.mem_iff.mp hk with rfl|hk
  · exact .refl ..
  · exact h'.trans (h.2 _ hk)

lemma chamber_exists (h : I.Nonempty) (t : Times) : ∃ i, t ∈ chamber I i := by
  induction I using Finset.induction_on with
  | empty => simp at h
  | @insert j I hj ih =>
    by_cases ne : I.Nonempty
    · obtain ⟨i, hi⟩ := ih ne
      rcases earlier.total t i j with le | ge
      · exact ⟨i, chamber_add hi (.of_notMem hj) le⟩
      · exact ⟨j, chamber_add' hi (.of_notMem hj) ge⟩
    · refine ⟨j, Finset.mem_insert_self .., fun _ hk => ?_⟩
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact .refl ..
      · exact (ne ⟨_, hk⟩).elim


lemma chamber_on_add (e : Adds j I J) (hi : i ∈ I) :
    chamber J i = chamber I i \ chamber J j := by
  ext t
  constructor
  · exact fun h => ⟨chamber_restrict h e.subset hi, fun h' =>
      e.notMem ((chamber_unique h h') ▸ hi)⟩
  · rintro ⟨h, h'⟩
    exact chamber_add h e ((earlier.total _ _ _).resolve_right
      (fun le => h' (chamber_add' h e le)))

lemma chamber_disjoint (hne : i ≠ j) : Disjoint (chamber I i) (chamber I j) :=
  Set.disjoint_left.mpr fun _ hi hj => hne (chamber_unique hi hj)

/-- Times in a common horizon. -/
def spanCut (I : Face) (H : ℝ) : Set Times :=
  {t | ∀ i ∈ I, ∀ j ∈ I, t i - t j ≤ H}

lemma sector_spanCut (I : Face) (H : ℝ) : IsSector I (spanCut I H) := by
  rw [show spanCut I H = ⋂ i ∈ I, ⋂ j ∈ I, {t | t i - t j ≤ H} by ext; simp [spanCut]]
  exact .biInter fun _ hi => .biInter fun _ hj => .le hi hj H

variable {H H' : ℝ}

lemma spanCut_restrict (sub : I ⊆ J) : spanCut J H ⊆ spanCut I H :=
  fun _ h _ hi _ hj => h _ (sub hi) _ (sub hj)

lemma spanCut_mono (le : H ≤ H') : spanCut I H ⊆ spanCut I H' :=
  fun _ h _ hi _ hj => (h _ hi _ hj).trans le


lemma spanCut_chamber (h : t ∈ chamber I r) :
    t ∈ spanCut I H ↔ ∀ i ∈ I, t i - t r ≤ H :=
  ⟨fun h' _ hi => h' _ hi _ h.1,
    fun h' _ hi _ hj => (sub_le_sub_left (h.2 _ hj).le _).trans (h' _ hi)⟩

lemma spanCut_add (e : Adds j I J) (h : t ∈ chamber J r) (hr : r ∈ I)
    (le : t j - t r ≤ H) : t ∈ spanCut J H ↔ t ∈ spanCut I H := by
  refine ⟨fun h' => spanCut_restrict e.subset h', fun h' => (spanCut_chamber h).mpr ?_⟩
  intro i hi
  rcases e.mem_iff.mp hi with rfl | hi
  · exact le
  · exact h' i hi r hr

def Room.region (c : Room) (b : Scale) : Set Times :=
  chamber c.I c.r ∩ spanCut c.I b.horizon

lemma Room.sector_region (c : Room) (b : Scale) : IsSector c.I (c.region b) :=
  (sector_chamber ..).inter (sector_spanCut ..)

/-! ## Relay packets -/

variable {C : Type*} [Category* C] [Preadditive C]

variable (C) in
/-- Raw operations; `proj` does already include its Boolean laws. -/
structure Ops where
  X : Face → C
  proj : ∀ I, PartialSectorProj I (X I)
  ins : ∀ {j I J}, Adds j I J → (X I ⟶ X J)
  rm : ∀ {j I J}, Adds j I J → (X J ⟶ X I)


namespace Ops
variable (R : Ops C)

abbrev cut (I : Face) := (R.proj I).cut
abbrev unit (I : Face) := R.cut I Set.univ
abbrev root (I : Face) (r : ℕ) := R.cut I (chamber I r)

/-- Leaf insertion `e_j`. -/
def leaf (e : Adds j I J) : R.X I ⟶ R.X J :=
  R.ins e ≫ R.cut J (chamber J j)ᶜ

def swap (e : Adds j I J) : R.X I ⟶ R.X J :=
  R.ins e ≫ R.root J j

end Ops

variable (C) in
/-- Algebraic data of a relay, before imposing horizon or minimum delay.
Removal `rm` is packaged over the whole face (the leaf retraction on each
chamber, with zero on the chamber where the removed vertex is root). -/
structure Packet extends Ops C where
  void : toOps.unit ∅ = 0
  unit_ins : ∀ {j I J} (e : Adds j I J), toOps.unit I ≫ ins e = ins e
  unit_rm : ∀ {j I J} (e : Adds j I J), toOps.unit J ≫ rm e = rm e
  cut_ins : ∀ {j I J s} (e : Adds j I J), IsSector I s →
    toOps.cut I s ≫ ins e = ins e ≫ toOps.cut J s
  cut_rm : ∀ {j I J s} (e : Adds j I J), IsSector I s →
    toOps.cut J s ≫ rm e = rm e ≫ toOps.cut I s
  root_rm_zero : ∀ {j I J} (e : Adds j I J), toOps.root J j ≫ rm e = 0
  retract : ∀ {j I J} (e : Adds j I J), toOps.leaf e ≫ rm e = toOps.unit I

  ins_ins : ∀ {i j I J K L} (e : Adds i I J) (e' : Adds j J L)
    (f : Adds j I K) (f' : Adds i K L),
    ins e ≫ ins e' = ins f ≫ ins f'
  rm_rm : ∀ {i j I J K L} (e : Adds i I J) (e' : Adds j J L)
    (f : Adds j I K) (f' : Adds i K L),
    rm e' ≫ rm e = rm f' ≫ rm f
  leaf_rm : ∀ {i j I J K L} (e : Adds i I J) (e' : Adds j J L)
    (f : Adds j I K) (f' : Adds i K L),
    toOps.leaf e' ≫ rm f' = rm e ≫ toOps.leaf f

namespace Packet

attribute [reassoc] unit_ins unit_rm cut_ins cut_rm root_rm_zero retract ins_ins rm_rm leaf_rm

/-- Unital packet. -/
def Full (R : Packet C) : Prop := ∀ I, R.unit I = 𝟙 (R.X I)

/-- Removal supported in this offset interval. -/
def Window (R : Packet C) (lo hi : ℝ) : Prop :=
  ∀ {j I J r} (e : Adds j I J), r ∈ I →
    R.root J r ≫ R.cut J {t | t j - t r ∈ Set.Icc lo hi} ≫ R.rm e =
      R.root J r ≫ R.rm e

/-- On every face, action supported on times of span ≤ H. -/
def Horizon (R : Packet C) (H : ℝ) : Prop :=
  ∀ I, R.cut I (spanCut I H) = R.unit I

structure FitsRange (R : Packet C) (b : Scale) : Prop where
  window : R.Window b.lo b.hi
  horizon : R.Horizon b.horizon

/-- Packet morphism. No requirement of killing inactive summands. -/
structure Map (R R' : Packet C) where
  f : ∀ I, R.X I ⟶ R'.X I
  cut_f : ∀ {I s}, IsSector I s → R.cut I s ≫ f I = f I ≫ R'.cut I s
  ins_f : ∀ {j I J} (e : Adds j I J), R.ins e ≫ f J = f I ≫ R'.ins e
  rm_f : ∀ {j I J} (e : Adds j I J), R.rm e ≫ f I = f J ≫ R'.rm e

attribute [reassoc] Map.cut_f Map.ins_f Map.rm_f


/-- Cube functor from the insertion arrows (at full support, this is the diagram
on which we consider the face complex). -/
@[instance_reducible] def inserts (R : Packet C) : CubeInserts R.X where
  map e := R.ins e
  square := R.ins_ins

@[instance_reducible] noncomputable def cube (R : Packet C) : Face ⥤ C :=
  R.inserts.functor

lemma cube_map (R : Packet C) (e : Adds j I J) : R.cube.map e.hom = R.ins e :=
  R.inserts.functor_map e

@[instance_reducible] noncomputable def Map.cube {R R' : Packet C} (f : Map R R') :
    R.cube ⟶ R'.cube where
  app I := f.f I
  naturality _ _ h :=
    CubeInserts.naturality (F := R.cube) (G := R'.cube) f.f
      (fun e => by rw [cube_map, cube_map]; exact f.ins_f e) h

end Packet
end BSD.P4.Relay

end OAI.NumberTheory.BirchSwinnertonDyer
