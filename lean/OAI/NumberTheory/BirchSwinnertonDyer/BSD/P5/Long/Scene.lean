module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Long.Turns

/-!
# The probe floor

Scene for the key calculation. Two levels of binning in the
time range where root switches continue.

* 3000 pages. Resets attached to a vertex in a page cannot
  read any other vertex in the page; this gives persistence.
* ⌈T³⌉+1 slots in each page. Within a slot, two choices of
  attachment will admit a close comparison on the y-arm.
* An address is a slot and a vertex (within some page).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Long

open CategoryTheory P3.Stars P4

open Setting

structure Scene where
  g : Setting
  n : ℤ

namespace Scene

variable (s : Scene)

abbrev floor := Relay.initial s.n
abbrev sheet := s.g.sheet s.floor
abbrev base := s.g.market s.floor
abbrev times := s.base.times
abbrev Node := ↥s.floor

def axis (i : s.Node) := s.g.ordinary i
def hole (j : s.Node) := s.g.sheet (s.floor.erase j)
def time (i : s.Node) := s.g.time i

lemma card_node : Fintype.card s.Node = s.n.toNat := by simp [Node,floor]

lemma here (i : s.Node) : s.axis i ∈ s.sheet := s.g.here i.property
lemma probe : s.g.probe ∈ s.sheet := s.g.probe_sheet _

variable {s} {i j r : s.Node}

lemma erased (ne : i ≠ j) : i.val ∈ s.floor.erase j :=
  Finset.mem_erase.mpr ⟨Subtype.coe_injective.ne ne,i.property⟩

lemma here_hole (ne : i ≠ j) : s.axis i ∈ s.hole j := s.g.here (erased ne)

variable (s)

lemma hole_probe (j) : s.g.probe ∈ s.hole j := s.g.probe_sheet _

/-- A sector on the ordinary probe variables. -/
structure Region where
  set : Sector
  sec : IsSector s.sheet set

namespace Region
variable {s}

instance : Membership (ℝ → ℝ) s.Region := ⟨fun A z => z ∈ A.set⟩
instance : Inter s.Region := ⟨fun A B => ⟨_, A.sec.inter B.sec⟩⟩

def Away (A : s.Region) (j : s.Node) : Prop := IsSector (s.hole j) A.set

lemma Away.inter {A B : s.Region} (ha : A.Away j) (hb : B.Away j) :
    (A ∩ B).Away j := IsSector.inter ha hb

end Region

variable {z : ℝ → ℝ}

/-- The total sector for the probe latch. -/
def active : s.Region := ⟨_,s.g.sector_open s.floor⟩

def room (r : s.Node) : s.Region := ⟨_, (s.g.rect_room r.property).isSector⟩

def first (i r : s.Node) : s.Region := ⟨_, (s.g.rect_early i.property r.property).isSector⟩

def late (r j : s.Node) : s.Region := ⟨_, (s.g.rect_late r.property j.property).isSector⟩

/-- r first among the vertices other than j, also valid for j=r. -/
def ahead (r j : s.Node) : s.Region :=
  ⟨⋂ i ∈ Finset.univ.erase j, (s.first r i).set,
    .biInter fun i _ => (s.first r i).sec⟩

variable {s}

lemma first_self : z ∈ s.first i i := Relay.earlier.refl ..

lemma snake (h : z ∈ s.first i j) (k : z ∈ s.first j r) :
    z ∈ s.first i r := Relay.earlier.trans h k

lemma first_anti (h : z ∈ s.first i j) (k : z ∈ s.first j i) : i = j :=
  Subtype.ext (Relay.earlier.antisymm h k)

lemma first_le (h : z ∈ s.first i j) : s.time i z ≤ s.time j z :=
  s.g.early_le h

lemma first_of_lt (h : s.time i z < s.time j z) : z ∈ s.first i j :=
  (Relay.earlier.total ..).resolve_right (fun hj => h.not_ge (first_le hj))

lemma room_iff : z ∈ s.room r ↔ ∀ i, z ∈ s.first r i :=
  ⟨fun h _ => h.2 _ (Subtype.property _),
    fun h => ⟨r.property, fun i hi => h ⟨i,hi⟩⟩⟩

lemma room_first (h : z ∈ s.room r) (i) : z ∈ s.first r i :=
  room_iff.mp h i

lemma ahead_iff : z ∈ s.ahead r j ↔ ∀ i, i ≠ j → z ∈ s.first r i := by
  simp [show ∀ A : s.Region, z ∈ A ↔ z ∈ A.set from fun _ => Iff.rfl, ahead]

lemma room_ahead (h : z ∈ s.room r) (j) : z ∈ s.ahead r j :=
  ahead_iff.mpr fun i _ => room_first h i

lemma room_back (ha : z ∈ s.ahead r j) (h : z ∈ s.first r j) :
    z ∈ s.room r := room_iff.mpr fun i => by
  by_cases e : i = j
  · rwa [e]
  exact ahead_iff.mp ha i e

lemma room_move (ha : z ∈ s.ahead r j) (h : z ∈ s.first j r) :
    z ∈ s.room j := room_iff.mpr fun i => by
  by_cases e : i = j
  · rw [e]; exact first_self
  exact snake h (ahead_iff.mp ha i e)

lemma room_unique (h : z ∈ s.room r) (k : z ∈ s.room i) : r = i :=
  first_anti (room_first h i) (room_first k r)

lemma first_away (e : i ≠ j) (f : r ≠ j) : (s.first i r).Away j :=
  (s.g.rect_early (erased e) (erased f)).isSector

lemma ahead_away (e : r ≠ j) : (s.ahead r j).Away j :=
  IsSector.biInter fun _ hi => first_away e (Finset.mem_erase.mp hi).1

abbrev Page := Fin 3000
abbrev Slot (s : Scene) := Fin (⌈s.g.T^3⌉₊ + 1)

variable (s)

def range : Strip :=
  ⟨2*s.g.T-3, 4*s.g.T, by linarith [s.g.large], true⟩

def sheetTime (u : Strip) (r : s.Node) : s.Region :=
  ⟨_, (u.rect (s.here r) s.probe).isSector⟩

def wet := s.sheetTime s.range

def line (p : Page) := s.range.part p

def bin (p : Page) (a : s.Slot) := (s.line p).part a

def running (p) := s.sheetTime (s.line p)

def on (p) (a : s.Slot) := s.sheetTime (s.bin p a)

lemma width (p) : (s.line p).width < 0.001*s.g.T := by
  rw [line,Strip.width_part]
  dsimp [Strip.width,range]
  linarith [s.g.large]


lemma slot_width (p) (b) : (s.bin p b).width ≤ s.g.T⁻¹ ^ 2 := by
  rw [bin,Strip.width_part,div_le_iff₀ (by positivity)]
  calc
    _ ≤ s.g.T := by linarith [s.width p,s.g.large]
    _ = s.g.T⁻¹ ^ 2 * s.g.T^3 := by field_simp [s.g.pos.ne']
    _ ≤ _ := by
      gcongr
      push_cast
      linarith [Nat.le_ceil (s.g.T^3)]

variable {s} {p q : Page} {a b : s.Slot}

lemma time_mem {u} (h : z ∈ s.sheetTime u r) : s.time r z ∈ u.set := h

lemma on_away (ne : r ≠ j) : (s.on p a r).Away j :=
  ((s.bin p a).rect (here_hole ne) (s.hole_probe _)).isSector

lemma wet_active (h : z ∈ s.wet r) : z ∈ s.active :=
  s.g.wet_open r.property h

lemma running_wet (h : z ∈ s.running p r) : z ∈ s.wet r :=
  s.range.sub p h

lemma run (h : z ∈ s.on p a r) : z ∈ s.running p r :=
  (s.line p).sub a h

lemma same (h : z ∈ s.on p a r) (k : z ∈ s.on p b r) : a = b :=
  (s.line p).unique h k

lemma stays (h : z ∈ s.on p a r) (k : z ∈ s.on p b i)
    (le : z ∈ s.first r i) : a ≤ b :=
  (s.line p).stays h k (first_le le)

lemma lag (h : z ∈ s.running p r) (h' : z ∈ s.running p i)
    (l : z ∈ s.late i j) : s.time r z < s.time j z := by
  have hr := ((s.line p).bound (time_mem h)).2
  have hi := ((s.line p).bound (time_mem h')).1
  have ll : 0.089*s.g.T ≤ s.time j z - s.time i z := (Setting.late_bound l).1
  have w := s.width p
  unfold Strip.width at w
  linarith [s.g.large]

lemma timely (h : z ∈ s.on p a r) (h' : z ∈ s.on p b i) :
    z ∉ s.late r i :=
  fun l => (lag (run h') (run h) l).false

/-! ### The address partition -/

variable (s)

abbrev Addr := s.Slot × s.Node

def flag (p) (a : s.Slot) (r) := s.room r ∩ s.on p a r

def rect (p) (x : s.Addr) := s.flag p x.1 x.2

/-- Pages already done. -/
def read (c : ℕ) : s.Region :=
  ⟨⋃ q ∈ Finset.univ.filter (fun q : Page => q.val < c),
    ⋃ r, (s.room r).set ∩ (s.running q r).set,
   .biUnion fun q _ => .iUnion fun r => (s.room r).sec.inter (s.running q r).sec⟩

lemma disjoint_rect (p) : Pairwise fun x y : s.Addr =>
    Disjoint (s.rect p x).set (s.rect p y).set := by
  rintro ⟨a,i⟩ ⟨b,j⟩ ne
  refine Set.disjoint_left.mpr fun _ hx hy => ne ?_
  have e : i = j := room_unique hx.1 hy.1
  subst j
  exact Prod.ext (same hx.2 hy.2) rfl

variable {s} {c : ℕ}

lemma read_iff : z ∈ (s.read c).set ↔
    ∃ q : Page, q.val < c ∧ ∃ r, z ∈ (s.room r).set ∧ z ∈ (s.running q r).set := by
  simp [read]

lemma read_zero (s : Scene) : (s.read 0).set = ∅ := by
  ext; simp [read_iff]

lemma branch (hz : z ∈ s.times) (h : z ∈ s.active) :
    ∃ r, z ∈ s.room r ∧ ∃ q, z ∈ s.running q r := by
  obtain ⟨i,hi,-⟩ := s.g.mem_open.mp h
  obtain ⟨j,hj⟩ := Relay.chamber_exists ⟨i,hi⟩ (fun t => z (s.g.ordinary t))
  refine ⟨⟨j,hj.1⟩,hj,?_⟩
  have hw : z ∈ s.wet ⟨j,hj.1⟩ := s.g.open_wet hz h hj
  exact s.range.cover (by decide : 0 < 3000) hw

lemma read_all (hz : z ∈ s.times) : z ∈ s.read 3000 ↔ z ∈ s.active := by
  constructor
  · intro h; obtain ⟨_,-,_,-,m⟩ := read_iff.mp h
    exact wet_active (running_wet m)
  · intro h; obtain ⟨r,m,q,l⟩ := branch hz h
    exact read_iff.mpr ⟨q,q.isLt,r,m,l⟩

lemma read_on (hz : z ∈ s.times) (h : z ∈ s.on p a r) : z ∈ s.read (p.val+1) := by
  obtain ⟨j,m,q,l⟩ := branch hz (wet_active (running_wet (run h)))
  exact read_iff.mpr ⟨q,Nat.lt_succ_of_le
    (s.range.stays l (run h) (first_le (room_first m r))),j,m,l⟩

lemma disjoint_read (x : s.Addr) : Disjoint (s.read p.val).set (s.rect p x).set := by
  refine Set.disjoint_left.mpr fun _ h m => ?_
  obtain ⟨q,lt,j,u,v⟩ := read_iff.mp h
  have := room_unique u m.1
  subst j
  exact lt.ne (congrArg Fin.val (s.range.unique v (run m.2)))

lemma read_more (s : Scene) (p : Page) :
    (s.read (p.val+1)).set =
      (s.read p.val).set ∪ ⋃ x ∈ (Finset.univ : Finset (s.Addr)), (s.rect p x).set := by
  ext z
  simp only [Set.mem_union,Set.mem_iUnion,Finset.mem_univ,exists_const,read_iff]
  constructor
  · rintro ⟨q,h,r,m,l⟩
    rcases (Nat.le_of_lt_succ h).lt_or_eq with lt|e
    · exact .inl ⟨q,lt,r,m,l⟩
    · have := Fin.ext e
      subst q
      obtain ⟨a,b⟩ := (s.line p).cover (Nat.succ_pos ⌈s.g.T^3⌉₊) l
      exact .inr ⟨(a,r),m,b⟩
  · rintro (⟨q,l,m⟩|⟨x,m⟩)
    · exact ⟨q,Nat.lt_succ_of_lt l,m⟩
    · exact ⟨p,Nat.lt_succ_self _,x.2,m.1,run m.2⟩

end Scene
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Long
