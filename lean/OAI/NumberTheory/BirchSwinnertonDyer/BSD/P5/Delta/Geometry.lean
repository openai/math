module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Stamp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Window.WindowOps


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta

open P3.Stars P4
open scoped NNReal

variable {s : Setting}

/-- Configuration for one gate. Center the action on a pair
retaining the pin at its root. -/
structure Gate (s : Setting) where
  B : Chest s
  i : ℝ
  bin : s.k.Bin
  d : Duo s
  sub : d.face ⊆ B.face
  length : B.time d.root = (d.n : ℝ) + 1
  ends : d.leaf = i ∧ d.root = s.k.o ∨ d.leaf = s.k.o ∧ d.root = i

namespace Gate

variable (g : Gate s)

abbrev interval := s.k.range g.bin

def center := if g.d.leaf = g.i then s.k.base g.bin else - s.k.base g.bin

lemma ends_mem : g.i ∈ g.d.face ∧ s.k.o ∈ g.d.face := by
  rcases g.ends with ⟨l,r⟩ | ⟨l,r⟩ <;> simp [Duo.face,l,r]

lemma center_mem : -s.k.l ≤ g.center ∧ g.center ≤ s.k.l := by
  have n : 0 ≤ s.k.base g.bin := by unfold Calendar.base; positivity
  have u : s.k.base g.bin ≤ s.k.l := by
    have : (g.bin.val : ℝ) ≤ (⌊1000*s.k.l⌋₊ : ℝ) :=
      Nat.cast_le.mpr (Nat.le_of_lt_succ g.bin.isLt)
    unfold Calendar.base
    rw [div_le_iff₀ (by norm_num),mul_comm s.k.l]
    exact this.trans (Nat.floor_le (mul_nonneg (by norm_num) s.k.pos.le))
  unfold center
  split <;> constructor <;> linarith

/-! Smooth windows -/

def need := g.B.need (2*s.k.l)
def height : ℝ≥0 := g.need + 1

def lo := g.center - 1/5
def hi := g.center + 1/5
def arc := Set.Ioo g.lo g.hi

/-- Short edge. -/
def a := g.height • Window.plateau g.lo g.hi (1/100)

/-- Cutoff. -/
def clip := Window.plateau (g.center - 1/10) (g.center + 1/10) (1/100)

def x := g.a * g.clip

def y : Window where
  toFun t := g.a t * (1 - g.clip t)
  smooth' := g.a.smooth.mul (contDiff_const.sub g.clip.smooth)
  compact' := g.a.compact.mul_right
  nonneg' t := mul_nonneg (g.a.nonneg t) (sub_nonneg.mpr (Window.plateau_le_one ..))

/-- Complementary edge. -/
def c := g.height • Window.plateau g.hi (g.lo + s.k.l) (1/100)

def other := g.y + g.c
def full := g.a + g.c

lemma split : g.a = g.x + g.y := by
  ext t
  change _ = g.a t * g.clip t + g.a t * _
  ring

lemma y_a : g.y ≤ g.a := g.split ▸ le_add_of_nonneg_left g.x.zero_le
lemma y_other : g.y ≤ g.other := le_add_of_nonneg_right g.c.zero_le
lemma c_other : g.c ≤ g.other := le_add_of_nonneg_left g.y.zero_le
lemma a_full : g.a ≤ g.full := le_add_of_nonneg_right g.c.zero_le
lemma other_full : g.other ≤ g.full := add_le_add_left g.y_a _
lemma c_full : g.c ≤ g.full := g.c_other.trans g.other_full

private lemma height_eq : (g.height : ℝ) = g.need+1 := by simp [height]

variable {t u : ℝ}

lemma pos_a : 0 < g.a t ↔ t ∈ Set.Ioo (g.lo-1/100) (g.hi+1/100) := by
  rw [a,Window.smul_apply,height_eq,mul_pos_iff_of_pos_left (by positivity),Window.plateau_pos (by norm_num)]

lemma pos_c : 0 < g.c t ↔ t ∈ Set.Ioo (g.hi-1/100) (g.lo+s.k.l+1/100) := by
  rw [c,Window.smul_apply,height_eq,mul_pos_iff_of_pos_left (by positivity),Window.plateau_pos (by norm_num)]

lemma high_a (h : t ∈ g.arc) : g.need < g.a t := by
  rw [a,Window.smul_apply,Window.plateau_one (by norm_num) ⟨h.1.le,h.2.le⟩,mul_one,height_eq]
  exact lt_add_one _

lemma high_c (h : t ∈ Set.Icc g.hi (g.lo+s.k.l)) : g.need < g.c t := by
  rw [c,Window.smul_apply,Window.plateau_one (by norm_num) h,mul_one,height_eq]
  exact lt_add_one _

lemma gap (ht : 0 < g.x t) (hu : 0 < g.c u) (h : ℤ) :
    1/1000 ≤ |t-u+h*s.k.l| := by
  have p : 0 < g.clip t := pos_of_mul_pos_right ht (g.a.nonneg _)
  obtain ⟨_,_⟩ := (Window.plateau_pos (by norm_num)).mp p
  obtain ⟨_,_⟩ := g.pos_c.mp hu
  unfold lo hi at *
  rw [le_abs]
  rcases le_or_gt h 0 with l|l
  · right; linarith [mul_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr l) s.k.pos.le]
  · left
    have : (1:ℝ) ≤ h := by exact_mod_cast Int.add_one_le_of_lt l
    linarith [mul_le_mul_of_nonneg_right this s.k.pos.le]

lemma fits (h : 0 < g.a t) : |t| ≤ 2*s.k.l := by
  obtain ⟨_,_⟩ := g.pos_a.mp h
  unfold lo hi at *
  obtain ⟨_,_⟩ := g.center_mem
  rw [abs_le]
  constructor <;> linarith [s.k.big]

lemma fits_c (h : 0 < g.c t) : |t| ≤ 2*s.k.l := by
  obtain ⟨_,_⟩ := g.pos_c.mp h
  unfold lo hi at *
  obtain ⟨_,_⟩ := g.center_mem
  rw [abs_le]
  constructor <;> linarith [s.k.big]

lemma short : (g.d.pair g.a).Short := by
  rintro i m
  obtain rfl := (g.d.leaf_iff _).mp m
  refine ⟨g.lo-1/100,g.hi+1/100,by unfold lo hi; linarith [s.k.roomy],?_⟩
  rintro ⟨⟩ t p
  rw [g.d.leaf_wind] at p
  exact Set.Ioo_subset_Icc_self (g.pos_a.mp p)

lemma calm : (g.d.pair g.a).Calm := g.short.at_p

/-! The lifted arc. -/

variable {r : s.k.Sky}

def event := {r | ∃ h, s.span g.d.leaf g.d.root h r ∈ g.arc}

lemma meas : MeasurableSet g.event := by
  rw [event,Set.ofPred_exists]
  exact MeasurableSet.iUnion (fun h => (s.span_meas _ _ h) measurableSet_Ioo)

lemma complementary (m : r ∉ g.event) :
    ∃ h, s.span g.d.leaf g.d.root h r ∈ Set.Icc g.hi (g.lo+s.k.l) := by
  obtain ⟨h,a⟩ := (existsUnique_add_zsmul_mem_Ioc s.k.pos
    ((r g.d.leaf : ℝ)-r g.d.root) g.lo).exists
  rw [zsmul_eq_mul] at a
  exact ⟨h,le_of_not_gt (fun e => m ⟨h,a.1,e⟩),a.2⟩

abbrev phase (U : Set ℝ) := s.k.theta g.i ⁻¹' U

def target (U : Set ℝ) := {t : ℝ → ℝ | t g.i - t s.k.o ∈ U}

abbrev zeroSpan (r : s.k.Sky) :=
  s.k.time 0 r g.d.leaf - s.k.time 0 r g.d.root

lemma near (m : r ∈ g.phase g.interval) :
    |g.zeroSpan r - g.center| < 1/1000 := by
  have l := m.1
  have u := lt_min_iff.mp m.2 |>.1
  rw [abs_lt]
  rcases g.ends with ⟨x,y⟩ | ⟨x,y⟩
  · simp [zeroSpan,center,x,y,Calendar.time]
    constructor <;> linarith
  · have n : g.d.leaf ≠ g.i := y ▸ g.d.ne
    simp [zeroSpan,center,n,Calendar.time,y]
    rw [x,s.k.theta_o]
    constructor <;> linarith

lemma inside (m : r ∈ g.phase g.interval) : g.zeroSpan r ∈ g.arc := by
  obtain ⟨_,_⟩ := abs_lt.mp (g.near m)
  unfold arc lo hi
  constructor <;> linarith

lemma on : g.phase g.interval ⊆ g.event := by
  intro r m
  have w := g.inside m
  rw [zeroSpan,s.k.sub_time_abs] at w
  exact ⟨_,w⟩

lemma meets (m : r ∈ g.phase g.interval) :
    s.k.Meets (g.d.pair g.a).toAster 0 r := by
  intro i e
  obtain rfl := (g.d.leaf_iff _).mp e
  rw [g.d.leaf_wind]
  exact (Nat.cast_nonneg _).trans_lt (g.high_a (g.inside m))

lemma detect {U} (u : U ⊆ g.interval) (p : IsSector g.d.face (g.target U))
    (m : r ∈ s.k.matchesOf (g.d.pair g.a).toAster) :
    (g.d.pair g.a).listen r ∈ g.target U ↔ r ∈ g.phase U := by
  constructor
  · obtain ⟨n,m⟩ := m
    rw [g.calm.read m p]
    intro h
    change s.k.theta g.i r ∈ U
    rw [s.k.theta_of_lift (s.k.range_subset _ (u h))]
    exact h
  · intro h
    rw [g.calm.read (g.meets (u h)) p]
    simpa [target, Calendar.time]

lemma avoid (m : r ∈ g.phase g.interval) :
    r ∉ s.k.matchesOf (g.d.pair g.y).toAster := by
  rintro ⟨n,e⟩
  have e' : s.k.Meets (g.d.pair g.a).toAster n r := by
    intro i hi
    obtain rfl := (g.d.leaf_iff _).mp hi
    have p := e _ ((g.d.leaf_iff _).mpr rfl)
    rw [g.d.leaf_wind] at p ⊢
    exact p.trans_le (g.y_a _)
  have l := (g.d.leaf_iff g.a).mpr rfl
  have eq := (g.calm.wind l e').symm.trans (g.calm.wind l (g.meets m))
  have p : 0 < g.y (g.zeroSpan r) := by
    have z := e _ ((g.d.leaf_iff _).mpr rfl)
    change s.k.winding n r g.d.leaf g.d.root = s.k.winding 0 r g.d.leaf g.d.root at eq
    rw [g.d.leaf_wind] at z
    rw [zeroSpan,s.k.sub_time_abs,← eq,← s.k.sub_time_abs]
    exact z
  obtain ⟨_,_⟩ := abs_lt.mp (g.near m)
  have cut : g.clip (g.zeroSpan r) = 1 :=
    Window.plateau_one (by norm_num) (by constructor <;> linarith)
  change 0 < _ * (1-g.clip (g.zeroSpan r)) at p
  rw [cut,sub_self,mul_zero] at p
  exact lt_irrefl _ p

/-! Keeping the remaining pins as spectators. -/

@[instance_reducible] def rest : Ground s :=
  Ground.box (I := g.B.face \ g.d.face)
    (fun _ h => g.B.live (Finset.sdiff_subset h)) g.B.time
    (fun _ h => g.B.pos _ (Finset.sdiff_subset h))

lemma disjoint : Disjoint g.d.face g.rest.face := disjoint_sdiff_self_right

abbrev scene (w) := g.d.withPair g.rest g.disjoint w

lemma joint (w) : (g.d.pair w).scene.Joint g.rest (g.scene w) := g.d.joint ..

lemma union : g.d.face ∪ g.rest.face = g.B.face :=
  Finset.union_sdiff_of_subset g.sub

lemma face (w) : (g.scene w).face = g.B.face := g.union

lemma same {w j t} (p : (g.scene w).Pin j t) : g.B.time j = t := by
  rcases (g.joint w).pin.mp p with p|p
  · obtain ⟨rfl,rfl⟩ := (g.d.pair w).pin_iff.mp p
    rw [Venue.rim_cast]
    exact g.length
  · exact ((Ground.box_pin ..).mp p).2

lemma edge {w i j v} (e : (g.scene w).Edge i j v) :
    i = g.d.leaf ∧ j = g.d.root ∧ v = w := by
  rcases (g.joint w).edge.mp e with e|e
  · obtain ⟨l,rfl,rfl⟩ := (g.d.pair w).edge_iff.mp e
    obtain rfl := (g.d.leaf_iff _).mp l
    exact ⟨rfl,rfl,g.d.leaf_wind _⟩
  · exact (Ground.box_edge _ _ _ e).elim

lemma matched (w) :
    (g.scene w).fair ⊆ s.k.matchesOf (g.d.pair w).toAster :=
  Venue.matched (Venue.joint_edges (g.joint w))

lemma inc {v w} (l : v ≤ w) : (g.scene w).Inc (g.scene v) :=
  g.d.inc _ _ l

lemma read_a : Redundant (g.scene g.a) g.B (s.time ⁻¹' g.event) := by
  refine g.B.thick (g.face _) (fun _ _ p => (g.same p).le) (2*s.k.l) ?_
  intro i j v e r hr
  obtain ⟨rfl,rfl,rfl⟩ := g.edge e
  obtain ⟨h,m⟩ := hr
  have p := g.high_a m
  exact ⟨_,(abs_le.mp (g.fits ((Nat.cast_nonneg _).trans_lt p))).1,⟨h,rfl⟩,p.le⟩

lemma read_c : Redundant (g.scene g.c) g.B (s.time ⁻¹' g.eventᶜ) := by
  refine g.B.thick (g.face _) (fun _ _ p => (g.same p).le) (2*s.k.l) ?_
  intro i j v e r hr
  obtain ⟨rfl,rfl,rfl⟩ := g.edge e
  obtain ⟨h,m⟩ := g.complementary hr
  have p := g.high_c m
  exact ⟨_,(abs_le.mp (g.fits_c ((Nat.cast_nonneg _).trans_lt p))).1,⟨h,rfl⟩,p.le⟩

abbrev Fits (q : Motif) (p : Stamp) := p.Plus g.d.root g.rest.face q

end Gate

namespace Chest

variable (B : Chest s) (whole : B.Whole) {i : ℝ} (ne : i ≠ s.k.o)
  (hi : i ∈ B.face) (ho : s.k.o ∈ B.face) (bin : s.k.Bin)

include whole ne hi ho

private lemma pick_o : ∃ g : Gate s, g.B = B ∧ g.i = i ∧ g.bin = bin ∧
    g.d.leaf = i ∧ g.d.root = s.k.o := by
  obtain ⟨n,l⟩ := whole _ ho
  exact ⟨⟨B,i,bin,⟨_,_,B.live hi,B.live ho,ne,n⟩,
    by simp [Duo.face,Finset.insert_subset_iff,hi,ho],l,.inl ⟨rfl,rfl⟩⟩,
    rfl,rfl,rfl,rfl,rfl⟩

lemma gate {q : Motif} (h : q.Fits B.face) :
    ∃ (g : Gate s) (p : Stamp), g.B = B ∧ g.i = i ∧ g.bin = bin ∧ g.Fits q p := by
  obtain ⟨g,b,l,x,m,o⟩ := B.pick_o whole ne hi ho bin
  cases q with
  | stripe => exact ⟨g,none,b,l,x,True.intro⟩
  | lead j t =>
    by_cases e : j = i
    · subst j
      obtain ⟨n,len⟩ := whole _ hi
      exact ⟨⟨B,i,bin,⟨_,_,B.live ho,B.live hi,ne.symm,n⟩,
        by simp [Duo.face,Finset.insert_subset_iff,hi,ho],len,.inr ⟨rfl,rfl⟩⟩,
        some t,rfl,rfl,rfl,rfl⟩
    by_cases f : j = s.k.o
    · rw [← o] at f
      subst j
      exact ⟨g,some t,b,l,x,rfl⟩
    refine ⟨g,none,b,l,x,Finset.mem_sdiff.mpr ⟨?_,?_⟩⟩
    · rw [b]; exact h
    · simp [Duo.face,m,o,e,f]

end Chest

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta
