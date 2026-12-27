module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Put
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Dominate

/-!
# Templates and grids
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Rig

open SharedCat Real Filter

variable {ι G : Type} [Group G]
variable {p : Aster ι G → Prop} {ℓ : ℝ} {bw : ι → ℝ} {A B B' : Sample p}

/-- Fixed template: a firm source tile, inner rectangles of
(at least) critical area, uniform room. These provide material for
windows in a deleted join. -/
structure Template (A : Sample p) (ℓ : ℝ) (bw : ι → ℝ) where
  bar : ι → Bar
  tile : A.test.val.HasTile ℓ bw bar
  core : ι → Bar
  room : ℝ
  pos : 0 < room
  area i : i ∈ A.block → bw i ≤ (core i).area
  inset i : i ∈ A.block →
    (bar i).lo ≤ (core i).lo - 2*room ∧ (core i).hi + 2*room ≤ (bar i).hi ∧
    (core i).height + room ≤ (bar i).height
  bound : ℝ
  times i : i ∈ A.block → -(bound) ≤ (bar i).lo ∧ (bar i).hi ≤ bound
  append (a : Subtype p) (w : ι → Window) (s : Finset ι) (h : s ⊆ A.block)
    (k : ∀ i ∈ s, ShortWind ℓ (fun _ : G => w i)) :
    p (a.val.put (fun i _ => w i) s)

  eventually_bounded (B : Sample p) : ∀ᶠ R in atTop, B.test.val.Bounded R R

namespace Template

private lemma exists_inside (r : Bar) (x : ℝ) (h : x < r.area) :
    ∃ c : Bar, x ≤ c.area ∧ (0 < x → c.area = x) ∧
      r.lo < c.lo ∧ c.hi < r.hi ∧ c.height < r.height := by
  obtain ⟨y,p,yx,e,h'⟩ : ∃ y > (0:ℝ), x ≤ y ∧ (0 < x → y = x) ∧ y < r.area := by
    rcases lt_or_ge 0 x with l|l
    · exact ⟨x,l,le_rfl,fun _ => rfl,h⟩
    · obtain ⟨y,py,hy⟩ := exists_between (show 0 < r.area from mul_pos (sub_pos.mpr r.lt) r.pos)
      exact ⟨y,py,l.trans py.le,fun m => (m.not_ge l).elim,hy⟩
  obtain ⟨w,l,u⟩ := exists_between
    (show y / r.height < r.hi-r.lo from (div_lt_iff₀ r.pos).mpr h')
  have wp := (div_pos p r.pos).trans l
  let c : Bar := ⟨(r.lo+r.hi-w)/2,(r.lo+r.hi+w)/2,y/w,by linarith,div_pos p wp⟩
  have cw : c.hi-c.lo = w := by simp only [c]; ring
  have ar : c.area = y := by
    rw [Bar.area,cw,mul_comm]
    exact div_mul_cancel₀ _ wp.ne'
  refine ⟨c,yx.trans ar.ge,fun q => ar.trans (e q),?_,?_,?_⟩
  · simp only [c]; linarith
  · simp only [c]; linarith
  · exact (div_lt_iff₀ wp).mpr (by rw [mul_comm]; exact (div_lt_iff₀ r.pos).mp l)

open Topology

lemma of_tile {b : Base ι G} {ℓ'} (hp : Stage b ℓ' p) (le : ℓ ≤ ℓ')
    (r : ι → Bar) (t : A.test.val.HasTile ℓ bw r) :
    ∃ T : Template A ℓ bw, T.bar = r ∧
      ∀ i ∈ A.block, 0 < bw i → (T.core i).area = bw i := by
  classical
  let c (i : ι) := if h : i ∈ A.block then
    (exists_inside (r i) (bw i) (t.1 i h).2).choose else r i
  have g i (h : i ∈ A.block) : bw i ≤ (c i).area ∧ (0 < bw i → (c i).area = bw i) ∧
      (r i).lo < (c i).lo ∧ (c i).hi < (r i).hi ∧ (c i).height < (r i).height := by
    simp only [c,_root_.dite_eq_left h]
    exact (exists_inside _ _ (t.1 i h).2).choose_spec
  have : ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ i ∈ (↑A.block : Set ι),
      (r i).lo ≤ (c i).lo - 2*d ∧ (c i).hi + 2*d ≤ (r i).hi ∧
      (c i).height + d ≤ (r i).height := by
    refine (eventually_all_finite A.block.finite_toSet).mpr fun i hi => ?_
    obtain ⟨_,_,l,u,k⟩ := g i hi
    filter_upwards [
      mem_nhdsWithin_of_mem_nhds (ge_mem_nhds (half_pos (sub_pos.mpr l))),
      mem_nhdsWithin_of_mem_nhds (ge_mem_nhds (half_pos (sub_pos.mpr u))),
      mem_nhdsWithin_of_mem_nhds (ge_mem_nhds (sub_pos.mpr k))] with d dl du dk
    exact ⟨by linarith, by linarith, by linarith⟩
  obtain ⟨d,f,pd⟩ := (this.and self_mem_nhdsWithin).exists
  have : ∀ᶠ M in atTop, ∀ i ∈ (↑A.block : Set ι), -M ≤ (r i).lo ∧ (r i).hi ≤ M :=
    (eventually_all_finite A.block.finite_toSet).mpr fun i _ =>
      ((eventually_ge_atTop (-(r i).lo)).mono (fun _ => neg_le.mp)).and (eventually_ge_atTop _)
  obtain ⟨M,m⟩ := this.exists
  exact ⟨{
    bar := r
    tile := t
    core := c
    room := d
    pos := pd
    area := fun i h => (g i h).1
    inset := f
    bound := M
    times := m
    append := fun a _ _ h k => hp.put a.property
      (fun _ hi => (A.relax hp.valid).axes (h hi))
      (fun _ _ => b.palette.const _) (fun i hi => (k i hi).mono le)
    eventually_bounded := fun B => (B.relax hp.valid).eventually_bounded
  },rfl,fun i h => (g i h).2.1⟩

end Template

/-- A closed interval meshed at spacing at most `rim`. We use the same
number for the width of the taper on each window. -/
structure Grid where
  lo : ℝ
  hi : ℝ
  le : lo ≤ hi
  rim : ℝ
  pos : 0 < rim

namespace Grid

variable (g : Grid)

def len := ⌈(g.hi - g.lo) / g.rim⌉₊

lemma length : (g.len : ℝ) + 1 ≤ (g.hi - g.lo) / g.rim + 2 := by
  have := Nat.ceil_lt_add_one (div_nonneg (sub_nonneg.mpr g.le) g.pos.le)
  unfold len
  linarith

def atPt (i : Fin (g.len+1)) := min (g.lo + i.val * g.rim) g.hi

lemma lo_le (i) : g.lo ≤ g.atPt i :=
  le_min (le_add_of_nonneg_right (mul_nonneg (by positivity) g.pos.le)) g.le

lemma le_hi (i) : g.atPt i ≤ g.hi := min_le_right ..

lemma mono : Monotone g.atPt := by
  intro i j h
  exact min_le_min (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr h) g.pos.le)) le_rfl

lemma step (i : Fin g.len) : g.atPt i.succ - g.atPt i.castSucc ≤ g.rim := by
  rw [sub_le_iff_le_add,atPt,atPt,add_min]
  refine le_min ?_ ((g.le_hi _).trans (le_add_of_nonneg_left g.pos.le))
  exact (min_le_left ..).trans (by simp; linarith)

lemma approx {x} (l : g.lo ≤ x) (u : x ≤ g.hi) :
    ∃ i, |g.atPt i - x| ≤ g.rim := by
  let n := ⌈(x - g.lo) / g.rim⌉₊
  have nle : n ≤ g.len := Nat.ceil_mono (by have := g.pos; gcongr)
  refine ⟨⟨n,Nat.lt_succ_of_le nle⟩, ?_⟩
  have a : x - g.lo ≤ (n : ℝ) * g.rim :=
    (div_le_iff₀ g.pos).mp (Nat.le_ceil _)
  have b : (n : ℝ) - 1 < (x - g.lo) / g.rim :=
    (sub_lt_iff_lt_add).mpr (Nat.ceil_lt_add_one (div_nonneg (sub_nonneg.mpr l) g.pos.le))
  rw [lt_div_iff₀ g.pos] at b
  change |min (g.lo + (n : ℝ)*g.rim) g.hi - x| ≤ _
  rw [abs_of_nonneg (sub_nonneg.mpr (le_min (by linarith) u)), sub_le_iff_le_add]
  exact (min_le_left ..).trans (by linarith)

/-- A window location. A point location is (x,x); an overlap is
(x,y) with x ≤ y the adjacent translations; the dominator uses
(hi,lo). -/
structure Loc where
  x : ℝ
  y : ℝ
  x_mem : x ∈ Set.Icc g.lo g.hi
  y_mem : y ∈ Set.Icc g.lo g.hi
  step : y-x ≤ g.rim

def pt (i : Fin (g.len+1)) : g.Loc where
  x := g.atPt i
  y := g.atPt i
  x_mem := ⟨g.lo_le _,g.le_hi _⟩
  y_mem := ⟨g.lo_le _,g.le_hi _⟩
  step := by simpa using g.pos.le

def ov (i : Fin g.len) : g.Loc where
  x := g.atPt i.castSucc
  y := g.atPt i.succ
  x_mem := ⟨g.lo_le _,g.le_hi _⟩
  y_mem := ⟨g.lo_le _,g.le_hi _⟩
  step := g.step _

def cover : g.Loc :=
  ⟨g.hi,g.lo,⟨g.le,le_rfl⟩,⟨le_rfl,g.le⟩,(sub_nonpos.mpr g.le).trans g.pos.le⟩

def Loc.Ordinary {g : Grid} (l : g.Loc) := l.x ≤ l.y
lemma ord_pt (i) : (g.pt i).Ordinary := le_rfl
lemma ord_ov (i) : (g.ov i).Ordinary := g.mono Fin.castSucc_lt_succ.le

end Grid

structure Sail (A : Sample p) where
  room : ℝ
  pos : 0 < room
  bound : ℝ
  eventually_bounded (B : Sample p) : ∀ᶠ R in atTop, B.test.val.Bounded R R
  window : (g : Grid) → (c : ℝ) → g.rim ≤ c → c ≤ room → g.Loc → ι → Window

/-- Parameters of one series of insertions. -/
structure Pattern (T : Sail A) where
  grid : Grid
  collar : ℝ
  rim_le : grid.rim ≤ collar
  room : collar ≤ T.room

namespace Pattern

variable {T : Sail A} (r : Pattern T)

lemma pos : 0 < r.collar := r.grid.pos.trans_le r.rim_le
lemma rim_room : r.grid.rim ≤ T.room := r.rim_le.trans r.room

def window : r.grid.Loc → ι → Window :=
  T.window r.grid r.collar r.rim_le r.room

def wind (l : r.grid.Loc) (i : ι) (_ : G) := r.window l i

end Pattern

class Sail.Law (T : Sail A) : Prop where
  append (r : Pattern T) (l : r.grid.Loc) : l.Ordinary → ∀ (a : Subtype p) (s : Finset ι),
    s ⊆ A.block → p (a.val.put (r.wind l) s)
  ov_min (r : Pattern T) (k) (i) (t) :
    r.window (r.grid.ov k) i t =
      min (r.window (r.grid.pt k.castSucc) i t) (r.window (r.grid.pt k.succ) i t)
  between (r : Pattern T) {j k l} (h : j ≤ k) (h' : k ≤ l) (i) (t) :
    min (r.window (r.grid.pt j) i t) (r.window (r.grid.pt l) i t) ≤
      r.window (r.grid.pt k) i t
  late (r : Pattern T) (k) {i} (h : i ∈ A.block) {t} :
    0 < r.window (r.grid.pt k) i t → -T.bound + r.grid.lo ≤ t
  tile (r : Pattern T) (d : FaceIx A.block) (k) (x : Box ι G) (z : ℝ) :
    (∀ i ∈ d.val, x.a i ∈ Set.Ioo 0 (r.window (r.grid.pt k) i (x.t i - z))) →
    x ∈ (A.test.val.star d).mask
  nest (r r' : Pattern T) (gap : r'.collar + r'.grid.rim + 2*r.grid.rim ≤ r.collar)
      {i} (h : i ∈ A.block) {k k'} {t t'}
      (pos : 0 < r'.window (r'.grid.pt k') i t')
      (near : |(t-r.grid.atPt k) - (t'-r'.grid.atPt k')| ≤ 2*r.grid.rim) :
    r'.window (r'.grid.pt k') i t' + (r.collar-r'.collar) ≤ r.window (r.grid.pt k) i t

lemma mask_of_shift {a : Aster ι G} {x : Box ι G} (z w : ℝ)
    (m : { x with t := fun i => x.t i - z - w } ∈ a.mask) : x ∈ a.mask :=
  ⟨m.1,fun i hi => by simpa using m.2 i hi⟩

namespace Template

variable (T : Template A ℓ bw) (g : Grid) (c : ℝ) (le : g.rim ≤ c)

def base (i : ι) : Awning where
  lo := (T.core i).lo - c
  hi := (T.core i).hi + c
  lt := by linarith only [(T.core i).lt,(g.pos.trans_le le)]
  height := (T.core i).height + c
  pos := add_pos (T.core i).pos (g.pos.trans_le le)
  rim := g.rim
  rim_pos := g.pos

/-- The awning on an inserted leaf, for a point or overlap (or cover). -/
def wing (l : g.Loc) (i : ι) : Awning :=
  (T.base g c le i).overlap l.x l.y (by
    simp only [base]
    linarith only [(T.core i).lt,(g.pos.trans_le le),le,l.step])

def sail : Sail A where
  room := T.room
  pos := T.pos
  bound := T.bound
  eventually_bounded := T.eventually_bounded
  window g c le _ l i := (T.wing g c le l i).window

end Template

namespace Pattern

variable {T : Template A ℓ bw} (r : Pattern T.sail)

def wing := T.wing r.grid r.collar r.rim_le

section

variable (l : r.grid.Loc) (i : ι)
lemma lo : (r.wing l i).lo = (T.core i).lo - r.collar + l.y := rfl
lemma hi : (r.wing l i).hi = (T.core i).hi + r.collar + l.x := rfl
lemma ht : (r.wing l i).height = (T.core i).height + r.collar := rfl
lemma rim : (r.wing l i).rim = r.grid.rim := rfl

lemma lower_core :
    (T.core i).hi - (T.core i).lo + r.collar ≤
      (r.wing l i).hi - (r.wing l i).lo := by
  rw [lo,hi]
  linarith only [r.rim_le,l.step]

lemma lower_area :
    (T.core i).area + r.collar * (T.core i).height ≤ (r.wing l i).area := by
  rw [Bar.area,Bar.area,← add_mul]
  exact mul_le_mul (r.lower_core l i)
    (by rw [ht]; exact le_add_of_nonneg_right r.pos.le)
    (T.core i).pos.le (sub_nonneg.mpr (r.wing l i).lt.le)

lemma upper_span (ord : l.Ordinary) :
    (r.wing l i).span ≤ (T.core i).hi - (T.core i).lo + 4*r.collar := by
  rw [Awning.span,lo,hi,rim]
  linarith only [r.rim_le,show l.x ≤ l.y from ord]

variable {i}

lemma ht_le (h : i ∈ A.block) : (r.wing l i).height ≤ (T.bar i).height :=
  (add_le_add le_rfl r.room).trans (T.inset i h).2.2

lemma left (h : i ∈ A.block) :
    (T.bar i).lo + l.y ≤ (r.wing l i).lo - (r.wing l i).rim := by
  rw [lo,rim]
  linarith only [show r.collar ≤ T.room from r.room,r.rim_le,(T.inset i h).1]

lemma right (h : i ∈ A.block) :
    (r.wing l i).hi + (r.wing l i).rim ≤ (T.bar i).hi + l.x := by
  rw [hi,rim]
  linarith only [show r.collar ≤ T.room from r.room,r.rim_le,(T.inset i h).2.1]

lemma span_le (h : i ∈ A.block) :
    (r.wing l i).span ≤ (T.bar i).hi - (T.bar i).lo + l.x - l.y := by
  rw [Awning.span]
  linarith only [r.left l h,r.right l h]

lemma support (h : i ∈ A.block) {t} (p : 0 < (r.wing l i).window t) :
    t ∈ Set.Icc (-T.bound + r.grid.lo) (T.bound + r.grid.hi) := by
  obtain ⟨a,b⟩ := (r.wing l i).pos_iff.mp p
  exact ⟨((add_le_add (T.times i h).1 l.y_mem.1).trans (r.left l h)).trans a.le,
    (b.le.trans (r.right l h)).trans (add_le_add (T.times i h).2 l.x_mem.2)⟩

lemma big (ord : l.Ordinary) (h : i ∈ A.block) : BigWind ℓ (bw i) (r.wind l i) := by
  refine ⟨(r.wing l i).super G ?_ ?_, fun _ _ => rfl⟩
  · apply (r.span_le l h).trans_lt
    linarith only [(T.tile.1 i h).1,show l.x ≤ l.y from ord]
  · exact (T.area i h).trans_lt
      ((lt_add_of_pos_right _ (mul_pos r.pos (T.core i).pos)).trans_le (r.lower_area l i))

end

lemma tile_time {i} (h : i ∈ A.block) (k) {t}
    (p : 0 < (r.wing (r.grid.pt k) i).window t) :
    t - r.grid.atPt k ∈ (T.bar i).times := by
  obtain ⟨a,b⟩ := (r.wing _ _).pos_iff.mp p
  exact ⟨lt_sub_iff_add_lt.mpr ((r.left _ h).trans_lt a),
    sub_lt_iff_lt_add.mpr (b.trans_le (r.right _ h))⟩

lemma le_cover (l) (i) : r.wind l i ≤ r.wind r.grid.cover i := by
  intro g
  refine (r.wing l i).mono (r.wing r.grid.cover i) rfl le_rfl ?_ ?_
  · exact add_le_add le_rfl l.y_mem.1
  · exact add_le_add le_rfl l.x_mem.2

instance {T : Template A ℓ bw} : T.sail.Law where
  append r l ord a _ h := T.append a _ _ h (fun _ hi => (r.big l ord (h hi)).1.1)
  ov_min r k i _ :=
    (T.base _ _ r.rim_le i).overlap_apply (r.grid.ord_ov k) _ _
  between r _ _ _ h h' i _ :=
    (T.base _ _ r.rim_le i).min_slide (r.grid.mono h) (r.grid.mono h') _
  late r _ _ h _ p := (r.support _ h p).1
  tile r d k x z under := mask_of_shift z (r.grid.atPt k) (T.tile.2 d _ fun i hi =>
    let m := d.property.1 hi
    let ⟨p,u⟩ := under i hi
    ⟨r.tile_time m k (p.trans u),p,u.trans_le (((r.wing _ i).bound _).trans (r.ht_le _ m))⟩)
  nest r r' gap i _ k k' t t' pos near := by
    obtain ⟨a,b⟩ := (r'.wing _ _).pos_iff.mp pos
    obtain ⟨u,v⟩ := abs_le.mp near
    have core : t ∈ Set.Icc (r.wing (r.grid.pt k) i).lo (r.wing (r.grid.pt k) i).hi := by
      rw [lo,rim] at a
      rw [hi,rim] at b
      rw [lo,hi]
      simp only [Grid.pt] at a b ⊢
      exact ⟨by linarith only [a,u,gap], by linarith only [b,v,gap]⟩
    refine (add_le_add ((r'.wing (r'.grid.pt k') i).bound t') le_rfl).trans
      (le_trans ?_ ((r.wing _ _).core core).ge)
    rw [ht,ht]; exact le_of_eq (by ring)

end Pattern

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Rig
