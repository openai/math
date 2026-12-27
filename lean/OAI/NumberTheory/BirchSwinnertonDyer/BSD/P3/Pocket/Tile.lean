module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket.Dial


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket
open Stars Finset
open scoped Classical

/-!
Principal windows of individual mesh indices, their closed support
footprints, and their locality and shortness ("Window increments").
-/
section

namespace Stamp

variable {Y : Yard} {i j : Stamp Y}

/-- Strict predecessors. -/
def before (i : Stamp Y) := i.down.erase i

@[simp] theorem mem_before : i ∈ j.before ↔ i < j := by
  rw [before, mem_erase, mem_down]
  exact and_comm.trans lt_iff_le_and_ne.symm

theorem down_mono (h : i ≤ j) : i.down ⊆ j.down :=
  fun _ ha => mem_down.mpr ((mem_down.mp ha).trans h)

theorem before_sub (i : Stamp Y) : i.before ⊆ i.down := erase_subset _ _

def window (i : Stamp Y) (d : ℝ) := ∑ j ∈ i.down, j.leaf d

def offset (i : Stamp Y) (d : ℝ) := ∑ j ∈ i.before, j.leaf d

theorem window_mono (h : i ≤ j) (d : ℝ) : i.window d ≤ j.window d :=
  sum_le_sum_of_subset_of_nonneg (down_mono h) fun _ _ _ => Window.zero_le _

theorem offset_le (i : Stamp Y) (d : ℝ) : i.offset d ≤ i.window d :=
  sum_le_sum_of_subset_of_nonneg i.before_sub fun _ _ _ => Window.zero_le _

theorem window_eq (i : Stamp Y) (d : ℝ) : i.window d = i.offset d + i.leaf d :=
  (sum_erase_add _ _ (mem_down.mpr le_rfl)).symm

theorem tsupport_sum_iff {ι : Type*} (s : Finset ι) (w : ι → Window) (t : ℝ) :
    t ∈ tsupport (∑ j ∈ s, w j : Window) ↔ ∃ j ∈ s, t ∈ tsupport (w j) := by
  have h : Function.support (∑ j ∈ s, w j : Window) = ⋃ j : s, Function.support (w j) := by
    ext
    rw [Function.mem_support, Window.sum_apply, Ne,
      sum_eq_zero_iff_of_nonneg (fun j _ => (w j).nonneg _)]
    simp
  rw [tsupport, h, closure_iUnion_of_finite]
  simp [tsupport]

theorem leaf_tsupp (i : Stamp Y) (d t : ℝ) :
    t ∈ tsupport (i.leaf d) ↔ t + d ∈ tsupport i.inc := by
  have h : Function.support (i.leaf d) =
      Homeomorph.addRight d ⁻¹' Function.support i.inc := by
    ext
    simp [leaf_apply]
  rw [tsupport, h, ← Homeomorph.preimage_closure]
  rfl

theorem sum_leaf_tsupp (s : Finset (Stamp Y)) (d t : ℝ) :
    t ∈ tsupport (∑ j ∈ s, j.leaf d : Window) ↔
      ∃ j ∈ s, t + d ∈ tsupport j.inc := by
  simp only [tsupport_sum_iff, leaf_tsupp]

theorem sum_leaf_apply (s : Finset (Stamp Y)) (d t : ℝ) :
    Real.exp (t + d) * (∑ j ∈ s, j.leaf d : Window) t =
      ∑ j ∈ s, j.inc (t + d) := by
  rw [Window.sum_apply, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [leaf_apply, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

theorem window_cap (i : Stamp Y) (d t : ℝ) :
    Real.exp (t + d) * i.window d t ≤ Y.f (t+d) + i.lev * Y.σ := by
  rw [window, sum_leaf_apply]
  rw [mul_comm _ Y.σ]
  exact Y.through_le (fun _ hj => lev_mono (mem_down.mp hj)) _

/-- Reference lags in the footprint of the window. -/
def Hit (i : Stamp Y) (x : ℝ) : Prop := ∃ j ≤ i, x ∈ tsupport j.inc

theorem hit_iff (i : Stamp Y) (t d : ℝ) :
    i.Hit (t+d) ↔ t ∈ tsupport (i.window d) := by
  simp only [window, sum_leaf_tsupp, mem_down, Hit]

variable {x y : ℝ}

theorem hit_inc (h : x ∈ tsupport i.inc) : i.Hit x := ⟨i, le_rfl, h⟩

theorem hit_pos (h : 0 < i.inc x) : i.Hit x := hit_inc (subset_closure h.ne')

theorem exists_hit (i : Stamp Y) : ∃ x, i.Hit x := by
  obtain ⟨x,h⟩ := i.inc_pos
  exact ⟨x, hit_pos h⟩

theorem Hit.up (h : i.Hit x) (le : i ≤ j) : j.Hit x := by
  obtain ⟨k,l,h⟩ := h
  exact ⟨k, l.trans le, h⟩

theorem Hit.zero (h : i.Hit x) (zero : i.lev = 0) : x ∈ Set.Icc (1/2) Y.T := by
  obtain ⟨j, l, h⟩ := h
  exact j.free_support (by have := lev_mono l; omega) h

theorem Hit.range (h : i.Hit x) :
    x ≤ i.center + 21 * Y.σ ∧
      (i.center - 21 * Y.σ ≤ x ∨
        (1/3 ≤ x ∧ i.center ∈ Set.Icc (1/3) (Y.T + 1))) := by
  obtain ⟨j,l,h⟩ := h
  have n := abs_le.mp (j.near h)
  refine ⟨by linarith only [n, behind l, Y.σ_pos], ?_⟩
  by_cases e : j.lev = 0
  · right
    obtain ⟨a,b⟩ := locality_free l e
    refine ⟨?_, ?_, ?_⟩ <;> linarith only [(j.free_support e h).1,a,b,Y.gaps]
  · left
    linarith only [n, abs_le.mp (locality_pos l e), Y.σ_pos]

/-- If chosen positive at x, other hits drift at most 100σ, except
possibly earlier when both lags are late. -/
theorem drift (p : 0 < i.inc x) (h : i.Hit y) :
    y ≤ x + 100 * Y.σ ∧ (|y-x| ≤ 100 * Y.σ ∨ (1/4 ≤ x ∧ 1/4 ≤ y)) := by
  have n := abs_le.mp (i.near (subset_closure p.ne'))
  obtain ⟨a,e⟩ := h.range
  refine ⟨by linarith only [n,a,Y.gaps], ?_⟩
  rcases e with b | ⟨b,c,_⟩
  · left
    rw [abs_le]
    constructor <;> linarith only [a,b,n,Y.gaps]
  · right
    constructor <;> linarith only [b,c,n,Y.gaps]

theorem window_short (i : Stamp Y) (d : ℝ) :
    ∃ a b, b - a < Y.T + 10 ∧ ∀ t, 0 < i.window d t → t ∈ Set.Icc a b := by
  have hx (t : ℝ) (p : 0 < i.window d t) := ((i.hit_iff t d).mpr (subset_closure p.ne')).range
  by_cases hc : i.center ∈ Set.Icc (1/3) (Y.T + 1)
  · refine ⟨-d, Y.T + 2 - d, by linarith only, ?_⟩
    intro t p
    rcases hx t p with ⟨u,l|⟨l,_⟩⟩ <;>
      constructor <;> linarith only [u,l,hc.1,hc.2,Y.gaps]
  · refine ⟨i.center - d - 1, i.center - d + 1, by linarith only [Y.T_ge], ?_⟩
    intro t p
    obtain ⟨u,l⟩ := hx t p
    rcases l with l|⟨_,h⟩
    · constructor <;> linarith only [u,l,Y.gaps]
    · exact (hc h).elim

theorem center_bound {T : ℝ} (h : ∀ x, i.Hit x → 0 < x ∧ x ≤ T) :
    |i.center| ≤ T + 1 := by
  obtain ⟨x,p⟩ := i.inc_pos
  have l := abs_le.mp (i.near (subset_closure p.ne'))
  rw [abs_le]
  constructor <;> linarith only [h x (hit_pos p),l,Y.gaps]

theorem in_book (h : ∀ x, i.Hit x → 0 < x ∧ x ≤ Y.T + 1)
    (b : i.lev * Y.σ ≤ 10 * Y.n) : i ∈ Y.book := by
  have cb := center_bound h
  exact Y.mem_book.mpr ⟨b, by linarith only [cb]⟩

theorem down_book (h : ∀ x, i.Hit x → 0 < x ∧ x ≤ Y.T + 1)
    (b : i.lev * Y.σ ≤ 10 * Y.n) : i.down ⊆ Y.book := by
  intro j hj
  have l := mem_down.mp hj
  exact in_book (fun x hj => h x (hj.up l))
    ((mul_le_mul_of_nonneg_right (by exact_mod_cast lev_mono l) Y.σ_pos.le).trans b)

end Stamp

end

section

/-- Tuple of mesh indices. The entries read are at leaves of the
current face (root is ignored); other entries are parked at the
maximal free/zero-layer index on a tile in use on that face. -/
@[ext]
structure Tile (Y : Yard) where
  atVertex : ℝ → Stamp Y

instance {Y : Yard} : CoeFun (Tile Y) (fun _ => ℝ → Stamp Y) :=
  ⟨Tile.atVertex⟩

namespace Tile

variable {Y : Yard}

/-- Tile is in bounds for the face s (state-independent). -/
def On (z : Tile Y) (s : Finset ℝ) : Prop :=
  ∀ i, i ∉ s → z i = Y.last

/-- The closed footprint at lag tuple t, on s. -/
def Foot (z : Tile Y) (A : Pack Y) (s : Finset ℝ) (t : ℝ → ℝ) : Prop :=
  ∀ i ∈ s.erase A.r, (z i).Hit (A.x t i)

def charge (z : Tile Y) : ℕ :=
  ∑ i ∈ Y.V, (z i).charge

def depth (z : Tile Y) (A : Pack Y) (u : Knob) (f : ℝ) :=
  u.pay f A z.charge

/-- Passing the eligible lag bounds and thickness budget. -/
structure Play (z : Tile Y) (A : Pack Y) (u : Knob) : Prop where
  onV : z.On Y.V
  root : z A.r = Y.last
  budget : ∑ i ∈ Y.V, (z i).lev * Y.σ ≤ u.B
  root_lt : A.d < u.T A.r
  band : ∀ i ∈ Y.V.erase A.r, ∀ x, (z i).Hit x → -u.l < A.band i x ∧ x < u.T i

/-- Overlap condition (to use on played tiles). -/
def Overlap (z : Tile Y) (A : Pack Y) (u : Knob) : Prop :=
  ∀ t, z.Foot A A.U t → ∃ B : Pack Y,
    B < A ∧ B.U ⊆ A.U ∧ u.h < B.score A.U t

variable {A B C : Pack Y} {s s' : Finset ℝ} {t t' : ℝ → ℝ}
  {k k' : Dial Y} {u v : Knob} {f : ℝ}
  {w z : Tile Y} {i : ℝ}

theorem On.mono (o : z.On s) (sub : s ⊆ s') : z.On s' :=
  fun i h => o i (fun hi => h (sub hi))

theorem Foot.shrink (h : z.Foot A s t) (sub : s' ⊆ s) :
    z.Foot A s' t :=
  fun _ hi => h _ (erase_subset_erase _ sub hi)

theorem depth_mono (less : u.Z ≤ v.Z) (le : w.charge ≤ z.charge) :
    z.depth A u f ≤ w.depth A v f :=
  Knob.pay_mono _ _ less le

theorem depth_top (top : u.Z = ⊤) : z.depth A u f = ⊤ :=
  Knob.pay_top top _ _ _

theorem Play.up' (p : z.Play A u)
    (l : u.l ≤ v.l) (b : u.B ≤ v.B) (T : ∀ i, u.T i ≤ v.T i) : z.Play A v where
  onV := p.onV
  root := p.root
  budget := p.budget.trans b
  root_lt := p.root_lt.trans_le (T _)
  band i hi x hx := by
    obtain ⟨h,g⟩ := p.band i hi x hx
    exact ⟨(neg_le_neg l).trans_lt h, g.trans_le (T _)⟩

theorem Play.up (p : z.Play A u) (le : u.Wider v) : z.Play A v :=
  p.up' le.l le.B le.T

theorem play_same (e : u.Same v) : z.Play A u ↔ z.Play A v :=
  ⟨fun p => p.up' e.l.le e.B.le (fun i => (congrFun e.T i).le),
    fun p => p.up' e.l.ge e.B.ge (fun i => (congrFun e.T i).ge)⟩

theorem Overlap.up (ov : z.Overlap A u) (le : v.h ≤ u.h) : z.Overlap A v := by
  intro t ht
  obtain ⟨B,b,sub,g⟩ := ov t ht
  exact ⟨B,b,sub,le.trans_lt g⟩

private theorem cost_nonneg (z : Tile Y) (i : ℝ) : 0 ≤ (z i).lev * Y.σ :=
  mul_nonneg (by positivity) Y.σ_pos.le

theorem Play.lev_le (p : z.Play A u) (hi : i ∈ Y.V) : (z i).lev * Y.σ ≤ u.B :=
  le_trans (single_le_sum (fun i _ => cost_nonneg z i) hi) p.budget

namespace Play

section Good

variable (p : z.Play A (k A)) (g : k.Good f)
include p g

theorem lag (hi : i ∈ Y.V.erase A.r) {x : ℝ} (hx : (z i).Hit x) :
    0 < x ∧ x < (k A).T i :=
  ⟨Pack.band_lag_pos ((by linarith only [g.l A] :
    -Y.ρ / 2 ≤ -(k A).l).trans_lt (p.band i hi x hx).1),
    (p.band i hi x hx).2⟩

theorem T_pos (hi : i ∈ Y.V) : 0 < (k A).T i := by
  by_cases e : i = A.r
  · rw [e]
    linarith only [p.root_lt,A.spans,Y.gaps]
  obtain ⟨x,hx⟩ := (z i).exists_hit
  have bounds := p.lag g (mem_erase.mpr ⟨e,hi⟩) hx
  exact bounds.1.trans bounds.2

theorem admissible (sub : s ⊆ Y.V) (ht : z.Foot A s t) :
    -(k A).l < A.score s t ∧ ∀ i ∈ s, A.x t i < (k A).T i := by
  have at_i (i : ℝ) (hi : i ∈ s) :
      -(k A).l < A.band i (A.x t i) ∧ A.x t i < (k A).T i := by
    by_cases e : i = A.r
    · rw [e, Pack.x_r, Pack.band_r]
      exact ⟨by linarith only [g.l A, Y.gaps], p.root_lt⟩
    · exact p.band i (mem_erase.mpr ⟨e, sub hi⟩) _ (ht i (mem_erase.mpr ⟨e,hi⟩))
  exact ⟨Pack.lt_score.mpr ⟨by linarith only [g.l A, Y.gaps],
    fun i h => (at_i i h).1⟩, fun i h => (at_i i h).2⟩

theorem active (sub : s ⊆ Y.V) (hs : A.U ⊆ s) (ht : z.Foot A s t) :
    A.Active s t :=
  ⟨hs, by linarith only [g.l A, (p.admissible g sub ht).1]⟩

theorem trigger (ov : z.Overlap A (k A)) (sub : s ⊆ Y.V) (hs : A.U ⊆ s)
    (ht : z.Foot A s t) :
    ∃ B : Pack Y, B < A ∧ B.U ⊆ A.U ∧ (k A).h < B.score s t := by
  have a := p.active g sub hs ht
  obtain ⟨B,b,bU,score⟩ := ov t (ht.shrink hs)
  have ab : B.Active A.U t :=
    ⟨bU, by linarith only [g.clears A B, g.l B, score, Y.gaps]⟩
  exact ⟨B, b, bU, by rw [a.pack_score ab b]; exact score⟩

theorem packed_pos (hi : i ∈ A.U.erase A.r) :
    0 < (z i).lev := by
  by_contra! h
  obtain ⟨x,hx⟩ := (z i).exists_hit
  have low := (hx.zero (by omega)).1
  have hi' := (p.band i (erase_subset_erase _ A.sub hi) x hx).1
  have small := Pack.band_packed (mem_of_mem_erase hi)
    (show -Y.ρ / 2 < A.band i x by linarith only [hi', g.l A])
  linarith only [low,small]

theorem positive_inc (hi : i ∈ Y.V.erase A.r) {x : ℝ} (hx : 0 < (z i).inc x) :
    0 < x := (p.lag g hi (Stamp.hit_pos hx)).1

theorem down_book (tight : (k A).Tight Y) (hi : i ∈ Y.V.erase A.r) :
    (z i).down ⊆ Y.book :=
  Stamp.down_book (fun _ hx => ⟨(p.lag g hi hx).1,
    (p.lag g hi hx).2.le.trans (tight.2 i (mem_of_mem_erase hi))⟩)
    (tight.1 ▸ p.lev_le (mem_of_mem_erase hi))

theorem bounded (tight : (k A).Tight Y) : (z.charge : ℝ) ≤ Y.size := by
  rw [Yard.size, charge, Nat.cast_sum]
  calc
    _ ≤ ∑ _ ∈ Y.V, Y.toll := by
      refine sum_le_sum fun i hi => ?_
      by_cases e : i = A.r
      · rw [e, p.root, Stamp.charge_free Y.last_lev, Nat.cast_zero]
        linarith only [Y.toll_one]
      exact Y.toll_charge (p.down_book g tight (mem_erase.mpr ⟨e,hi⟩)
        (Stamp.mem_down.mpr le_rfl))
    _ = _ := by rw [sum_const, nsmul_eq_mul, Yard.n]

end Good
end Play

/-- Extend footprint from smaller to larger face; each lag can be
chosen independently. -/
theorem Foot.extend (h : z.Foot A s t) (s' : Finset ℝ) :
    ∃ t', z.Foot A s' t' ∧ t' A.r = t A.r ∧ ∀ i ∈ s, t' i = t i := by
  choose x hx using fun i => (z i).exists_hit
  let t' (i : ℝ) := if i = A.r ∨ i ∈ s then t i else x i + A.p t
  have r : t' A.r = t A.r := _root_.ite_eq_left (.inl rfl)
  refine ⟨t', ?_, r, fun _ hi => _root_.ite_eq_left (.inr hi)⟩
  intro i hi
  have ne := (mem_erase.mp hi).1
  rw [Pack.x, show A.p t' = A.p t by unfold Pack.p; rw [r]]
  dsimp [t']
  split
  · rename_i m
    exact h i (mem_erase.mpr ⟨ne,m.resolve_left ne⟩)
  · rw [add_sub_cancel_right]
    exact hx i

theorem exists_foot (z : Tile Y) (A : Pack Y) (s : Finset ℝ) : ∃ t, z.Foot A s t := by
  have h : z.Foot A ∅ 0 := by simp [Foot]
  obtain ⟨t, ht, _⟩ := h.extend s
  exact ⟨t, ht⟩

theorem Play.eq_pack (p : z.Play A (k A)) (p' : z.Play B (k' B))
    (g : k.Good f) (g' : k'.Good f)
    (h : A.q = B.q) : A = B := by
  obtain ⟨t, ht⟩ := z.exists_foot A Y.V
  have ht' : z.Foot B Y.V t := by
    unfold Foot Pack.x Pack.p Pack.d at *
    rw [← Pack.r_eq h, ← h]
    exact ht
  exact (p.active g (by rfl) A.sub ht).eq_of_q (p'.active g' (by rfl) B.sub ht') h

theorem finite_play (A : Pack Y) (g : k.Good f) :
    Set.Finite {z : Tile Y | z.Play A (k A)} := by
  let readLeaf (z : Tile Y) (i : Y.V.erase A.r) := z i
  refine Set.Finite.of_injOn (f := readLeaf) ?_ ?_
    (Set.Finite.pi' (fun i : Y.V.erase A.r =>
      Y.finite ⌊(k A).B / Y.σ⌋₊ ((k A).T i + 1)))
  · intro z p i
    change z.Play A (k A) at p
    exact ⟨Nat.le_floor ((le_div_iff₀ Y.σ_pos).mpr (p.lev_le (mem_of_mem_erase i.prop))),
      Stamp.center_bound (fun _ hx =>
        ⟨(p.lag g i.prop hx).1, (p.lag g i.prop hx).2.le⟩)⟩
  · intro z p w r e
    change z.Play A (k A) at p
    change w.Play A (k A) at r
    refine Tile.ext (funext fun i => ?_)
    by_cases hi : i ∈ Y.V
    · by_cases h : i = A.r
      · rw [h, p.root, r.root]
      exact congrFun e ⟨i, mem_erase.mpr ⟨h,hi⟩⟩
    · rw [p.onV i hi, r.onV i hi]

/-- A free exterior leaf automatically passes all the bounds. -/
theorem passes_free (g : k.Good f) (ho : i ∉ A.U) (T : Y.T + 1 ≤ (k A).T i)
    {c : Stamp Y} (zero : c.lev = 0) {x : ℝ} (hx : c.Hit x) :
    -(k A).l < A.band i x ∧ x < (k A).T i := by
  obtain ⟨l,r⟩ := hx.zero zero
  have b := Pack.band_late ho (show 1/4 ≤ x by linarith)
  constructor <;> linarith only [b,g.l A,r,T,Y.gaps]

variable {m : Finset ℝ}

/-- Leafwise resize, allowing restoration of free unmarked toll-free choices. -/
def Resize (z w : Tile Y) (A : Pack Y) (m : Finset ℝ) : Prop :=
  ∀ i, w i ≤ z i ∨ (i ∉ A.U ∧ i ∉ m ∧ (w i).lev = 0)

namespace Resize

variable (h : z.Resize w A m)
include h

theorem lev (i : ℝ) : (w i).lev ≤ (z i).lev := by
  rcases h i with l|⟨_,_,e⟩
  · exact Stamp.lev_mono l
  · rw [e]; exact Nat.zero_le _

theorem charge_le : w.charge ≤ z.charge := by
  refine sum_le_sum fun i _ => ?_
  rcases h i with l|⟨_,_,e⟩
  · exact Stamp.charge_mono l
  · rw [Stamp.charge_free e]; exact Nat.zero_le _

theorem depth_ge : z.depth A u f ≤ w.depth A u f := depth_mono le_rfl h.charge_le

theorem play (p : z.Play A (k A)) (g : k.Good f) (c : k.Carries m)
    (onV : w.On Y.V) (root : w A.r = Y.last) : w.Play A (k A) where
  onV := onV
  root := root
  budget := le_trans (sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast h.lev i) Y.σ_pos.le) p.budget
  root_lt := p.root_lt
  band i hi x hx := by
    rcases h i with l|⟨ho,hm,e⟩
    · exact p.band i hi x (hx.up l)
    · exact passes_free g ho (c A i (mem_of_mem_erase hi) hm) e hx

theorem overlap (ov : z.Overlap A u) : w.Overlap A u := by
  intro t ht
  refine ov t (fun i hi => (ht i hi).up ?_)
  exact (h i).resolve_right (fun r => r.1 (mem_of_mem_erase hi))

end Resize

/-- Drop vertices off the face by replacing by a free placeholder. -/
def trim (z : Tile Y) (s : Finset ℝ) : Tile Y :=
  ⟨fun i => if i ∈ s then z i else Y.last⟩

theorem trim_eq (z : Tile Y) (hi : i ∈ s) : z.trim s i = z i :=
  _root_.ite_eq_left hi

theorem trim_on (z : Tile Y) (s : Finset ℝ) : (z.trim s).On s :=
  fun _ h => _root_.ite_eq_right h

theorem resize_trim (z : Tile Y) (hs : A.U ⊆ s) :
    z.Resize (z.trim s) A s := by
  intro i
  by_cases hi : i ∈ s
  · exact .inl (z.trim_eq hi).le
  · rw [trim_on _ _ _ hi]
    exact .inr ⟨fun h => hi (hs h), hi, Y.last_lev⟩

theorem Play.trim (p : z.Play A (k A)) (g : k.Good f)
    (face : k.Show s) (hs : A.U ⊆ s) :
    (z.trim s).Play A (k A) :=
  (z.resize_trim hs).play p g face.carries ((z.trim_on s).mono face.sub)
    ((z.trim_eq (hs A.mem)).trans p.root)

def set (z : Tile Y) (i : ℝ) (c : Stamp Y) : Tile Y :=
  ⟨Function.update z.atVertex i c⟩

@[simp] theorem set_self (z : Tile Y) (i : ℝ) (c : Stamp Y) :
    z.set i c i = c :=
  Function.update_self ..

theorem set_ne (z : Tile Y) {j : ℝ} (ne : j ≠ i) (c : Stamp Y) :
    z.set i c j = z j :=
  Function.update_of_ne ne ..

variable {c : Stamp Y}

theorem set_le (le : c ≤ z i) (j : ℝ) : z.set i c j ≤ z j := by
  obtain rfl|ne := eq_or_ne j i
  · simpa only [set_self]
  · exact (z.set_ne ne c).le

theorem resize_set (A : Pack Y) (le : c ≤ z i) : z.Resize (z.set i c) A Y.V :=
  fun _ => .inl (set_le le _)

theorem On.set (o : z.On s) (hi : i ∈ s) (c : Stamp Y) :
    (z.set i c).On s := by
  intro j hj
  have ne : j ≠ i := by rintro rfl; contradiction
  exact (z.set_ne ne c).trans (o _ hj)

theorem Play.set (p : z.Play A (k A)) (g : k.Good f)
    (hi : i ∈ Y.V.erase A.r) (le : c ≤ z i) :
    (z.set i c).Play A (k A) :=
  (resize_set A le).play p g
    (fun _ _ hi ho => (ho hi).elim)
    (p.onV.set (mem_of_mem_erase hi) c)
    ((z.set_ne (mem_erase.mp hi).1.symm c).trans p.root)

theorem set_charge_lt (hi : i ∈ Y.V) (pos : 0 < (z i).lev) (lt : c < z i) :
    (z.set i c).charge < z.charge := by
  refine sum_lt_sum (fun _ _ => Stamp.charge_mono (set_le lt.le _)) ⟨i, hi, ?_⟩
  rw [set_self]
  exact Stamp.charge_lt lt pos.ne'

end Tile

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket
