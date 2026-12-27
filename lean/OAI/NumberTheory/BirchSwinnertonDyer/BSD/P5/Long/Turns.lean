module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Long.Setting.Market
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Long.Taste

/-!
# Two changes of center

Entrance cut to a time bin, exit using a single auxiliary probe spoke.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Long

open CategoryTheory P3.Stars P4

/-! ### Interval subdivision -/

structure Strip where
  lo : ℝ
  hi : ℝ
  le : lo ≤ hi
  closed : Bool

namespace Strip

def set (s : Strip) : Set ℝ :=
  if s.closed then Set.Icc s.lo s.hi else Set.Ico s.lo s.hi

def width (s : Strip) := s.hi-s.lo

variable (s : Strip)

lemma nonneg : 0 ≤ s.width := sub_nonneg.mpr s.le

lemma bound {x} (hx : x ∈ s.set) : x ∈ Set.Icc s.lo s.hi := by
  unfold set at hx
  split at hx
  · exact hx
  · exact ⟨hx.1,hx.2.le⟩

lemma ord : s.set.OrdConnected := by unfold set; split <;> infer_instance

lemma rect {ι : Type*} {I : Finset ι} {i j}
    (hi : i ∈ I) (hj : j ∈ I) :
    RectSector I {t | t i - t j ∈ s.set} := by
  unfold set
  split
  · exact .Icc hi hj ..
  · exact .Ico hi hj ..

def mark (n k : ℕ) := s.lo + k * (s.width / n)

lemma mono (n) : Monotone (s.mark n) := by
  intro i j h
  have := s.nonneg
  unfold mark
  gcongr


variable {n : ℕ}

def part (k : Fin n) : Strip :=
  ⟨s.mark n k, s.mark n (k.val+1), s.mono n (Nat.le_succ _), s.closed && k.val+1 == n⟩

lemma first (n) : s.mark n 0 = s.lo := by simp [mark]

lemma last (h : 0 < n) : s.mark n n = s.hi := by
  unfold mark width
  rw [mul_div_cancel₀ _ (by positivity)]
  ring

lemma low (k : Fin n) : s.lo ≤ (s.part k).lo :=
  (s.first n).symm.trans_le (s.mono n (Nat.zero_le _))

lemma high (k : Fin n) : (s.part k).hi ≤ s.hi :=
  (s.mono n k.isLt).trans_eq (s.last (by have := k.isLt; omega))

lemma width_part (k : Fin n) : (s.part k).width = s.width / n := by
  simp only [width,part,mark,Nat.cast_add,Nat.cast_one]
  ring

lemma sub (k : Fin n) : (s.part k).set ⊆ s.set := by
  intro x hx
  obtain ⟨a,b⟩ := (s.part k).bound hx
  unfold set
  split
  · exact ⟨(s.low k).trans a,b.trans (s.high k)⟩
  · next h =>
      rw [set, _root_.ite_eq_right (by simp [part,h])] at hx
      exact ⟨(s.low k).trans a,hx.2.trans_le (s.high k)⟩

lemma stays {i j : Fin n} {x y}
    (hx : x ∈ (s.part i).set) (hy : y ∈ (s.part j).set) (h : x ≤ y) :
    i ≤ j := by
  by_contra! lt
  have ji : j.val+1 ≤ i.val := lt

  have ne : j.val+1 ≠ n := (ji.trans_lt i.isLt).ne
  rw [set, _root_.ite_eq_right (by simp [part,ne])] at hy
  exact hy.2.not_ge (((s.mono n ji).trans ((s.part i).bound hx).1).trans h)

lemma unique {i j : Fin n} {x}
    (hx : x ∈ (s.part i).set) (hy : x ∈ (s.part j).set) : i = j :=
  (s.stays hx hy le_rfl).antisymm (s.stays hy hx le_rfl)

lemma disjoint : Pairwise fun i j : Fin n => Disjoint (s.part i).set (s.part j).set :=
  fun _ _ ne => Set.disjoint_left.mpr fun _ hx hy => ne (s.unique hx hy)

/-- Intervals cover also in degenerate cases (e.g. zero width). -/
lemma cover (h : 0 < n) {x} (hx : x ∈ s.set) :
    ∃ i : Fin n, x ∈ (s.part i).set := by
  by_contra! he
  have step (k) (le : k ≤ n) : s.mark n k ≤ x := by
    induction k with
    | zero => rw [s.first]; exact (s.bound hx).1
    | succ k ih =>
      by_contra! lt
      apply he ⟨k,le⟩
      unfold set
      split
      · exact ⟨ih (by omega),lt.le⟩
      · exact ⟨ih (by omega),lt⟩
  let i : Fin n := ⟨n-1,by omega⟩
  have eq : i.val+1 = n := by dsimp [i]; omega
  apply he i
  simp only [set,part,eq,last _ h,beq_self_eq_true,Bool.and_true] at hx ⊢
  split_ifs at hx ⊢ <;> exact ⟨step _ i.isLt.le,hx.2⟩


end Strip

/-! ### Entrance bins -/

namespace Horizon
variable (h : Horizon)

def field : Strip :=
  ⟨2.08*h.T + 3, 4*h.T - 18, by linarith [h.large], true⟩

lemma tags_pos : 0 < ⌈400*h.T⌉₊ := by have := h.pos; positivity

def bin (t : h.Tags) := h.field.part t

lemma bin_width (t : h.Tags) : (h.bin t).width ≤ 0.005 := by
  rw [bin,Strip.width_part,div_le_iff₀ (by exact_mod_cast h.tags_pos)]
  dsimp [Strip.width,field]
  linarith [Nat.le_ceil (400*h.T),h.large]

lemma bin_thick (t : h.Tags) : 0.002 ≤ (h.bin t).width := by
  rw [bin,Strip.width_part,le_div_iff₀ (by exact_mod_cast h.tags_pos)]
  dsimp [Strip.width,field]
  linarith [Nat.ceil_lt_add_one (by linarith [h.large] : 0 ≤ 400*h.T),h.large]

lemma bin_low (t : h.Tags) : 2.08*h.T + 3 ≤ (h.bin t).lo :=
  h.field.low _

lemma bin_high (t : h.Tags) : (h.bin t).hi ≤ 4*h.T - 18 :=
  h.field.high _

lemma slope_eq : slope h.T = h.P.plane 0 := by
  funext x
  simp [slope,Rope.Config.plane,Rope.width,P]

lemma exit_through :
    Through (h.W .exit) (h.P.window 0) h.shape.V := by
  intro x y hx hy
  refine (add_le_add le_rfl (h.P.window_le _ y)).trans ?_
  rw [← h.slope_eq]
  exact h.shape.exit hx (Set.Ioo_subset_Icc_self ((h.P.window_pos _ _).mp hy))

lemma pos_width {w : Window} (mass : 0 < w.mass) : ∃ x, 0 < w x := by
  by_contra! he
  have e : w = 0 := by ext; exact le_antisymm (he _) (w.nonneg _)
  simp [e] at mass


/-- Entrance windows for offsets 0 (source center), T (others). -/
def capper (t : h.Tags) (d : ℝ) : Rack.Gate :=
  padGate (h.bin t).lo ((h.bin t).hi+d)

def shell (t : h.Tags) (d : ℝ) :=
  (h.capper t d).wind h.shape.V

lemma shell_le (t d) : h.shell t d ≤ h.shape.V :=
  Rack.Gate.wind_le _ _

lemma shell_short (t d) : h.P.Small (h.shell t d) :=
  h.short_V.of_le (fun _ => h.shell_le t d)

lemma shell_eq {t d x} (hx : x ∈ Set.Icc (h.bin t).lo ((h.bin t).hi+d)) :
    h.shell t d x = h.shape.V x :=
  (congrArg (_ * ·) ((h.capper t d).one _ hx)).trans (mul_one _)

lemma shell_pos (t) {d} (hd : 0 ≤ d) :
    ∃ x, 0 < h.shell t d x := by
  refine ⟨(h.bin t).lo, ?_⟩
  rw [h.shell_eq ⟨le_rfl, (h.bin t).le.trans (le_add_of_nonneg_right hd)⟩]
  exact h.P.scale_pos.trans_le (h.shape.V_plateau
    ⟨by linarith [h.bin_low t,h.large],
     by linarith [(h.bin t).le.trans (h.bin_high t),h.large]⟩)

lemma shell_bound {t d x} (hx : 0 < h.shell t d x) :
    x ∈ Set.Icc ((h.bin t).lo - 0.005) ((h.bin t).hi+d+0.005) :=
  padGate_bound hx


lemma entrance_through (t) :
    Through (h.shell t 0) (h.shell t h.T) (h.P.window 0) := by
  intro x y hx hy
  obtain ⟨a,b⟩ := h.shell_bound hx
  obtain ⟨c,d⟩ := h.shell_bound hy
  have gap := h.bin_width t
  unfold Strip.width at gap
  rw [h.P.window_eq, ← h.slope_eq]
  · exact (add_le_add
      (mul_le_mul_of_nonneg_left (h.shell_le _ _ x) (Real.exp_pos _).le)
      (h.shell_le _ _ y)).trans (h.shape.entrance (by linarith [h.bin_low t,h.large]))
  · rw [P_T]; constructor <;> linarith
end Horizon

namespace Setting
variable (g : Setting)

lemma report {n : ℤ} {a b : g.Test} (sa : g.Stock n a) (sb : g.Stock n b)
    (face : b.face = insert b.center a.face) (sw : Swing a b)
    (pos : ∀ k, b.Leaf k → ∃ x, 0 < b.wind k x)
    {l u : ℝ} (bounds : ∀ x, 0 < b.wind a.center x → x ∈ Set.Icc l u)
    (gap : u < l + 1) (e : g.Step a b) :
    g.Turn n e ∧ l ≤ e.lo ∧ e.hi ≤ u := by
  obtain ⟨x,hx⟩ := pos a.center ⟨sw.sub a.mem, sw.ne⟩

  have ne : e.advances ≠ ∅ := by
    rw [e.advances_move sw.ne]
    exact Set.Nonempty.ne_empty ⟨x,hx.ne'⟩
  have h (y) (hy : y ∈ e.advances) := bounds y
    (lt_of_le_of_ne (Window.nonneg ..) (by rw [e.advances_move sw.ne] at hy; exact Ne.symm hy))
  have lo := e.le_lo (fun y hy => (h y hy).1) (fun e => (ne e).elim)
  have hi := e.hi_le (fun y hy => (h y hy).2) (fun e => (ne e).elim)
  exact ⟨⟨sa,sb,sw.ne,face,pos,sw.rev,sw.pair,by linarith⟩,lo,hi⟩

open Relay (initial)
variable {n : ℤ}

lemma cell_face (i : Rope.Center n) :
    (g.cell n i).face = (initial n).map g.ordinary := rfl

lemma cell_wind (i : Rope.Center n) {k} (l : (g.cell n i).Leaf k) :
    (g.cell n i).wind k = g.P.window 0 := by
  obtain ⟨j,-,rfl⟩ := Finset.mem_map.mp l.1
  exact Slice.Test.wind_rename g.route (g.P.cell 0 n i) j

abbrev depart (n : ℤ) := g.market (initial n)

/-! ### Entrance -/

section
variable (i : Rope.Center n) (t : g.Tags)

def lag (k : ℝ) := if k = g.ordinary i then 0 else g.T

def arrival : g.Local g.probe :=
  .mk _ (g.sheet (initial n)) (g.probe_sheet _) (g.sheet_axes _)
    (fun k => g.shell t (g.lag i k)) (fun _ _ _ => g.shell_short _ _)


def net : Sector :=
  g.zone (initial n) i ∩ (g.time i ⁻¹' (g.bin t).set)

def total : Sector :=
  g.zone (initial n) i ∩ (g.time i ⁻¹' g.field.set)

lemma rect_net : RectSector (g.sheet (initial n)) (g.net i t) :=
  (g.rect_zone i.property).inter ((g.bin t).rect (g.here i.property) (g.probe_sheet _))

lemma rect_total : RectSector (g.sheet (initial n)) (g.total i) :=
  (g.rect_zone i.property).inter (g.field.rect (g.here i.property) (g.probe_sheet _))

lemma total_floor : g.total i ⊆ g.floor (initial n) i := by
  rintro z ⟨zone,⟨lo,hi⟩⟩
  change 2.08*g.T + 3 ≤ g.time i z at lo
  change g.time i z ≤ 4*g.T - 18 at hi
  exact ⟨zone.1, by linarith [g.large], by linarith⟩

lemma net_sub : g.net i t ⊆ g.total i :=
  fun _ h => ⟨h.1,g.field.sub t h.2⟩

lemma total_iUnion : g.total i = ⋃ t, g.net i t := by
  refine Set.Subset.antisymm ?_ (Set.iUnion_subset (g.net_sub i))
  rintro z ⟨zone,x⟩
  obtain ⟨t,ht⟩ := g.field.cover g.tags_pos x
  exact Set.mem_iUnion.mpr ⟨t,zone,ht⟩

lemma net_disjoint : Pairwise (fun t u => Disjoint (g.net i t) (g.net i u)) :=
  fun _ _ ne => Set.disjoint_left.mpr fun _ h k => ne (g.field.unique h.2 k.2)

lemma arrival_time {z} (hz : z ∈ g.net i t) (k) (l : (g.depart n).Leaf k) :
    z k - z g.probe ∈ Set.Icc (g.bin t).lo ((g.bin t).hi+g.lag i k) := by
  obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp ((Finset.mem_insert.mp l.1).resolve_left l.2)
  change g.time j z ∈ _
  obtain ⟨a,b⟩ := (g.bin t).bound hz.2
  change (g.bin t).lo ≤ g.time i z at a
  change g.time i z ≤ _ at b
  obtain ⟨c,d⟩ := g.zone_diff hz.1 hj
  unfold lag
  split
  · next eq =>
      rw [g.ordinary.injective eq, add_zero]
      exact ⟨a,b⟩
  · constructor <;> linarith

lemma arrival_collar : g.Collar (g.depart n) (g.arrival i t) (g.net i t) :=
  fun k l => .inr ⟨_,_,rfl,fun _ hz => g.arrival_time i t hz k l⟩

lemma arrival_clip : (g.depart n).Clip (g.arrival i t) (g.net i t) where
  sub := Finset.Subset.rfl
  center := rfl
  wind _ _ := g.shell_le _ _

  face := rfl
  sector := (g.rect_net i t).isSector
  plateau _ hz k l := g.shell_eq (g.arrival_time i t hz k l)

lemma arrival_stock : g.Stock n (g.arrival i t) where
  axes := (g.market_stock (in_next n)).axes
  admit k _ := .clip _ _ ⟨(g.bin t).lo,
    by linarith [g.bin_low t,g.large],
    by linarith [g.bin_high t,(g.bin t).le,g.large],
    by linarith,
    by
      have lagpos : 0 ≤ g.lag i k := by unfold lag; split; exact le_rfl; exact g.pos.le
      have w := g.bin_thick t
      unfold Strip.width at w
      linarith⟩

lemma arrival_med :
    (g.global (g.arrival i t)).wind (g.cell n i).center = g.shell t 0 := by
  change g.shell t (g.lag i (g.ordinary i)) = _
  simp [lag]

lemma entrance : Swing (g.cell n i) (g.global (g.arrival i t)) where
  ne := g.ordinary_probe _
  sub := g.map_sheet _
  rev h := (g.probe_fresh _ h).elim
  pair k l _ := by
    rw [g.cell_wind i l,g.arrival_med i t]
    change Through _ (g.shell _ (g.lag i k)) _
    have ne : k ≠ g.ordinary i := l.2
    rw [lag,_root_.ite_eq_right ne]
    exact g.entrance_through t


lemma entrance_report (e : g.Step (g.cell n i) (g.global (g.arrival i t))) :
    g.Turn n e ∧ 2.08*g.T + 2 ≤ e.lo ∧ e.hi ≤ 4*g.T - 10 := by
  have gap := g.bin_width t
  unfold Strip.width at gap
  have h := g.report (g.cell_stock n i) (stock_global (g.arrival_stock i t)) rfl
    (g.entrance i t)
    (fun k _ => g.shell_pos t (by unfold lag; split; exact le_rfl; exact g.pos.le))
    (by rw [g.arrival_med i t]; exact fun _ hx => g.shell_bound hx)
    (by linarith) e
  exact ⟨h.1,(le_trans (by linarith [g.bin_low t,g.large]) h.2.1),
    h.2.2.trans (by linarith [g.bin_high t,g.large])⟩
end

/-! ### Exit -/
section
variable (j : Rope.Center n)

def landing : g.Local (g.ordinary j) :=
  (g.pinned n j).add g.probe (g.W .exit) g.live_probe g.short_exit

lemma landing_wind : (g.landing j).wind g.probe = g.W .exit :=
  Rack.Test.wind_add ..

lemma landing_cover :
    (g.pinned n j).Cover (g.landing j) g.probe (g.ordinary j) (g.W .exit) :=
  .center_of ((g.pinned n j).graft_add (g.probe_fresh _) ..) (g.landing_wind j).ge

lemma landing_face :
    (g.landing j).face = g.sheet (initial n) := rfl


lemma landing_other {k} (l : (g.landing j).Leaf k) (ne : k ≠ g.probe) :
    (g.landing j).wind k = g.P.window 0 := by
  have h := g.landing_cover j
  have l' := ((Rack.Test.graft_leaf_iff h.toGraft).mp l).resolve_left ne
  exact (h.wind l').trans (g.cell_wind j l')

lemma landing_stock : g.Stock n (g.landing j) where
  axes := (g.market_stock (in_next n)).axes
  admit k l := by
    by_cases e : k = g.probe
    · subst k; rw [g.landing_wind]; exact .job _
    · rw [g.landing_other j l e]; exact .cell

lemma tip :
    (g.global (g.landing j)).wind (g.global (g.depart n)).center = g.W .exit :=
  g.landing_wind j

lemma leave : Swing (g.global (g.depart n)) (g.global (g.landing j)) where
  ne := (g.ordinary_probe _).symm
  sub := Finset.Subset.rfl
  rev _ := by
    rw [g.tip]
    exact fun _ hx => g.shape.exit_rev hx
  pair k l ne := by
    rw [g.tip]
    change Through _ ((g.landing j).wind k) _
    rw [g.landing_other j ⟨l.1,ne⟩ l.2]
    exact g.exit_through

lemma leave_pos (k) (l : (g.landing j).Leaf k) : ∃ x, 0 < (g.landing j).wind k x := by
  apply Horizon.pos_width
  by_cases e : k = g.probe
  · subst k; rw [g.landing_wind]
    exact b₀_pos.trans (g.W_gap _)
  · rw [g.landing_other j l e]
    exact b₀_pos.trans g.endpoint_gap


lemma depart_stock (n) : g.Stock n (g.depart n) :=
  g.market_stock (in_next n)

lemma leave_report (e : g.Step (g.global (g.depart n)) (g.global (g.landing j))) :
    g.Turn n e ∧ -2*g.T ≤ e.lo ∧ e.hi ≤ -2*g.T + 0.25 :=
  g.report (stock_global (g.depart_stock n)) (stock_global (g.landing_stock j))
    (Finset.insert_eq_of_mem (g.here j.property)).symm
    (g.leave j) (g.leave_pos j)
    (by rw [g.tip]; exact fun _ hx => g.shape.exit_spec hx)
    (by linarith) e

/-- Exit time cut; automatic at landing. -/
def dock : Sector :=
  g.time j ⁻¹' Set.Icc (2*g.T-0.25) (2*g.T)

lemma rect_dock : RectSector (g.sheet (initial n)) (g.dock j) :=
  .Icc (g.here j.property) (g.probe_sheet _) ..

lemma dock_wet : g.dock j ⊆ g.wet j :=
  Set.preimage_mono (Set.Icc_subset_Icc (by linarith)
    (by linarith [g.large]))

lemma landing_dock : (g.landing j).times ⊆ g.dock j := by
  intro z hz
  have hx : 0 < (g.landing j).wind g.probe (z g.probe - z (g.ordinary j)) :=
    hz _ (g.landing_cover j).leaf
  rw [g.landing_wind] at hx
  obtain ⟨a,b⟩ := g.shape.exit_spec hx
  change z (g.ordinary j) - z g.probe ∈ Set.Icc _ _
  constructor <;> linarith

end
end Setting
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Long
