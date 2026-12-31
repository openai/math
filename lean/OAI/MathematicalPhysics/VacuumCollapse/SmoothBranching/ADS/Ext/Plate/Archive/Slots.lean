module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Archive.Bricks
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Simple

/-!
# Slots in the optical plate archive

Islands in the energy graph (ADS, approximate integrals in roptic):
reference patches with their own exact first integral, and how they
are read in any later stage and kept from generation to generation.
See in particular `Season.retrieve` and `Keep.advance`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Archive

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Ultra

/-!
## Prerequisites to read the stamps

We specialize the year parameters and their links to what the patch
system needs; these assumptions are `Season`. Under them, every
entry of an archived set of stamps can be realized by a patch in
the symbol field. We read the frame, and get clearance in the slot
and frequency relations for the year. Then the soundness of the
stamp rules applies.
-/

section

variable [Request] [Design] [Forecast] [Block] [Zoom]

/-- Width slots relative to the current year. -/
abbrev width (y : Slip) (q : ℚ) : ℝ := y.x * c q

/-- Width used for the patches. -/
abbrev gauge (y : Slip) := width y 84

omit [Block] in
theorem gauge_nn (y : Slip) : 0 ≤ gauge y :=
  mul_nonneg y.pos.le (Nat.cast_nonneg _)

/-- Reading all the year parameters needed for stamps. -/
structure Season [Rules] (d : Date) (a : Hall K) (y : Slip) : Prop where
  X : Reads y.X d.slip.X
  nu : Reads y.time.inherited d.slip.time.inherited
  mz : Reads a.mz d.hall.mz
  d_read : Reads a.d d.hall.d
  lane : Ev (d.hall.lane = a.lane)
  pos : 0 < y.X
  exact : ExactPrice (-y.x) y.X
  time_pos : 0 < y.time.inherited
  mz_pos : 0 < a.mz
  mz_int : IntK a.mz
  level : ModelsOn a.level d.hall.level Set.univ
  rot_level (z : Pt K) (θ : K) : a.level (rot θ z).1 = a.level z.1
  shift_level (z : Pt K) (t : K) : a.level (shift t z).1 = a.level z.1
  lip {z u} : u ∈ disc (gauge y) z → High (width y 80) (a.level u - a.level z)
  sound : Sound allowed d.site (gauge y) (width y 80) a (a.aperture/2) (a.d ^ s 350)

/-- Geometry and frequency budget for a stamp in this year. -/
structure Roomy (a : Hall K) (y : Slip) (f : Frame K) : Prop where
  pos : 0 < f.q
  price : Price (-width y 80) f.q
  order : f.lo ≤ f.hi
  lo : floorLevel y.X ≤ f.lo
  hi : a.lane = .main → f.hi ≤ a.d ^ s 640
  freq : 0 < f.freq
  turns {t} : Turn y.time.inherited t → Turn f.freq t
  mz : f.m = a.mz

namespace Roomy
variable {a : Hall K} {y : Slip} {f : Frame K} (h : Roomy a y f)
include h

theorem space {x u} (hx : f.Inside x) (hu : High (width y 80) (u - x)) : Slot f u := by
  have l := h.price.inv h.pos.ne'
  rw [neg_neg] at l
  have d := hu.abs_lt l
  rw [abs_of_pos (inv_pos.mpr h.pos), abs_lt] at d
  constructor
  · linarith only [d.1, hx.1]
  · linarith only [d.2, hx.2]

theorem slot {x} (hx : f.Inside x) : Slot f x :=
  h.space hx (by rw [sub_self]; exact High.zero)

theorem zone {x} (hx : f.Inside (a.level x)) (hr : Reef a x) : Zone a y.X x :=
  ⟨hr, h.lo.trans (h.slot hx).1.le, fun l => (h.slot hx).2.le.trans (h.hi l)⟩

end Roomy

omit [Request] [Design] [Forecast] [Block] [Zoom] in
private theorem div_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : ∃ z : ℤ, a / b = z) : b ≤ a := by
  obtain ⟨z, h⟩ := h
  rw [← one_le_div hb, h]
  have hp := h ▸ div_pos ha hb
  exact_mod_cast (Int.add_one_le_iff.mpr (Int.cast_pos.mp hp) : (0:ℤ)+1 ≤ z)

namespace Season
variable [Rules] {d : Date} {a : Hall K} {y : Slip} (h : Season d a y)
include h

theorem power (q : ℚ) : ExactPrice (-width y q) (y.X ^ c q) := by
  simpa only [mul_neg, mul_comm (y.x)] using h.exact.pow (c q)

theorem floor : Reads (floorLevel y.X) (floorLevel d.slip.X) :=
  ((Reads.ofNat 10).pow 9).mul ((h.X.pow 10).inv (pow_ne_zero _ h.pos.ne'))

theorem link_exists {p : Hy (Frame ℝ)} (hp : Ev (Dated d.hall d.slip p)) :
    ∃ f : Frame K, f.Link p := by
  have qp : Ev (|p.q| ≤ d.slip.X ^ c 80) := hp.mono fun b =>
    (abs_of_pos (zero_lt_one.trans_le b.q)).trans_le b.q_bound
  obtain ⟨q, z⟩ := read_bounded (h.X.pow (c 80)) qp
  obtain ⟨l, L⟩ := read_bounded z (hp.mono fun b => b.lo)
  obtain ⟨r, R⟩ := read_bounded z (hp.mono fun b => b.hi)
  obtain ⟨t, T⟩ := read_bounded z (hp.mono fun b => b.freq)
  exact ⟨⟨l, r, q, t, a.mz⟩, L, R, z, T, h.mz.congr (hp.mono fun b => b.mz.symm)⟩

theorem roomy {p : Hy (Frame ℝ)} (hp : Ev (Dated d.hall d.slip p))
    {f : Frame K} (hf : f.Link p) : Roomy a y f := by
  have pos : 0 < f.q := zero_lt_one.trans_le (Reads.one.le hf.q (hp.mono fun b => b.q))
  constructor
  · exact pos
  · exact (h.power 80).price.of_le pos.le
      (hf.q.le (h.X.pow _) (hp.mono fun b => b.q_bound))
  · exact hf.lo.le hf.hi (hp.mono fun b => b.ordered)
  · exact h.floor.le hf.lo (hp.mono fun b => b.lo_bound)
  · intro l
    exact hf.hi.le (h.d_read.pow _) ((hp.and h.lane).mono fun b =>
      b.1.hi_bound (b.2.trans l))
  · exact h.time_pos.trans_le (h.nu.le hf.freq ((hp.and (h.nu.ev_pos h.time_pos)).mono
      fun b => div_one b.1.freq_pos b.2 b.1.freq_div))
  · intro t ht
    obtain ⟨z, hz⟩ := ev_exists.mp (hp.mono fun b => b.freq_div)
    have g : IntK (f.freq / y.time.inherited) :=
      ⟨z, (hf.freq.div h.nu h.time_pos.ne').congr hz⟩
    rw [Turn, ← div_mul_cancel₀ f.freq h.time_pos.ne', mul_assoc, mul_div_assoc]
    exact g.mul ht
  · exact (hf.m.congr (hp.mono fun b => b.mz)).uniq h.mz

theorem birth_roomy {r : Rule} {b} (hb : Birth r d a y b) : Roomy a y b.frame :=
  h.roomy hb.dated hb.link

theorem realize {S : Hy (Set Stamp)} (hs : Ev (Roll d.site d.hall d.slip S))
    (r : Hy Stamp) (hr : Ev (r ∈ S)) : ∃ f g, Birth allowed d a y ⟨r, f, g⟩ := by
  have v := (hs.and hr).mono fun b => b.1.stamps _ b.2
  have hp := v.mono And.right
  have hl := v.mono And.left
  obtain ⟨f, hf⟩ := h.link_exists hp
  have u := h.roomy hp hf
  obtain ⟨g, ok, i⟩ := h.sound r (hp.mono fun b => b.toSane) hl f hf u.price u.freq
    (u.mz ▸ h.mz_pos) (u.mz ▸ h.mz_int)
  exact ⟨f, g, hp, hl, hf, ok, i⟩

end Season

end

/-!
## Orbits of a phase point in the zone

The support condition of an archived shard is rotation invariant.
Also basic identities used for recovery with symmetry masks.
-/

section

variable [Zoom]

private theorem euclidean_rot (p : Fin 4 → K) (θ : K) :
    Hall.radius (AxK.rot θ p) = Hall.radius p := by
  apply congrArg Hall.Scalar.sqrt
  rw [dotProduct, dotProduct, Fin.sum_univ_three, Fin.sum_univ_three]
  let x := K.cos θ * p 1 - K.sin θ * p 2
  let y := K.sin θ * p 1 + K.cos θ * p 2
  change x*x + y*y + p 3 * p 3 = p 1 * p 1 + p 2 * p 2 + p 3 * p 3
  dsimp [x, y]
  linear_combination (p 1 ^ 2 + p 2 ^ 2) * K.sin_sq_add_cos_sq θ

theorem radius_rot (z : Pt K) (θ : K) :
    Hall.radius (rot θ z).1 = Hall.radius z.1 :=
  euclidean_rot _ _

theorem length_rot (z : Pt K) (θ : K) :
    Hall.length (rot θ z).2 = Hall.length z.2 :=
  euclidean_rot (ktx 0 z.2) _

theorem radius_shift (z : Pt K) (t : K) :
    Hall.radius (shift t z).1 = Hall.radius z.1 := by
  refine congrArg Hall.length (funext fun i => ?_)
  simp [Hall.spatialPart, shift]

theorem R_rot (a : Hall K) (z : Pt K) (θ : K) :
    a.R (rot θ z).1 = a.R z.1 := by
  rw [Hall.R, Hall.R, radius_rot]

theorem R_shift (a : Hall K) (z : Pt K) (t : K) :
    a.R (shift t z).1 = a.R z.1 := by
  rw [Hall.R, Hall.R, radius_shift]

theorem rot_shift (z : Pt K) (θ t : K) :
    rot θ (shift t z) = shift t (rot θ z) :=
  (rot_read (.rep θ) (shift_read (.rep t) (.rep z))).uniq
    ((shift_read (.rep t) (rot_read (.rep θ) (.rep z))).congr
      (.of_forall (rotR_shift ..).symm))

theorem rot_zoom (z : Pt K) (θ r : K) :
    rot θ (zoom r z) = zoom r (rot θ z) := by
  refine Prod.ext rfl (funext fun i => ?_)
  fin_cases i
  · change θ.cos * (r * z.2 0) - θ.sin * (r * z.2 1)
      = r * (θ.cos * z.2 0 - θ.sin * z.2 1)
    ring
  · change θ.sin * (r * z.2 0) + θ.cos * (r * z.2 1)
      = r * (θ.sin * z.2 0 + θ.cos * z.2 1)
    ring
  · rfl

theorem slit_rot {z : Pt K} (hz : z ∈ slit) (θ : K) : rot θ z ∈ slit := by
  obtain ⟨r, _, hb⟩ := exists_zoom_mem_band hz
  have b := rot_band hb θ
  rw [rot_zoom] at b
  exact fun e => (ne_zero_of_mem_band b) (by simp [zoom, e])

variable [Request] [Design] [Forecast] [Block] [Rules] {d : Date} {a : Hall K} {y : Slip}

theorem Season.zone_rot (h : Season d a y) (X : K) (z : Pt K) (θ : K) :
    Zone a X (rot θ z).1 ↔ Zone a X z.1 := by
  simp only [Zone, Reef, h.rot_level, R_rot]

end

/-!
## Shards

For any part of the collection of stamps in the checkpoint, one
can consider the patchwork recovered in the symbol field using just
that part. Here we formulate the minimal conditions on such a
`Shard`: representative at all finer scales, support in the zone.

These conditions are very easy to preserve when joining disjoint
collections (we add the patches), and are all we need when preparing
the next checkpoint. No re-decoding of the whole patchwork is needed
on that side of the step!

The ingress side of the step will use much stronger properties,
after studying regularity and conservation.
-/

section

abbrev Slice (R : Type) := R × R × R

def sample {R : Type} (g : Graft R) (z : Pt R) : Slice R :=
  (g.cover z, g.H z, g.Y z)

theorem sample_zero [Zoom] {g : Graft K} {z : Pt K} :
    sample g z = 0 ↔ g.ZeroAt z :=
  ⟨fun e => ⟨congrArg Prod.fst e, congrArg (·.2.1) e, congrArg (·.2.2) e⟩,
    fun h => Prod.ext h.1 (Prod.ext h.2.1 h.2.2)⟩

def plus {R : Type} [Add R] (g h : Graft R) : Graft R :=
  ⟨g.cover+h.cover, g.H+h.H, g.Y+h.Y⟩

def pick (a : Hall ℝ) (S : Set Stamp) (σ : ℝ) (x : Pt ℝ) : Slice ℝ :=
  sample (lookup S σ (a.level x.1)) x

def Hit (S : Set Stamp) (l : ℝ) : Prop :=
  ∃ r ∈ S, Slot r.frame l

def Apart (S T : Set Stamp) : Prop :=
  ∀ l, Hit S l → Hit T l → False

section Real
variable {a : Hall ℝ} {S T : Set Stamp} {x : Pt ℝ}

theorem pick_zero (h : ¬ Hit S (a.level x.1)) (σ : ℝ) : pick a S σ x = 0 := by
  unfold Hit at h
  rw [pick, lookup, dite_eq_right h]; rfl

theorem hit_union (l : ℝ) : Hit (S ∪ T) l ↔ Hit S l ∨ Hit T l := by
  simp only [Hit, Set.mem_union, or_and_right, exists_or]

variable [Request] [Design] [Forecast] [Block] [Rules] {p : Stage.Site} {y : Almanac ℝ}

theorem Roll.pick_eq (h : Roll p a y S) {r} (hr : r ∈ S) (hx : Slot r.frame (a.level x.1))
    (σ : ℝ) : pick a S σ x = sample (r.render σ) x := by
  have u : ∃ r ∈ S, Slot r.frame (a.level x.1) := ⟨r, hr, hx⟩
  rw [pick, lookup, dite_eq_left u, h.slots _ _ u.choose_spec.1 u.choose_spec.2 _ hr hx]

theorem Roll.union (h : Roll p a y S) (i : Roll p a y T) (e : Apart S T) :
    Roll p a y (S ∪ T) where
  stamps r hr := Or.elim hr (h.stamps r) (i.stamps r)
  slots l r hr u t ht v := by
    rcases hr with hr|hr <;> rcases ht with ht|ht
    · exact h.slots _ _ hr u _ ht v
    · exact (e l ⟨r, hr, u⟩ ⟨t, ht, v⟩).elim
    · exact (e l ⟨t, ht, v⟩ ⟨r, hr, u⟩).elim
    · exact i.slots _ _ hr u _ ht v

theorem Roll.pick_union (h : Roll p a y S) (i : Roll p a y T) (e : Apart S T) (σ : ℝ) :
    pick a (S ∪ T) σ x = pick a S σ x + pick a T σ x := by
  have g := h.union i e
  by_cases u : Hit S (a.level x.1)
  · have v := e _ u
    obtain ⟨r, hr, hx⟩ := u
    rw [g.pick_eq (Or.inl hr) hx, h.pick_eq hr hx, pick_zero v, add_zero]
  rw [pick_zero u, zero_add]
  by_cases v : Hit T (a.level x.1)
  · obtain ⟨r, hr, hx⟩ := v
    rw [g.pick_eq (Or.inr hr) hx, i.pick_eq hr hx]
  · rw [pick_zero ((hit_union _).not.mpr (not_or.mpr ⟨u, v⟩)), pick_zero v]

end Real

variable [Request] [Design] [Forecast] [Block] [Zoom] [Rules]

/-- Validity of a reading scale (it must work for all our stamps). -/
def Fine (y : Slip) (σ : Hy ℝ) : Prop :=
  ∃ p : ℝ, gauge y < p ∧ ∃ t : K, ExactPrice p t ∧ Reads t σ

/-- Interpretation of a collection of stamps. -/
structure Shard (d : Date) (a : Hall K) (y : Slip) (S : Hy (Set Stamp)) (g : Graft K) : Prop where
  roll : Ev (Roll d.site d.hall d.slip S)
  rep {σ : Hy ℝ} : Fine y σ → ModelsOn (sample g) (pick d.hall S σ) slit
  support {z} : z ∈ slit → ¬ Zone a y.X z.1 → sample g z = 0

variable {d : Date} {a : Hall K} {y : Slip} {S T : Hy (Set Stamp)} {g g' : Graft K}

theorem Shard.union (h : Shard d a y S g) (i : Shard d a y T g') (e : Ev (Apart S T)) :
    Shard d a y (S ∪ T) (plus g g') where
  roll := by
    filter_upwards [h.roll, i.roll, e] with _ r s v
    exact r.union s v
  rep hσ _ hz _ hx := by
    refine ((h.rep hσ hz hx).add (i.rep hσ hz hx)).congr ?_
    filter_upwards [h.roll, i.roll, e] with _ r s v
    exact (r.pick_union s v _).symm
  support {z} hz u := by
    change sample g z + sample g' z = 0
    rw [h.support hz u, i.support hz u, add_zero]

theorem Shard.empty : Shard d a y ∅ blank where
  roll := .of_forall ⟨fun _ h => h.elim, fun _ _ h => h.elim⟩
  rep _ _ _ _ _ := (Reads.zero (A := Slice K)).congr
    (.of_forall (pick_zero (fun ⟨_, h, _⟩ => h.elim) _).symm)
  support _ _ := rfl

variable {r : Rule} {b : Badge}

theorem birth_hit (hb : Birth r d a y b) (hs : Ev (Roll d.site d.hall d.slip S))
    (mem : Ev (b.raw ∈ S)) {σ : Hy ℝ} (fine : Fine y σ)
    {z} (hz : z ∈ slit) {x : Hy (Pt ℝ)} (hx : Reads z x)
    (hit : Ev (Slot b.raw.frame (d.hall.level x.1))) :
    Reads (sample b.g z) (pick d.hall S σ x) := by
  obtain ⟨_, hp, _, ht, he⟩ := fine
  have i := hb.ink _ hp _ _ ht he
  have read : Reads (sample b.g z) (sample (b.raw.render σ) x) :=
    (i.cover hz hx).pair ((i.H hz hx).pair (i.Y hz hx))
  apply read.congr
  filter_upwards [hs, mem, hit] with _ g h e
  exact (g.pick_eq h e _).symm

theorem birth_slot (h : Season d a y) (hb : Birth r d a y b)
    {z : Pt K} {x : Hy (Pt ℝ)} (hx : Reads z x) (hs : Slot b.frame (a.level z.1)) :
    Ev (Slot b.raw.frame (d.hall.level x.1)) :=
  have l := h.level (Set.mem_univ _) hx.fst
  (hb.link.lo.ev_lt l hs.1).and (l.ev_lt hb.link.hi hs.2)

theorem Shard.singleton (h : Season d a y) (hb : Birth r d a y b)
    (rule : ∀ p t, r p t → allowed p t) :
    Shard d a y {b.raw} b.g := by
  have hs : Ev (Roll d.site d.hall d.slip {b.raw}) := by
    filter_upwards [hb.legal, hb.dated] with _ legal dated
    exact ⟨fun _ e => Set.mem_singleton_iff.mp e ▸ ⟨rule _ _ legal, dated⟩,
      fun _ _ e _ _ f _ => Eq.trans e (Eq.symm f)⟩
  have room := h.birth_roomy hb
  refine ⟨hs, ?_, ?_⟩
  · intro σ fine z hz x hx
    by_cases hit : Ev (Slot b.raw.frame (d.hall.level x.1))
    · exact birth_hit hb hs (.of_forall rfl) fine hz hx hit
    · have v : b.g.ZeroAt z := by
        by_contra h0
        exact hit (birth_slot h hb hx (room.slot (hb.ok.support z hz h0).1))
      rw [sample_zero.mpr v]
      apply Reads.zero.congr
      filter_upwards [ev_not.mpr hit] with _ e
      refine (pick_zero ?_ _).symm
      rintro ⟨t, m, u⟩
      exact e (Set.mem_singleton_iff.mp m ▸ u)
  · intro z hz off
    apply sample_zero.mpr
    by_contra h0
    obtain ⟨u, v⟩ := hb.ok.support z hz h0
    exact off (room.zone u v)

end

/-!
## Regularity and conservation for patchwork

A pasteable patch (single island, blank, or whole patchwork) has a
common contract `Mosaic`. It suffices that the pieces at every level
are themselves such patches and the assembled object has a lift.
-/

section

variable [Request] [Design] [Forecast] [Block] [Zoom]

structure Mosaic (a : Hall K) (y : Slip) (g : Graft K) : Prop where
  cover : Regular0 (gauge y) g.cover
  graph : Regular (gauge y) g.H
  correction : Regular (gauge y) g.Y
  time_cover : Time y.time.inherited g.cover
  time_H : Time y.time.inherited g.H
  spin_H : Spin a.mz g.H
  axial : ∀ z ∈ slit, AxialAt g.cover z
  support : ∀ z ∈ slit, ¬ Zone a y.X z.1 → sample g z = 0
  full : ∀ z ∈ slit, g.cover z ≠ 1 → g.Y z = 0
  integral : ∀ z : Pt K, a.Cone (a.aperture/2) z.1 z.2 → drift g.H (pPhi + g.Y) z = 0
  low : ∀ z : Pt K, a.Cone (a.aperture/2) z.1 z.2 →
    a.d ^ s 350 * |pPhi z| ≤ |pPhi z + g.Y z|

variable {a : Hall K} {y : Slip}

theorem mosaic_blank (h : a.d ^ s 350 ≤ 1) : Mosaic a y blank where
  cover := ⟨gauge_nn y, fun {_} _ {_} _ => rfl, fun _ _ => Hol.const _, LiftsOn.const 0, Paid.zero⟩
  graph := .zero (gauge_nn y)
  correction := .zero (gauge_nn y)
  time_cover _ _ _ _ := rfl
  time_H _ _ _ _ := rfl
  spin_H _ _ _ _ := rfl
  axial _ _ _ := rfl
  support _ _ _ := rfl
  full _ _ _ := rfl
  integral z _ := by
    change drift 0 (pPhi + 0) z = 0
    rw [add_zero, Simple.drift_blank]
  low z _ := by
    change _ ≤ |pPhi z + 0|
    rw [add_zero]
    exact mul_le_of_le_one_left (abs_nonneg _) h

theorem birth_mosaic {d : Date} {r : Rule} {b} (hb : Birth r d a y b)
    (m : Roomy a y b.frame) : Mosaic a y b.g where
  cover := hb.ok.regular_cover
  graph := hb.ok.regular_H
  correction := hb.ok.regular_Y
  time_cover _ t := hb.ok.time_cover _ (m.turns t)
  time_H _ t := hb.ok.time_H _ (m.turns t)
  spin_H := m.mz ▸ hb.ok.spin_H
  axial := hb.ok.axial
  support z hz u := by
    apply sample_zero.mpr
    by_contra e
    obtain ⟨i, j⟩ := hb.ok.support z hz e
    exact u (m.zone i j)
  full := hb.ok.full
  integral := hb.ok.integral
  low := hb.ok.low

def join (a : Hall K) (k : K → Graft K) : Graft K :=
  samples fun z => k (a.level z.1)

/-- Gluing along the level. -/
theorem mosaic_join [Rules] {d : Date} (h : Season d a y) {k : K → Graft K}
    (hk : ∀ l, Mosaic a y (k l))
    (glue : ∀ l z, z ∈ slit → High (width y 80) (a.level z.1 - l) →
      sample (k l) z = sample (join a k) z)
    (lift : LiftsOn (sample (join a k)) band) : Mosaic a y (join a k) := by
  let row := fun z : Pt K => k (a.level z.1)
  have hr z : Mosaic a y (row z) := hk _
  have w := gauge_nn y
  have agree {z u} (d0 : u ∈ disc (gauge y) z) (hs : u ∈ slit) :
      sample (row z) u = sample (join a k) u :=
    glue _ u hs (h.lip (mem_disc.mp d0).fst)
  have hol {z u} (hz : z ∈ band) (d0 : u ∈ disc (gauge y) z) :=
    agree d0 (band_subset_slit (disc_subset_band hz w d0))
  have s z t : row (shift t z) = row z := congrArg k (h.shift_level ..)
  have r z t : row (rot t z) = row z := congrArg k (h.rot_level ..)
  constructor
  · refine ⟨w, fun {z} => (hr z).cover.conic, fun z hz => ?_, lift.fst, (fun z => (hr z).cover.paid z)⟩
    exact ((hr z).cover.hol z hz).congr fun _ d0 => congrArg Prod.fst (hol hz d0)
  · refine ⟨w, fun {z} => (hr z).graph.conic, fun z hz => ?_, lift.snd.fst,
      fun z => (hr z).graph.paid z⟩
    exact ((hr z).graph.hol z hz).congr fun _ d0 => congrArg (·.2.1) (hol hz d0)
  · refine ⟨w, fun {z} => (hr z).correction.conic, fun z hz => ?_, lift.snd.snd,
      fun z => (hr z).correction.paid z⟩
    exact ((hr z).correction.hol z hz).congr fun _ d0 => congrArg (·.2.2) (hol hz d0)
  · intro t ht z hz
    change (row _).cover _ = _
    rw [s]
    exact (hr z).time_cover _ ht z hz
  · intro t ht z hz
    change (row _).H _ = _
    rw [s]
    exact (hr z).time_H _ ht z hz
  · intro t ht z hz
    change (row _).H _ = _
    rw [r]
    exact (hr z).spin_H _ ht z hz
  · intro z hz t
    change (row _).cover _ = _
    rw [r]
    exact (hr z).axial z hz t
  · exact fun z => (hr z).support z
  · exact fun z => (hr z).full z
  · intro z hz
    have e : sample (row z) =ᶠ[nhdsZ z] sample (join a k) := by
      filter_upwards [disc_mem_nhdsZ (gauge y), Simple.slit_nhds hz.1] with u d0 hs
      exact agree d0 hs
    refine (Simple.drift_congr ?_ ?_).trans ((hr z).integral z hz)
    · exact e.symm.mono fun _ b => congrArg (·.2.1) b
    · exact e.symm.mono fun u b => congrArg (pPhi u + ·.2.2) b
  · exact fun z => (hr z).low z

end

/-!
## Recomputing the patchwork

Retrieve from an archive, obtaining both a `Shard` and a
`Mosaic`. There might be many stamps. But in any sufficiently small
level disc, it's enough to read one. Either some allocated stamp
can be active somewhere there (its contribution not forced to
vanish by the frame support condition), in which case it fills
the disc by its budget and is read off from the real lookup
throughout; or they all must be zero through that disc, in which
case even if the real lookup does hit a frame, it reads as zero.
Thus nothing need be decided at a level that's on the edge of a
slot. We glue by agreeing with the algorithm.
-/

section

variable [Request] [Design] [Forecast] [Block] [Zoom] [Rules]

variable {d : Date} {a : Hall K} {y : Slip} {S : Hy (Set Stamp)}

def ReadsAround (d : Date) (a : Hall K) (y : Slip) (S : Hy (Set Stamp))
    (l : K) (g : Graft K) : Prop :=
  ∀ (σ : Hy ℝ), Fine y σ →
    ModelsOn (sample g) (pick d.hall S σ) {z | z ∈ slit ∧ High (width y 80) (a.level z.1 - l)}

namespace Season
variable (h : Season d a y) (r : Ev (Roll d.site d.hall d.slip S))
include h r

theorem tile (small : a.d ^ s 350 ≤ 1) (l : K) :
    ∃ g, Mosaic a y g ∧ ReadsAround d a y S l g := by
  by_cases active : ∃ b : Badge, Birth allowed d a y b ∧ Ev (b.raw ∈ S) ∧
    ∃ u, High (width y 80) (u-l) ∧ b.frame.Inside u
  · obtain ⟨b, hb, m, u, hu, i⟩ := active
    have room := h.birth_roomy hb
    refine ⟨b.g, birth_mosaic hb room, ?_⟩
    intro σ f z hz x hx
    have s := hz.2.sub hu
    rw [sub_sub_sub_cancel_right] at s
    exact birth_hit hb r m f hz.1 hx (birth_slot h hb hx (room.space i s))
  · refine ⟨blank, mosaic_blank small, ?_⟩
    intro σ f z hz x hx
    change Reads (0 : Slice K) _
    by_cases hit : Ev (Hit S (d.hall.level x.1))
    · obtain ⟨t, v⟩ := ev_exists.mp hit
      obtain ⟨p, g, b⟩ := h.realize r t (v.mono And.left)
      have e : sample g z = 0 := by
        apply sample_zero.mpr
        by_contra n
        exact active ⟨_, b, v.mono And.left, _, hz.2, (b.ok.support _ hz.1 n).1⟩
      rw [← e]
      exact birth_hit b r (v.mono And.left) f hz.1 hx (v.mono And.right)
    · exact Reads.zero.congr ((ev_not.mpr hit).mono fun n => (pick_zero n _).symm)

/-- The recovered patchwork in this year. -/
theorem retrieve (small : a.d ^ s 350 ≤ 1) :
    ∃ g, Shard d a y S g ∧ Mosaic a y g := by
  choose k u ink using h.tile r small
  let g := join a k
  have read (σ : Hy ℝ) (f : Fine y σ) :
      ModelsOn (sample g) (pick d.hall S σ) slit := by
    intro z hz x hx
    exact ink (a.level z.1) σ f ⟨hz, by rw [sub_self]; exact High.zero⟩ hx
  have fine : Fine y (rep (mon (gauge y + 1))) :=
    ⟨_, lt_add_one _, _, ExactPrice.mon _, .rep _⟩
  have v : Mosaic a y g := by
    refine mosaic_join h u ?_ ((read _ fine).mono band_subset_slit).lifts
    intro l z hz e
    exact (ink l _ fine ⟨hz, e⟩ (.rep z)).uniq (read _ fine hz (.rep z))
  exact ⟨g, ⟨r, read _, v.support _⟩, v⟩

end Season

end

/-!
## Advancing the date

The raw laws on frequencies fit the stamp system exactly: an allocated
stamp stays allocated, with the same bounds on its slot, and its
frequency remains a multiple of the inherited frequency. The whole
year's patchwork is still good at the next finer scale.
-/

section

theorem floor_anti {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {x y : R} (hx : 0 < x) (hxy : x ≤ y) : floorLevel y ≤ floorLevel x :=
  mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos hx 10)
    (pow_le_pow_left₀ hx.le hxy 10)) (by positivity)

variable [Request] [Design] [Forecast] [Block]

theorem dated_advance {u v : Almanac ℝ} (hu : 0 < u.X) (huv : u.X ≤ v.X)
    (ht : 0 < u.time.inherited)
    (hv : ∃ i : ℤ, u.time.inherited / v.time.inherited = i)
    {a : Hall ℝ} {p : Frame ℝ} (h : Dated a u p) : Dated a v p where
  toSane := h.toSane
  lo_bound := (floor_anti hu huv).trans h.lo_bound
  hi_bound := h.hi_bound
  q_bound := h.q_bound.trans (pow_le_pow_left₀ hu.le huv _)
  freq_pos := h.freq_pos
  freq_div := by
    obtain ⟨i, f⟩ := h.freq_div
    obtain ⟨j, d⟩ := hv
    exact ⟨i*j, by rw [Int.cast_mul, ← f, ← d, ← mul_div_assoc, div_mul_cancel₀ _ ht.ne']⟩
  mz := h.mz

variable [Zoom] [Rules]

structure Advance (d d' : Date) (a : Hall K) (y y' : Slip) : Prop where
  first : Season d a y
  second : Season d' a y'
  step : y.x < y'.x
  site : Ev (d'.site = d.site)
  hall : Ev (d'.hall = d.hall)
  inheritance : Ev (∃ i : ℤ, d.slip.time.inherited / d'.slip.time.inherited = i)

namespace Advance
variable {d d' : Date} {a : Hall K} {y y' : Slip} (h : Advance d d' a y y')
include h

theorem jump : 2 * y.X < y'.X := by
  have p := (Price.ofNat 2).mul h.first.exact.price
  rw [zero_add] at p
  have b := (p.high (neg_lt_neg h.step)).abs_lt h.second.exact.low
  rw [abs_of_pos h.second.pos] at b
  exact (le_abs_self _).trans_lt b

theorem grows : y.X < y'.X :=
  lt_trans (lt_mul_of_one_lt_left h.first.pos one_lt_two) h.jump

theorem double : 2 * y'.X⁻¹ < y.X⁻¹ := by
  rw [← div_eq_mul_inv, ← one_div y.X, div_lt_div_iff₀ h.second.pos h.first.pos, one_mul]
  exact h.jump

theorem clears : seam y'.X ≤ line y.X := by
  rw [seam, line, div_eq_mul_inv 2]
  exact add_le_add le_rfl h.double.le

theorem zone {x} (hx : Zone a y.X x) : Zone a y'.X x :=
  ⟨hx.1, (floor_anti h.first.pos h.grows.le).trans hx.2.1, hx.2.2⟩

theorem fine {σ : Hy ℝ} (hf : Fine y' σ) : Fine y σ :=
  have u : gauge y ≤ gauge y' := mul_le_mul_of_nonneg_right h.step.le (Nat.cast_nonneg _)
  let ⟨p, hp, t⟩ := hf
  ⟨p, u.trans_lt hp, t⟩

theorem shard {S : Hy (Set Stamp)} {g} (s : Shard d a y S g) : Shard d' a y' S g where
  roll := by
    filter_upwards [s.roll, h.first.X.ev_pos h.first.pos, h.first.X.ev_lt h.second.X h.grows,
      h.first.nu.ev_pos h.first.time_pos, h.inheritance, h.site, h.hall] with _ r u v t i p a'
    rw [p, a']
    exact ⟨fun x hx => ⟨(r.stamps x hx).1, dated_advance u v.le t i (r.stamps x hx).2⟩,
      r.slots⟩
  rep hf _ hz _ hx := (s.rep (h.fine hf) hz hx).congr
    (h.hall.mono (by intro i e; dsimp only; rw [e]))
  support hz u := s.support hz (fun e => u (h.zone e))

end Advance

end

/-!
## Keeping the patches while joining two new ones

The patchwork and a background energy graph are carried into the
next year. We extend with two new islands (resource `Finale`), and
preserve an exact overlay formula and a conditional axial symmetry,
including on the old patches. See `Keep.advance`.

This argument does not preserve the background: rather, the
difference between background and patched graph is exactly preserved
as long as we don't re-decode. (The result here prepares the archiving
of the background.)
-/

section

variable [Request] [Design] [Forecast] [Block] [Zoom] [Rules]

/-- Matching the patchwork, a background, and the patched graph.
Through a radial bound, require axial symmetry on the background
where not fully covered. -/
structure Keep (d : Date) (a : Hall K) (y : Slip)
    (S : Hy (Set Stamp)) (g : Graft K) (r : K) (B H : Fn K) : Prop
    extends Shard d a y S g where
  pasting : ∀ z ∈ slit, H z = g.H z + (1 - g.cover z)*B z
  guard : ∀ z ∈ slit, a.R z.1 ≤ r → g.cover z ≠ 1 → AxialAt B z

variable {d d' : Date} {a : Hall K} {y y' : Slip}
  {S : Hy (Set Stamp)} {g : Graft K} {r : K} {B H J : Fn K}

namespace Keep

theorem off (h : Keep d a y S g r B H) {z} (hz : z ∈ slit) (e : ¬ Zone a y.X z.1) :
    B z = H z := by
  have m := sample_zero.mp (h.support hz e)
  rw [h.pasting z hz, m.1, m.2.1, zero_add, sub_zero, one_mul]

theorem axial (h : Keep d a y S g r B H) (s : Season d a y)
    {z} (hz : z ∈ slit) (hr : a.R z.1 ≤ r) (e : ¬ Zone a y.X z.1) : AxialAt H z := by
  intro θ
  have c := (sample_zero.mp (h.support hz e)).1
  rw [← h.off hz e, ← h.off (slit_rot hz θ) ((s.zone_rot ..).not.mpr e)]
  exact h.guard z hz hr (c ▸ zero_ne_one) θ

theorem debut (s : Season d a y) (m : Debut Rules.vortex d a y H) :
    ∃ T : Hy (Set Stamp), ∃ f, Keep d a y T f (line y.X) H H := by
  by_cases l : a.lane = .main
  · refine ⟨∅, blank, .empty, fun z _ => ?_, fun z hz u _ => m.main l z hz u⟩
    change H z = 0 + (1 - 0)*H z
    simp
  obtain ⟨b, h, k, i⟩ := m.disk l
  refine ⟨_, _, .singleton s h (fun _ _ => Or.inl), fun z hz => ?_, i⟩
  rw [k z hz, sub_mul, one_mul, add_sub_cancel]

section
variable {b c : Badge} (hb : Birth Rules.island d' a y' b)
  (hc : Birth Rules.island d' a y' c)

omit [Request] [Design] [Forecast] [Block] [Zoom] [Rules] in
private theorem hit {r : Stamp} {l : ℝ} (h : Hit {r} l) : Slot r.frame l := by
  obtain ⟨_, rfl : _ = _, e⟩ := h
  exact e

include hb hc in
private theorem apart_pair (sep : b.frame.hi < c.frame.lo) :
    Ev (Apart {b.raw} {c.raw}) :=
  (hb.link.hi.ev_lt hc.link.lo sep).mono fun e _ u v =>
    (hit v).1.not_ge ((hit u).2.trans e).le

include hb in
private theorem apart_old (g0 : Shard d a y S g) (s : Season d a y)
    (small : b.frame.hi < floorLevel y.X) :
    Ev (Apart S {b.raw}) := by
  filter_upwards [hb.link.hi.ev_lt s.floor small, g0.roll] with _ e roll
  rintro l ⟨t, m, u⟩ v
  have w := (roll.stamps t m).2.lo_bound
  exact u.1.not_ge (((hit v).2.trans e).le.trans w)

include hb in
private theorem away (s : Season d' a y') {z} (hz : z ∈ slit)
    (n : ¬Slot b.frame (a.level z.1)) : b.g.ZeroAt z := by
  by_contra h
  exact n ((s.birth_roomy hb).slot (hb.ok.support _ hz h).1)

include hb hc in
private theorem neither (s : Season d' a y') (sep : b.frame.hi < c.frame.lo)
    {z} (hz : z ∈ slit) (n : b.g.cover z + c.g.cover z ≠ 1) :
    b.g.cover z ≠ 1 ∧ c.g.cover z ≠ 1 := by
  by_cases e : Slot b.frame (a.level z.1)
  · have q := (away hc s hz (fun j => j.1.not_ge (e.2.trans sep).le)).1
    rw [q, add_zero] at n
    exact ⟨n, q ▸ zero_ne_one⟩
  · have q := (away hb s hz e).1
    rw [q, zero_add] at n
    exact ⟨q ▸ zero_ne_one, n⟩

end

/-- Keeping through all renewals and advancing to the next year.
In the old zone the graph (hence background) is unchanged, with
no new stamps there. In its complement, no old stamps, so the new
background coincides with the new graph. -/
theorem advance (h : Keep d a y S g (line y.X) B H) (p : Advance d d' a y y')
    (same : ∀ z ∈ slit, Zone a y.X z.1 → J z = H z)
    (f : Finale Rules.island d' a y y' J) :
    ∃ T : Hy (Set Stamp), ∃ k, Keep d' a y' T k (seam y'.X) (J + (B - H)) J := by
  obtain ⟨b, c, hb, mb, hc, mc, sep, sc, ax⟩ := f
  have sb := (sep.trans_le (p.second.birth_roomy hc).order).trans sc
  have l := apart_old hb h.toShard p.first sb
  have r := apart_old hc h.toShard p.first sc
  have pair := (Shard.singleton p.second hb (fun _ _ => Or.inr)).union
    (.singleton p.second hc (fun _ _ => Or.inr)) (apart_pair hb hc sep)
  have all := (p.shard h.toShard).union pair
    ((l.and r).mono fun m x u t => ((hit_union _).mp t).elim (m.1 x u) (m.2 x u))
  let bg := J + (B - H)
  have within {z} (hz : z ∈ slit) (e : Zone a y.X z.1) : bg z = B z := by
    change J z + (B z - H z) = B z
    rw [same _ hz e, add_sub_cancel]
  have outside {z} (hz : z ∈ slit) (e : ¬ Zone a y.X z.1) : bg z = J z := by
    change J z + (B z - H z) = J z
    rw [h.off hz e, sub_self, add_zero]
  have covers {z} (hz : z ∈ slit) (e : Zone a y.X z.1) :
      b.g.cover z + c.g.cover z = 0 := by
    rw [(away hb p.second hz (fun v => v.2.not_ge (sb.le.trans e.2.1))).1,
        (away hc p.second hz (fun v => v.2.not_ge (sc.le.trans e.2.1))).1, add_zero]
  refine ⟨_, _, all, fun z hz => ?_, fun z hz u v θ => ?_⟩
  · change J z = (g.H z + (b.g.H z + c.g.H z)) +
      (1 - (g.cover z + (b.g.cover z + c.g.cover z))) * bg z
    rw [mb z hz, mc z hz, ← add_mul]
    by_cases e : Zone a y.X z.1
    · rw [covers hz e, zero_mul, add_zero, add_zero, within hz e, same _ hz e]
      exact h.pasting _ hz
    · have m := sample_zero.mp (h.support hz e)
      rw [m.1, m.2.1, outside hz e, zero_add, zero_add, sub_mul, one_mul, add_sub_cancel]
  · change g.cover z + (b.g.cover z + c.g.cover z) ≠ 1 at v
    change bg (rot θ z) = bg z
    have hs := slit_rot hz θ
    have t := p.first.zone_rot y.X z θ
    by_cases e : Zone a y.X z.1
    · rw [covers hz e, add_zero] at v
      rw [within hz e, within hs (t.mpr e)]
      exact h.guard _ hz (u.trans p.clears) v θ
    · rw [(sample_zero.mp (h.support hz e)).1, zero_add] at v
      rw [outside hz e, outside hs (t.not.mpr e)]
      obtain ⟨l', r'⟩ := neither hb hc p.second sep hz v
      exact ax _ hz u e l' r' θ

end Keep

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Archive
