module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Admission
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.HeadStream
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastAdd
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.EngineAuroraHalo
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.BandSlowPurse
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay

/-!
# Looking in the hall

Admissions, for ADS `dann` (F.D). Here:

* a bundle of assumptions on the geometry and roll for a jar;
* looking at an entry, budgets, and widths through a pose;
* occupancy, wings and grammar;
* exit;
* admission algebra.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped XPay

open ZoomCalc Place G.Head T.Glide
open scoped FastAdd ComplexConjugate Classical

variable [Request] [Design] [Forecast] [Zoom] {b : Book} {j : Jar b}

/-- Basic assumptions for slot analysis. -/
structure Hall (j : Jar b) where
  sprite : Sprite b j.g
  active : j.a.Active sprite
  ready : b.Ready
  venue : j.a.Venue
  tar : j.a.Tariff
  meter : j.a.Meter
  bells : j.a.Bells
  gap {c job} : j.a.works c job → j.a.Gap c job
  receipt {c job} : j.a.works c job → j.a.Receipt c job
  change {c job y} : j.a.works c job → Slate.Owned y job → j.a.Change sprite c job y
  geo : j.Geometry
  reg : j.g.Register b.f
  stream : j.g.Streams b.f
  wide : b.d * c 13.02 ≤ j.wide

/-- A sound showing in a hall. -/
structure Hall.Adapted (s : Show j) extends Hall j where
  ok : s.Sound

namespace Hall

variable (h : Hall j)

abbrev adapt {s : Show j} (hs : s.Sound) : Adapted s := ⟨h, hs⟩

lemma pos (h : Hall j) : 0 < b.f := h.tar.f

lemma blank_pos (_h : Hall j) : 0 < b.blank := by xpay b.yr.pos []

include h

lemma wide_high : 100*b.d ≤ j.wide := le_trans (by xpay b.yr.pos []) h.wide

lemma i3_pos : 0 < b.i 3 := by eprice [h.pos]

lemma i43 : b.i 3 < b.i 4 := by eprice [h.pos]

lemma iwide : b.i 4 < j.wide := lt_of_lt_of_le (by eprice [h.pos]) h.wide

namespace Adapted
omit h

variable {s : Show j} {d : SeatPoint} {c : j.a.Cell} {job : Job b.page}
  {e : Code b.page K} {y : Slate b.page K}

variable (A : Adapted s)

include A

lemma pulse_pos : 0 < s.program.pulse :=
  (by xpay b.yr.pos [] : 0 < b.pulse/2).trans_le A.ok.program.pulse.1

lemma pad_pos : 0 < s.program.pad :=
  (by xpay b.yr.pos [] : 0 < b.pad/2).trans_le A.ok.program.pad.1

lemma pad_le : s.program.pad ≤ 0.2*b.d :=
  A.ok.program.pad.2.trans (by xpay b.yr.pos [])

lemma tz_pos : 0 < s.time :=
  (by xpay b.yr.pos [] : 0 < 0.9*b.tz).trans_le A.ok.time.1

lemma x_pos : 0 < s.x := A.blank_pos.trans_le A.ok.x.1

lemma moderate : s.widths.Moderate b s.x := by
  have ux : s.x ≤ 0.2*b.d := A.ok.x.2.trans (by xpay b.yr.pos [])
  have ut : s.time ≤ 0.2*b.d := A.ok.time.2.trans (by xpay b.yr.pos [])
  exact ⟨⟨le_trans (by xpay b.yr.pos []) A.ok.x.1, ux⟩,
    ⟨A.tz_pos.le, ut⟩, ⟨A.ok.x.1, ux⟩⟩

lemma cost_lt : cost b s.program.level < b.i 3 := by
  unfold cost
  calc
    _ ≤ (3+1)*b.i 2 :=
      mul_le_mul_of_nonneg_right (by gcongr; exact A.ok.program.level.2)
        (by eprice [b.yr.pos])
    _ < _ := by eprice [b.yr.pos]

lemma entry_price (u : s.Entry d c job e y) : Price (-b.i 3) y :=
  fun r => (u.witness.budget r).price.mono (neg_le_neg A.cost_lt.le)

lemma beat (u : s.Active d c job) :
    High 0 (j.beat d - j.a.pulse c job) :=
  u.slot.pulse.high A.pulse_pos

end Adapted

end Hall

/-! ## Reading entries -/

namespace Hall

variable (h : Hall j)

variable {s : Show j} {d : SeatPoint} {c : j.a.Cell} {job : Job b.page}
  {e : Code b.page K} {y : Slate b.page K}

abbrev till (s : Show j) (job : Job b.page) : Fund b.page :=
  pot j.a j.g s.program.level job

lemma owned (u : s.Entry d c job e y) : y.Owned job :=
  fun _ ne => (u.witness.hit ne).job

lemma funded (u : s.Entry d c job e y) : (till s job).Backs y :=
  u.witness.budget

lemma ints (u : s.Entry d c job e y) (r i) : IntK (y r i) :=
  (u.witness.budget r).int i

lemma rect_eq (u : s.Entry d c job e y) : rect y = e.1 :=
  congrArg Prod.fst u.wire

lemma move_entry {d'} (u : s.Entry d c job e y) (v : s.Active d' c job)
    (k : ∀ ⦃r⦄, s.Hit d c job r → s.Hit d' c job r) :
    s.Entry d' c job e y :=
  ⟨v, ⟨u.witness.visible, u.witness.budget, fun ne => k (u.witness.hit ne)⟩, u.wire⟩

section

variable [Wire]

lemma int (u : s.Entry d c job e y) : CartInt y :=
  (Wire.law.int_slate y).mpr (ints u)

include h in
lemma int_e (u : s.Entry d c job e y) : CartInt e := by
  rw [← u.wire]
  exact Wire.law.int_wire (h.venue.int ..) (int u)

lemma funded_e (u : s.Entry d c job e y) : (till s job).Backs e.1 := by
  rw [← rect_eq u]
  exact Wire.law.funded_rect (funded u)
end

/-- Active seat with pre-sky point & view. -/
structure Box (j : Jar b) (c : j.a.Cell) (d : SeatPoint) (q : KV 4) : Prop extends
    j.Seated c d q where
  point : j.Point c d q

include h

lemma box {q} (u : j.Point c d q) : Box j c d q :=
  ⟨h.geo.seating.seated u, u⟩

lemma center (u : s.Active d c job) :
    ∃ q, Box j c d q ∧ j.booth c d q = j.here c d := by
  obtain ⟨_, v, k⟩ := h.geo.seating.center u.lit u.slot.window
  exact ⟨_, h.box v, k⟩

lemma exists_box (u : s.Active d c job) : ∃ q, Box j c d q :=
  let ⟨_, v, _⟩ := h.center u
  ⟨_, v⟩

lemma here (u : s.Active d c job) :
    b.ann.pocketChart (j.here c d) = flight d.1 d.2.2 :=
  let ⟨_, v⟩ := h.exists_box u
  v.here

omit h

namespace Adapted
variable (A : Adapted s)
include A

lemma unique {c' job'} :
    s.Active d c job → s.Active d c' job' → c = c' ∧ job = job' :=
  fun u => A.geo.seating.unique A.ok A.ok u

end Adapted

/-! ## Entries along a track -/

/-- Moderate track with the estimates bundled. -/
structure Gallery (j : Jar b) (w : Widths) (v : ℝ) (c : j.a.Cell) (d : K → SeatPoint)
    (q : K → KV 4) : Prop extends j.Track w v c d q where
  see {t} : t ∈ delta → Box j c (d t) (q t)
  moderate : w.Moderate b v
  cost : j.Tracking w v c d q

variable {w : Widths} {v : ℝ} {d : K → SeatPoint} {q : K → KV 4}

include h in
lemma gallery (hw : w.Moderate b v) (tr : j.Track w v c d q) : Gallery j w v c d q :=
  ⟨tr, fun ht => h.box (tr.point ht), hw, h.geo.weather.tracking hw tr⟩

namespace Gallery

lemma enter (g : Gallery j w v c d q) (hs : s.Sound) {t t'}
    (ht : t ∈ delta) (ht' : t' ∈ delta)
    (u : s.Entry (d t) c job e y) :
    s.Entry (d t') c job e y :=
  move_entry u (g.cost.active hs ht ht' u.toActive) fun _ =>
    g.cost.hit hs u.slot.works ht ht'

end Gallery

namespace Adapted

variable (A : Adapted s) {t : K}
include A

lemma pose_at (hw : w.Moderate b s.x) (pose : s.ZoomPose (w.scope b) d)
    (ht : t ∈ delta) (u : s.Active (d t) c job)
    {q₀} (hq : j.Point c (d t) q₀) :
    ∃ q, Gallery j w s.x c d q ∧ q t = q₀ := by
  obtain ⟨_, tr, k⟩ := A.geo.weather.pose hw pose ht hq (A.beat u)
  exact ⟨_, A.gallery hw tr, k⟩

lemma pose (hw : w.Moderate b s.x) (pose : s.ZoomPose (w.scope b) d)
    (ht : t ∈ delta) (u : s.Active (d t) c job) :
    ∃ q, Gallery j w s.x c d q :=
  let ⟨_, v⟩ := A.exists_box u
  let ⟨_, g, _⟩ := A.pose_at hw pose ht u v.point
  ⟨_, g⟩

lemma pose_day (pose : s.ZoomPose s.day d)
    (ht : t ∈ delta) (u : s.Active (d t) c job) :
    ∃ q, Gallery j s.widths s.x c d q :=
  A.pose A.moderate pose ht u

end Adapted
end Hall

namespace Hall

variable {s : Show j} {d : SeatPoint} {c : j.a.Cell} {job : Job b.page}
  {e : Code b.page K} {y : Slate b.page K}

/-! ## Locating seats -/

namespace Box
variable {q : KV 4} (B : Box j c d q)
include B

lemma patch : q ∈ Glass.patch := B.point.stalls.1

lemma shutter_port : b.Shutter ((j.a.lensAt c).port q) := B.point.stalls.2

lemma port : (j.a.lensAt c).port q ∈ j.a.window c := by
  have a : Price (2*b.d) ((j.a.lensAt c).port q 2 + 0) := B.view.1
  have v : Price b.d ((j.a.lensAt c).port q 3 + 0 - j.a.y c) := B.view.2
  rw [add_zero] at a v
  exact ⟨a, v⟩

lemma pre :
    b.ann.pocketChart ((j.a.lensAt c).port q) = d.2.2 :=
  B.point.screen

end Box

lemma depth {q : KV 4} (h : Hall j) (B : Box j c d q) :
    (j.a.lensAt c).port q 2 = b.ann.level d.2.2 := by
  rw [← B.pre, h.geo.aperture.level (h.geo.atlas.here B.port)]

lemma locate (h : Hall j) {t : Show j} {d' c' job' y'}
    (u : s.Entry d c job e y) (v : t.Entry d' c' job' e y')
    (ne : e ≠ 0) (atX : d.2.2 = d'.2.2) :
    c = c' ∧ job = job' := by
  obtain ⟨_, B⟩ := h.exists_box u.toActive
  obtain ⟨_, B'⟩ := h.exists_box v.toActive
  exact h.venue.unique_lane (h.geo.atlas.neighbors B.port B'.port
      (B.pre.trans (atX.trans B'.pre.symm)))
    (wire_lane (u.wire.trans v.wire.symm) (by rw [u.wire]; exact ne))

/-! ## Occupancy -/

variable {r r' : Ray b.page} {n : Node b.page} {q : KV 4}

abbrev hits (s : Show j) (d) (c) (job) := {r | s.Hit d c job r}

lemma hitsIn (u : s.Entry d c job e y) : y.In (hits s d c job) :=
  fun _ ne => u.witness.hit ne

lemma wing_prior (hn : s.program.Allows n) (hr : r ∈ n.wing) :
    r.node.job = n.job ∧ s.program.Allows r.node := by
  rcases hr with eq|⟨_, eq⟩
  · rw [eq]
    exact ⟨rfl, hn⟩
  refine ⟨?_, Program.allows_prev hn eq⟩
  cases n using Node.cases
  · cases eq
  · cases eq
    rfl

lemma owner (hr : r ∈ n.wing) (hr' : r' ∈ n.wing) (ne : r ≠ r') :
    r.node = n ∨ r'.node = n := by
  rcases hr with eq|⟨_, eq⟩
  · exact .inl eq
  rcases hr' with eq'|⟨_, eq'⟩
  · exact .inr eq'
  exact (ne (congrArg Prod.fst (Option.some.inj (eq.symm.trans eq')))).elim

lemma intercept (B : Box j c d q) (hr : s.Hit d c job r) :
    Price s.program.pad (j.a.intercept c r q) := by
  rw [← B.intercept]
  exact hr.onRay

omit [Request] [Design] [Forecast] in
lemma high_little {a : K} (ha : High 0 a) : a ≺ₖ 1 := by
  rw [← mon_zero]
  exact (high_iff_kstrict.mp ha).down

namespace Adapted
variable (A : Adapted s)
include A

lemma intercepted (B : Box j c d q) (hr : s.Hit d c job r) :
    High 0 (j.a.intercept c r q) :=
  (intercept B hr).high A.pad_pos

lemma wing_hits (u : s.Active d c job) (w : s.Wing d c job n) :
    hits s d c job = n.wing := by
  rcases w with ⟨rfl, yes, nd⟩
  obtain ⟨q, B⟩ := A.exists_box u
  obtain ⟨ins, out⟩ := A.geo.layout.node n u.slot.works A.pad_pos ((B.node ..).mp nd)
  ext r
  constructor
  · intro (hr : s.Hit ..)
    exact out r hr.job (A.intercepted B hr)
  intro hr
  obtain ⟨k, yes⟩ := wing_prior yes hr
  refine ⟨k, yes, ?_⟩
  unfold Program.OnRay
  rw [B.intercept]
  exact ins r hr

lemma wing_open (u : s.Active d c job) (w : s.Wing d c job n) (hk : n.kind = .cut) :
    s.Open d.2.2 := by
  rcases w with ⟨rfl, _, nd⟩
  obtain ⟨q, B⟩ := A.exists_box u
  obtain ⟨_, birth, _⟩ := A.geo.layout.born_node n u.slot.works A.pad_pos A.pad_le
    ((B.node ..).mp nd)
  have cut := (le_abs_self _).trans (A.geo.layout.cut n u.slot.works hk)
  right
  rw [← A.depth B]
  refine KBound.trans_strict (KBound.of_abs_le ?_) (high_little (birth.high A.pad_pos))
  rw [abs_of_nonneg (le_max_right ..)]
  exact max_le (le_trans (sub_le_sub_left (cut.trans (by norm_num)) _) (le_abs_self _)) (abs_nonneg _)

lemma triple {r''} (u : s.Active d c job) (hr : s.Hit d c job r) (hr' : s.Hit d c job r')
    (hr'' : s.Hit d c job r'') (ne : r ≠ r') (ne' : r' ≠ r'') (ne'' : r ≠ r'') :
    ∃ n, s.Wing d c job n := by
  obtain ⟨_, B⟩ := A.exists_box u
  obtain ⟨n, rfl, nd⟩ := (A.venue.turf u.slot.works).triple hr.job hr'.job hr''.job
    ne ne' ne'' A.pad_pos (intercept B hr) (intercept B hr') (intercept B hr'')
  have out := (A.geo.layout.node n u.slot.works A.pad_pos nd).2
  refine ⟨n, rfl, ?_, (B.node ..).mpr nd⟩
  rcases owner (out r hr.job (A.intercepted B hr)) (out r' hr'.job (A.intercepted B hr')) ne with h|h
  · exact h ▸ hr.allows
  · exact h ▸ hr'.allows

lemma crossing (u : s.Active d c job) (hu : ∃ r, s.Hit d c job r) :
    (∃ n, s.Wing d c job n) ∨ ∃ r r', hits s d c job = {r, r'} := by
  obtain ⟨r, hr⟩ := hu
  by_cases h : ∀ t, s.Hit d c job t → r = t
  · right
    refine ⟨r, r, Set.ext fun t => ⟨fun ht => .inl (h _ ht).symm, ?_⟩⟩
    rintro (rfl|rfl) <;> exact hr
  push Not at h
  obtain ⟨r', hr', ne⟩ := h
  by_cases h : ∀ t, s.Hit d c job t → t = r ∨ t = r'
  · right
    refine ⟨r, r', Set.ext fun t => ⟨h _, ?_⟩⟩
    rintro (rfl|rfl)
    · exact hr
    exact hr'
  push Not at h
  obtain ⟨_, ht, ne₁, ne₂⟩ := h
  exact .inl (A.triple u hr hr' ht ne ne₂.symm ne₁.symm)

omit A in
lemma crossing_support (u : s.Entry d c job e y) (ny : y ≠ 0) :
    ∃ r, s.Hit d c job r :=
  let ⟨_, t⟩ := Function.ne_iff.mp ny
  ⟨_, hitsIn u _ t⟩

/-- A dated cluster. -/
lemma cluster (u : s.Entry d c job e y) (ny : y ≠ 0)
    (dates : Set (Date b.page)) (later : ∀ r, y r ≠ 0 → r.node.date ∈ dates) :
    Atlas.Cluster y job dates := by
  obtain ⟨r, hr⟩ := Function.ne_iff.mp ny
  have kj := owned u r hr
  have rd := later r hr
  by_cases h : y.In {r}
  · right
    rw [show ({r} : Set (Ray b.page)) = {r, r} by simp] at h
    exact ⟨r, r, kj, kj, rd, rd, h⟩
  unfold Slate.In at h; push Not at h
  obtain ⟨r', hr', ne⟩ := h
  have ne : r ≠ r' := fun k => ne k.symm
  by_cases h : y.In {r, r'}
  · exact .inr ⟨_, _, kj, owned u r' hr', rd, later r' hr', h⟩
  unfold Slate.In at h; push Not at h
  obtain ⟨_, ht, nt⟩ := h
  have Y := hitsIn u
  obtain ⟨n, w⟩ := A.triple u.toActive (Y r hr) (Y r' hr') (Y _ ht) ne
    (fun k => nt (.inr k.symm)) (fun k => nt (.inl k.symm))
  rw [A.wing_hits u.toActive w] at Y
  left
  refine ⟨_, w.1, ?_, Y⟩
  rcases owner (Y r hr) (Y r' hr') ne with k|k
  · exact k ▸ rd
  · exact k ▸ later r' hr'

lemma occupancy : s.Occupancy where
  wing _ _ _ _ u w := ⟨A.wing_hits u w, fun no k => no (A.wing_open u w k)⟩
  crossing _ _ _ u hu := A.crossing u hu
  cluster _ _ _ _ _ u ny := A.cluster u ny

/-! ## Early -/

lemma link (B : Box j c d q) (job) :
    j.a.Link c job (j.a.mark c job q) ((j.a.lensAt c).port q) 0 q := by
  have e : j.a.send c 0 q = (j.a.lensAt c).port q := by
    funext i; fin_cases i <;> exact add_zero _
  rw [← e]
  exact A.meter.write _ _ _ B.patch

omit A [Request] [Design] [Forecast] in
private lemma first {a b c : K} {k : ℕ}
    (bc : max (b - c) 0 ≺ₖ 1) (ac : a - c ≺ₖ 1)
    (today : max (a - 0.45) 0 ≺ₖ 1) (born : (k : K) - 0.33 ≤ b) :
    k = 0 := by
  have small {x : K} (h : x ≺ₖ 1) : |x| < 1/20 := by
    simpa only [map_div₀, map_one, map_ofNat] using kstrict_one_iff.mp h (1/20) (by norm_num)
  have fuzzy {x : K} (h : max x 0 ≺ₖ 1) : x < 1/20 :=
    (le_max_left ..).trans_lt ((le_abs_self _).trans_lt (small h))
  by_contra ne
  have one : (1 : K) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr ne
  linarith only [one, born, fuzzy today, fuzzy bc, (abs_lt.mp (small ac)).1]

lemma early_ray (u : s.Active d c job) (ho : s.Open d.2.2) (hr : s.Hit d c job r) :
    Shear.YoungRay r := by
  intro t ht
  rcases ho with st|early
  · have ok := hr.allows
    rw [Program.Allows, A.ok.program.count st] at ok
    generalize r.node = n at ht ok ⊢
    cases n using Node.cases with
    | root j =>
      change j = .cut t at ht
      subst j
      rfl
    | kid =>
      rcases ok with k|⟨_, k⟩|k
      · cases k
      · cases k
      · exact (Nat.not_lt_zero _ k).elim
  obtain ⟨_, B⟩ := A.exists_box u
  rw [← A.depth B] at early
  have day := high_little ((A.link B job).day.high (by xpay b.yr.pos []))
  have born := ((A.venue.turf u.slot.works).line hr.job).born B.patch (A.intercepted B hr)
  have stretch := A.venue.long.inv_rev one_ne_zero
  rw [inv_one] at stretch
  exact Fin.ext (first (born.trans stretch) day early
    (A.geo.layout.later _ (hr.job.symm ▸ u.slot.works)))

lemma young (u : s.Entry d c job e y) (ho : s.Open d.2.2) : Shear.Young y := by
  intro r t ht pos
  by_contra ne
  exact pos.ne' (A.early_ray u.toActive ho (u.witness.hit ne) t ht)

/-! ## Reading -/

lemma post (c : j.a.Cell) (job) {y : Slate b.page K} (p : Price (-b.i 3) y) :
    Price (-b.i 4) (j.a.lane c job • y) :=
  ((A.venue.lane c job).smul p).mono (by eprice [A.pos])

section
variable [Wire]

lemma price_rect (u : s.Entry d c job e y) : Price (-b.i 3) e.1 := by
  intro r
  have paid : Budget j.a j.g s.program.level job _ := funded_e u r
  exact paid.price.mono (neg_le_neg A.cost_lt.le)

lemma price (u : s.Entry d c job e y) : Price (-j.wide) e := by
  have p := A.price_rect u
  rw [← u.wire] at p
  rw [← u.wire, wire_eq]
  exact Price.mono ⟨p.mono (neg_le_neg A.i43.le), A.post c job p⟩ (neg_le_neg A.iwide.le)

lemma hit_point (u : s.Entry d c job e y) (one : e.Single) : s.Hit d c job e.point := by
  have ny : y ≠ 0 := fun k => Wire.law.single_ne one (by rw [← rect_eq u, k, map_zero])
  have Y := hitsIn u
  have E := (rect_eq u).symm
  change e.point ∈ hits _ _ _ _
  rcases A.crossing u.toActive (crossing_support u ny) with ⟨_, w⟩ | ⟨_, _, pair⟩
  · rw [A.wing_hits u.toActive w] at Y ⊢
    exact Wire.law.wing_single Y E one
  rw [pair] at Y ⊢
  exact (Wire.law.cross_single Y E one).1

lemma copy_zero (u : s.Entry d c job 0 y) (no : ¬s.Open d.2.2) : Slate.copy y = 0 := by
  by_cases ny : y = 0
  · rw [ny, map_zero]
  have Y := hitsIn u
  have eq : rect y = rect 0 := (rect_eq u).trans (map_zero _).symm
  rcases A.crossing u.toActive (crossing_support u ny) with ⟨_, w⟩ | ⟨_, _, pair⟩
  · obtain ⟨_, hk⟩ := A.occupancy.wing u.toActive w
    rw [A.wing_hits u.toActive w] at Y
    exact (Wire.law.wing_copy Y (fun _ ne => (ne rfl).elim) eq (hk no)).trans (map_zero _)
  rw [pair] at Y
  exact (ny (Wire.law.cross_zero Y (rect_eq u))).elim

lemma read {k : Stem j.a} (u : s.Speaks d k) : Show.Read (j := j) k := by
  have h : k.code.AtRay k.r k.x := ⟨u.visible, u.ne, rfl⟩
  have one : k.code.Single := ⟨_, _, h⟩
  obtain ⟨p, q⟩ := Wire.law.unique_ray h
  exact ⟨one, fun z => Wire.law.single_ne one (congrArg Prod.fst z),
    p, q, u.budget.price.mono (neg_le_neg A.cost_lt.le)⟩

lemma grammar : s.Grammar where
  toOccupancy := A.occupancy
  single _ _ _ _ _ u one := by
    have hit := A.hit_point u one
    obtain ⟨vis, ne, p⟩ := Wire.law.single one
    obtain rfl := hit.job
    refine ⟨rfl, ?_, u.toActive, vis, ne, Wire.law.funded_phrase (funded_e u), hit⟩
    refine Eq.trans ?_ u.wire
    rw [wire_eq, wire_eq, ← p, rect_eq u]
  read _ _ u := A.read u
  price _ _ _ _ _ u := ⟨A.entry_price u, A.price u⟩
  young _ _ _ _ _ u := A.young u
  copy_eq _ _ _ _ _ _ u v no := by
    have k := u.sub v
    rw [sub_self] at k
    exact sub_eq_zero.mp (by rw [← map_sub]; exact A.copy_zero k no)
end

/-! ## Exit -/

private lemma dist_shallow {x y : K} (h : |x| ≤ 1e-5*b.δ^2)
    (dp : Price (2.9*b.d) (x-y)) :
    |y| ≤ 1e-4*b.δ^2 := by
  have small : |100000*(x-y)| < |b.δ^2| := by
    rw [sq]
    exact ((high_iff_kstrict.mp (((Price.ofNat 100000).mul dp).high
      (by xpay b.yr.pos [] : b.d+b.d < _))).trans_bound
      (low_iff_kbound.mp (A.tar.δ.low.mul A.tar.δ.low))).lt
  rw [abs_of_nonneg (sq_nonneg b.δ)] at small
  rw [abs_le] at h ⊢
  rw [abs_lt] at small
  constructor <;> linarith only [h.1, h.2, small.1, small.2]

lemma exit (u : s.Active d c job) (shallow : |b.ann.level d.2.2| ≤ 1e-5*b.δ^2)
    (hr : s.Hit d c job r) (hr' : s.Hit d c job r') : r = r' := by
  obtain ⟨_, B⟩ := A.exists_box u
  rw [← A.depth B] at shallow
  exact (A.venue.turf u.slot.works).exit hr.job hr'.job B.patch
    (dist_shallow A shallow (A.link B job).depth)
    (A.intercepted B hr) (A.intercepted B hr')

lemma exit_one (u : s.Entry d c job e y)
    (shallow : |b.ann.level d.2.2| ≤ 1e-5*b.δ^2) (ne : e ≠ 0) : e.Single := by
  have ny : y ≠ 0 := fun z => ne (by rw [← u.wire, z, map_zero])
  obtain ⟨r, hr⟩ := Function.ne_iff.mp ny
  have vis := u.witness.visible r
  have eq : r.put (y r) = y := by
    funext r'
    rw [Ray.put_apply]
    split
    · subst r'; exact vis.eq
    next k =>
      symm
      exact not_not.mp fun hr' => k
        (A.exit u.toActive shallow (u.witness.hit hr') (u.witness.hit hr))
  exact ⟨r, y r, vis, hr, by rw [eq, rect_eq u]⟩

lemma exit_single {l} (pay : s.Admits d l)
    (shallow : |b.ann.level d.2.2| ≤ 1e-5*b.δ^2) (ne : l.1 ≠ 0) : l.1.Single :=
  let ⟨_, _, _, u⟩ := pay.entry ne
  A.exit_one u shallow ne

end Adapted

/-! ## Aged -/

variable [Wire]

lemma cash (u : s.Entry d c job e y) {p : ℝ}
    (ok : ∀ (r : Ray b.page), y r ≠ 0 → ∀ i : ℕ, i ≤ r.node.date.val →
      b.dayT (vintage i s.program.level) ≤ p) :
    Price (-p) (Slate.cash y * b.cashUnit) := by
  change Price _ ((∑ a : Ask b.page, tap y a (a.node.date, .cash)) * _)
  rw [Finset.sum_mul]
  refine .sum fun a _ => ?_
  by_cases h : b.dayT (vintage a.node.date.val s.program.level) ≤ p
  · have paid : Budget j.a j.g s.program.level job (tap y a) := Wire.law.funded_tap (funded u) a
    exact ((paid (a.node.date, .cash)).cash rfl).mono (neg_le_neg h)
  have off (i) : tap y a i = 0 := by
    refine AddSubgroup.mem_bot.mp (Wire.law.tap_ok.band _ _ _ _ fun r _ le => ?_)
    have e : y r = 0 := by
      by_contra ne
      apply h
      refine ok r ne _ ?_
      rcases le with k | lt
      · exact le_of_eq (by rw [k])
      exact (Fin.lt_def.mp lt).le
    exact AddSubgroup.mem_bot.mpr (congrFun e i)
  rw [off, zero_mul]
  exact .zero

lemma Adapted.aged (A : Adapted s) : s.Aged where
  cash _ age _ time _ _ _ _ _ u old :=
    cash u fun r ne _ le =>
      le_trans ((dayT_strict A.pos) (age.vintage_old
        (le.trans_lt (old r ne)) A.ok.program.level.2)).le time.ge

end Hall

/-! ## Admission algebra -/

namespace Hall

variable {s : Show j} {d : SeatPoint} {c : j.a.Cell} {job : Job b.page}
  {e : Code b.page K} {y : Slate b.page K} {l l' : Ticket b.page}

/-- Voucher, possibly trivial. -/
def Slip (s : Show j) (d : SeatPoint) (e : Code b.page K) (y : Slate b.page K) : Prop :=
  e = 0 ∧ y = 0 ∨ ∃ c job, s.Entry d c job e y

lemma slip_zero : Slip s d 0 0 := .inl ⟨rfl, rfl⟩

lemma slip (u : s.Entry d c job e y) : Slip s d e y := .inr ⟨_, _, u⟩

lemma voucher (p : s.Admits d l) :
    ∃ y, Slip s d l.1 y ∧ (¬ s.Open d.2.2 → l.2 = Slate.copy y) := by
  by_cases z : l.1 = 0
  · exact ⟨0, .inl ⟨z, rfl⟩, fun no => (p.zero no z).trans (map_zero _).symm⟩
  obtain ⟨_, _, _, u⟩ := p.entry z
  exact ⟨_, slip u, fun no => p.copy no u⟩

lemma cellar_zero : s.CellarOK 0 :=
  fun _ σ _ => ⟨⟨0, (map_zero _).symm, by rw [mul_zero, map_zero]; rfl⟩,
    fun _ => rfl, fun _ => (mul_zero σ).symm⟩

lemma cellar_sub (x : s.CellarOK l) (y : s.CellarOK l') : s.CellarOK (l-l') := by
  intro t σ hs
  refine ⟨?_, fun ne => sub_eq_zero.mpr (((x hs).other ne).trans ((y hs).other ne).symm), ?_⟩
  · obtain ⟨k, hk, ht⟩ := (x hs).raw
    obtain ⟨k', hk', ht'⟩ := (y hs).raw
    exact ⟨k-k', by rw [map_sub, ← hk, ← hk']; rfl, by rw [mul_sub, map_sub, ← ht, ← ht']; rfl⟩
  · intro r
    change _ - _ = σ*(_ - _)
    rw [(x hs).code, (y hs).code, mul_sub]

lemma dark (X) : s.LitUp X 0 :=
  ⟨fun _ ne => (ne rfl).elim, fun _ ne => (ne rfl).elim⟩

lemma light_sub {X g g'} (x : s.LitUp X g) (y : s.LitUp X g') : s.LitUp X (g-g') where
  soft h ne := by
    by_cases z : g h = 0
    · exact y.soft h (fun k => ne (sub_eq_zero.mpr (z.trans k.symm)))
    exact x.soft h z
  hard h ne := by
    by_cases z : (g h).hard = 0
    · exact y.hard h (fun k => ne (sub_eq_zero.mpr (z.trans k.symm)))
    exact x.hard h z

namespace Adapted
variable (A : Adapted s)
include A

lemma activate (a : s.Active d c job) (u : Slip s d e y) : s.Entry d c job e y := by
  rcases u with ⟨rfl, rfl⟩|⟨_, _, u⟩
  · exact .zero a
  obtain ⟨rfl, rfl⟩ := A.unique a u.toActive
  exact u

lemma slip_sub {e' y'} (u : Slip s d e y) (v : Slip s d e' y') :
    Slip s d (e-e') (y-y') := by
  rcases v with ⟨rfl, rfl⟩|⟨_, _, v⟩
  · rwa [sub_zero, sub_zero]
  exact slip ((A.activate v.toActive u).sub v)

variable [Wire]

lemma redeem (u : Slip s d l.1 y) (paid : ¬ s.Open d.2.2 → l.2 = Slate.copy y)
    (budget : RawBudget b.f j.g s.program.raw l.2)
    (light : s.LitUp d.2.2 l.2) (cellar : s.CellarOK l) :
    s.Admits d l where
  budget := budget
  light := light
  cellar := cellar
  entry ne :=
    let ⟨_, _, v⟩ := Or.resolve_left u (fun z => ne z.1)
    ⟨_, _, _, v⟩
  zero no z := by
    rw [paid no]
    rw [z] at u
    rcases u with ⟨_, rfl⟩ | ⟨_, _, u⟩
    · exact map_zero _
    exact A.copy_zero u no
  copy no := fun _ _ _ v =>
    (paid no).trans (A.grammar.copy_eq (A.activate v.toActive u) v no)

lemma pay (u : s.Entry d c job e y) :
    RawBudget b.f j.g s.program.raw (Slate.copy y) → s.LitUp d.2.2 (Slate.copy y) →
    s.CellarOK (e, Slate.copy y) → s.Admits d (e, Slate.copy y) :=
  A.redeem (l := (e, Slate.copy y)) (slip u) (fun _ => rfl)

lemma zero (d) : s.Admits d 0 :=
  A.redeem slip_zero (fun _ => (map_zero _).symm)
    (fun _ => .zero) (dark _) cellar_zero

lemma sub (p : s.Admits d l) (r : s.Admits d l') : s.Admits d (l-l') := by
  obtain ⟨_, u, f⟩ := voucher p
  obtain ⟨_, v, g⟩ := voucher r
  refine A.redeem (A.slip_sub u v) (fun no => ?_) ?_
    (light_sub p.light r.light) (cellar_sub p.cellar r.cellar)
  · rw [map_sub, ← f no, ← g no]; rfl
  · rw [sub_eq_add_neg]
    exact fun h => (p.budget h).add (r.budget h).neg

lemma neg (p : s.Admits d l) : s.Admits d (-l) := by
  rw [← zero_sub]; exact A.sub (A.zero d) p

lemma add (p : s.Admits d l) (r : s.Admits d l') : s.Admits d (l+l') := by
  rw [← sub_neg_eq_add]
  exact A.sub p (A.neg r)

end Adapted
end Hall

/-!
# The admission pass

Range, copy eligibility, stream tones and prices for ADS `dann` (F.D).
-/

namespace Hall

variable {s : Show j} {d : SeatPoint} {c : j.a.Cell} {job : Job b.page}
  {e : Code b.page K} {y : Slate b.page K} {l l' : Ticket b.page}
  {g g' : G.Head.Score b.page K} {k : Stem j.a}

/-! ## Scores in range -/

lemma stream_range (h : Hall j) {σ} (p : RawBudget b.f j.g σ g)
    (a : σ ∈ Set.Icc 0 1) : j.g.StreamRange b.f g :=
  ⟨fun r => (p r).tight
      ((khuge_iff h.reg.limit_pos.le).mpr h.reg.growing)
      (mul_pos h.reg.tau_pos (h.reg.mesh_pos r)).le a,
    fun r => (p r).harmonic h.pos a.2⟩

lemma int_g (p : j.g.StreamRange b.f g) : CartInt g := by
  rintro ⟨r, ((⟨s, i, _⟩|⟨s, i, _⟩)|_)⟩
  · exact (p.hard r).int_knot s i
  · exact (p.hard r).int_tick s i
  · exact (p.mask r).1

lemma tick_price (h : Hall j) (p : j.g.StreamRange b.f g) (r s i) :
    Price (-(b.f * r.band.cap)) ((g.hard r).tick s i) :=
  ((p.hard r).tick_price h.reg ..).mono (neg_le_neg (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (by norm_num) r.band.gap_pos.le) h.pos.le))

lemma cap_le_wide (h : Hall j) (r : G.Hue b.page) : b.f * r.band.cap ≤ j.wide :=
  calc
    _ ≤ _ := Finset.single_le_sum (s := Finset.univ) (f := Roll.wage b.f)
      (fun _ _ => Roll.wage_nn h.pos _) (Finset.mem_univ (r, none))
    _ ≤ _ := Roll.wage_total h.pos
    _ ≤ _ := le_trans (by xpay b.yr.pos []) h.wide

lemma price_g (h : Hall j) (p : j.g.StreamRange b.f g) : Price (-j.wide) g :=
  fun r =>
    have w := neg_le_neg (h.cap_le_wide r)
    have pos := (h.i3_pos.trans h.i43).trans h.iwide
    ⟨⟨fun s i => ((p.hard r).knot_price h.reg s i).mono (neg_nonpos.mpr pos.le),
      fun s i => (h.tick_price p r s i).mono w⟩,
      (p.mask r).2.mono w⟩

namespace Adapted
variable (A : Adapted s)
include A

lemma range (p : s.Admits d l) : j.g.StreamRange b.f l.2 :=
  A.stream_range p.budget A.ok.program.raw

variable [Wire]

lemma copy_range (u : s.Entry d c job e y) : j.g.StreamRange b.f (Slate.copy y) :=
  A.stream_range u.witness.copy A.ok.program.level

lemma lattice (p : s.Admits d l) : CartInt l := by
  suffices e : CartInt l.1 by
    rintro (i|i)
    · exact e i
    · exact int_g (A.range p) i
  by_cases z : l.1 = 0
  · rw [z]; exact .zero
  obtain ⟨_, _, _, u⟩ := p.entry z
  exact A.int_e u

lemma price_admits (p : s.Admits d l) : Price (-j.wide) l := by
  refine ⟨?_, A.price_g (A.range p)⟩
  by_cases z : l.1 = 0
  · rw [z]; exact .zero
  obtain ⟨_, _, _, u⟩ := p.entry z
  exact A.price u

end Adapted

/-! ## Copy support -/

section
variable [Wire]

lemma copy_cut {t} (u : y.Owned (.cut t)) :
    Slate.copy y t.hue = t.copy (Slate.cut t y) := by
  rw [Wire.law.copy_owned u]
  exact Pi.single_eq_same ..

lemma copy_support (u : y.Owned job) {r}
    (ne : Slate.copy y r ≠ 0) :
    ∃ t : Target b.page, job = .cut t ∧ r = t.hue := by
  rw [Wire.law.copy_owned u] at ne
  cases job with
  | cut t =>
    refine ⟨_, rfl, ?_⟩
    change Pi.single t.hue _ r ≠ 0 at ne
    by_contra h
    exact ne (Pi.single_eq_of_ne h _)
  | _ => exact (ne rfl).elim

end

/-! ## Fares -/

structure Warm (j : Jar b) : Prop where
  works {c t} : j.a.works c (.cut t) →
    ∀ ⦃p⦄, b.Shutter p → p ∈ j.a.window c →
      j.soft (b.ann.pocketChart p) t.hue
  late {X r} : j.soft X r → j.hard .late X r
  shines {X r} : j.soft X r → ∀ v, j.g.On r (flight v X)

namespace Warm

variable (w : Warm j)
include w

lemma shining (p : s.Admits d l) : j.g.Shining l.2 (flight d.1 d.2.2) :=
  fun r ne => w.shines (p.light.soft r ne) d.1

variable [Wire]

lemma soft_copy (u : y.Owned job) (works : j.a.works c job)
    {p} (sh : b.Shutter p) (here : p ∈ j.a.window c) {r}
    (ne : Slate.copy y r ≠ 0) :
    j.soft (b.ann.pocketChart p) r := by
  obtain ⟨_, rfl, rfl⟩ := copy_support u ne
  exact w.works works sh here

lemma light_late (st : s.Replete) (u : y.Owned job) (works : j.a.works c job)
    {p} (sh : b.Shutter p) (here : p ∈ j.a.window c) :
    s.LitUp (b.ann.pocketChart p) (Slate.copy y) :=
  ⟨fun _ => w.soft_copy u works sh here,
   fun _ ne => st.1.symm ▸ w.late (w.soft_copy u works sh here
     fun z => ne (congrArg Prod.fst z))⟩

end Warm

namespace Adapted
variable (A : Adapted s)
include A

lemma cellar_late (st : s.Replete) : s.CellarOK l := by
  intro _ _ k
  cases st.1.symm.trans (A.ok.cellar k).1

variable [Wire] (w : Warm j)
include w

lemma afford (u : s.Entry d c job e y) (st : s.Replete) :
    s.Admits d (e, Slate.copy y) := by
  refine A.pay u ?_ ?_ (A.cellar_late st)
  · rw [st.2]
    exact u.witness.copy
  obtain ⟨_, B⟩ := A.exists_box u.toActive
  rw [← B.pre]
  exact w.light_late st (owned u) u.slot.works B.shutter_port B.port

lemma affordable : s.Affordable where
  price _ _ p := A.price_admits p
  zero := A.zero
  neg _ _ p := A.neg p
  add _ _ _ p := A.add p
  entry _ _ _ _ _ u := A.afford w u
  pay _ _ _ _ _ u := A.pay u
  fare k st works paid cash :=
    ⟨by rw [st.2]; exact Budget.copy_put paid,
      A.cellar_late st, w.light_late st (Purse.owned_put k.r k.x) works, cash, False.elim⟩

omit w in
lemma offer_pay {v} {F : Kick j.a} (o : s.Offers v F)
    (u : s.Speaks d k) (ne : F k ≠ 0) : s.Admits d k.word := by
  have fare := o.fare ne
  refine A.pay u.entry fare.budget ?_ fare.cellar
  obtain ⟨_, B⟩ := A.exists_box u.active
  rw [← B.pre]
  exact fare.light B.shutter_port B.port

end Adapted

/-! ## Dye G -/

lemma stream_eq (j : Jar b) (d g) :
    j.dyeG d g = conj (j.g.stream g (flight d.1 d.2.2)) := by
  unfold Jar.dyeG Roll.stream
  dsimp only
  exact congrArg _ (congrArg (· * _) (Finset.prod_congr
    (by ext; simp only [Score.allHard, Finset.mem_filter])
    (fun _ _ => rfl)))

lemma zero_g (j : Jar b) (d) : j.dyeG d 0 = 1 :=
  (stream_eq ..).trans (by rw [Roll.stream_zero, map_one])

/-- The royalty: job-pool reference correction on mask phases, in turns. -/
def royalty (j : Jar b) (g : G.Head.Score b.page K) : Job b.page → K
  | .cut t => g.mask t.hue * j.g.pool t.pool
  | _ => 0

namespace Adapted

variable (A : Adapted s)
include A

lemma dye_add (w : Warm j) (p : s.Admits d l) (p' : s.Admits d l') :
    j.dyeG d (l.2 + l'.2) = j.dyeG d l.2 * j.dyeG d l'.2 := by
  refine (stream_eq ..).trans (Eq.trans ?_
    (congrArg₂ _ (stream_eq ..).symm (stream_eq ..).symm))
  rw [A.stream.add (A.range p).keys (A.range p').keys (w.shining p) (w.shining p'), map_mul]

lemma dye_unit_g (w : Warm j) (p : s.Admits d l) :
    conj (j.dyeG d l.2) * j.dyeG d l.2 = 1 := by
  rw [stream_eq, starRingEnd_self_apply]
  exact A.stream.unit (A.range p).keys (w.shining p)

variable [Wire]

lemma torch (u : s.Entry d c job e y)
    {p} (here : p ∈ j.a.window c) (screen : b.ann.pocketChart p = flight d.1 d.2.2) :
    j.g.ShinesAt (Slate.copy y) (flight d.1 d.2.2) (fun r => A.sprite.anchor r p) := by
  intro r ne
  obtain ⟨t, rfl, rfl⟩ := copy_support (owned u) ne
  have tone := A.active.tone t u.slot.works
  exact ⟨tone.lit here, (tone.pos here).trans screen⟩

lemma copy_shining (w : Warm j) (u : s.Entry d c job e y) :
    j.g.Shining (Slate.copy y) (flight d.1 d.2.2) := by
  obtain ⟨_, B⟩ := A.exists_box u.toActive
  intro r ne
  rw [← B.pre]
  exact w.shines (w.soft_copy (owned u) u.slot.works B.shutter_port B.port ne) _

lemma loan_stream (u : s.Entry d c job e y)
    {p} (here : p ∈ j.a.window c) (screen : b.ann.pocketChart p = flight d.1 d.2.2) :
    j.dyeG d (Slate.copy y) =
      KC.phase (- (Atlas.loan A.sprite job y p + 2*K.pi*royalty j (Slate.copy y) job)) := by
  cases job with
  | cut t =>
    refine (stream_eq ..).trans ?_
    rw [A.stream.riff (A.copy_range u).keys (A.torch u here screen), KC.conj_phase,
      Finset.sum_eq_single_of_mem t.hue (Finset.mem_univ _)]
    · congr 2
      change j.g.music t.hue (Slate.copy y t.hue).hard (A.sprite.anchor _ _) +
          2*K.pi*((Slate.copy y t.hue).mask * j.g.mask t.hue _) =
        A.sprite.speaks t.hue t.pool (t.copy (Slate.cut t y)) p +
          2*K.pi*((Slate.copy y t.hue).mask * j.g.pool t.pool)
      rw [← copy_cut (owned u)]
      unfold Sprite.speaks
      ring
    intro r _ hr
    apply Roll.riff_mute
    by_contra ne
    obtain ⟨_, eq, k⟩ := copy_support (owned u) ne
    cases eq
    exact hr k
  | _ =>
    rw [Wire.law.copy_owned (owned u)]
    change j.dyeG _ 0 = KC.phase (-(0 + 2*K.pi*0))
    rw [zero_g, mul_zero, add_zero, neg_zero, KC.phase_zero]

end Adapted

/-! ## Linear formulas -/

section
variable (a : Atlas b) (c : a.Cell)

lemma theme_add (y z) (ξ p) :
    a.theme c (y+z) ξ p = a.theme c y ξ p + a.theme c z ξ p := by
  simp only [Atlas.theme, Atlas.note, Pi.add_apply, add_dotProduct, Finset.sum_add_distrib]

lemma theme_smul (n : K) (y) (ξ p) :
    a.theme c (n • y) ξ p = n * a.theme c y ξ p := by
  simp only [Atlas.theme, Atlas.note, Pi.smul_apply, smul_dotProduct, smul_eq_mul, Finset.mul_sum]

lemma theme_page (k : Stem a) (vis : k.r.Visible k.x) (ξ p) :
    a.theme k.c k.page ξ p = a.note k.c k.r k.x ξ p := by
  rw [Atlas.theme, Finset.sum_eq_single_of_mem k.r (Finset.mem_univ _)]
  · rw [Stem.page, Ray.put_apply, ite_eq_left rfl, vis.eq]
  intro r _ ne
  rw [Stem.page, Ray.put_apply, ite_eq_right ne, Atlas.note, zero_dotProduct]

lemma echo_add (P : Program a) (job y z q) :
    P.echo c job (y+z) q = P.echo c job y q + P.echo c job z q := by
  unfold Program.echo
  split
  · simp only [Pi.add_apply, add_sub_add_comm, add_mul, Finset.sum_add_distrib]
  · rw [add_zero]

end

section
variable {r : Roll b.page K} (v : Sprite b r) (p : KV 4)

lemma loan_add (job y z) :
    Atlas.loan v job (y+z) p = Atlas.loan v job y p + Atlas.loan v job z p := by
  cases job with
  | cut t =>
    simp only [Atlas.loan, map_add, Sprite.speaks, Roll.music_line,
      Row.hard, Row.mask, Prod.fst_add, Prod.snd_add, mul_add, add_mul]
    exact add_add_add_comm ..
  | _ => exact (add_zero 0).symm

lemma loan_smul (job) (n : K) (y) : Atlas.loan v job (n • y) p = n * Atlas.loan v job y p := by
  cases job with
  | cut t =>
    simp only [Atlas.loan, map_smul, Sprite.speaks, Roll.music_line,
      Row.hard, Row.mask, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  | _ => exact (mul_zero n).symm

lemma tip_add (a : Atlas b) (c job y z ξ) :
    a.tip v c job (y+z) ξ p = a.tip v c job y ξ p + a.tip v c job z ξ p := by
  simp only [Atlas.tip, theme_add, map_add, loan_add, add_mul, add_sub_add_comm]

lemma tip_smul (a : Atlas b) (c job) (n : K) (y ξ) :
    a.tip v c job (n • y) ξ p = n * a.tip v c job y ξ p := by
  simp only [Atlas.tip, theme_smul, map_smul, loan_smul, smul_eq_mul, mul_sub, mul_assoc]
end

/-! ## Canvas -/

lemma wage_add (s : Show j) (d e e') :
    s.wage d (e+e') = s.wage d e + s.wage d e' := by
  unfold Show.wage
  split
  · simp only [Program.wage, Prod.fst_add, theme_add, echo_add, mul_add]
    exact add_add_add_comm ..
  exact (add_zero _).symm

lemma wage_zero (s : Show j) (d) : s.wage d 0 = 0 := by
  have eq := (wage_add s d 0 0).symm
  rw [add_zero] at eq
  exact (add_eq_left.mp eq)

lemma dye_zero (s : Show j) (d) : s.dye d 0 = 1 := by
  change KC.phase (-(s.wage d 0)) * j.dyeG d 0 = 1
  rw [wage_zero, zero_g, neg_zero, KC.phase_zero, mul_one]

lemma probe_valid [Wire] (s : Show j) (q d) : (s.probe q d).Valid where
  rev {t} _ := by
    refine ⟨{ q.slide t with
      invFun := q.slide (-t)
      left_inv := ?_
      right_inv := ?_ }, rfl⟩
    · intro l
      change q.slide (-t) (q.slide t l) = _
      rw [← q.slide_add, neg_add_cancel, q.slide_zero]
    · intro l
      change q.slide t _ = _
      rw [← q.slide_add, add_neg_cancel, q.slide_zero]
  lat {t} ht l := by
    refine ⟨fun h => ?_, q.int_slide ht.1⟩
    change CartInt (q.slide t l) at h
    have i := q.int_slide ht.1.neg h
    rwa [← q.slide_add, neg_add_cancel, q.slide_zero] at i

namespace Adapted

variable (A : Adapted s)
include A

lemma wage (u : s.Active d c job) (e) :
    s.wage d e = s.program.wage c job e (j.beat d) (j.here c d) := by
  unfold Show.wage
  split
  next h =>
    obtain ⟨x, y⟩ := A.unique h.choose_spec u
    rw [x, y]
  next h => exact (h ⟨(c, job), u⟩).elim

variable (w : Warm j)
include w

lemma dye_add_all (p : s.Admits d l) (p' : s.Admits d l') :
    s.dye d (l+l') = s.dye d l * s.dye d l' := by
  simp only [Show.dye, Prod.fst_add, Prod.snd_add, Show.dyeE, wage_add, neg_add,
    KC.phase_add, A.dye_add w p p']
  exact mul_mul_mul_comm _ _ _ _

lemma dye_unit (p : s.Admits d l) : conj (s.dye d l) * s.dye d l = 1 := by
  rw [Show.dye, map_mul, mul_mul_mul_comm, A.dye_unit_g w p, Show.dyeE,
    KC.conj_phase, ← KC.phase_add, neg_add_cancel, KC.phase_zero, mul_one]

lemma canvas [Wire] : s.canvas.Valid where
  scans := by
    rintro _ (⟨_, _, rfl⟩ | ⟨_, _, _, _, rfl⟩)
    · exact ⟨fun _ => ⟨.refl _ _, rfl⟩, fun _ _ => .rfl⟩
    · exact probe_valid ..
  zero := A.zero
  add _ _ := A.add
  dye_zero := by
    rintro _ (⟨_, _, rfl⟩ | ⟨_, q, d, _, rfl⟩) t _
    · exact dye_zero ..
    · change KC.wave (t * q.cost _ 0) * s.dye d (q.slide t 0) = 1
      rw [map_zero, LinearMap.map_zero, mul_zero, KC.wave_zero, dye_zero, mul_one]
  dye := by
    rintro _ (⟨_, _, rfl⟩ | ⟨_, q, d, _, rfl⟩) t _ l l' _ _ u v
    · exact A.dye_add_all w u v
    · change s.Admits d (q.slide t _) at u v
      change KC.wave (_ * q.cost _ (l+l')) * s.dye d (q.slide t _) = _
      rw [map_add, map_add, mul_add, KC.wave_add, A.dye_add_all w u v]
      exact mul_mul_mul_comm _ _ _ _

end Adapted

lemma Adapted.payable [Wire] (A : Adapted s) (w : Warm j) (sturdy : s.Sturdy)
    (curtain : ∀ ⦃d c job e y⦄, s.Entry d c job e y → s.Curtain c job d e y)
    (tiny : ∀ ⦃d : K → SeatPoint⦄ ⦃l⦄, Arc d → Set.MapsTo d delta (disc j.wide (d 0)) →
      b.Lit (d 0).2.2 → s.Admits (d 0) l → Arc (fun z => s.dye (d z) l)) :
    s.Payable where
  canvas := A.canvas w
  unit _ _ := A.dye_unit w
  curtain := curtain
  tiny := tiny
  wide l {f} hf light ok := by
    refine ⟨hf, fun x d hd m => ?_⟩
    by_cases off : ∀ t ∈ delta, f (d t) = 0
    · exact (Arc.const 0).congr (fun _ ht => (off _ ht).symm)
    push Not at off
    obtain ⟨t, ht, ne⟩ := off
    obtain ⟨bri, p⟩ := light _ ne
    have also (u) (hu : u ∈ delta) : s.Also (d t) (d u) := by
      apply sturdy.wide bri
      change _ ∈ disc _ _
      rw [disc_eq (m ht)]
      exact m hu
    have pay (u) (hu : u ∈ delta) := (also u hu).admits.mp p
    have m' : Set.MapsTo d delta (disc j.wide (d 0)) := by rwa [disc_eq (m zero_mem_delta)]
    have bright := (also _ zero_mem_delta).lit.mp bri
    have a := tiny hd m' bright (pay _ zero_mem_delta)
    have cv : Arc fun u => conj (s.dye (d u) l) := by
      constructor
      · simpa using a.re
      · simpa using a.im.neg
    refine (cv.mul (ok _ (sturdy.tiny hd m' bright))).congr (fun u hu => ?_)
    beta_reduce
    rw [← mul_assoc, A.dye_unit w (pay _ hu), one_mul]

end Hall

/-!
# Entropy of labels

For ADS `dann` (F.D), charging for the labels at any
show. We go through unrectified addresses on the Fourier lattice.
There the E message fits in one wing (or two rays), so we can use
a bounded number of vouchers for raw E digits. G vouchers as in
`G.Head.Register`, here doubled (two pools).
-/

open scoped ArrayFast

namespace Hall.Entropy

variable {m : Menu}

abbrev width : ℕ := c 16

omit [Forecast] [Zoom] in
lemma width_leg (k : Kind) : Fintype.card (Leg k) + 1 ≤ width := by
  cases k
  all_goals
    simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, Leg, Dim.Leg,
      Dim.Point, Dim.Peg, Dim.Lane, Dim.Part, ZMod.card]
    simp only [dims]
    apply (Nat.cast_le (α := ℝ)).mp
    eprice []

omit [Forecast] [Zoom] in
lemma width_two : 2 ≤ width :=
  le_trans (Nat.add_le_add_right (Fintype.card_pos (α := Leg .pair)) 1) (width_leg _)

omit [Zoom] in
lemma wing (n : Node m) :
    ∃ f : Fin width → Ray m, n.wing ⊆ Set.range f := by
  obtain ⟨f, hf⟩ : ∃ f : Fin width → Option (Leg n.kind), Function.Surjective f :=
    by
      obtain ⟨g⟩ : Nonempty (Option (Leg n.kind) ↪ Fin width) :=
        Function.Embedding.nonempty_of_card_le (by
          rw [Fintype.card_option, Fintype.card_fin]; exact width_leg _)
      exact ⟨Function.invFun g, (Function.leftInverse_invFun g.injective).surjective⟩
  let prior := (n.prev?.map Prod.fst).getD (Classical.arbitrary _)
  refine ⟨fun i => (f i).elim prior n.ray, ?_⟩
  rintro r (rfl | ⟨_, t⟩)
  · obtain ⟨i, hi⟩ := hf (some r.leg)
    exact ⟨i, by beta_reduce; rw [hi]; rfl⟩
  obtain ⟨i, hi⟩ := hf none
  exact ⟨i, by simp [hi, prior, t]⟩

lemma narrow {s : Show j} (A : Adapted s) {d c job e y} (u : s.Entry d c job e y) :
    ∃ f : Fin width → Ray b.page, y.In (Set.range f) := by
  by_cases ny : y = 0
  · subst y
    exact ⟨Classical.arbitrary _, fun _ ne => (ne rfl).elim⟩
  have Y := hitsIn u
  rcases A.crossing u.toActive (Adapted.crossing_support u ny) with ⟨n, w⟩|⟨a, b', p⟩
  · obtain ⟨f, hf⟩ := wing n
    rw [A.wing_hits u.toActive w] at Y
    exact ⟨f, fun _ ne => hf (Y _ ne)⟩
  rw [p] at Y
  refine ⟨fun i => if i.val = 0 then a else b', fun r ne => ?_⟩
  rcases Y r ne with eq|eq
  · exact ⟨⟨0, lt_trans Nat.zero_lt_one width_two⟩, by simp [eq]⟩
  · exact ⟨⟨1, width_two⟩, by simpa using (Set.mem_singleton_iff.mp eq).symm⟩

omit [Forecast] [Zoom] in
lemma card_dot : Fintype.card Dot ≤ Rung.order := by
  let f : Dot → Fin 5 ⊕ Tag
    | .head => .inl 0
    | .cash => .inl 1
    | .knot => .inl 2
    | .tick => .inl 3
    | .echo => .inl 4
    | .foil t => .inr t
  refine le_trans (Fintype.card_le_of_injective f ?_) ?_
  · rintro (_|_|_|_|_|_) (_|_|_|_|_|_) h <;> cases h <;> rfl
  rw [Fintype.card_sum, Fintype.card_fin, Dim.card_tag]
  have big := dims.big
  have upper := dims.base_bound
  change _ ≤ dims.order
  omega

/-- Bank of E vouchers. -/
abbrev Bank (m : Menu) := Bool × Fin width × Index m

lemma total_bank (p : 0 < b.f) :
    Fintype.card (Bank b.page) * b.i 4 ≤ b.d := by
  rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_prod, Fintype.card_fin]
  push_cast
  calc
    _ ≤ 2 * (width * (((Real.log b.page.ratio)^2 + 1) * Rung.order)) * b.i 4 := by
      have : 0 ≤ b.i 4 := by eprice [p]
      gcongr
      · exact Rung.steps_bound b.page
      · exact card_dot
    _ ≤ _ := by eprice [p]

/-! ## Assembling vouchers -/

omit [Request] [Design] [Forecast] in
def Bought {I T : Type} (v : T → ℝ) (k : I → K) : Prop :=
  ∃ a : T → I, ∀ i, Price 0 (k i) ∨ ∃ t, a t = i ∧ Price (-v t) (k i)

abbrev eCost (b : Book) (_ : Bank b.page) : ℝ := b.i 4

lemma boughtE (e : Code b.page K) (p : Price (-b.i 4) e) {f : Fin width → Ray b.page}
    (a : e.1.In (Set.range f)) (z : e.2.In (Set.range f)) :
    Bought (eCost b) (Code.bit e) := by
  refine ⟨fun (t, r, i) => (t, f r, i), ?_⟩
  rintro ⟨_|_, r, i⟩
  · by_cases ne : e.1 r = 0
    · left; rw [Code.bit, ne]; exact .zero
    · obtain ⟨n, rfl⟩ := a r ne
      exact .inr ⟨(false, n, i), rfl, p.1 _ _⟩
  · by_cases ne : e.2 r = 0
    · left; rw [Code.bit, ne]; exact .zero
    · obtain ⟨n, rfl⟩ := z r ne
      exact .inr ⟨(true, n, i), rfl, p.2 _ _⟩

def pool (p q : G.Hue m → G.Pool m) : Bool × Roll.Voucher m → G.Key m
  | (_, h, none) => (h, .mask)
  | (false, h, some i) => (h, .tick (p h) i)
  | (true, h, some i) => (h, .tick (q h) i)

abbrev gCost (b : Book) (v : Bool × Roll.Voucher b.page) := Roll.wage b.f v.2

lemma boughtG (h : Hall j) {g : G.Head.Score b.page K} (range : j.g.StreamRange b.f g)
    (thin : Thin g) : Bought (gCost b) g.write := by
  choose p q ok using thin
  refine ⟨pool p q, ?_⟩
  rintro ⟨k, _ | ⟨r, i⟩ | ⟨r, i⟩⟩
  · exact .inr ⟨(false, k, none), rfl, (range.mask k).2⟩
  · exact .inl ((range.hard k).knot_price h.reg r i)
  have price := ((range.hard k).tick_price h.reg r i).mono (neg_le_neg
    (mul_le_mul_of_nonneg_left (show k.band.grid ≤ k.band.cap from
      mul_le_mul_of_nonneg_right (by norm_num) k.band.gap_pos.le) h.pos.le))
  by_cases a : r = p k
  · subst r
    exact .inr ⟨(false, k, some i), rfl, price⟩
  by_cases d : r = q k
  · subst r
    exact .inr ⟨(true, k, some i), rfl, price⟩
  left
  change Price _ ((g.hard k).tick r i)
  rw [(ok k r a d).2]
  exact .zero

abbrev Bundle (m : Menu) := (Bank m ⊕ Bool × Roll.Voucher m) ⊕ Unit

abbrev ceiling (b : Book) := b.d * c 13.02

def cost (b : Book) : Bundle b.page → ℝ :=
  Sum.elim (Sum.elim (eCost b) (gCost b)) (fun _ => ceiling b)

lemma nn (p : 0 < b.f) : ∀ v, 0 ≤ cost b v
  | .inl (.inl _) => show 0 ≤ b.i 4 by eprice [p]
  | .inl (.inr v) => Roll.wage_nn p v.2
  | .inr _ => show 0 ≤ ceiling b by eprice [p]

lemma total (p : 0 < b.f) : ∑ t, cost b t ≤ b.d * c 13.1 := by
  simp only [Fintype.sum_sum_type, cost, Sum.elim_inl, Sum.elim_inr, eCost,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_unit,
    Nat.cast_one, one_mul]
  rw [Fintype.sum_prod_type]
  simp only [gCost, Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul]
  exact le_trans (add_le_add_left (add_le_add (total_bank p)
    (mul_le_mul_of_nonneg_left (Roll.wage_total (m := b.page) p) (Nat.cast_nonneg _))) _)
      (by eprice [p])

variable [Size] [Socket]

def ekey (q : Bit m) := G.dial m (.inr (some ((Socket.addr m).symm q)))

lemma bought {e : Code b.page K} {g : G.Head.Score b.page K} {η : K}
    (buy : Bought (eCost b) (Code.bit e)) (buy' : Bought (gCost b) g.write)
    (pay : Price (-(ceiling b)) η) :
    Bought (cost b) (enc e g η) := by
  obtain ⟨a, p⟩ := buy
  obtain ⟨a', p'⟩ := buy'
  refine ⟨Sum.elim (Sum.elim (fun v => ekey (a v)) (fun v => G.dial b.page (.inl (a' v))))
    (fun _ => G.dial b.page (.inr none)), fun i => ?_⟩
  obtain ⟨q | (_|q), rfl⟩ := (G.dial _).surjective i
  · rw [enc_left]
    rcases p' q with lp|⟨v, rfl, r⟩
    · exact .inl lp
    · exact .inr ⟨.inl (.inr v), rfl, r⟩
  · exact .inr ⟨.inr (), rfl, by rw [enc_none]; exact pay⟩
  · rw [enc_some]
    rcases p (Socket.addr _ q) with lp|⟨v, k, r⟩
    · exact .inl lp
    · refine .inr ⟨.inl (.inl v), ?_, r⟩
      change ekey (a v) = _
      rw [ekey, k, Equiv.symm_apply_apply]

/-! ## Image on the lattice -/

def tidy (e : Code m K) : Code m K := (rect e.1, rect e.2)

def send (k : Spool m) := enc (tidy (eh k)) (gh k) (chi k)

lemma lift : LiftsOn (send (m := m)) (Clock.lattice _) :=
  (liftsOn_enc ((lifts_eh.fst.linear rect).pair (lifts_eh.snd.linear rect))
    lifts_gh lifts_chi).mono (Set.subset_univ _)

variable [Wire]

omit [Size] [Socket] in
lemma unrect {s : Show j} (A : Adapted s) {d l} (p : s.Admits d l) :
    ∃ e : Code b.page K, CartInt e ∧ tidy e = l.1 ∧ Bought (eCost b) (Code.bit e) := by
  by_cases z : l.1 = 0
  · refine ⟨(0, 0), CartInt.zero, by simp [z, tidy], ?_⟩
    exact boughtE (f := Classical.arbitrary _) 0 Price.zero
      (fun _ ne => (ne rfl).elim) (fun _ ne => (ne rfl).elim)
  obtain ⟨c, job, y, u⟩ := p.entry z
  refine ⟨(y, j.a.lane c job • y), cartInt_prod.mpr ⟨int u, (Wire.law.int_slate _).mpr
    (fun r i => (A.venue.int c job).mul (ints u r i))⟩, ?_, ?_⟩
  · dsimp [tidy]
    rw [map_smul, ← u.wire, wire_eq]
  obtain ⟨f, a⟩ := narrow A u
  exact boughtE _ ⟨(A.entry_price u).mono (neg_le_neg A.i43.le), A.post c job (A.entry_price u)⟩ a
    (fun r ne => a r (fun z => ne (by change (_ : K) • y r = 0; rw [z, smul_zero])))

theorem weight [ClockTheory] (h : Hall j) :
    Clock.Weight { k : Spool b.page |
      IntK (chi k) ∧ Price (-ceiling b) (chi k) ∧
      ∃ s : Show j, s.Sound ∧ ∃ d, s.Paid d (eh k, gh k) }
      (b.d * c 13.1) := by
  have raw : Clock.Weight { k : Spool b.page | Bought (cost b) k } (b.d * c 13.1) :=
    (Roll.vouchers_weight (cost b) (nn h.pos) (fun _ hk => hk)).mono (total h.pos)
  refine (Clock.weight_image raw lift).of_subset ?_
  rintro k ⟨ic, pc, s, hs, d, t⟩
  obtain ⟨e, i, te, buy⟩ := unrect (h.adapt hs) t.toAdmits
  have r := (h.adapt hs).range t.toAdmits
  change tidy e = eh k at te
  exact ⟨enc e (gh k) (chi k), ⟨bought buy (boughtG h r t.thin) pc,
    cartInt_enc.mpr ⟨i, int_g r, ic⟩⟩, by rw [send, eh_enc, gh_enc, chi_enc, te, enc_decode]⟩

end Hall.Entropy

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora
