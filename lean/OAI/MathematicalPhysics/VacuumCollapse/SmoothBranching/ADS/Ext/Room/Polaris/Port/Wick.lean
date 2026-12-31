module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Polaris.Port.Sheet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.RoomMuffle
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Radial.Gauged
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationGenericAPI

/-!
# Public reach and the support cutoff

We must work with two regions. The equation is to be controlled
through a "hall" cut by the public meter, while metric updates are
allowed only sufficiently deep (behind the apertures). There is
room to erode both requirements during the iteration.

Here are these conventions and some tools:

* smooth masks to the regions, preserving the rate `T`;
* the freedom to continue radially outward from a public point,
  despite the slight loss allowed for the scores;
* completeness of the disk around any public waist point — buying
  room even to differentiate;
* the arm gate: we will also target a gauge improvement, waiving it
  on a small (slowly expanding) waist.

Finally we lift the radial estimates: see `Reaches.flux`
and `Reaches.correct`. Here the conormal and transverse test
arcs from `Sheet` enter.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Polaris.Port

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped KArith

open Ultra ZoomCalc Cal
open scoped Matrix

/-- Progress parameter for withdrawing the hall and cold/arm thresholds:
`score` = public meter budget, `cost` = depth protect threshold (depths
below need not change from seed), `cuff` = distance beyond which we
charge gauge. -/
abbrev Turn := Set.Ioo (0 : ℝ) 1

def score (t : Turn) := 17 - t.val
def cost (t : Turn) := (0.39 : ℝ) - 0.04 * t.val
def cuff (t : Turn) := (1 + t.val) / 4

variable {s t : Turn}

theorem score_lo (t) : 16 ≤ score t := by unfold score; linarith [t.property.2]
theorem score_hi (t) : score t ≤ 17 := by unfold score; linarith [t.property.1]
theorem score_lt (g : s < t) : score t < score s :=
  sub_lt_sub_left (show s.val < t.val from g) _

theorem cost_lo (t) : 0.35 ≤ cost t := by unfold cost; linarith [t.property.2]
theorem cost_hi (t) : cost t ≤ 0.39 := by unfold cost; linarith [t.property.1]
theorem cost_lt (g : s < t) : cost t < cost s :=
  sub_lt_sub_left (mul_lt_mul_of_pos_left (show s.val < t.val from g) (by norm_num)) _

theorem cuff_lo (t) : (1 : ℝ) / 4 ≤ cuff t := by unfold cuff; linarith [t.property.1]
theorem cuff_hi (t) : cuff t ≤ 1 / 2 := by unfold cuff; linarith [t.property.2]
theorem cuff_lt (g : s < t) : cuff s < cuff t := by
  unfold cuff
  linarith [show s.val < t.val from g]

variable [Zoom]

variable (e : Port)

/-- The public region on this turn, in the spherical chart. -/
def aisle (b : Bool) (t : Turn) : Set (KV 4) :=
  {y ∈ e.pad | embed b y ∈ e.P.hall (score t)}

/-- Normalized waist distance (signed). -/
def turn (y : KV 4) : K := (e.r y - e.P.j) / e.P.δ

def arm (t : Turn) : Set (KV 4) :=
  {y | K.real (cuff t) ≤ₛ |e.turn y|}

def waist : Set (KV 4) := {y | |e.turn y| ≤ 1}

/-- Depth up to which untouched. -/
def shelf (b : Bool) (t : Turn) : Set (KV 4) :=
  {y ∈ e.pad | embed b y ∈ e.P.cold (cost t)}

def rim : Set (KV 4) :=
  {y | 0.604 * e.P.ep < |e.r y - rp|}

variable {e} {b : Bool} {y : KV 4}

theorem aisle_mono (g : s < t) : e.aisle b t ⊆ e.aisle b s :=
  fun _ hy => ⟨hy.1, Pier.hall_mono (score_lt g).le hy.2⟩

theorem aisle_hall (hy : y ∈ e.aisle b t) : embed b y ∈ e.P.hall 17 :=
  Pier.hall_mono (score_hi t) hy.2

theorem shelf_mono (g : s < t) : e.shelf b t ⊆ e.shelf b s :=
  fun _ hy => ⟨hy.1, Pier.cold_mono (cost_lt g).le hy.2⟩

theorem arm_mono (g : s < t) : e.arm t ⊆ e.arm s :=
  fun _ hy => (LEstd.real (cuff_lt g).le).trans hy

theorem enough {l m : ℝ} (g : l < m) {x} (k : K.real m ≤ₛ x) :
    K.real l < x :=
  lt_of_not_ge fun f => g.not_ge (k.trans (.of_le f)).real_le

theorem safe {l m : ℝ} (g : l < m) {x} (k : x ≤ₛ K.real l) :
    x < K.real m :=
  lt_of_not_ge fun f => g.not_ge ((LEstd.of_le f).trans k).real_le

theorem on_arm (k : 1 ≤ |e.turn y|) : y ∈ e.arm t :=
  (LEstd.real ((cuff_hi t).trans (by norm_num : (1 : ℝ) / 2 ≤ 1))).trans
    (.of_le ((map_one K.real).le.trans k))

theorem waist_of_not (g : y ∉ e.arm t) : y ∈ e.waist :=
  le_of_not_ge (fun k => g (on_arm k))

theorem arm_clear (k : y ∈ e.arm t) : 1 / 5 < |e.turn y| := by
  have := enough (lt_of_lt_of_le (by norm_num : (1 : ℝ) / 5 < 1 / 4) (cuff_lo t)) k
  rwa [map_div₀, map_one, map_ofNat] at this

theorem lifts_turn (e : Port) : Lifts e.turn := by
  unfold turn
  simp only [div_eq_mul_inv]
  exact (e.lifts_r.sub (.const _)).mul (.const _)

namespace Ready

variable (h : e.Ready)
include h

theorem high_turn {x z} (nz : z ∈ e.box e.A x) :
    High 0 (e.turn z - e.turn x) := by
  rw [turn, turn, ← sub_div, sub_sub_sub_cancel_right]
  simpa only [sub_self] using nz.2.div h.δ_price.low

theorem turn_near {z} (k : z ∈ e.box e.P.T y) : High 0 (e.turn z - e.turn y) :=
  h.high_turn (e.box_mono h.A_le_T k)

theorem arm_near (k : y ∈ e.arm t) : e.box e.P.T y ⊆ e.arm t := by
  intro z hz
  exact LEstd.trans k (.of_high
    ((h.turn_near (box_symm hz)).of_abs_le (abs_abs_sub_abs_le_abs_sub ..)))

theorem waist_iff : y ∈ e.waist ↔ |e.r y - e.P.j| ≤ e.P.δ := by
  rw [← div_le_one h.δ_pos]
  change |e.turn y| ≤ 1 ↔ _
  rw [turn, abs_div, abs_of_pos h.δ_pos]

theorem cuff_waist (k : e.P.δ ≤ |e.r y - e.P.j|) : y ∈ e.arm t := by
  apply on_arm
  rwa [turn, abs_div, abs_of_pos h.δ_pos, one_le_div h.δ_pos]

theorem rim_near_edge {u} (k : u = e.P.lowEdge ∨ u = e.P.highEdge) (y) :
    e.box e.P.T (e.setR y u) ⊆ e.rim := by
  intro z hz
  have m := hz.2
  rw [h.r_setR] at m
  have v := h.epStd.dust.exceeds (m.mono h.T_pos.le)
  have a := abs_lt.mp v
  change 0.604 * e.P.ep < |e.r z - rp|
  rcases k with rfl | rfl
  · rw [Pier.lowEdge] at a
    exact lt_of_lt_of_le (by karith [a.2, h.epStd.pos]) (neg_le_abs _)
  · rw [Pier.highEdge] at a
    exact lt_of_lt_of_le (by karith [a.1, h.epStd.pos]) (le_abs_self _)

variable [AxK.Theory]

theorem aisle_near (k : y ∈ e.aisle b t) : e.box e.P.T y ⊆ e.aisle b t := by
  intro z hz
  exact ⟨pad_near k.1 (e.box_mono h.T_pos.le hz),
    h.hall_near k.2 (Pier.box_mono h.A_le_T (h.embed_maps_box h.T_pos.le _ k.1 hz))⟩

theorem shelf_near (k : y ∈ e.shelf b t) : e.box e.P.T y ⊆ e.shelf b t := by
  intro z hz
  exact ⟨pad_near k.1 (e.box_mono h.T_pos.le hz),
    h.cold_near k.2 (Pier.box_mono h.A_le_T (h.embed_maps_box h.T_pos.le _ k.1 hz))⟩

theorem shelf_rim (hy : y ∈ e.pad) (hr : y ∈ e.rim) : y ∈ e.shelf b t := by
  refine ⟨hy, Pier.cold_mono ((by norm_num : (0.32 : ℝ) ≤ 0.35).trans (cost_lo t))
    (Pier.cold_of_not (h.slab_embed _ hy) ?_)⟩
  intro hb
  have := h.depth.extent hb
  rw [h.R_embed _ hy] at this
  exact this.not_gt hr

theorem shelf_far (g : y ∈ e.shelf b t) : y ∉ e.waist := by
  intro wy
  have k := h.depth.waist g.2.1 (by rw [h.R_embed _ g.1]; exact h.waist_iff.mp wy)
  have a := ((g.2.2).trans (LEstd.real (cost_hi t)))
  have := safe (by norm_num : (0.39 : ℝ) < 0.4) a
  rw [show (0.4 : ℝ) = 2 / 5 by norm_num, map_div₀, map_ofNat, map_ofNat, show (2 : K) / 5 = 0.4 by norm_num] at this
  exact k.not_gt this

end Ready

/-! ### Reachability -/

/-- Sheet-wide region with radial influx at `S`. -/
structure Reaches (e : Port) (Z S : Set (KV 4)) : Prop where
  pad : Z ⊆ e.pad
  wide {y : KV 4} : y ∈ Z → e.box e.P.T y ⊆ Z
  path {y : KV 4} : y ∈ Z → ∃ v, e.setR y v ∈ S ∧
    ∀ r ∈ Set.uIcc v (e.r y), e.setR y r ∈ Z

/-- Continuity from one side, to keep reachability exact. -/
theorem limes {l m : ℝ} (g : l < m) {x}
    (k : ∀ r, l < r → r ≤ m → x ≤ₛ K.real r) :
    x ≤ₛ K.real l := by
  rintro ⟨c, hc, hx⟩
  obtain ⟨r, gr, hr⟩ := exists_between (lt_min g (lt_add_of_pos_right _ hc))
  have v := safe (lt_min_iff.mp hr).2 (k r gr ((lt_min_iff.mp hr).1.le))
  rw [map_add] at v
  karith [hx, v]

def edge (e : Port) (y : KV 4) : K :=
  if e.r y ≤ e.P.j then e.P.lowEdge else e.P.highEdge

theorem edge_cases :
    (e.r y ≤ e.P.j ∧ e.edge y = e.P.lowEdge) ∨
      (e.P.j ≤ e.r y ∧ e.edge y = e.P.highEdge) := by
  unfold edge
  split
  · exact Or.inl ⟨by assumption, rfl⟩
  exact Or.inr ⟨le_of_not_ge (by assumption), rfl⟩

namespace Ready
variable (h : e.Ready)
include h

theorem edge_band (y) : e.edge y ∈ e.P.band := by
  apply h.band_interval
  unfold edge
  split
  · exact Set.left_mem_uIcc
  · exact Set.right_mem_uIcc

theorem past_low (g : e.r y ≤ e.P.lowEdge) : y ∈ e.rim := by
  rw [Pier.lowEdge] at g
  exact lt_of_lt_of_le (by karith [g, h.epStd.pos]) (neg_le_abs _)

theorem past_high (g : e.P.highEdge ≤ e.r y) : y ∈ e.rim := by
  rw [Pier.highEdge] at g
  exact lt_of_lt_of_le (by karith [g, h.epStd.pos]) (le_abs_self _)

theorem along_edge {v} (k : v ∈ Set.uIcc (e.edge y) (e.r y)) :
    Pier.Outer e.P.j (e.r y) v ∨ (y ∈ e.rim ∧ e.setR y v ∈ e.rim) := by
  rcases edge_cases (e := e) (y := y) with ⟨w, a⟩ | ⟨w, a⟩ <;>
    rw [a, Set.mem_uIcc] at k <;> rcases k with k | k
  · exact Or.inl (Or.inr ⟨w, k.2⟩)
  · exact Or.inr ⟨h.past_low (k.1.trans k.2), h.past_low (by rw [h.r_setR]; exact k.2)⟩
  · exact Or.inr ⟨h.past_high (k.1.trans k.2), h.past_high (by rw [h.r_setR]; exact k.1)⟩
  · exact Or.inl (Or.inl ⟨w, k.1⟩)

theorem arm_outer (k : y ∈ e.arm t) {v} (g : Pier.Outer e.P.j (e.r y) v) :
    e.setR y v ∈ e.arm t := by
  refine LEstd.trans k (.of_le ?_)
  simp only [turn, h.r_setR, abs_div]
  apply div_le_div_of_nonneg_right _ (abs_nonneg _)
  rcases g with g | g
  · rw [abs_of_nonneg (sub_nonneg.mpr g.1)]
    exact (sub_le_sub_right g.2 _).trans (le_abs_self _)
  · rw [abs_of_nonpos (sub_nonpos.mpr g.1)]
    exact (neg_le_neg (sub_le_sub_right g.2 _)).trans (neg_le_abs _)

theorem here_self (b y) : e.P.here b (y 0) (q y) (e.r y) = embed b y :=
  congrArg (embed b) (h.setR_r y)

variable [AxK.Theory]

theorem aisle_outer (k : y ∈ e.aisle b t) {v} (hv : v ∈ e.P.band)
    (g : Pier.Outer e.P.j (e.r y) v) : e.setR y v ∈ e.aisle b t := by
  have pd := h.pad_setR k.1.2 hv
  refine ⟨pd, h.slab_embed b pd, limes
    (show score t < 17 by unfold score; linarith [t.property.1]) ?_⟩
  intro a ga ka
  exact (h.hall.radial (score_lo _) ga ka (b := b) (t := y 0) (x := q y) k.1.1 hv g
    (by rw [h.here_self]; exact k.2)).2

theorem shelf_along (k : y ∈ e.shelf b t) {v}
    (m : v ∈ Set.uIcc (e.edge y) (e.r y)) : e.setR y v ∈ e.shelf b t := by
  have hv := band_between (h.edge_band _) k.1.1 m
  have pd := h.pad_setR k.1.2 hv
  rcases h.along_edge m with g | g
  swap
  · exact h.shelf_rim pd g.2
  refine ⟨pd, h.slab_embed b pd, limes
    (show cost t < 0.39 by unfold cost; linarith [t.property.1]) ?_⟩
  intro a ga ka
  exact (h.depth.radial (by linarith [cost_lo t]) ga ka (b := b) (t := y 0) (x := q y)
    k.1.1 hv g (by rw [h.here_self]; exact k.2)).2

omit [AxK.Theory] in
theorem reaches {Z : Set (KV 4)} (sub : Z ⊆ e.pad)
    (w : ∀ z ∈ Z, e.box e.P.T z ⊆ Z)
    (g : ∀ z ∈ Z, ∀ v ∈ e.P.band, Pier.Outer e.P.j (e.r z) v → e.setR z v ∈ Z) :
    e.Reaches Z e.rim := by
  refine ⟨sub, fun k => w _ k, ?_⟩
  intro y k
  by_cases r : y ∈ e.rim
  · exact ⟨e.r y, by simpa only [h.setR_r], fun v hv => by
      rw [Set.uIcc_self, Set.mem_singleton_iff] at hv
      rwa [hv, h.setR_r]⟩
  refine ⟨e.edge y, ?_, fun v hv => g _ k _ (band_between (h.edge_band _) (sub k).1 hv)
    ((h.along_edge hv).resolve_right fun a => r a.1)⟩
  apply h.rim_near_edge _ y box_self
  rcases edge_cases (e := e) (y := y) with k | k
  · exact Or.inl k.2
  · exact Or.inr k.2

theorem reaches_aisle : e.Reaches (e.aisle b t) e.rim :=
  h.reaches (fun _ k => k.1) (fun _ => h.aisle_near) (fun _ k _ => h.aisle_outer k)

theorem reaches_arm : e.Reaches (e.aisle b t ∩ e.arm s) e.rim :=
  h.reaches (fun _ k => k.1.1)
    (fun _ k _ v => ⟨h.aisle_near k.1 v, h.arm_near k.2 v⟩)
    (fun _ k _ v g => ⟨h.aisle_outer k.1 v g, h.arm_outer k.2 g⟩)

end Ready

/-! ### Full chords across the waist -/

/-- Choose an angular disk at the price of a little public meter budget. -/
structure Scope (e : Port) (s t : Turn) (ρ : K) : Prop where
  lo : 0 ≤ ρ
  hi : ρ ≤ 0.27 * e.P.p
  enters {b : Bool} {y : KV 4} : y ∈ e.aisle b t → y ∈ e.waist → q y ∈ Two.disk ρ
  fills (b : Bool) {y : KV 4} :
    q y ∈ Two.disk ρ → e.r y ∈ e.P.band → y ∈ e.aisle b s

namespace Ready
variable (h : e.Ready)
include h

theorem scope (g : s < t) : ∃ ρ, e.Scope s t ρ := by
  obtain ⟨ρ, ⟨l, u⟩, k⟩ := h.hall.disk (score_lo t) (score_lt g) (score_hi s)
  have l₀ : 0 ≤ ρ := by karith [h.pStd.pos, l]
  refine ⟨ρ, l₀, by karith [h.pStd.pos, u], ?_, ?_⟩
  · intro b y a w
    exact (k b (y 0) (q y) _ a.1.1).2 (h.waist_iff.mp w)
      (by rw [h.here_self]; exact a.2)
  intro b y d m
  refine ⟨⟨m, h.cone_of_dot ?_⟩, ?_⟩
  · exact le_trans (show q y ⬝ᵥ q y ≤ ρ ^ 2 from d) (pow_le_pow_left₀ l₀ (by karith [h.pStd.pos, u]) _)
  rw [← h.here_self]
  exact (k b (y 0) (q y) _ m).1 d

end Ready

/-- Part of that disk cleared for differentiation. -/
def court (e : Port) (ρ : K) : Set (KV 4) :=
  {y ∈ e.pad | disc e.P.T (q y) ⊆ Two.disk ρ}

def door (e : Port) : Set (KV 4) :=
  {y | e.r y = e.P.lowEdge}

variable {ρ : K}

theorem court_disk (k : y ∈ e.court ρ) : q y ∈ Two.disk ρ :=
  k.2 mem_disc_self

theorem Scope.includeCourt (σ : e.Scope s t ρ) (b) : e.court ρ ⊆ e.aisle b s :=
  fun _ k => σ.fills b (court_disk k) k.1.1

def seat (e : Port) (a : K) (x : KV 2) (r : K) :=
  pt a x (3 + e.P.s * r)

namespace Ready
variable (h : e.Ready)
include h

theorem seat_self (y) : e.seat (y 0) (q y) (e.r y) = y := h.setR_r y
theorem seat_r (a x r) : e.r (e.seat a x r) = r :=
  (show e.seat a x r = e.setR (pt a x 0) r by simp [seat, setR, withRad]) ▸ h.r_setR _ _

theorem seat_disk (σ : e.Scope s t ρ) (b a) {x r}
    (dx : x ∈ Two.disk ρ) (hr : r ∈ e.P.band) : e.seat a x r ∈ e.aisle b s :=
  σ.fills b (by simpa [seat]) (by simpa only [h.seat_r])

theorem whole (σ : e.Scope s t ρ) : e.Whole ρ :=
  ⟨σ.lo, σ.hi, fun b _ dx _ hr => aisle_hall (h.seat_disk σ b 0 dx hr)⟩

variable [AxK.Theory]

theorem in_court (σ : e.Scope s t ρ) (k : y ∈ e.aisle b t) (w : y ∈ e.waist) :
    y ∈ e.court ρ := by
  refine ⟨k.1, ?_⟩
  intro x dx
  let z := e.seat (y 0) x (e.r y)
  have ez : e.r z = e.r y := h.seat_r ..
  have nz : z ∈ e.box e.P.T y := by
    refine ⟨?_, by simp [ez]⟩
    rw [← h.seat_self y]
    simp only [z, seat, pt_sub, sub_self]
    exact high_pt .zero dx .zero
  have wz : z ∈ e.waist := h.waist_iff.mpr (ez.symm ▸ h.waist_iff.mp w)
  have := σ.enters (h.aisle_near k nz) wz
  simpa [z, seat]

theorem reaches_court : e.Reaches (e.court ρ) e.door where
  pad := Set.sep_subset _ _
  wide k _ nz :=
    ⟨pad_near k.1 (e.box_mono h.T_pos.le nz),
      (disc_subset (Gnomon.q_close nz.1)).trans k.2⟩
  path k :=
    ⟨_, h.r_setR _ _, fun _ hr =>
      ⟨h.pad_setR k.1.2 (band_between (h.band_interval Set.left_mem_uIcc) k.1.1 hr),
        by rw [q_setR]; exact k.2⟩⟩

end Ready

/-! ### Masks -/

/-- Broad regularity, price zero. -/
structure Silk (e : Port) (f : KV 4 → K) : Prop where
  lifts : Lifts f
  time (x t) : f (AxK.shiftT t x) = f x
  hol (x) : Hol f (e.box e.P.T x)
  price (x) : Price 0 (f x)

theorem Silk.reg [AxK.Theory] (h : e.Ready) {f} (g : e.Silk f) (b) : e.Reg b f :=
  ⟨g.lifts.restrict _, fun x _ => (g.hol _).mono (h.cell_box b x), fun _ => g.time _⟩

theorem Silk.mul {f g} (a : e.Silk f) (b : e.Silk g) :
    e.Silk (fun y => f y * g y) :=
  ⟨a.lifts.mul b.lifts, fun x t => by rw [a.time, b.time],
    fun _ => (a.hol _).mul (b.hol _), fun x => by
      simpa only [add_zero] using (a.price x).mul (b.price x)⟩

theorem Silk.sub {f} (a : e.Silk f) : e.Silk (fun y => 1 - f y) :=
  ⟨(LiftsOn.const _).sub a.lifts, fun x t => by rw [a.time],
    fun _ => (Hol.const _).sub (a.hol _), fun x => Price.one.sub (a.price x)⟩

/-- Before mollifying to make a mask, we have some crude regularity. -/
structure Fleck (e : Port) (f : KV 4 → K) : Prop where
  lifts : Lifts f
  shade {x z : KV 4} : x ∈ e.pad → z ∈ e.box e.A x → f z ≤ₛ f x
  time {x : KV 4} : x ∈ e.pad → ∀ t, f (AxK.shiftT t x) ≤ₛ f x

namespace Ready
variable (h : e.Ready)
include h

theorem fleck_turn : e.Fleck e.turn :=
  ⟨e.lifts_turn, fun _ nz => .of_high (h.high_turn nz), fun _ _ => .of_le le_rfl⟩

theorem fleck_abs : e.Fleck fun x => |e.turn x| :=
  ⟨e.lifts_turn.abs, fun _ nz =>
    .of_high ((h.high_turn nz).of_abs_le (abs_abs_sub_abs_le_abs_sub ..)),
    fun _ _ => .of_le le_rfl⟩

variable [AxK.Theory]

theorem fleck {f} (b) (g : e.P.Haze e.A f) : e.Fleck (fun x => f (embed b x)) where
  lifts := (Gnomon.lifts_embed b).post g.lifts
  shade hx nz := by
    have hz := pad_near hx (e.box_mono h.A_pos.le nz)
    have m := h.embed_maps_box h.A_pos.le b hx nz
    exact g.fade (h.slab_embed _ hx) (h.slab_embed _ hz) m.1 m.2
  time hx t := by rw [Gnomon.embed_shift]; exact g.shift (h.slab_embed _ hx) _

end Ready

def noon (y : KV 4) := pt 0 (q y) (y 3)
def stillPin (e : Port) (y : KV 4) : Pin := (0, e.expand (noon y))

theorem noon_shift (y) : AxK.shiftT (-(y 0)) y = noon y := by
  ext i; fin_cases i
  · exact add_neg_cancel _
  all_goals rfl

theorem shift_noon (y) : AxK.shiftT (y 0) (noon y) = y := by
  ext i; fin_cases i
  · exact zero_add _
  all_goals rfl

theorem still_near (e : Port) {x z p} (nz : z ∈ e.box p x) :
    e.stillPin z ∈ disc p (e.stillPin x) := by
  have g : noon z ∈ e.box p (noon x) := by
    refine ⟨?_, nz.2⟩
    rw [noon, noon, pt_sub, sub_self]
    exact high_pt .zero (Gnomon.q_close nz.1) (nz.1.apply 3)
  change High _ ((0 : K) - 0, _)
  exact (show High p ((0 : K) - 0) by simp).pair (e.expand_disc g)

theorem silk_of (e : Port) {f : Pin → K}
    (g : UniformZ e.P.T f) (p : ∀ u, Price 0 (f u)) :
    e.Silk (fun y => f (e.stillPin y)) where
  lifts := ((LiftsOn.const _).pair
    ((liftsOn_pt (.const _) (liftsOn_q .id) (.apply .id _)).post e.lifts_expand)).post g.lifts
  time _ _ := rfl
  hol y := by
    intro a ha ma
    have arc := arc_pt (Arc.const 0) (arc_q ha) (ha.apply 3)
    exact g.hol (e.stillPin y) ((Arc.const _).pair (e.hol_expand arc (Set.mapsTo_univ ..)))
      (fun _ ht => e.still_near (ma ht))
  price _ := p _

namespace Ready

variable [AxK.Theory] [GenericTheory] (h : e.Ready)
include h

theorem fleck_still {f} (g : e.Fleck f) (hy : y ∈ e.pad) {u}
    (m : Cart.size (u - e.stillPin y) ≤ mon e.P.T) :
    f (e.thin u.2) ≤ₛ f y ∧ f y ≤ₛ f (e.thin u.2) := by
  have ne : High e.A (u - e.stillPin y) :=
    (Cart.price_size.mp ((Price.mon _).of_le (Cart.size_nonneg _) m)).high
      (by linarith [h.T_room, h.A_pos])
  have bz : e.thin u.2 ∈ e.box e.A (noon y) := by
    rw [← h.thin_expand (noon y)]
    exact h.thin_box ne.snd
  have hn : noon y ∈ e.pad := by rw [← noon_shift]; exact pad_shift _ hy _
  have hz := pad_near hn (e.box_mono h.A_pos.le bz)
  exact ⟨(g.shade hn bz).trans (noon_shift y ▸ g.time hy _),
    LEstd.trans (shift_noon y ▸ g.time hn _) (g.shade hz (box_symm bz))⟩

variable [Muffle.Theory]

theorem mask {f} (g : e.Fleck f) {l r : ℝ} (lt : l < r) :
    ∃ m, e.Silk m ∧
      (∀ x ∈ e.pad, f x ≤ₛ K.real l → m x = 0) ∧
      (∀ x ∈ e.pad, K.real r ≤ₛ f x → m x = 1) := by
  obtain ⟨b, hb, kr⟩ := exists_between lt
  obtain ⟨a, ha, kab⟩ := exists_between hb
  have pos := sub_pos.mpr (K.real_strictMono kab)
  let q (u : Pin) := (f (e.thin u.2) - K.real a) / (K.real b - K.real a)
  have lifted : Lifts q :=
    ((((LiftsOn.snd .id).post e.lifts_thin).post g.lifts).sub (.const _)).div
      (.const _) (fun _ _ => pos.ne')
  let raw u := min 1 (max 0 (q u))
  have ready : Lifts raw := (LiftsOn.const _).min ((LiftsOn.const _).max lifted)
  have k := Muffle.laws (mon_pos e.P.T) ready
  refine ⟨_, e.silk_of (k.regular (ExactPrice.mon _).low)
    (fun u => Price.one.of_le (k.range u).1 (k.range u).2), ?_, ?_⟩
  · intro x hx m
    apply k.constant ⟨le_rfl, zero_le_one⟩
    intro u hu
    have l := safe ha ((h.fleck_still g hx hu).1.trans m)
    have v : q u ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr l.le) pos.le
    unfold raw
    rw [max_eq_left v, min_eq_right zero_le_one]
  · intro x hx m
    apply k.constant ⟨zero_le_one, le_rfl⟩
    intro u hu
    have l := enough kr (m.trans (h.fleck_still g hx hu).2)
    have v : 1 ≤ q u := (one_le_div pos).mpr (sub_le_sub_right l.le _)
    exact min_eq_left (v.trans (le_max_right _ _))

end Ready

theorem compare {x y : K} (k : ¬ x ≤ₛ y) : y ≤ₛ x :=
  (.of_le (le_of_not_ge fun e => k (.of_le e)))

/-- Mask the residual and gauge target jointly; use just the
aisle factor to trim the glued metric correction. -/
structure Wick (e : Port) (b : Bool) (s t : Turn) where
  residual : KV 4 → K
  gauge : KV 4 → K
  trim : KV 4 → K
  r : e.Silk residual
  g : e.Silk gauge
  tr : e.Silk trim
  cut {x : KV 4} : x ∈ e.pad → x ∉ e.aisle b s →
    residual x = 0 ∧ gauge x = 0 ∧ trim x = 0
  loose {x : KV 4} : x ∈ e.pad → x ∉ e.arm s → gauge x = 0
  untouched {x : KV 4} : x ∈ e.shelf b t → residual x = 0 ∧ gauge x = 0
  through {x : KV 4} : x ∈ e.aisle b t →
    (residual x = 1 ∧ (x ∈ e.arm t → gauge x = 1)) ∨
      ∃ u, s < u ∧ x ∈ e.shelf b u
  whole {x : KV 4} : x ∈ e.aisle b t → trim x = 1

namespace Ready

variable (h : e.Ready) [AxK.Theory] [GenericTheory] [Muffle.Theory]
include h

theorem wick (b) (lt : s < t) : Nonempty (e.Wick b s t) := by
  obtain ⟨u, su, ut⟩ := exists_between lt
  obtain ⟨m, M, mz, mo⟩ := h.mask (h.fleck b h.hall.meter) (score_lt lt)
  obtain ⟨d, D, dz, dc⟩ := h.mask (h.fleck b h.depth.beta) (cost_lt ut)
  obtain ⟨a, A, az, ao⟩ := h.mask h.fleck_abs (cuff_lt lt)
  exact ⟨{
    residual := _
    gauge := _
    trim := _
    r := M.sub.mul D
    g := (M.sub.mul D).mul A
    tr := M.sub
    cut := by
      intro x hx k
      have e₁ := mo x hx (compare (fun g => k ⟨hx, h.slab_embed _ hx, g⟩))
      simp [e₁]
    loose := by
      intro x hx k
      rw [az x hx (compare k), mul_zero]
    untouched := by
      intro x hx
      simp [dz x hx.1 hx.2.2]
    through := by
      intro x hx
      by_cases hx' : x ∈ e.shelf b u
      · exact Or.inr ⟨u, su, hx'⟩
      left
      rw [mz x hx.1 hx.2.2, dc x hx.1 (compare (fun g => hx' ⟨hx.1, hx.2.1, g⟩)),
        sub_zero, one_mul, one_mul]
      exact ⟨rfl, ao x hx.1⟩
    whole := by
      intro x hx
      rw [mz x hx.1 hx.2.2, sub_zero]
  }⟩

end Ready

/-! ### Waist splice mask -/

def side (e : Port) (y : KV 4) : K := if e.r y ≤ e.P.j then 0 else 1

structure Splice (e : Port) where
  gate : KV 4 → K
  silk : e.Silk gate
  outside {y : KV 4} : y ∈ e.pad → 1 / 5 < |e.turn y| →
    ∀ z ∈ e.box e.P.T y, gate z = e.side y

namespace Ready

variable (h : e.Ready)
include h

theorem splice [AxK.Theory] [GenericTheory] [Muffle.Theory] : Nonempty e.Splice := by
  obtain ⟨m, M, mz, mo⟩ := h.mask h.fleck_turn (by norm_num : -(1 : ℝ) / 5 < 1 / 5)
  refine ⟨⟨m, M, ?_⟩⟩
  intro y hy k z nz
  have hz := pad_near hy (e.box_mono h.T_pos.le nz)
  unfold side
  split
  next g =>
    have sign : e.turn y ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr g) h.δ_pos.le
    rw [abs_of_nonpos sign] at k
    apply mz z hz
    refine (LEstd.of_high (h.turn_near nz)).trans (.of_le ?_)
    rw [map_div₀, map_neg, map_one, map_ofNat]
    karith [k]
  next g =>
    have sign : 0 ≤ e.turn y := div_nonneg (sub_nonneg.mpr (le_of_not_ge g)) h.δ_pos.le
    rw [abs_of_nonneg sign] at k
    apply mo z hz
    rw [map_div₀, map_one, map_ofNat]
    exact (LEstd.of_le k.le).trans (.of_high (h.turn_near (box_symm nz)))

theorem shelf_arm [AxK.Theory] (k : y ∈ e.shelf b t) : y ∈ e.arm s :=
  on_arm (le_of_not_ge (h.shelf_far k))

end Ready

/-! ### Buying radial estimates -/

open Radial EE.Spot

variable {Z S : Set (KV 4)}

theorem interp {t : K} (ht : t ∈ Set.Icc (0 : K) 1) (a b : K) :
    a + t * (b - a) ∈ Set.uIcc a b := by
  rw [Set.mem_uIcc]
  rcases le_total a b with g | g
  · have v := sub_nonneg.mpr g
    exact Or.inl ⟨le_add_of_nonneg_right (mul_nonneg ht.1 v), by
      rw [← le_sub_iff_add_le']
      exact mul_le_of_le_one_left v ht.2⟩
  · have v := sub_nonpos.mpr g
    refine Or.inr ⟨?_, add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht.1 v)⟩
    rw [← sub_le_iff_le_add']
    exact (one_mul _).symm.le.trans (mul_le_mul_of_nonpos_right ht.2 v)

theorem Reaches.segment (w : e.Reaches Z S) (h : e.Ready) (k : y ∈ Z) :
    ∃ (γ : K → Point) (u : K), Lifts γ ∧ γ 0 ∈ S ∧ γ 1 = y ∧
      Set.MapsTo γ (Set.Icc 0 1) Z ∧ (∀ t, HasDifZ γ t 1 (u • ray)) ∧ Price e.spin u := by
  obtain ⟨r, rs, inside⟩ := w.path k
  have z := w.pad (inside _ Set.left_mem_uIcc)
  let u := (e.r y - r) * e.P.s
  let γ (t : K) := e.setR y r + t • u • ray
  have eq (t) : γ t = e.setR y (r + t * (e.r y - r)) := by
    rw [setR_add, mul_smul]
    simp only [γ, u, mul_smul]
  refine ⟨γ, u, (LiftsOn.const _).add (.smul .id (.const _)), by simpa [γ],
    by simp [eq, h.setR_r], fun t ht => by rw [eq]; exact inside _ (interp ht ..),
    ?_, ?_⟩
  · intro t
    simpa using (HasDifZ.const (x := t) (v := 1) (e.setR y r)).add (.smul .id (.const (u • ray)))
  · have v := h.band_price z.1
    rw [h.r_setR] at v
    simpa only [zero_add] using ((h.band_price (w.pad k).1).sub v).mul h.s_price.price

def tube (a : e.Alignment b) :=
  {y | ∀ r ∈ e.P.band, e.expand (e.setR y r) ∈ a.U}

theorem Reaches.inter (w : e.Reaches Z S) (h : e.Ready) (a : e.Alignment b) :
    e.Reaches (Z ∩ tube a) S where
  pad _ k := w.pad k.1
  wide k _ nz := ⟨w.wide k.1 nz, fun _ hr => a.wide (k.2 _ hr) (by
    rw [h.expand_setR, h.expand_setR]
    exact disc_rad nz.1 (by simp))⟩
  path k := by
    obtain ⟨r, m, g⟩ := w.path k.1
    exact ⟨r, m, fun _ hr => ⟨g _ hr, fun _ ht => by rw [setR_setR]; exact k.2 _ ht⟩⟩

theorem Reaches.expands (w : e.Reaches Z S) (h : e.Ready) (a : e.Alignment b)
    (k : y ∈ Z ∩ tube a) : e.expand y ∈ a.U := by
  have v := k.2 _ (w.pad k.1).1
  rwa [h.setR_r] at v

theorem price_c (h : e.Ready) {v} (g : Price e.spin (v - ray)) : Price 0 v := by
  simpa only [sub_add_cancel] using (g.mono h.spin_pos.le).add price_ray

/-- Restrict a region of reach to one tube, using one alignment
formula for the conormal. -/
structure Rod (e : Port) (b : Bool) (Z S : Set Point) where
  a : e.Alignment b
  zone : Set Point
  through : e.Reaches zone S
  sub : zone ⊆ Z
  aligned {y : Point} : y ∈ zone → e.expand y ∈ a.U

theorem Reaches.rod [AxK.Theory] [ArcTheory] [TransferTheory] [FilterTheory]
    (w : e.Reaches Z S) (h : e.Ready) (b) (k : y ∈ Z) :
    ∃ r : e.Rod b Z S, y ∈ r.zone := by
  obtain ⟨a, m⟩ := h.alignment b _ (w.pad k)
  exact ⟨⟨a, _, w.inter h a, Set.inter_subset_left, w.expands h a⟩, k, m⟩

namespace Rod

variable (r : e.Rod b Z S)

def strip (fee : ℝ) : Strip where
  zone := r.zone
  inlet := r.zone ∩ S
  n := fun _ => ray
  c := r.a.c
  len := e.spin
  fee := fee
  rate := fun _ => e.P.T
  base := e.P.T
  boxes := e.cell b '' r.zone
  width := e.spin + e.spin

theorem reg (fee) {f : Field4} (g : e.Reg b f) {p}
    (pays : ∀ y ∈ Z, Price p (f y)) : (r.strip fee).Reg f where
  hol := by rintro _ ⟨x, k, rfl⟩; exact g.hol _ (r.through.pad k)
  lifts := g.lifts.mono r.through.pad
  pays := ⟨p, fun y k => pays y (r.sub k)⟩

variable (h : e.Ready) [ArcTheory]
include h

theorem gap (k : y ∈ r.zone) : Price e.spin (r.a.c y - ray) :=
  r.a.price_gap h (r.aligned k)

theorem price (k : y ∈ r.zone) : Price 0 (r.a.c y) := price_c h (r.gap h k)

theorem short [AxK.Theory] [TransferTheory] [FilterTheory]
    {fee} (pos : 0 < fee) (small : e.P.T + 100000 * fee ≤ e.spin) :
    (r.strip fee).Short where
  fee := pos
  base := h.T_pos.le
  len := small
  inlet := Set.inter_subset_left
  boxes := by
    rintro _ ⟨x, k, rfl⟩
    exact (h.cell_box _ _).trans (r.through.wide k)
  stable := by
    rintro _ ⟨x, _, rfl⟩ _ nz
    exact (h.disc_cell _ _).trans (h.cell_trans nz)
  n := ⟨fun _ _ => .const _, .const _, _, fun _ _ => price_ray⟩
  c := by
    refine ⟨?_, r.a.lifts_c.mono (fun _ => r.aligned), _, fun _ k => r.price h k⟩
    rintro _ ⟨x, k, rfl⟩
    exact (r.a.hol_c (r.aligned k)).mono (h.cell_box _ _)
  normed x _ := r.a.normed _
  pay_n _ _ := price_ray.mono (neg_nonpos.mpr pos.le)
  pay_c _ k := (r.price h k).mono (neg_nonpos.mpr pos.le)
  pay_Nc _ k := r.a.price_N h (r.aligned k)
  pay_dn x _ := by
    have eq : dv (r.strip fee).n x = 0 := by
      ext i j
      exact difZ_const (ray j) _ _
    rw [eq]
    exact .zero
  test x k i := by
    obtain ⟨γ, test⟩ := r.a.tangent h (r.aligned k) i
    exact ⟨_, ⟨_, k, rfl⟩, γ, _, (ExactPrice.mon _).low, test⟩
  path x k := by
    obtain ⟨γ, u, lifts, γs, γx, path, dif, price⟩ := r.through.segment h k
    exact ⟨γ, fun _ => u, lifts.restrict _, .const _, ⟨path ⟨le_rfl, zero_le_one⟩, γs⟩, γx,
      path, fun t _ => dif t, fun _ _ => price.mono (max_le le_rfl small)⟩

end Rod

/-- Background requirements for the radial steps in the polar chart. -/
structure Fair (e : Port) (g : Field4) : Prop where
  nice : ∀ y ∈ e.pad, niceM g y
  symm : ∀ y ∈ e.pad, (g y).IsSymm
  det : ∀ y ∈ e.pad, Low 0 (g y).det
  normal : ∀ y ∈ e.pad, ∀ c, Price e.spin (c - ray) → Low 0 (Strip.sq (g y) c)
  pay : ∀ y ∈ e.pad, Price 0 (g y)
  pay_d : ∀ y ∈ e.pad, Price 0 (dm g y)
  pay_dd : ∀ y ∈ e.pad, Price 0 (ddm g y)

variable {g : Field4} {p fee : ℝ}

theorem Rod.sound [ArcTheory] (r : e.Rod b Z S) (h : e.Ready) (pos : 0 < fee)
    (G : e.Fair g) : (r.strip fee).Sound g where
  nice x k := G.nice _ (r.through.pad k)
  symm x k := G.symm _ (r.through.pad k)
  det x k := (G.det _ (r.through.pad k)).mono pos.le
  normal x k := (G.normal _ (r.through.pad k) _ (r.gap h k)).mono pos.le
  pay x k := (G.pay _ (r.through.pad k)).mono (neg_nonpos.mpr pos.le)
  pay_d x k := (G.pay_d _ (r.through.pad k)).mono (neg_nonpos.mpr h.T_pos.le)
  pay_dd x k := (G.pay_dd _ (r.through.pad k)).mono
    (neg_nonpos.mpr (mul_nonneg (by norm_num) h.T_pos.le))

section

variable [AxK.Theory] [ArcTheory] [TransferTheory] [FilterTheory] [Radial.Theory]

/-- The radial slots are exceedingly small for a tensor satisfying
the approximate divergence law with small boundary data. -/
theorem Reaches.flux (w : e.Reaches Z S) (h : e.Ready)
    (pos : 0 < fee) (small : e.P.T + 100000 * fee ≤ e.spin) (G : e.Fair g)
    {f : Field4} (reg : e.Reg b f) (sy : ∀ x ∈ Z, (f x).IsSymm)
    (pay : ∀ x ∈ Z, Price p (f x))
    (div : ∀ x ∈ Z, Price p (divDen g f x))
    (entry : ∀ x ∈ Z ∩ S, Price (p + 10000 * fee) (f x)) (k : y ∈ Z) :
    Price (p + 10000 * fee) (f y *ᵥ ray) := by
  obtain ⟨r, m⟩ := w.rod h b k
  have v : Price (p + 10000 * fee) (f y *ᵥ r.a.c y) :=
    flux_improves (r.short h pos small) (r.sound h pos G)
      (fun _ hz => sy _ (r.sub hz)) (r.reg _ reg pay)
      (fun _ hz => pay _ (r.sub hz))
      (fun _ hz => (div _ (r.sub hz)).mono (sub_le_self _ h.T_pos.le))
      (fun _ hz => ((entry _ ⟨r.sub hz.1, hz.2⟩).mulVec (r.price h hz.1)).mono (by rw [add_zero]; exact le_rfl))
      _ m
  have d := (pay _ k).mulVec (r.gap h m)
  simpa only [Matrix.mulVec_sub, sub_sub_cancel] using v.sub (d.mono (by linarith [h.T_pos]))

end

open Filter

variable {g' : Field4}

theorem here {F : Type} {f g : Point → F} (k : f =ᶠ[nhdsZ y] g) : f y = g y :=
  mem_of_mem_nhdsZ (x := y) (S := {x | f x = g x}) k

theorem dm_congr (k : g =ᶠ[nhdsZ y] g') : dm g y = dm g' y := by
  ext i j l
  exact difZ_congr (k.fun_comp fun m => m j l) _

theorem ddm_congr (k : g =ᶠ[nhdsZ y] g') : ddm g y = ddm g' y := by
  have eq : dm g =ᶠ[nhdsZ y] dm g' :=
    (eventually_eventually_nhdsZ k).mono (fun _ => dm_congr)
  funext i j
  exact congrFun (dm_congr (eq.fun_comp fun u => u j)) i

theorem dm_zero (k : g =ᶠ[nhdsZ y] 0) : dm g y = 0 := by
  rw [dm_congr k]
  ext i j l
  exact difZ_const 0 _ _

theorem ddm_zero (k : g =ᶠ[nhdsZ y] 0) : ddm g y = 0 := by
  have eq : dm g =ᶠ[nhdsZ y] 0 :=
    (eventually_eventually_nhdsZ k).mono (fun _ => dm_zero)
  funext i j
  exact congrFun (dm_zero (eq.fun_comp fun u => u j)) i

/-- Here the radial direction in the spherical chart: ∂ with respect
to the physical radius, not the scaled radius `e.r`. -/
def N {F : Type} [Sub F] [SMul K F] [Prices F] (f : Point → F) (x : Point) :=
  difZ f x ray

theorem nn_congr (k : g =ᶠ[nhdsZ y] g') : N (N g) y = N (N g') y :=
  difZ_congr ((eventually_eventually_nhdsZ k).mono fun _ m => difZ_congr m _) _

/-- The exact impulse for error `f`, gauge target `d`, and
strip conormal `c`. The target for the density is `-f`. -/
def strike (g f : KMat 4 4) (d c : Point) : KMat 4 4 :=
  (Strip.sq g c)⁻¹ •
    ((-(rt g.det)⁻¹) • EE.rev g g⁻¹ (EE.raise g (-f)) + EE.sym c d)

/-- Data for a common use of the radial estimates. -/
structure Ticket (e : Port) (b : Bool) (Z S : Set Point) (p fee : ℝ)
    (g f : Field4) (d : Point → Point) (k : Field4) : Prop where
  symm : ∀ y ∈ Z, (f y).IsSymm
  pay : ∀ y ∈ Z, Price p (f y)
  pay_d : ∀ y ∈ Z, Price p (d y)
  flux : ∀ y ∈ Z, Price (p + 10000 * fee) (f y *ᵥ ray)
  symm_k : ∀ y ∈ Z, (k y).IsSymm
  reg : e.Reg b k
  pays : ∃ l, ∀ y ∈ Z, Price l (k y)
  zero : ∀ y ∈ Z ∩ S, k =ᶠ[nhdsZ y] 0
  nn : ∀ y ∈ Z, ∀ c, Price e.spin (c - ray) →
    Price (p + 10000 * fee) (N (N k) y - strike (g y) (f y) (d y) c)

variable {f k : Field4} {d : Point → Point}

namespace Ticket
variable [ArcTheory] (m : e.Ticket b Z S p fee g f d k) (h : e.Ready) (r : e.Rod b Z S)
include m h

theorem target (small : 10000 * fee ≤ e.spin) : (r.strip fee).Target p (-f) d where
  symm _ hy := (m.symm _ (r.sub hy)).neg
  pay _ hy := (m.pay _ (r.sub hy)).neg
  pay_b _ hy := m.pay_d _ (r.sub hy)
  flux y hy := by
    change Price _ (-f y *ᵥ r.a.c y)
    have gap := (m.pay _ (r.sub hy)).mulVec (r.gap h hy)
    have ok := (gap.mono (add_le_add le_rfl small)).add (m.flux _ (r.sub hy))
    rw [Matrix.mulVec_sub, sub_add_cancel] at ok
    rw [Matrix.neg_mulVec]
    exact ok.neg

theorem primitive :
    (r.strip fee).Primitive p ((r.strip fee).impulse g (-f) d) k where
  symm _ hy := m.symm_k _ (r.sub hy)
  reg := m.pays.elim fun _ pays => r.reg _ m.reg pays
  residual _ hy := m.nn _ (r.sub hy) _ (r.gap h hy)
  inlet _ hy := by rw [here (m.zero _ ⟨r.sub hy.1, hy.2⟩)]; exact .zero
  inlet_d _ hy := by rw [dm_zero (m.zero _ ⟨r.sub hy.1, hy.2⟩)]; exact .zero
  inlet_mixed _ _ y hy := by
    simp only [ddm_zero (m.zero _ ⟨r.sub hy.1, hy.2⟩), Pi.zero_apply, smul_zero, Finset.sum_const_zero]
    exact .zero

end Ticket

/-- A joint update estimate. -/
theorem Reaches.correct [AxK.Theory] [ArcTheory] [TransferTheory] [FilterTheory]
    [Radial.Theory] [Radial.Gauged] {bg : Field4}
    (w : e.Reaches Z S) (h : e.Ready)
    (pos : 0 < fee) (small : e.P.T + 100000 * fee ≤ e.spin) (lo : 1000 * fee ≤ p)
    (G : e.Fair g) (bg_ok : e.Fair bg)
    (m : e.Ticket b Z S p fee g f d k) (here : y ∈ Z) :
    Price (p + fee) (e.vacuum (g + k) y - e.vacuum g y + f y) ∧
      Price (p + fee) (N (DeT.w (g + k) bg - DeT.w g bg) y - d y) := by
  obtain ⟨r, hy⟩ := w.rod h b here
  have hs := r.short h pos small
  have hp : 1000 * (r.strip fee).fee ≤ p := lo
  have tg := m.target h r (by linarith [h.T_pos])
  have pm := m.primitive h r
  have hg := r.sound h pos G
  constructor
  · rw [← sub_neg_eq_add _ (f y)]
    exact (succeeds hs (h.cosmo.mono (neg_nonpos.mpr pos.le)) hp hg tg pm).accuracy _ hy
  · exact Radial.gauge hs hp hg tg pm (r.sound h pos bg_ok) _ hy

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Polaris.Port
