module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcRender
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Dict.Mint
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Dict.ActorTheory

/-!
# Staging a pressure request

Reduction of the effective physical dictionary to the column
method of demand matching. Here define the stage:

* prices and iteration budget;
* shrinking aprons and waste cuts across the budget;
* chambers and rays;
* what's in the bank after an iteration.

We justify the price schedule and analyze the ruling apertures
and primitives. To cut primitives and pay stress columns at any
of our working apertures we will need exact chords through the core.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Dict.Mint

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped Pen

open ZoomCalc
open scoped Matrix

open SlotAperture Function

/-! ## Apron cuts

Across any number of iterations we still only require a little
room between rating thresholds: one can keep a strictly positive
*standard* gap for each cut.
-/

/-- Thresholds for advancing an apron test. -/
def mark (j : ℕ) : ℝ := 0.5 - 1 / (100 + j)

theorem mark_in (j) : 0.4 < mark j ∧ mark j < 0.5 := by
  have h : (0 : ℝ) ≤ j := by positivity
  have d : (0 : ℝ) < 100 + j := by positivity
  constructor
  · have : (1 : ℝ) / (100+j) < 0.1 := (div_lt_iff₀ d).mpr (by linarith only [h])
    unfold mark; linarith only [this]
  · exact sub_lt_self _ (one_div_pos.mpr d)

theorem mark_mono : StrictMono mark := by
  intro i j h
  exact sub_lt_sub_left (one_div_lt_one_div_of_lt (by positivity)
    (add_lt_add_right (Nat.cast_lt.mpr h) 100)) _

variable [Zoom]

/-- Advancing ramp, for high rating. -/
def up (j : ℕ) (z : K) : KC := ramp (K.real (mark (2*j))) (K.real (mark (2*j+1))) z

/-- Descending ramp, for low rating. -/
def down (j : ℕ) (z : K) : KC :=
  1 - (ramp (K.real (1-mark (2*j+1))) (K.real (1-mark (2*j))) z : KC)

/-- Passing the apron tests, up to standard part. -/
def Pass (j : ℕ) : K → Prop := ShadeLE (K.real (mark (2*j)))

def Below (j : ℕ) (z : K) : Prop := ShadeLE z (K.real (1-mark (2*j)))

/-! ## Reliable switch -/

namespace Sleeve

variable {s : Pen.Staff} {ι : Type} (u : Sleeve s ι)

/-- Pins good for all gloss levels of interest. -/
structure Pins (r : Ray ι) (pin : Bool → K) : Prop where
  switch : u.Switch r (pin false) (pin true)
  keep {c t} : 0.4 ≤ c → u.Apron c r t → ∀ b, u.Apron c r (pin b)

def pin (r : Ray ι) : Bool → K := Classical.epsilon (u.Pins r)

def take (f : View ι) (r : Ray ι) : K → KC :=
  u.primitive f r (u.pin r false) (u.pin r true)

end Sleeve

/-! ## Stage -/

abbrev Site (ι : Type) := Actor.Site (Ray ι)
abbrev Banknote (ι : Type) := Site ι → KM

section Years

variable [Request] [Design] [Forecast] {y : Year} {ι : Type}

namespace Shop
variable (s : Shop y ι)

/-- A response at a given budget, with guaranteed witnesses. -/
structure Can (k : ℕ) (T : Banknote ι) : Prop where
  entries : s.Entries k (curry T)
  symm : s.Symm (curry T)
  matchable : ∃ M f g, s.Note k M ∧ s.CanPay k false f ∧ s.CanPay k true g ∧
    (s.useIso = false → g = 0) ∧
    ∀ ⦃r t⦄, s.V r t → T (r,t) = s.charge (s.response M f g) r t

/-- The density in chamber coordinates. -/
def cost (F : World ι) : Banknote ι := uncurry (s.charge F)

/-- Accuracy apron, for iteration j. -/
structure HereAt (j : ℕ) (x : Site ι) : Prop where
  v : s.V x.1 x.2
  canvas : Pass j (s.canvas x.1 x.2)
  gloss : Pass j (s.gloss x.1 x.2)

/-- Boost chamber at a ray; the transverse origin maps along that ray. -/
def chart (r : Ray ι) : PoseChart := ⟨s.wing r.i,r.z,r.l,(s.snap r.i).mill.α⟩

def hop (r : Ray ι) (z : K4) : Site ι :=
  (⟨r.i,(s.chart r).Z z, ((s.chart r).a z).1⟩,z 3)

def boosted : Banknote ι := uncurry (s.metric fun i _ => s.venue i)

/-- Area element of the plane model. -/
def volume (x : Site ι) : KC := ↑(s.area x.1 x.2 ^ 2)

def rounds : ℕ := ⌈(s.gain + toll y / 2) / s.key.w 40⌉₊

variable [Pen.Press]

/-- Fixed printing settings. -/
def knobs : ℕ → K := Classical.epsilon s.License

def mill := Pen.Print.build y.menu s.knobs

/-- Stage set for the request. The same chamber hop
works across the whole ruling interval on a ray. -/
abbrev stage : Actor.Stage (Ray ι) where
  w := s.key.w 20
  gain := s.key.w 40
  b := s.key.w 4000
  N := s.key.w 200000
  p₀ := s.q - toll y / 4
  n := s.rounds
  hop x := s.hop x.1
  g := s.boosted
  μ := s.volume
  Λ := s.mill.α ^ 2 * s.Λ
  γ x := (s.γ x.1 x.2).map (algebraMap K KC)
  G x := (s.G x.1 x.2).map (algebraMap K KC)
  ν := s.volume
  Q x := ((s.wing x.1.i).q x.1.l).map (algebraMap K KC)
  D := {x | s.V x.1 x.2}
  U j := {x | s.HereAt j x}
  W j := {x | s.V x.1 x.2 ∧ Below j (s.waste x.1 x.2)}
  cutU j x := up j (s.canvas x.1 x.2) * up j (s.gloss x.1 x.2)
  cutW j x := down j (s.waste x.1 x.2)
  P k f := s.P k (curry f)
  take f := uncurry (s.take (curry f))
  Can := s.Can

/-- Our common hypotheses. -/
structure Live [Pen.Chief] : Prop where
  set : s.Setup
  lic : s.License s.knobs
  bank : s.Holds s.Receipt

theorem rates : s.stage.Rates where
  pos := by dsimp only [stage]; penfee []
  gain_le := by dsimp only [stage]; penfee []
  b_le := by dsimp only [stage]; penfee []
  N_le := by dsimp only [stage]; penfee []

omit [Pen.Press] in
theorem width_cost (w) : y.x * c 100 ≤ s.key.w w ∧ s.key.w w < y.x * c 150 :=
  y.width_bounds _ _

omit [Pen.Press] in
theorem toll_gap : 10000 * s.key.w 400000 < toll y := by
  unfold toll
  price [s.width_cost 400000, y.pos]

/-- Unboosted accuracy budget after the nominal request is run. -/
theorem level_le :
    s.q + s.gain ≤ s.stage.level s.stage.n - 4*s.stage.N - 12*s.key.w 400000 := by
  unfold Actor.Stage.level
  dsimp only [stage]
  have hi : s.gain + toll y / 2 ≤ s.rounds * s.key.w 40 :=
    (div_le_iff₀ (s.key.pos _)).mp (Nat.le_ceil _)
  penfee [hi,s.toll_gap]

theorem demand_budget :
    s.stage.p₀ + s.stage.N ≤ s.q - 12*s.key.w 400000 := by
  dsimp only [stage]; penfee [s.toll_gap]

/-- Saved nominal accuracy. -/
def buffer : ℝ := s.gain + 7/8 * toll y

omit [Pen.Press] in
theorem buffer_le : s.buffer ≤ s.gain + toll y - 12*s.key.w 400000 := by
  unfold buffer; penfee [s.toll_gap]

theorem floor_bond : s.q - toll y ≤ s.stage.floor := by
  unfold Actor.Stage.floor; dsimp only [stage]; penfee [s.toll_gap]

variable {s}
variable [Pen.Chief]

namespace Live
variable (h : s.Live)
include h

theorem licensed : s.toSleeve.Licensed s.key :=
  h.lic.sleeve h.set

theorem mill (i) : (s.snap i).mill = s.mill :=
  h.lic.mill i

theorem toll_le : toll y ≤ s.gain := by
  unfold toll; price [y.pos,h.set.floor]

theorem buffer_min : 3/2 * toll y ≤ s.buffer := by
  unfold buffer; penfee [s.toll_gap,h.toll_le]

theorem steps_lt : s.stage.steps < c 180 := by
  have : (s.gain + toll y / 2) / s.key.w 40 ≤ 2 * c 178 := by
    rw [div_le_iff₀ (s.key.pos _)]
    price [y.pos,s.width_cost 40,h.set.gain_le,h.toll_le]
  have hl : s.rounds ≤ 2 * c 178 := Nat.ceil_le.mpr (by simpa using this)
  change 3 * s.rounds < _
  price [hl]

theorem cap {k} (hk : k ≤ s.stage.steps) : k < c 180 :=
  lt_of_le_of_lt hk h.steps_lt

private theorem rounds :
    s.rounds * s.key.w 40 ≤ s.gain + toll y / 2 + s.key.w 40 := by
  have hp : 0 ≤ (s.gain + toll y / 2) / s.key.w 40 :=
    div_nonneg (by penfee [s.toll_gap,h.toll_le]) (s.key.pos _).le
  rw [← le_div_iff₀ (s.key.pos _), add_div, div_self (s.key.pos _).ne']
  exact (Nat.ceil_lt_add_one hp).le

theorem div_budget :
    s.stage.hard ≤ s.q + s.gain + toll y - 12*s.key.w 400000 := by
  unfold Actor.Stage.hard Actor.Stage.level
  dsimp only [stage]; penfee [h.rounds,s.toll_gap]

theorem defect_budget :
    s.stage.hard - s.stage.p₀ + 16*s.stage.N ≤ s.buffer := by
  unfold Actor.Stage.hard Actor.Stage.level buffer
  dsimp only [stage]; penfee [h.rounds,s.toll_gap]

theorem column_budget :
    s.stage.hard ≤ s.stage.floor + (s.gain + 3/4 * toll y) := by
  unfold Actor.Stage.hard Actor.Stage.level Actor.Stage.floor
  dsimp only [stage]; penfee [h.rounds,s.toll_gap]

theorem terrain {k} (hk : k ≤ s.stage.steps) :
    s.Terrain (s.key.w 2) (s.P k) :=
  h.set.ledger.one (h.cap hk).le

theorem mono {i j f} (hi : i ≤ j) (hj : j ≤ s.stage.steps) (hf : s.P i f) : s.P j f :=
  h.set.ledger.mono hi (h.cap hj).le hf

end Live
end Shop

end Years

/-! ## Level cuts -/

variable {j : ℕ} {z z' : K}

omit [Zoom] in
private theorem mark_half : 0.4 < mark j := (mark_in j).1

omit [Zoom] in
private theorem inv_mark_half : 0.5 < 1-mark j ∧ 1-mark j < 0.6 :=
  ⟨by linarith only [(mark_in j).2], by linarith only [mark_half (j:=j)]⟩

theorem gap_std {a b : ℝ} (h : a < b) : Stave.Bright (K.real b - K.real a) := by
  rw [← map_sub]; exact .real (sub_pos.mpr h)

namespace Pass

theorem lower (hz : Pass j z) : 0.4 ≤ z := by
  have h : (0.4 : K) = K.real 0.4 := by norm_num [map_ofNat]
  rw [h]
  exact (ShadeLE.gt hz (gap_std mark_half)).le

theorem enough (hz : 0.65 ≤ z) : Pass j z := by
  have : mark (2*j) < 0.65 := (mark_in _).2.trans (by norm_num)
  rw [show (0.65 : K) = K.real 0.65 by norm_num [map_ofNat]] at hz
  exact ShadeLE.of_le ((K.real_strictMono this).le.trans hz)

theorem anti {i} (h : i ≤ j) (hz : Pass j z) : Pass i z :=
  (ShadeLE.of_le (K.real_strictMono.monotone (mark_mono.monotone (by omega : 2*i ≤ 2*j)))).trans hz

theorem near (hz : Pass j z) (h : High 0 (z'-z)) : Pass j z' :=
  ShadeLE.of_high_right hz h

theorem above (hz : Pass j z) (h : z ≤ z') : Pass j z' :=
  ShadeLE.trans_le hz h

theorem of_up (h : up j z ≠ 0) : Pass j z := by
  apply ShadeLE.of_le
  by_contra! g
  exact h (by rw [up, ramp_eq_zero
    (K.real_strictMono (mark_mono (by omega))) g.le]; simp)

theorem one (h : Pass (j+1) z) : up j z = 1 := by
  rw [up, ramp_eq_one (K.real_strictMono (mark_mono (by omega)))
    (ShadeLE.gt h (gap_std (mark_mono (by omega)))).le]
  simp

end Pass

namespace Below

theorem upper (hz : Below j z) : z ≤ 0.8 := by
  rw [show (0.8 : K) = K.real 0.8 by norm_num [map_ofNat]]
  exact (ShadeLE.lt hz (gap_std (inv_mark_half.2.trans (by norm_num)))).le

theorem enough (hz : z ≤ 0.3) : Below j z := by
  rw [show (0.3 : K) = K.real 0.3 by norm_num [map_ofNat]] at hz
  exact ShadeLE.of_le (hz.trans (K.real_strictMono
    (lt_trans (by norm_num) inv_mark_half.1)).le)

theorem anti {i} (h : i ≤ j) (hz : Below j z) : Below i z :=
  ShadeLE.trans_le hz (K.real_strictMono.monotone
    (sub_le_sub_left (mark_mono.monotone (by omega : 2*i ≤ 2*j)) _))

theorem near (hz : Below j z) (h : High 0 (z'-z)) : Below j z' :=
  ShadeLE.of_high_left hz h

theorem of_down (h : down j z ≠ 0) : Below j z := by
  apply ShadeLE.of_le
  by_contra! g
  exact h (by rw [down, ramp_eq_one
    (K.real_strictMono (sub_lt_sub_left (mark_mono (by omega)) _)) g.le]; simp)

theorem one (h : Below (j+1) z) : down j z = 1 := by
  rw [down, ramp_eq_zero (K.real_strictMono (sub_lt_sub_left (mark_mono (by omega)) _))
    (ShadeLE.lt h (gap_std (sub_lt_sub_left (mark_mono (by omega)) _))).le]
  simp

end Below

theorem price_up (j z) : Price 0 (up j z) :=
  (price_ramp _ _ _).ofK

theorem price_down (j z) : Price 0 (down j z) :=
  Price.one.sub (price_ramp _ _ _).ofK

theorem hol_ofK {X : Type} [Arcs X] {s : Set X} {f : X → K}
    (hf : Hol f s) : Hol (fun x => (f x : KC)) s :=
  fun _ g m => (hf g m).ofK

theorem hol_up [ElemTheory] (j z) : Hol (up j) (disc 0 z) :=
  (hol_ofK ((uniform_ramp (gap_std (mark_mono (by omega))).low).hol z))

theorem hol_down [ElemTheory] (j z) : Hol (down j) (disc 0 z) :=
  (Hol.const 1).sub
    (hol_ofK ((uniform_ramp (gap_std (sub_lt_sub_left (mark_mono (by omega)) _)).low).hol z))

theorem Cuts.up {ι : Type} {P} {f : View ι K} (h : Cuts P f) (j) :
    Acts P (fun r t => Mint.up j (f r t)) :=
  h ((by norm_num : (0:ℝ)<0.4).trans mark_half) (mark_mono (by omega))
    ((mark_in _).2.trans (by norm_num))

theorem Sleeve.Terrain.down {s : Pen.Staff} {ι : Type} {u : Sleeve s ι}
    {b P} (hp : u.Terrain b P) (j) :
    Acts P (fun r t => Mint.down j (u.waste r t)) :=
  hp.acts_sub (.one P) (hp.waste
    (lt_trans (by norm_num) inv_mark_half.1) (sub_lt_sub_left (mark_mono (by omega)) _)
    (inv_mark_half.2.trans (by norm_num)))

/-! ## Ruling apertures

An apron connects through an interval (the hinge trail covers
it from the two ends). On a shaded ray we find core hinge
pins good for every apron in use. One has to pay attention to
possible plateaus at the ends of the switch.

If a point in an apron exists, take a middle point with hinge 1/2
and full canvas. Any such apron contains the middle, by the
trail condition. On the segment from the left core endpoint
(hinge 0) to the middle, every point with hinge positive has
gloss at least the gloss of the middle, by applying the condition
from the middle at its own gloss. Hence we can also achieve
this gloss threshold at a zero of hinge: use intermediate
value on hinge + gloss if necessary. Similarly to the right.
-/

namespace Sleeve

open Set

variable {s : Pen.Staff} {ι : Type} {u : Sleeve s ι}
  {k : Pen.Key} {r : Ray ι} {a b t v : K}

theorem Switch.v_left (hp : u.Switch r a b) (hr : u.shade r) : u.V r a :=
  .of_canvas hr (by rw [hp.left]; norm_num)

theorem Switch.v_right (hp : u.Switch r a b) (hr : u.shade r) : u.V r b :=
  .of_canvas hr (by rw [hp.right]; norm_num)

theorem Apron.lower {c d} (ht : u.Apron d r t) (h : c ≤ d) : u.Apron c r t :=
  ⟨ht.1,h.trans ht.2.1,h.trans ht.2.2⟩

namespace Licensed
variable (h : u.Licensed k)
include h

theorem between (hv : v ∈ uIcc a b) :
    min (u.canvas r a) (u.canvas r b) ≤ u.canvas r v := by
  rcases mem_uIcc.mp hv with g | g
  · exact (h.legal _).aperture.between _ g.1 g.2
  · rw [min_comm]
    exact (h.legal _).aperture.between _ g.1 g.2

theorem chord (ha : u.V r a) (hb : u.V r b) {v} (hv : v ∈ uIcc a b) : u.V r v := by
  refine ⟨ha.1, ?_⟩
  rcases min_le_iff.mp (h.between (r := r) hv) with g | g
  · exact ha.2.trans_le g
  · exact hb.2.trans_le g

theorem core (hp : u.Switch r a b) (hv : v ∈ uIcc a b) : u.canvas r v = 1 :=
  le_antisymm ((h.legal _).aperture.canvas _).2
    ((le_min hp.left.ge hp.right.ge).trans (h.between hv))

theorem shine_pos (hr : u.shade r) : 0 < (u.wing r.i).shine r.l :=
  lt_of_lt_of_le (by norm_num) (h.shade.shine hr)

theorem switch (hr : u.shade r) : ∃ a b, u.Switch r a b := by
  obtain ⟨a,b,x,y,z,w⟩ := (h.legal _).aperture.switch (h.shine_pos hr)
  exact ⟨a,b,x,y,z,w⟩

theorem mono (hr : u.shade r) : Monotone (u.hinge r) :=
  (h.legal _).aperture.mono (h.shine_pos hr)

theorem order (hr : u.shade r) (hp : u.Switch r a b) : a < b :=
  (h.mono hr).reflect_lt (by rw [hp.zero, hp.one]; exact zero_lt_one)

theorem hinge (v) : u.hinge r v ∈ Icc 0 1 :=
  (h.legal _).aperture.hinge _

theorem extent (ht : u.V r t) : Price (-k.w 2) t :=
  ((h.legal _).aperture.extent (h.lit ht)).mono (neg_le_neg (h.b_le _))

theorem apron_chord (hd : u.Decor (k.w 2)) {c} (hc : 0.4 ≤ c)
    (ha : u.Apron c r a) (hb : u.Apron c r b) (hv : v ∈ uIcc a b) : u.Apron c r v := by
  refine ⟨ha.1,(le_min ha.2.1 hb.2.1).trans (h.between hv), ?_⟩
  rcases lt_or_ge (u.hinge r v) 1 with g | g
  · rcases mem_uIcc.mp hv with m | m
    · exact hd.trail hc ha (.inl ⟨m.1,g⟩)
    · exact hd.trail hc hb (.inl ⟨m.1,g⟩)
  · rcases mem_uIcc.mp hv with m | m
    · exact hd.trail hc hb (.inr ⟨m.2,one_pos.trans_le g⟩)
    · exact hd.trail hc ha (.inr ⟨m.2,one_pos.trans_le g⟩)

variable [Stave.Theory]

theorem hinge_lifts (r) : Lifts (u.hinge r) :=
  (h.rich _).smooth.hinge.lifts.comp (.pair (.const r.l) .id) (mapsTo_univ ..)

variable [IntegrationTheory]

omit [Stave.Theory] h in
private theorem side {a m : K} {H g : K → K} (h₁ : LiftsOn H (uIcc a m))
    (h₂ : LiftsOn g (uIcc a m)) (ha : H a = 0) (hH : ∀ t, 0 ≤ H t)
    (hs : ∀ t ∈ uIcc a m, 0 < H t → g m ≤ g t) :
    ∃ t ∈ uIcc a m, H t = 0 ∧ g m ≤ g t := by
  rcases le_total (g m) (g a) with h | h
  · exact ⟨a,left_mem_uIcc,ha,h⟩
  obtain ⟨t,ht,e⟩ := intermediate_valueZ (h₁.add h₂) (show g m ∈ _ from
    mem_uIcc.mpr (.inl ⟨by rwa [ha,zero_add], le_add_of_nonneg_left (hH _)⟩))
  change H t + g t = g m at e
  rcases (hH t).eq_or_lt with h0 | hp
  · rw [← h0, zero_add] at e
    exact ⟨t,ht,h0.symm,e.ge⟩
  · exact ((hs t ht hp).not_gt (e ▸ lt_add_of_pos_left _ hp)).elim

theorem pins (hd : u.Decor (k.w 2)) (hr : u.shade r) : u.Pins r (u.pin r) := by
  apply Classical.epsilon_spec
  obtain ⟨a,b,hp⟩ := h.switch hr
  by_cases hn : ∃ t, u.Apron 0.4 r t
  swap
  · exact ⟨fun e => if e then b else a, hp, fun hc ht => (hn ⟨_, ht.lower hc⟩).elim⟩
  obtain ⟨m,hm,zm⟩ := intermediate_valueZ ((h.hinge_lifts r).restrict (uIcc a b))
    (show (1:K)/2 ∈ _ from by rw [hp.zero,hp.one]; exact mem_uIcc.mpr (.inl (by norm_num)))
  have high {c t} (hc : 0.4 ≤ c) (ht : u.Apron c r t) : c ≤ u.gloss r m := by
    apply hd.trail hc ht
    rcases le_total t m with e | e
    · exact .inl ⟨e,lt_of_eq_of_lt zm (by norm_num)⟩
    · exact .inr ⟨e,lt_of_lt_of_eq (by norm_num) zm.symm⟩
  have sub {x} (hx : x ∈ uIcc a b) : u.V r x :=
    h.chord (hp.v_left hr) (hp.v_right hr) hx
  have low := high le_rfl hn.choose_spec
  have one := (hd.gloss (sub hm)).2
  have apron : u.Apron (u.gloss r m) r m := ⟨hr,(h.core hp hm).symm ▸ one,le_rfl⟩
  have mm := (uIcc_of_le (h.order hr hp).le).subset hm
  have ul : uIcc a m ⊆ uIcc a b := uIcc_subset_uIcc left_mem_uIcc hm
  have ur : uIcc b m ⊆ uIcc a b := uIcc_subset_uIcc right_mem_uIcc hm
  have hg : LiftsOn (u.gloss r) (uIcc a b) :=
    (hd.gloss_wide.line_lifts r).mono (fun _ => sub)
  obtain ⟨v,hv,zv,gv⟩ := side ((h.hinge_lifts r).restrict _) (hg.mono ul)
    hp.zero (fun t => (h.hinge t).1)
    (fun _ ht hp => hd.trail low apron (.inr ⟨((uIcc_of_le mm.1).subset ht).2,hp⟩))
  obtain ⟨w,hw,zw,gw⟩ := side ((LiftsOn.const 1).sub ((h.hinge_lifts r).restrict _))
    (hg.mono ur) (sub_eq_zero.mpr hp.one.symm) (fun t => sub_nonneg.mpr (h.hinge t).2)
    (fun _ ht hp => hd.trail low apron
      (.inl ⟨((uIcc_of_ge mm.2).subset ht).1,sub_pos.mp hp⟩))
  have lv := h.core hp (ul hv)
  have rw' := h.core hp (ur hw)
  refine ⟨fun e => if e then w else v, ⟨lv,rw',zv,(sub_eq_zero.mp zw).symm⟩,
    fun hc ht e => ?_⟩
  cases e
  · exact Apron.lower ⟨hr,one.trans_eq lv.symm,gv⟩ (high hc ht)
  · exact Apron.lower ⟨hr,one.trans_eq rw'.symm,gw⟩ (high hc ht)

/-! ## Primitive independence and calculus

Integrals only use chords contained in the working part
of the aperture; no joint extensions needed.
-/

variable {f : View ι}

omit [IntegrationTheory] in
private theorem left_lifts (hf : u.Wide (k.w 2) f) (r) :
    LiftsOn (fun v => (u.hinge r v : KC) * f r v) {t | u.V r t} :=
  ((h.hinge_lifts r).ofK.restrict _).mul (hf.line_lifts r)

omit [IntegrationTheory] in
private theorem right_lifts (hf : u.Wide (k.w 2) f) (r) :
    LiftsOn (fun v => (1 - (u.hinge r v : KC)) * f r v) {t | u.V r t} :=
  ((LiftsOn.const 1).sub ((h.hinge_lifts r).ofK.restrict _)).mul (hf.line_lifts r)

omit [Stave.Theory] in
private theorem add_box {g : K → KC} (hg : LiftsOn g {t | u.V r t})
    (ha : u.V r a) (hb : u.V r b) (ht : u.V r t) :
    integralZ (boxZ a b) g + integralZ (boxZ b t) g = integralZ (boxZ a t) g :=
  boxZ_add_k (hg.mono (union_subset (fun _ => h.chord ha hb) (fun _ => h.chord hb ht)))

omit [Stave.Theory] [IntegrationTheory] in
private theorem constant (hr : u.shade r) {c} (ha : u.hinge r a = c)
    (hb : u.hinge r b = c) (hv : v ∈ uIcc a b) : u.hinge r v = c := by
  rcases mem_uIcc.mp hv with hv | hv
  · exact le_antisymm ((h.mono hr hv.2).trans_eq hb) (ha.symm.trans_le (h.mono hr hv.1))
  · exact le_antisymm ((h.mono hr hv.2).trans_eq ha) (hb.symm.trans_le (h.mono hr hv.1))

omit [Stave.Theory] in
private theorem same_box {g : K → KC} (hg : LiftsOn g {t | u.V r t})
    (ha : u.V r a) (hb : u.V r b) (ht : u.V r t) (hz : ∀ v ∈ uIcc a b, g v = 0) :
    integralZ (boxZ a t) g = integralZ (boxZ b t) g := by
  have q : integralZ (boxZ a b) g = 0 :=
    (integralZ_congr (by rw [boxZ_set_k]; exact fun _ hv => hz _ hv)).trans (integralZ_zero _)
  rw [← h.add_box hg ha hb ht, q, zero_add]

theorem primitive_same (hf : u.Wide (k.w 2) f)
    (hp : u.Switch r a b) {a' b'} (hq : u.Switch r a' b') (ht : u.V r t) :
    u.primitive f r a b t = u.primitive f r a' b' t := by
  apply congrArg₂ (· + ·)
  · refine h.same_box (h.left_lifts hf r) (hp.v_left ht.1) (hq.v_left ht.1) ht
      (fun _ hv => ?_)
    rw [h.constant ht.1 hp.zero hq.zero hv, KC.ofK_zero, zero_mul]
  · refine h.same_box (h.right_lifts hf r) (hp.v_right ht.1) (hq.v_right ht.1) ht
      (fun _ hv => ?_)
    rw [h.constant ht.1 hp.one hq.one hv, KC.ofK_one, sub_self, zero_mul]

theorem primitive_eq (hf : u.Wide (k.w 2) f) (hp : u.Switch r a b) (ht : u.V r t) :
    u.primitive f r a b t =
      (∫ᶻ v in a..b, (u.hinge r v : KC) * f r v) + integralZ (boxZ b t) (f r) := by
  rw [primitive, ← h.add_box (h.left_lifts hf r) (hp.v_left ht.1) (hp.v_right ht.1) ht,
    add_assoc, ← integralZ_add]
  congr 1
  apply integralZ_congr
  intro v _
  dsimp only
  rw [← add_mul, add_sub_cancel, one_mul]

theorem primitive_dot [ArcTheory] (hf : u.Wide (k.w 2) f) (hp : u.Switch r a b)
    (ht : u.V r t) :
    difZ (u.primitive f r a b) t 1 = f r t := by
  have hn : NearZ t {v | u.V r v} :=
    ⟨k.w 2, fun v hv => h.through (i := r.i) (p := (r.z,r.l,t)) ht
      (show (r.z,r.l,v) ∈ _ from by rw [disc_prod, disc_prod]; exact ⟨by simp, by simp, hv⟩)⟩
  have h₁ := hasDifZ_primitive (h.left_lifts hf r)
    (fun _ => h.chord (hp.v_left ht.1) ht) hn
  have h₂ := hasDifZ_primitive (h.right_lifts hf r)
    (fun _ => h.chord (hp.v_right ht.1) ht) hn
  exact (h₁.add h₂).difZ.trans (by rw [← add_mul, add_sub_cancel, one_mul])

theorem primitive_price [GenericAPI.BoundTheory] (hf : u.Wide (k.w 2) f)
    (hp : u.Switch r a b) (ht : u.V r t) {p : ℝ}
    (hr : ∀ v ∈ uIcc a t ∪ uIcc b t, Price p (f r v)) :
    Price (p - k.w 20) (u.primitive f r a b t) := by
  have hbox {a : K} {g : K → KC} (hg : LiftsOn g {v | u.V r v})
      (ha : u.V r a) (pr : ∀ v ∈ uIcc a t, Price p (g v)) :
      Price (p - k.w 20) (integralZ (boxZ a t) g) := by
    have mass : Price (-k.w 2) (boxZ a t).mass := by
      rw [boxZ_mass_k]; exact (h.extent ht).sub (h.extent ha)
    refine (price_integralZ_finite mass (hg.mono ?_)
      (show ∀ v ∈ _, Price p (g v) from ?_)).mono (by penfee [])
    · rw [boxZ_set_k]; exact fun _ => h.chord ha ht
    · rwa [boxZ_set_k]
  have hinge (v) : Price 0 (u.hinge r v : KC) :=
    (Price.one.of_le (h.hinge (r:=r) v).1 (h.hinge v).2).ofK
  refine Price.add (hbox (h.left_lifts hf r) (hp.v_left ht.1) ?_)
    (hbox (h.right_lifts hf r) (hp.v_right ht.1) ?_)
  · intro v hv; simpa only [zero_add] using (hinge v).mul (hr v (.inl hv))
  · intro v hv; simpa only [zero_add] using (Price.one.sub (hinge v)).mul (hr v (.inr hv))

variable [ArcTheory]

omit [IntegrationTheory] in
theorem hinge_dot (r v) : HasDifZ (u.hinge r) v 1 (u.hinge' r v) := by
  have H : HolAt (u.wing r.i).hinge (r.l,v) := by
    have g := (h.rich r.i).smooth.hinge.hol (r.l,v)
    exact g.at_disc (by simp)
  intro p
  obtain ⟨d,hd⟩ := H.hasDifZ (0,1) p
  refine ⟨d,fun t ht hn => ?_⟩
  have eq : (r.l,v) + t • ((0,1) : DSL.Coord K) = (r.l,v+t • (1:K)) := by
    exact Prod.ext (by simp) rfl
  have := hd t ht hn
  rw [eq] at this
  exact this

variable [TransferTheory] [FilterTheory]

omit [IntegrationTheory] in
theorem tick_lifts (r) : Lifts (u.hinge' r) := by
  have H := (h.rich r.i).smooth.hinge
  have hol (v) : Hol (u.hinge r) (disc (u.gear r.i).b v) :=
    (H.hol (r.l,v)).comp (.pair (.const r.l) .id)
      (by intro v' hv'; rw [disc_prod]; exact ⟨by simp,hv'⟩)
  have R := (h.hinge_lifts r).difZ_local (fun v _ => ⟨subset_univ _,hol v⟩)
  exact (R.comp (LiftsOn.id.pair (.const 1)) (fun _ _ => ⟨trivial,trivial⟩)).congr
    fun v _ => (h.hinge_dot r v).difZ

theorem ftc (hf : u.Wide (k.w 2) f) (hg : u.Wide (k.w 2) (dot f))
    (hp : u.Switch r a b) (ht : u.V r t) :
    u.avg f r a b + u.primitive (dot f) r a b t = f r t := by
  have va := hp.v_left ht.1
  have vb := hp.v_right ht.1
  have ha : uIcc a b ⊆ {v | u.V r v} := fun _ => h.chord va vb
  have hb : uIcc b t ⊆ {v | u.V r v} := fun _ => h.chord vb ht
  have d {v} (hv : u.V r v) : HasDifZ (f r) v 1 (dot f r v) :=
    (hf.lineAt hv).hasDifZ 1
  have ibp := integralZ_eq_sub
    ((h.left_lifts hf r).mono ha)
    ((((h.tick_lifts r).ofK.restrict _).mul (hf.line_lifts r)).add
      (h.left_lifts hg r) |>.mono ha)
    (fun v hv => by
      have hd := (h.hinge_dot r v).smul (d (ha (uIoo_subset_uIcc_self hv)))
      simp only [Algebra.smul_def] at hd
      exact hd)
  rw [avg, h.primitive_eq hg hp ht,
    integralZ_eq_sub ((hf.line_lifts r).mono hb) ((hg.line_lifts r).mono hb)
      (fun v hv => d (hb (uIoo_subset_uIcc_self hv))),
    ← add_assoc, ← integralZ_add, ibp, hp.one, hp.zero]
  simp

end Licensed
end Sleeve

/-! ## Primitives in the stage -/

variable [Request] [Design] [Forecast] {y : Year} {ι : Type}

namespace Shop

open Sleeve

variable {s : Shop y ι} {x : Site ι}

namespace HereAt

theorem apron (hx : s.HereAt j x) : s.Apron 0.4 x.1 x.2 :=
  ⟨hx.v.1,hx.canvas.lower,hx.gloss.lower⟩

theorem of_apron (j) (hx : s.Apron 0.65 x.1 x.2) : s.HereAt j x :=
  ⟨.of_canvas hx.1 (le_trans (by norm_num) hx.2.1),.enough hx.2.1,.enough hx.2.2⟩

theorem anti {i} (h : i ≤ j) (hx : s.HereAt j x) : s.HereAt i x :=
  ⟨hx.v,hx.canvas.anti h,hx.gloss.anti h⟩

end HereAt

variable [Pen.Press] [Pen.Chief] [Stave.Theory] [IntegrationTheory]

namespace Live

variable (h : s.Live) {k : ℕ}
include h

theorem pins {r} (hr : s.shade r) : s.Pins r (s.pin r) :=
  h.licensed.pins h.set.decor hr

theorem chord (hx : s.HereAt j x) {b t} (ht : t ∈ Set.uIcc (s.pin x.1 b) x.2) :
    s.HereAt j (x.1,t) := by
  let c := min (s.canvas x.1 x.2) (s.gloss x.1 x.2)
  have pc : Pass j c :=
    (min_choice _ _).elim (fun g => hx.canvas.above (le_of_eq g.symm))
      (fun g => hx.gloss.above (le_of_eq g.symm))
  have ap : s.Apron c x.1 x.2 := ⟨hx.v.1,min_le_left ..,min_le_right ..⟩
  have av := h.licensed.apron_chord h.set.decor pc.lower
    ((h.pins ap.1).keep pc.lower ap b) ap ht
  have gv := pc.above av.2.1
  exact ⟨.of_canvas av.1 (le_trans (by norm_num) gv.lower), gv, pc.above av.2.2⟩

variable {f : Actor.Accent (Ray ι)}

theorem take_eq (hk : k ≤ s.stage.steps) (hf : s.stage.P k f) {r t} (ht : s.V r t)
    {a b} (hp : s.Switch r a b) :
    s.stage.take f (r,t) = s.primitive (curry f) r a b t :=
  h.licensed.primitive_same ((h.terrain hk).wide hf) (h.pins ht.1).switch hp ht

theorem take_mem (hk : k < s.stage.steps) (hf : s.stage.P k f) :
    s.stage.P (k+1) (s.stage.take f) := by
  obtain ⟨g,hg,he⟩ := h.set.ledger.primitive (h.cap hk.le) hf
  refine (h.terrain hk).congr hg ?_
  intro r t ht
  obtain ⟨_,_,hp,e⟩ := he ht
  exact e.trans (h.take_eq hk.le hf ht hp).symm

variable [ArcTheory]
theorem derivative (hk : k < s.stage.steps) (hf : s.stage.P k f)
    (x) (hx : x ∈ s.stage.D) : Actor.dot (s.stage.take f) x = f x := by
  change difZ (s.take (curry f) x.1) x.2 1 = _
  exact h.licensed.primitive_dot ((h.terrain hk.le).wide hf) (h.pins hx.1).switch hx
theorem primitive [GenericAPI.BoundTheory] (hk : k < s.stage.steps)
    (hf : s.stage.P k f) : s.stage.Primitive k f where
  mem := h.take_mem hk hf
  derivative := h.derivative hk hf
  price := by
    intro p hr x hx
    have hp := (h.pins hx.1).switch
    refine h.licensed.primitive_price ((h.terrain hk.le).wide hf) hp hx ?_
    rintro v (hv | hv)
    · exact hr (x.1,v) (h.licensed.chord (hp.v_left hx.1) hx hv)
    · exact hr (x.1,v) (h.licensed.chord (hp.v_right hx.1) hx hv)
  local_price := by
    intro j _ p hr x hx
    change s.HereAt j x at hx
    refine h.licensed.primitive_price ((h.terrain hk.le).wide hf) (h.pins hx.v.1).switch hx.v ?_
    rintro v (hv | hv) <;> exact hr (x.1,v) (h.chord hx hv)

theorem noIso [TransferTheory] [FilterTheory] (hn : s.useIso = false) : s.stage.NoIso where
  all _ _ := Set.Subset.antisymm (fun _ hx => hx.1) fun _ hx =>
    ⟨hx, Below.enough (by rw [(h.set.austere hn).waste hx]; norm_num)⟩
  start := by
    intro k hk f hf x hx
    have hp := h.terrain hk.le
    have hg : s.stage.P k (Actor.dot f) := hp.dot hf
    obtain ⟨a,b,sw,z⟩ := (h.set.austere hn).avg (h.cap hk.le).le hf hx.1
    have g := h.licensed.ftc (hp.wide hf) (hp.wide hg) sw hx
    rw [z,zero_add] at g
    exact (h.take_eq hk.le hg hx sw).trans g

end Live
end Shop

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Dict.Mint
