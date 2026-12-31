module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Grade.Play
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Bands
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Wx.RatesWatch

/-!
# Windows for the G improvement

In pocket annular coordinates. The geometric input is a family of
roofs (for various chord bands and states of progress), describing
the active stance. We use *all* the resulting active Wx probes as
box-width tests, not just the width we need at a particular radial
location.

Two key facts:

* The stance slides towards the deep end (so primitives radial in
  these coordinates preserve it).
* In the short strip at depth of price d, we can use a probe whose angular
  width parameter is at most .6d — thanks to the additional shorter bands.
  This will allow absorbing even mixed derivative costs in the short
  radial solve.

For locations see `Score`.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Grade

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

section

open ZoomCalc T.Glide Play Set

variable [Request] [Design] [Forecast] [Zoom]

/-- Width at which quantities are always controlled. -/
abbrev broad (y : Slip) : ℝ := 10 * y.nextDialPrices.δ

abbrev ink (y : Slip) (i : Band y.page) := y.f * i.scale

abbrev ink' (y : Slip) (i : Band y.page) := y.f * i.scope

abbrev fog (y : Slip) (i : Band y.page) := (Wx.activeGauge y i).ang

/-- The arena of estimates, with lower and upper radial thresholds. -/
abbrev lip (y : Slip) : K := K.real 1.2e-19 * y.nextDial.Ldiam

abbrev top (y : Slip) : K := 2 * y.nextDial.Hdiam

/-- Arithmetic facts for these scales. -/
structure Ranges (y : Slip) : Prop where
  freq : 0 < y.f
  top_pos : 0 < top y
  lpos : 0 < y.nextDial.Ldiam
  tall : ExactPrice y.nextDialPrices.W (top y)
  little : ExactPrice (2*y.nextDialPrices.δ) y.nextDial.Ldiam
  delta : ExactPrice y.nextDialPrices.Δ y.nextDial.Δ
  delta_pos : 0 < y.nextDial.Δ
  ink0 : 2*ink y 0 = y.nextDialPrices.W
  inkEnd : ink' y (Band.last _) = y.nextDialPrices.δ
  min_gap : y.nextDialPrices.Δ < ink y 0
  auxGap : y.f * (Spice.mesh y.page + Spice.slack y.page) ≤ 0.2*ink' y 0

variable {y : Slip}

/-- Geometric data for a play. -/
structure Studio (y : Slip) where
  b : Ann K
  diam : Band y.page → K
  down : Beat → Wx.Roof y
  deck : Sky → Sky → Pt → Prop

namespace Studio

variable (s : Studio y)

def floorZone (y : Slip) : Set K :=
  {x | Fuzzy (lip y) x ∧ Fuzzy x (top y)}

def ap (r : ℝ) (p : Pt) :=
  y.nextDial.Ap s.b (K.real r) (p 3)

def zone : Set Pt :=
  {p | p 2 ∈ floorZone y ∧ s.ap 550 p}

def Down (u) (i) (p : Pt) :=
  s.down u i (p 3) (p 2)

abbrev scope (u) :=
  Wx.activeScope y (s.down u)

def Lit (u) (i) (p : Pt) :=
  Wx.openZone y (s.down u) i (p 3) (p 2)

/-- Sky box, centered at a. -/
def sky (a : Sky) : Set Sky :=
  let t := Wx.activeTime y
  {z | High t ((z 0 - a 0)/s.b.red/s.b.pocketUnit) ∧
    High t ((z 1 - a 1)*3/s.b.pocketUnit) ∧ High t (z 2 - a 2)}

/-- Roof geometry. -/
structure Good : Prop extends Ranges y where
  wy : ∀ z, disc (broad y) z ⊆ s.sky z
  pos (i) : 0 < s.diam i
  price (i) : ExactPrice (2*ink y i) (s.diam i)
  small {u i Y x} : Fuzzy x (K.real 0.9 * s.diam i) → s.down u i Y x
  big {u i Y x} : s.down u i Y x → Fuzzy x (K.real 1.2 * s.diam i)
  enlarge {u v i Y x} : u ≤ v → s.down u i Y x → s.down v i Y x
  lower {u i Y x x'} : s.down u i Y x → Fuzzy x' x → s.down u i Y x'
  stable {u i Y x Y' x'} : s.down u i Y x → High (ink y i) (Y'-Y) →
    High (2*ink y i) (x'-x) → s.down u i Y' x'
  deck_note {a b v} : s.deck a b v → v 2 = 0 ∧ ∃ z, Turn z ∧ v 3 = s.b.a*z

end Studio

/-! ## Some scale arithmetic -/

section
omit [Request] [Design] [Forecast]

theorem kpos {c : ℝ} (h : 0 < c) : (0:K) < K.real c :=
  (map_zero _).symm.trans_lt (K.real_strictMono h)

structure Size (l : ℝ) (x : K) : Prop where
  pos : 0 < x
  exactp : ExactPrice l x

namespace Size
variable {l l' r : ℝ} {x x' : K}

theorem scale (h : Size l x) (hr : 0 < r) : Size l (K.real r*x) :=
  ⟨mul_pos (kpos hr) h.pos, by simpa using (ExactPrice.real hr.ne').mul h.exactp⟩

theorem cmp (h : Size l x) (k : Size l' x') (f : Fuzzy x x') : l' ≤ l :=
  (f.price h.pos.le k.exactp.price).le h.exactp.low

theorem less (h : Size l x) (k : Size l' x') (lt : l' < l) : x < x' :=
  lt_of_not_ge fun g => lt.not_ge (k.cmp h (.of_le g))

theorem sway (h : Size l x) (d : High l (x'-x)) : Fuzzy x' x ∧ Fuzzy x x' :=
  ⟨(Fuzzy.refl x).perturb h.exactp.low d, (Fuzzy.refl x).perturb_right h.exactp.low d⟩

theorem above (h : Size l x) (k : Size l' x') (f : ¬ Fuzzy x x') : l ≤ l' :=
  le_of_not_gt fun d => f (.of_le (h.less k d).le)

end Size
end

namespace Ranges

variable (h : Ranges y)
include h

theorem stretch (i) : ink y i < ink' y i :=
  mul_lt_mul_of_pos_left (Band.scale_lt_scope i) h.freq

theorem inks : StrictMono (ink y) :=
  fun _ _ hi => mul_lt_mul_of_pos_left (Band.scale_strict hi) h.freq

theorem inks' : StrictMono (ink' y) :=
  fun _ _ hi => mul_lt_mul_of_pos_left (Band.scope_strict hi) h.freq

theorem ink_pos (i) : 0 < ink y i :=
  mul_pos h.freq (Band.scale_pos i)

theorem ink_min (i) : ink' y 0 ≤ ink' y i :=
  h.inks'.monotone (Fin.zero_le i)

theorem ink_max (i) : ink' y i ≤ y.nextDialPrices.δ :=
  (h.inks'.monotone (Fin.le_last i)).trans h.inkEnd.le

theorem wδ : y.nextDialPrices.W < 2*y.nextDialPrices.δ := by
  linarith only [h.ink0, h.stretch 0, h.ink_max 0]

theorem ink'_pos : 0 < ink' y 0 := (h.ink_pos _).trans (h.stretch 0)

theorem slack : 0 < y.f * Spice.slack y.page :=
  mul_pos h.freq (Spice.slack_pos _)

omit h in
theorem haze (y : Slip) (i) : fog y i = ink' y i + y.f * Spice.slack y.page := mul_add ..

theorem hazy (i) : ink' y i < fog y i := by rw [haze]; exact lt_add_of_pos_right _ h.slack

theorem fogΔ (i) : y.nextDialPrices.Δ ≤ fog y i :=
  h.min_gap.le.trans ((h.stretch _).le.trans ((h.ink_min _).trans (h.hazy i).le))

theorem fogT (i) : Wx.activeTime y ≤ fog y i := by
  unfold Wx.activeTime
  rw [mul_add, ← Band.scope_zero, ← mul_div_assoc]
  rw [haze]
  exact add_le_add (h.ink_min i) (half_le_self h.slack.le)

theorem slack_max : y.f * Spice.slack y.page ≤ 0.2 * ink' y 0 := by
  have g := h.auxGap
  rw [mul_add] at g
  linarith only [g, mul_pos h.freq (Spice.mesh_pos y.page)]

theorem small_aux (i : Band y.page) (hi : i ≠ 0) :
    fog y i ≤ ink y i + 0.2 * ink' y 0 := by
  rw [haze, ink', ← Band.scope_eq, mul_add, add_assoc, ← mul_add]
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left
    (add_le_add_left (Band.aux_bounds i hi).1 _) h.freq.le).trans h.auxGap)

theorem broad_fog (i) : fog y i + y.nextDialPrices.δ ≤ broad y := by
  unfold broad
  rw [haze]
  linarith only [h.ink_max i, h.slack_max, h.ink_max 0, h.ink'_pos]

theorem lsize : Size (2*y.nextDialPrices.δ) y.nextDial.Ldiam := ⟨h.lpos, h.little⟩

theorem lipSize : Size (2*y.nextDialPrices.δ) (lip y) := h.lsize.scale (by norm_num)

theorem tallSize : Size y.nextDialPrices.W (top y) := ⟨h.top_pos, h.tall⟩

theorem height : lip y < top y := h.lipSize.less h.tallSize h.wδ

variable {x : K}

theorem level (hx : x ∈ Studio.floorZone y) : Size (Wx.kappa y x) x := by
  have pos := hx.1.pos h.lipSize.pos
  obtain ⟨l, hl⟩ := exists_exact pos.ne'
  have le : l ≤ 2*y.nextDialPrices.δ := h.lipSize.cmp ⟨pos, hl⟩ hx.1
  rw [Wx.kappa_exact y hl, min_eq_right le]
  exact ⟨pos,hl⟩

theorem onField (hx : x ∈ Studio.floorZone y) : x ∈ Wx.field y := by
  change Fuzzy _ _
  rw [abs_of_pos (h.level hx).pos]
  refine hx.2.trans_right ?_
  have hp := h.top_pos
  unfold top at *
  linarith

end Ranges

namespace Studio

abbrev depth (y : Slip) (p : Pt) := Wx.kappa y (p 2)

def span (y : Slip) (i : Band y.page) (p : Pt) : I → ℝ :=
  ![Wx.activeTime y, Wx.activeTime y, fog y i + depth y p/2, fog y i]

abbrev patch (y : Slip) (i) (p : Pt) := box (span y i p) p

namespace Good

variable {s : Studio y} (h : s.Good)
  {i j : Band y.page} {p q : Pt} {u v : Beat}
include h

theorem size (i) : Size (2*ink y i) (s.diam i) :=
  ⟨h.pos i, h.price i⟩

theorem ray (hp : p ∈ s.zone) : Size (depth y p) (p 2) := h.level hp.1

theorem dim (hu : s.Down u i p) (hp : p ∈ s.zone) : 2*ink y i ≤ depth y p :=
  (h.ray hp).cmp ((h.size i).scale (by norm_num : (0:ℝ)<1.2)) (h.big hu)

theorem dim_lit (hu : s.Lit u i p) : depth y p ≤ 2*ink' y i := by
  rcases Band.next_band i with ⟨j,-,e⟩ | ⟨rfl,-⟩
  · have nk : ¬ Fuzzy (p 2) (K.real 0.9 * s.diam j) := fun f => hu j e (h.small f)
    have lt := lt_of_not_ge (fun g => nk (.of_le g))
    have z := (h.size j).scale (by norm_num : (0:ℝ)<0.9)
    have low := (Fuzzy.of_le lt.le).low z.pos.le z.exactp.low
    simpa only [ink, ink', e] using (Wx.price_kappa y _).le low
  · rw [h.inkEnd]
    exact Wx.kappa_le ..

theorem last (p) : s.Lit u (Band.last _) p := by
  intro j e
  have d : ink y j = ink' y (Band.last _) := by unfold ink ink'; rw [e]
  rw [h.inkEnd] at d
  exact False.elim ((h.stretch j).not_ge ((h.ink_max j).trans d.ge))

theorem tight (hu : s.Lit u i p) : depth y p ≤ 2*fog y i := by
  linarith only [h.dim_lit hu, h.hazy i]

omit h in
theorem high (hd : depth y p ≤ 2*fog y i)
    (hq : q ∈ patch y i p) : High (depth y p) (q 2 - p 2) :=
  (mem_box.mp hq 2 : High (fog y i + depth y p/2) _).mono (show depth y p ≤ fog y i + depth y p/2 by linarith only [hd])

theorem kappa_eq (hu : s.Lit u i p) (hq : q ∈ patch y i p) :
    depth y q = depth y p :=
  Wx.kappa_congr _ (high (h.tight hu) hq)

theorem patch_eq (hu : s.Lit u i p) (hq : q ∈ patch y i p) :
    patch y i q = patch y i p := by
  have e : span y i q = span y i p := by unfold span; rw [h.kappa_eq hu hq]
  unfold patch
  rw [e]
  exact box_eq hq

theorem sway (hp : p ∈ s.zone) (hu : s.Lit u i p) (hq : q ∈ patch y i p) :
    Fuzzy (q 2) (p 2) ∧ Fuzzy (p 2) (q 2) :=
  (h.ray hp).sway (high (h.tight hu) hq)

theorem ap_move {r} (hp : s.ap r p) (hq : q ∈ patch y i p) : s.ap r q :=
  Dial.Ap.perturb hp h.delta_pos.le h.delta.low ((mem_box.mp hq 3).mono (h.fogΔ i))

private theorem zone_move (hp : p ∈ s.zone) (hd : depth y p ≤ 2*fog y i)
    (hq : q ∈ patch y i p) : q ∈ s.zone :=
  let k := (h.ray hp).sway (high hd hq)
  ⟨⟨hp.1.1.trans k.2, k.1.trans hp.1.2⟩, h.ap_move hp.2 hq⟩

theorem patch_subset (hp : p ∈ s.zone) (hu : s.Lit u i p) :
    patch y i p ⊆ s.zone :=
  fun _ => h.zone_move hp (h.tight hu)

theorem patch_zone (hu : s.Lit u i p) (hq : q ∈ patch y i p) :
    q ∈ s.zone ↔ p ∈ s.zone := by
  refine ⟨fun hz => h.zone_move (i := i) hz ?_ ?_, fun hp => h.patch_subset hp hu hq⟩
  · rw [h.kappa_eq hu hq]; exact h.tight hu
  · rw [h.patch_eq hu hq]; exact mem_box_self

theorem still (hp : p ∈ s.zone) (hu : s.Lit u i p) (hq : q ∈ patch y i p) :
    s.Lit u i q := by
  intro j e hd
  apply hu j e
  have k : High (ink y j) (p 3 - q 3) := by
    simpa only [ink, e, neg_sub] using ((mem_box.mp hq 3).mono (h.hazy i).le).neg
  exact h.stable (h.lower hd (h.sway hp hu hq).2) k (by rw [sub_self]; exact .zero)

theorem broad_patch (i p) : disc (broad y) p ⊆ patch y i p := by
  have δ := h.ink_max 0
  have ang : fog y i ≤ broad y := by
    linarith only [δ, h.ink'_pos, h.broad_fog i]
  have t := (h.fogT i).trans ang
  intro q hq
  rw [mem_disc, high_pi_iff] at hq
  exact mem_box.mpr fun j => (hq j).mono (by
    fin_cases j
    · exact t
    · exact t
    · refine (add_le_add le_rfl ?_).trans (h.broad_fog i)
      unfold depth
      linarith only [Wx.kappa_le y (p 2)]
    · exact ang)

theorem sky_refl (a) : a ∈ s.sky a := h.wy a mem_disc_self

end Good

variable {s : Studio y}

theorem sky_trans {a b c} (hc : c ∈ s.sky a) (hb : b ∈ s.sky a) :
    c ∈ s.sky b :=
  ⟨by simpa only [← sub_div, sub_sub_sub_cancel_right] using hc.1.sub hb.1,
    by simpa only [← sub_div, ← sub_mul, sub_sub_sub_cancel_right] using hc.2.1.sub hb.2.1,
    by simpa only [sub_sub_sub_cancel_right] using hc.2.2.sub hb.2.2⟩

namespace Good

variable (h : s.Good)
  {i : Band y.page} {p : Pt} {u : Beat}

include h

theorem sky_eq {a b} (hb : b ∈ s.sky a) : s.sky b = s.sky a :=
  Subset.antisymm (fun _ hc => sky_trans hc (sky_trans (h.sky_refl _) hb))
    (fun _ hc => sky_trans hc hb)

/-- All the active WX boxes, centered throughout our arena. -/
def window (h : s.Good) (u : Beat) : Window where
  zone := s.zone
  tests := {U | ∃ p ∈ s.zone, ∃ a i, s.Lit u i p ∧ U = s.sky a ×ˢ patch y i p}
  width := broad y
  interior := by
    rintro _ ⟨p,hp,a,i,hi,rfl⟩ _ hz
    exact ⟨trivial,h.patch_subset hp hi hz.2⟩
  cover := fun a p hp => ⟨_,⟨p,hp,a,_,h.last _,rfl⟩,h.sky_refl _,mem_box_self⟩
  wide := by
    rintro _ ⟨p,hp,a,i,hi,rfl⟩ ⟨b,q⟩ ⟨(hb : b ∈ _), (hq : q ∈ _)⟩
    rw [disc_prod, ← h.sky_eq hb, ← h.patch_eq hi hq]
    exact prod_mono (h.wy _) (h.broad_patch i q)
  deck := s.deck
  move := by
    intro a b v d p hp
    obtain ⟨e,z,turn,eq⟩ := h.deck_note d
    constructor
    · simpa only [Pi.add_apply,e,add_zero] using hp.1
    · simpa only [ap,Pi.add_apply,eq] using Dial.Ap.turn hp.2 turn

theorem test (hp : p ∈ s.zone) (hi : s.Lit u i p) (a) :
    s.sky a ×ˢ patch y i p ∈ (h.window u).tests :=
  ⟨p,hp,a,i,hi,rfl⟩

theorem probe {a : K → Sky} {q : K → Pt} (hp : p ∈ s.zone) (hi : s.Lit u i p)
    (ha : Arc a) (hq : Arc q) {b} (hb : MapsTo a delta (s.sky b))
    (hm : MapsTo q delta (patch y i p)) :
    Wx.Probe s.b (s.scope u i) a q where
  fair := {
    arc := ha
    time := fun ht => (sky_trans (hb ht) (hb zero_mem_delta)).1
    axis := fun ht _ => (sky_trans (hb ht) (hb zero_mem_delta)).2.1
    pass := fun ht => (sky_trans (hb ht) (hb zero_mem_delta)).2.2 }
  arc := hq
  zone := ⟨h.onField (h.patch_subset hp hi (hm zero_mem_delta)).1,
    h.still hp hi (hm zero_mem_delta)⟩
  move := by
    change MapsTo q delta (patch y i (q 0))
    rw [h.patch_eq hi (hm zero_mem_delta)]
    exact hm

omit h in
theorem slide {x} (hp : p ∈ s.zone) (hx : x ∈ uIcc (top y) (p 2)) :
    Window.setX p x ∈ s.zone ∧ Fuzzy (p 2) x := by
  have : Fuzzy x (top y) ∧ Fuzzy (p 2) x := by
    rcases mem_uIcc.mp hx with g | g
    · exact ⟨hp.1.2.trans_left g.2, hp.1.2.trans_right g.1⟩
    · exact ⟨.of_le g.2, .of_le g.1⟩
  exact ⟨⟨⟨hp.1.1.trans this.2,this.1⟩,hp.2⟩,this.2⟩

theorem slides (u : Beat) : (h.window u).Slides (top y) where
  level := fun _ _ _ d => (h.deck_note d).1
  through := fun _ hp _ hx => (slide hp hx).1
  sweep := by
    rintro _ ⟨p,hp,a,i,hi,rfl⟩ t ht
    let L (x : K) := top y + (x - top y) * t
    let q := Window.setX p (L (p 2))
    have mem : L (p 2) ∈ uIcc (top y) (p 2) := by
      rw [mem_uIcc]
      rcases le_total (top y) (p 2) with e | e
      · left; constructor
        · exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr e) ht.1)
        · linarith only [mul_le_of_le_one_right (sub_nonneg.mpr e) ht.2]
      · right; constructor
        · linarith only [mul_le_mul_of_nonpos_left ht.2 (sub_nonpos.mpr e)]
        · exact add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr e) ht.1)
    obtain ⟨(hq : q ∈ s.zone),(e : Fuzzy _ (q 2))⟩ := slide hp mem
    have light : s.Lit u i q :=
      fun j j' bad => hi j j' (h.lower bad e)
    refine ⟨_, h.test hq light a, ?_⟩
    rintro ⟨b,z⟩ ⟨hb,(hz : z ∈ _)⟩
    refine ⟨hb, mem_box.mpr fun j => ?_⟩
    fin_cases j
    · exact mem_box.mp hz 0
    · exact mem_box.mp hz 1
    · change High (fog y i + depth y q/2) (L (z 2) - L (p 2))
      have k := (h.ray hp).cmp (h.ray hq) e
      rw [show L (z 2)-L (p 2) = (z 2 - p 2)*t by unfold L; ring]
      refine ((mem_box.mp hz 2).mul_price (Price.one.of_le ht.1 ht.2)).mono ?_
      rw [add_zero]
      exact add_le_add le_rfl (by gcongr)
    · exact mem_box.mp hz 3

/-- On the short strip there's always a lit band with a cheap width. -/
theorem cheapest (hp : p ∈ s.zone) (d : 2*ink' y 0 ≤ depth y p) :
    ∃ i, s.Lit u i p ∧ fog y i ≤ 0.6 * depth y p := by
  obtain ⟨i,lit,low⟩ := Set.Finite.exists_minimalFor id
    {i | s.Lit u i p} (Set.toFinite _) ⟨_,h.last p⟩
  refine ⟨i,lit,?_⟩
  by_cases hi : i = 0
  · rw [hi, Ranges.haze]
    linarith only [d, h.slack_max]
  obtain ⟨j,ji,e⟩ := Band.prev i hi
  have nd : ¬ s.Lit u j p := fun k => ji.not_ge (low k ji.le)
  have roof : s.Down u i p := by
    by_contra no
    apply nd
    intro k eq
    exact Band.scale_strict.injective (eq.trans e) ▸ no
  linarith only [d, h.dim roof hp, h.small_aux i hi]

end Good

def alcove (s : Studio y) (l t : K) : Set Pt :=
  {p | p ∈ s.zone ∧ Fuzzy l (p 2) ∧ Fuzzy (p 2) t}

abbrev rate (y : Slip) (p : Pt) := 0.6 * depth y p

abbrev fee (y : Slip) := ink' y 0 / 1e8

open Room.Radial

def strip (s : Studio y) (u : Beat) (l t : K) : Strip where
  zone := s.alcove l t
  inlet := {p | p ∈ s.alcove l t ∧ p 2 = t}
  n _ := Pi.single 2 1
  c _ := Pi.single 2 1
  len := ink' y 0
  fee := fee y
  base := fee y
  rate := rate y
  boxes := {U | ∃ p ∈ s.alcove l t, ∃ i, s.Lit u i p ∧ U = patch y i p}
  width := broad y

namespace Good

variable (h : s.Good) {u : Beat} {l t : K}

include h

theorem cross {U} (hu : U ∈ (s.strip u l t).boxes) (a : Sky) :
    ∃ V ∈ (h.window u).tests, MapsTo (fun x => (a,x)) U V := by
  obtain ⟨p,hp,i,hi,rfl⟩ := hu
  exact ⟨_,h.test hp.1 hi a,fun _ hz => ⟨h.sky_refl _,hz⟩⟩

theorem fee_pos : 0 < fee y :=
  div_pos h.ink'_pos (by norm_num)

theorem short [Cal.ZoomTheory] (sz : Size (2*ink' y 0) t) :
    (s.strip u l t).Short := by
  have ht : Fuzzy t (top y) := .of_le (sz.less h.tallSize
    (by linarith only [h.ink0, h.stretch 0])).le
  have slide p (hp : p ∈ s.alcove l t) {x} (hx : x ∈ uIcc t (p 2)) :
      Window.setX p x ∈ s.alcove l t := by
    have f := hp.2.2
    have both : Fuzzy (p 2) x ∧ Fuzzy x t := by
      rcases mem_uIcc.mp hx with g | g
      · exact ⟨f.trans_right g.1,f.trans_left g.2⟩
      · exact ⟨.of_le g.1,.of_le g.2⟩
    exact ⟨⟨⟨hp.1.1.1.trans both.1,both.2.trans ht⟩,hp.1.2⟩,hp.2.1.trans both.1,both.2⟩
  have d {p} (hp : p ∈ s.alcove l t) : 2*ink' y 0 ≤ depth y p :=
    (h.ray hp.1).cmp sz hp.2.2
  refine Small.short (top := t) {
    fee := h.fee_pos
    base := h.fee_pos.le
    len := by simp only [strip, fee]; linarith only [h.ink'_pos]
    inlet := fun _ hx => hx.1
    n := rfl
    c := rfl
    boxes := ?_
    stable := ?_
    tangent := ?_
    start := fun p hp => ⟨slide p hp left_mem_uIcc,rfl⟩
    slide := fun p hp _ hx => slide p hp hx
    positive := fun _ hp => (h.ray hp.1).pos
    size := fun p hp => (h.ray hp.1).exactp.price.mono (by
      change ink' y 0 ≤ _
      linarith only [d hp,h.ink'_pos])
    bound := fun p hp => hp.2.2.two_mul sz.pos.le
    rate := fun p hp => ⟨_,(h.ray hp.1).exactp.price,
      by simp only [strip, rate, fee]; linarith only [d hp,h.ink'_pos]⟩ }
  · rintro _ ⟨p,hp,i,hi,rfl⟩ q hq
    have sw := h.sway hp.1 hi hq
    exact ⟨h.patch_subset hp.1 hi hq,hp.2.1.trans sw.2,sw.1.trans hp.2.2⟩
  · rintro _ ⟨p,hp,i,hi,rfl⟩ q hq
    rw [← h.patch_eq hi hq]
    exact h.broad_patch _ _
  · intro p hp
    obtain ⟨i,hi,cheap⟩ := h.cheapest (u := u) hp.1 (d hp)
    refine ⟨_,⟨p,hp,i,hi,rfl⟩,?_⟩
    rintro q ⟨hq,e⟩
    rw [mem_disc, high_pi_iff] at hq
    refine mem_box.mpr fun j => ?_
    fin_cases j
    · exact (hq 0).mono ((h.fogT i).trans cheap)
    · exact (hq 1).mono ((h.fogT i).trans cheap)
    · change High _ (q 2 - p 2)
      rw [e,sub_self]
      exact .zero
    · exact (hq 3).mono cheap

end Good
end Studio

end

open ZoomCalc T.Glide Play Set Filter

variable [Zoom]

/-! ## Mask construction -/

namespace Play.Mask

variable {w : Window}

instance : Mul (Mask w) := ⟨fun f g =>
  ⟨_,f.reg.mul g.reg,fun _ h => by simpa only [add_zero] using (f.pay _ h).mul (g.pay _ h)⟩⟩

instance : Add (Mask w) := ⟨fun f g =>
  ⟨_,f.reg.add g.reg,fun _ h => (f.pay _ h).add (g.pay _ h)⟩⟩

def flip (f : Mask w) : Mask w :=
  ⟨_,(.const 1 : w.Reg (fun _ _ => (1:K))).sub f.reg,fun _ h => Price.one.sub (f.pay _ h)⟩

variable (f g : Mask w) {p : Pt}

theorem mul_val : (f*g).val p = f.val p * g.val p := rfl

theorem add_val : (f+g).val p = f.val p + g.val p := rfl

theorem flip_val : f.flip.val p = 1 - f.val p := rfl

variable {f g}

theorem factors (h : (f*g).val p ≠ 0) : f.val p ≠ 0 ∧ g.val p ≠ 0 :=
  mul_ne_zero_iff.mp h

def prod {ι : Type} (t : Finset ι) (m : ι → Mask w) : Mask w where
  val p := ∏ i ∈ t, (m i).val p
  pay p hp := by simpa using Price.prod fun i (_ : i ∈ t) => (m i).pay p hp
  reg := by
    classical
    induction t using Finset.induction_on with
    | empty => simp only [Finset.prod_empty]; exact .const _
    | @insert i t hi ih =>
      simp only [Finset.prod_insert hi]
      exact (m i).reg.mul ih

variable {ι : Type} [LinearOrder ι] [Fintype ι]

/-- Smooth weights preferring larger indices. -/
def priority (m : ι → Mask w) (i : ι) : Mask w :=
  m i * prod {j | i < j} (fun j => (m j).flip)

theorem prefer {m : ι → Mask w} {i} (h : (priority m i).val p ≠ 0) :
    (m i).val p ≠ 0 ∧ ∀ j, i < j → (m j).val p ≠ 1 :=
  ⟨(factors h).1,fun j hj e => (factors h).2 <|
    Finset.prod_eq_zero (by simpa using hj : j ∈ _) (by rw [flip_val, e, sub_self])⟩

theorem select {m : ι → Mask w} {i} (h : (m i).val p = 1) :
    ∑ j, (priority m j).val p = 1 := by
  refine (sub_eq_zero.mp ((Finset.prod_one_sub_ordered (ι := OrderDual ι)
    (Finset.univ : Finset ι) (fun j => (m j).val p)).symm.trans ?_)).symm
  exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_eq_zero.mpr h.symm)

theorem still_high [ArcTheory] (hp : p ∈ w.zone) (hf : High 0 (f.val p)) :
    ∀ᶠ q in nhdsZ p, High 0 (f.val q) := by
  filter_upwards [disc_mem_nhdsZ w.width] with q hq
  have d := (f.reg.localHol 0 hp).high_sub_disc (fun x h => f.pay x (w.stable hp h))
    hq mem_disc_self (mem_disc.mp hq)
  rw [add_sub_cancel_right] at d
  simpa only [sub_add_cancel] using d.add hf

variable [ElemTheory]

def clip (n : ℕ) (f : Mask w) : Mask w where
  val q := K.smoothTransition (n * f.val q)
  pay _ _ := .smoothTransition _
  reg := {
    lifts := ((LiftsOn.const (n:K)).mul f.reg.lifts).smoothTransition
    per := fun _ _ _ d _ h => congrArg (fun x : K => (n*x).smoothTransition) (f.reg.per d h)
    hol := fun _ hu γ hg maps =>
      have pay t (ht : t ∈ delta) : Price 0 (n * f.val (γ t).2) := by
        simpa using (Price.natCast n).mul (f.pay _ (w.interior hu (maps ht)).2)
      ((Arc.const (n:K)).mul (f.reg.hol hu hg maps)).smoothTransition fun t ht =>
        (pay t ht).sub (pay _ zero_mem_delta) }

def robust (m : ι → Mask w) : ι → Mask w :=
  priority (fun i => clip (Fintype.card ι) (m i))

theorem robust_off {m : ι → Mask w} {i} (h : High 0 ((m i).val p)) :
    (robust m i).val p = 0 := by
  by_contra n
  exact (prefer n).1 (K.smoothTransition.zero_of_small (by
    simpa using (Price.natCast _).mul_high h))

theorem robust_sum [Nonempty ι] {m : ι → Mask w} (h : ∑ i, (m i).val p = 1) :
    ∑ i, (robust m i).val p = 1 := by
  obtain ⟨i,hi⟩ : ∃ i, 1 ≤ Fintype.card ι * (m i).val p := by
    by_contra! n
    have lt := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun j _ => n j)
    simp [← Finset.mul_sum, h] at lt
  exact select (i := i) (K.smoothTransition.one_of_one_le hi)

end Play.Mask

/-! ## Geometric masks -/

variable [Request] [Design] [Forecast] {y : Slip}

namespace Studio.Good

variable {s : Studio y} (h : s.Good)

def mask {u : Beat} (f : Pt → K) (hl : Lifts f)
    (hp : ∀ p, Price 0 (f p))
    (period : ∀ {a b v}, s.deck a b v → ∀ p, f (p+v) = f p)
    (hol : ∀ {i p}, p ∈ s.zone → s.Lit u i p → Hol f (patch y i p)) :
    Mask (h.window u) where
  val := f
  pay p _ := hp p
  reg := {
    lifts := LiftsOn.comp hl (.snd .id) fun _ _ => trivial
    per := fun _ _ _ d _ _ => period d _
    hol := by
      rintro _ ⟨p,hp,a,i,hi,rfl⟩
      exact (hol hp hi).comp (.snd .id) fun _ hz => hz.2 }

end Studio.Good

namespace Studio

/-- Aperture or sector cutoff at a given angular width. -/
structure FilterGlass (s : Studio y) (d : ℝ) where
  val : K → K
  lifts : Lifts val
  hol (z) : Hol val (disc d z)
  pay (z) : Price 0 (val z)
  turn (z) {v} : Turn v → val (z + s.b.a*v) = val z

/-- Roof shutter, viewed in the y-x plane. -/
structure Shutter (s : Studio y) (i : Band y.page) (u v : Beat) where
  val : K × K → K
  lifts : Lifts val
  hol (z x) : Hol val (disc (ink y i) z ×ˢ disc (2*ink y i) x)
  pay (p) : Price 0 (val p)
  turn (z x) {c} : Turn c → val (z+s.b.a*c,x) = val (z,x)
  one (p) : s.Down u i p → val (p 3, p 2) = 1
  roof (p) : val (p 3, p 2) ≠ 0 → s.Down v i p

namespace Good

variable {s : Studio y} (h : s.Good)
  {i j : Band y.page} {p q : Pt} {u v : Beat}

include h

def glass {d} (g : FilterGlass s d)
    (lo : ∀ i, d ≤ fog y i) : Mask (h.window u) :=
  h.mask (fun p => g.val (p 3))
    (LiftsOn.comp g.lifts (.apply .id _) fun _ _ => trivial)
    (fun _ => g.pay _)
    (by intro _ _ _ k p; obtain ⟨-,_,t,e⟩ := h.deck_note k
        rw [Pi.add_apply, e]; exact g.turn _ t)
    (fun {i p} _ _ => (g.hol (p 3)).comp (.apply .id _) fun _ hz =>
      mem_disc.mpr ((mem_box.mp hz 3).mono (lo i)))

theorem accessible (hp : p ∈ s.zone) (hl : s.Lit u i p)
    (hq : q ∈ patch y i p) (hd : s.Down v j q) :
    MapsTo (fun z => (z 3,z 2)) (patch y i p)
      (disc (ink y j) (p 3) ×ˢ disc (2*ink y j) (p 2)) := by
  have d := h.dim hd (h.patch_subset hp hl hq)
  rw [h.kappa_eq hl hq] at d
  have t := h.tight hl
  exact fun z hz => ⟨mem_disc.mpr ((mem_box.mp hz 3).mono (show ink y j ≤ fog y i by linarith only [d,t])),
    mem_disc.mpr ((high t hz).mono d)⟩

def shutter (g : Shutter s j u v) : Mask (h.window u) :=
  h.mask (fun p => g.val (p 3,p 2))
    (LiftsOn.comp g.lifts (.pair (.apply .id _) (.apply .id _)) fun _ _ => trivial)
    (fun _ => g.pay _)
    (by intro _ _ _ k p; obtain ⟨l,_,t,e⟩ := h.deck_note k
        rw [Pi.add_apply,Pi.add_apply,e,l,add_zero]; exact g.turn _ _ t)
    (by
      intro i p hp hl
      by_cases nz : ∃ z ∈ patch y i p, g.val (z 3,z 2) ≠ 0
      · obtain ⟨q,hq,n⟩ := nz
        exact (g.hol (p 3) (p 2)).comp (.pair (.apply .id _) (.apply .id _))
          (h.accessible hp hl hq (g.roof _ n))
      · push Not at nz
        exact (Hol.const 0).congr (fun z hz => (nz z hz).symm))

/-- Multiplication by angle filter: the angle width is available because
the mask is already supported below that roof. -/
def tint (g : FilterGlass s (ink y j)) (f : Mask (h.window u))
    (low : ∀ p, f.val p ≠ 0 → s.Down v j p) :
    Mask (h.window u) where
  val p := f.val p * g.val (p 3)
  pay p hp := by simpa using (f.pay p hp).mul (g.pay (p 3))
  reg := {
    lifts := f.reg.lifts.mul (LiftsOn.comp g.lifts (.apply (.snd .id) _) fun _ _ => trivial)
    per := by
      intro _ _ _ k p hp
      obtain ⟨-,_,t,e⟩ := h.deck_note k
      rw [Pi.add_apply,e,g.turn _ t,f.reg.per k hp]
    hol := by
      rintro _ ⟨p,hp,a,i,hl,rfl⟩
      by_cases nz : ∃ z ∈ patch y i p, f.val z ≠ 0
      · obtain ⟨q,hq,n⟩ := nz
        exact (f.reg.hol (h.test hp hl a)).mul ((g.hol (p 3)).comp (.apply (.snd .id) _)
          fun _ hz => (h.accessible hp hl hq (low _ n) hz.2).1)
      · push Not at nz
        exact (Hol.const 0).congr (fun z hz => by rw [nz _ hz.2, zero_mul]) }

end Good

namespace Good

/-- Radial cutoff (rising). -/
structure Rise {s : Studio y} (h : s.Good) (u : Beat) (l t : K) where
  f : Mask (h.window u)
  zero {p} : Fuzzy (p 2) l → f.val p = 0
  one {p} : Fuzzy t (p 2) → f.val p = 1

variable {s : Studio y} (h : s.Good) {p q : Pt}

omit [Request] [Design] [Forecast] in
theorem opposite {a b : K} (he : ¬ Fuzzy a b) : Fuzzy b a :=
  .of_le (le_of_not_gt fun g => he (.of_le g.le))

theorem rise [ElemTheory] (u : Beat) {D : K} {d a b : ℝ} (sk : Size d D)
    (ha : 0 < a) (hab : a < b) : Nonempty (h.Rise u (K.real a*D) (K.real b*D)) := by
  obtain ⟨c,ac,cb⟩ := exists_between hab
  obtain ⟨e,ce,eb⟩ := exists_between cb
  let L := K.real c * D
  let w := K.real (e-c)*D
  have dw : Size d w := sk.scale (sub_pos.mpr ce)
  let r (x : K) := K.smoothTransition ((x-L)/w)
  have hi {x} (hx : Fuzzy (K.real b*D) x) : r x = 1 := by
    apply K.smoothTransition.one_of_one_le
    rw [le_div_iff₀ dw.pos]
    dsimp only [L,w]
    rw [map_sub, one_mul, sub_mul]
    exact sub_le_sub_right (hx.coeff_lt sk.pos eb).le _
  have hol {i p} (hp : p ∈ s.zone) (hl : s.Lit u i p) :
      Hol (fun p => r (p 2)) (patch y i p) := by
    by_cases hbig : Fuzzy (K.real b*D) (p 2)
    · exact (Hol.const 1).congr fun _ hz => (hi (hbig.trans (h.sway hp hl hz).2)).symm
    intro γ hg maps
    have pay t (ht : t ∈ delta) : Price 0 ((γ t 2-L)/w) := by
      have pos := (h.ray (h.patch_subset hp hl (maps ht))).pos.le
      have k := ((h.sway hp hl (maps ht)).1.trans (opposite hbig)).price pos
        (sk.scale (ha.trans hab)).exactp.price
      simpa using (k.sub (sk.scale (ha.trans ac)).exactp.price).div dw.exactp.low
    apply Arc.smoothTransition _ fun _ ht => (pay _ ht).sub (pay _ zero_mem_delta)
    simp only [div_eq_mul_inv]
    exact ((hg.apply _).sub (.const _)).mul (.const _)
  refine ⟨⟨h.mask _ ?_ (fun _ => Price.smoothTransition _) ?_ hol, ?_, fun hk => hi hk⟩⟩
  · simp only [div_eq_mul_inv]
    exact LiftsOn.smoothTransition (.mul (.sub (.apply .id _) (.const _)) (.const _))
  · intro _ _ _ k p
    rw [Pi.add_apply,(h.deck_note k).1,add_zero]
  · intro p ht
    exact K.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (ht.lt_coeff sk.pos ac).le) dw.pos.le)

include h

structure Nearby (s : Studio y) (p q : Pt) : Prop where
  zone : q ∈ s.zone
  le : Fuzzy (q 2) (p 2)
  ge : Fuzzy (p 2) (q 2)
  ap {a} : s.ap a p ↔ s.ap a q
  roof {u i} : s.Down u i p ↔ s.Down u i q

theorem nearby (hp : p ∈ s.zone) : ∀ᶠ q in nhdsZ p, Nearby s p q := by
  filter_upwards [disc_mem_nhdsZ (broad y)] with q hq
  have pq := h.broad_patch (Band.last _) p hq
  have qp := h.broad_patch (Band.last _) q (show p ∈ disc _ q by rw [disc_eq hq]; exact mem_disc_self)
  have hi := h.last (u := 0) p
  have sw := h.sway hp hi pq
  refine ⟨h.patch_subset hp hi pq,sw.1,sw.2,
    ⟨fun g => h.ap_move g pq,fun g => h.ap_move g qp⟩, ?_⟩
  intro u i
  have k : ink y i ≤ fog y (Band.last _) :=
    ((h.stretch i).le.trans ((h.inks').monotone (Fin.le_last _))).trans (h.hazy _).le
  exact ⟨fun d => h.stable (h.lower d sw.1) ((mem_box.mp pq 3).mono k) (by rw [sub_self]; exact .zero),
    fun d => h.stable (h.lower d sw.2) ((mem_box.mp qp 3).mono k) (by rw [sub_self]; exact .zero)⟩

variable {h} {u : Beat} {l t : K}

namespace Rise

theorem lower (g : h.Rise u l t) (n : g.f.val p ≠ 0) : Fuzzy l (p 2) :=
  opposite fun k => n (g.zero k)

theorem high (g : h.Rise u l t) (hp : p ∈ s.zone) (hi : Fuzzy t (p 2)) :
    ∀ᶠ q in nhdsZ p, g.f.val q = 1 :=
  (h.nearby hp).mono fun _ hz => g.one (hi.trans hz.ge)

theorem flip_zero (g : h.Rise u l t) (hi : Fuzzy t (p 2)) : g.f.flip.val p = 0 := by
  rw [Mask.flip_val, g.one hi, sub_self]

theorem upper (g : h.Rise u l t) (n : g.f.flip.val p ≠ 0) : Fuzzy (p 2) t :=
  opposite fun k => n (g.flip_zero k)

theorem flip_one (g : h.Rise u l t) (hi : Fuzzy (p 2) l) : g.f.flip.val p = 1 := by
  rw [Mask.flip_val, g.zero hi, sub_zero]

end Rise
end Good
end Studio

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Grade
