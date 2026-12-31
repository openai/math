module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastWardrobeAdd
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BAxisBlind
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.UniformZ.BRawRegular

/-!
# Wardrobe proof: shooting, estimates and frame covariance

We connect the criteria on ink and the width forecasts
with geodesic shooting, to supply meeting and rate tests
for the lens. First with no frame change, then proving
the key snapshot covariance facts, finally deriving
joint rates and estimates in moving frames. See `Wardrobe.API`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wardwork

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

section
open Set Filter Ultra ZoomCalc DSL Stave
open scoped Matrix

variable [Zoom]

open Lens

/-- One half of a pen; `f` is its spectator family. -/
structure Yarn (r : Gear) (f : K → Half K) : Prop where
  valid : r.Valid
  broad : Half.Broad r f
  width : UniformZ (bid r) (fun z : K × K4 => (f z.1).guide.g z.2)
  price (v x) : Price 0 ((f v).guide.g x)

/-! ## Prices -/

variable {r : Gear}

structure Fees (r : Gear) : Prop where
  lo : 0 ≤ bid r
  first : 10^12 * bid r ≤ ask r
  next : ask r ≤ cleared r
  room : 10^50 * cleared r ≤ r.b
  pitch : r.b < r.pitch

theorem fees (v : r.Valid) : Fees r := by
  have h := v.cost_nonneg.trans v.cost_le
  constructor
  · exact div_nonneg h (by positivity)
  · unfold bid ask; linarith only [h]
  · unfold ask cleared; linarith only [h]
  · unfold cleared; linarith only [h]
  · linarith only [h, v.lt_pitch]

namespace Fees
variable (F : Fees r)
include F

theorem low : bid r ≤ ask r := by linarith only [F.first, F.lo]
theorem mid : 0 ≤ ask r := F.lo.trans F.low
theorem high : 0 ≤ cleared r := F.mid.trans F.next
theorem last : cleared r ≤ r.b := by linarith only [F.high, F.room]
theorem ask : Relay.ask r ≤ r.b := F.next.trans F.last
theorem pos : 0 < r.pitch := (F.high.trans F.last).trans_lt F.pitch

end Fees

/-- For `WardrobePlus` we reach the lens criterion with a more
general fee, affecting the gear validity, deck/mesh, rate and
width conclusions. `cleared` has room to do this. -/
def bill (r : Gear) (p : ℝ) : Gear := { r with b := p }

structure Reserve (r : Gear) (p : ℝ) : Prop where
  valid : (bill r p).Valid
  room : 10^50 * cleared r ≤ p
  last : cleared r ≤ p
  ask : ask r ≤ p

theorem full (v : r.Valid) : Reserve r r.b :=
  ⟨v, (fees v).room, (fees v).last, (fees v).ask⟩

theorem half (v : r.Valid)
    (h : 100 * (r.cap + r.η + r.offset + r.cost) ≤ r.b) : Reserve r (r.b/2) := by
  have ha := v.cap_nonneg
  have hb := v.η_nonneg
  have hc := v.offset_nonneg
  have hd := v.cost_nonneg
  have he := ha.trans v.cap_le
  have hl : cleared r ≤ r.b/2 := by unfold cleared; linarith only [he]
  refine ⟨?_, ?_, hl, (fees v).next.trans hl⟩
  · refine { v with η_le := ?_, cost_le := ?_, offset_le := ?_, cap_le := ?_, lt_pitch := ?_ }
    all_goals simp only [bill]; linarith [v.lt_pitch]
  · unfold cleared
    linarith only [he]

/-! ## Paint through the snapshot -/

namespace Yarn
variable {f : K → Half K} (y : Yarn r f)
include y

theorem groom (v) : (f v).Groom r := y.broad.groom v

theorem fit (v) : (f v).bare.BaseFit r := (y.groom v).fit

theorem fees : Fees r := Wardwork.fees y.valid

variable {v : K} {a b : Coord K}

theorem seat (ha : Bright ((f v).ink a)) : (f v).bare.Seat r a :=
  (y.groom v).seat ha

theorem lit (ha : 0 < (f v).light a) : (f v).Visible a :=
  Or.inl ⟨false, by rw [(y.groom v).haze_light _ ha]; exact one_pos⟩

theorem marked {s} (ha : 0 < (f v).mark s a) : (f v).Visible a :=
  Or.inl ⟨s, by rw [(y.groom v).haze_mark ha]; exact one_pos⟩

theorem checked (ha : (f v).Check a) : Bright ((f v).ink a) :=
  (y.groom v).check ha ▸ bright_one

theorem ink_lit (ha : 0 < (f v).light a) : Bright ((f v).ink a) :=
  y.checked (.inl (y.lit ha))

theorem coats {L : Hammock.Paint K} (hL : ∀ a, L a ∈ Icc 0 1)
    (vis : ∀ {a}, 0 < L a → (f v).Visible a)
    (agree : ∀ {a b}, (f v).Echo a b → L a = L b) :
    Hammock.Coats (f v).win L :=
  ⟨hL, fun ha => (y.groom v).cover (vis ha), fun hab ha hb =>
    agree ((y.groom v).echo (.inl (vis ha)) (hb.imp_left vis) hab)⟩

omit y in
theorem light_eq (e : (f v).Echo a b) : (f v).light a = (f v).light b :=
  (e.light a.2).trans (by rw [e.snd])

theorem light (v) : Hammock.Coats (f v).win (f v).light :=
  y.coats (y.groom v).light y.lit light_eq

theorem flag (v) : Hammock.Coats (f v).win (f v).flag :=
  y.coats (y.groom v).flag (fun h => .inr h) (fun e => e.flag)

theorem mark (v s) : Hammock.Coats (f v).win ((f v).mark s) :=
  y.coats ((y.groom v).mark s) y.marked (fun e => e.mark _)

theorem haze (v s) : Hammock.Coats (f v).win ((f v).haze s) :=
  y.coats ((y.groom v).haze s) (fun h => .inl ⟨_,h⟩) (fun e => e.haze _)

theorem overlay (v) : Geod.Overlay (f v).shot (f v).guide (f v).fringe :=
  ⟨rfl,rfl,rfl,(y.fit v).hit⟩

theorem token (ha : Bright ((f v).ink a)) :
    Geod.Token (bid r) (f v).shot (f v).guide (f v).fringe a :=
  (y.groom v).geodToken ha

theorem pos (ha : Bright ((f v).ink a)) : (f v).win.pos a = (f v).guide.Z a :=
  (y.groom v).pos ha

end Yarn

section
variable {A R : Type}
  [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A] [Reps A R]
  {g : K × Launch K → A} {p : ℝ}

omit [AddCommGroup A] [Module K A] [Prices A] [Cart A] in
theorem hol_shift (h : UniformZ p g) (v l) :
    Hol (fun d => g (v,l+d)) (disc p 0) :=
  (h.hol (v,l)).comp ((Hol.const v).pair ((Hol.const l).add Hol.id)) (by
    intro d hd
    simpa [disc, high_prod_iff] using hd)

theorem extend [ArcTheory] (h : UniformZ p g) {v l k q}
    (e : ∀ {d}, High q d → g (v,l+d) - g (v,l) = g (v,k+d) - g (v,k))
    {d} (hd : High p d) : g (v,l+d) - g (v,l) = g (v,k+d) - g (v,k) :=
  ((hol_shift h v l).sub (Hol.const _)).eqOn_disc_of_eventuallyEq
    ((hol_shift h v k).sub (Hol.const _))
    (by filter_upwards [eventually_high_nhdsZ q] with _ ha; exact e (by simpa using ha))
    (by simpa [disc] using hd)

end

/-! ## Deck -/

theorem keeps [ArcTheory] {p} {F : K × Coord K → K}
    (h : UniformZ p F) (hF : ∀ x, F x ∈ Icc 0 1) {a} (ha : Bright (F a))
    {b} (hb : b ∈ disc p a) : Bright (F b) := by
  have P (x) : Price 0 (F x) := Price.one.of_abs_le
    (by rw [abs_one, abs_of_nonneg (hF x).1]; exact (hF x).2)
  have d := (h.hol a).high_sub_disc (fun x _ => P x) hb mem_disc_self
    (show High p (b-a) from hb)
  rw [zero_add, sub_self] at d
  exact ha.congr d

namespace Yarn
variable {f : K → Half K} (y : Yarn r f)
include y

variable {v : K} {a b : Coord K}

section
variable [ArcTheory]

theorem keeps_ink (ha : Bright ((f v).ink a)) {c : K × Coord K}
    (hc : c ∈ disc (ask r) (v,a)) : Bright ((f c.1).ink c.2) :=
  keeps y.broad.ink (fun z => (y.groom z.1).aperture.ink _) ha hc

omit y [ArcTheory] in
theorem offset {p} {a d : Coord K} (hd : High p d) : (v,a+d) ∈ disc p (v,a) := by
  simpa [disc, high_prod_iff] using hd

theorem keeps_light (ha : Bright ((f v).light a)) {d} (hd : High (ask r) d) :
    Bright ((f v).light (a+d)) :=
  keeps y.broad.light (fun z => (y.groom z.1).light _) ha
    (offset hd)

end

def still : Geod.Motion := ⟨1,0⟩

/-- The local launch comparison given at a duplicate lift. -/
theorem matched (d : (f v).bare.Dub r a.1 b.1) :
    still.Match (bid r) (f v).guide (f v).guide a (b.1 - a.1) := by
  refine ⟨by simp [still], Price.one.mono (neg_nonpos.mpr y.fees.lo), ?_, ?_⟩
  · simpa only [Geod.Motion.pos, still, Matrix.one_mulVec, add_zero] using! d.launch
  · exact fun _ _ => ⟨0, fun _ _ => by simp [still, Geod.Motion.pos]⟩

/-- Including continuation on more ink along the same labels. -/
theorem mirrors [Geod.LensTheory] (ha : Bright ((f v).ink a)) (hb : Bright ((f v).ink b))
    (s : a.2 = b.2) (d : (f v).bare.Dub r a.1 b.1) :
    Geod.Mirrors still (f v).shot (f v).shot a b :=
  (y.token ha).mirrors (y.token hb) s (y.matched d) d.fringe

theorem slide [ArcTheory] [Geod.Theory]
    (ha : Bright ((f v).ink a)) (hb : Bright ((f v).ink b))
    (s : a.2 = b.2) (d : (f v).bare.Dub r a.1 b.1)
    {δ} (hδ : High (ask r) δ) :
    (f v).win.pos (a+δ) = (f v).win.pos (b+δ) := by
  obtain ⟨_, h⟩ := (y.token ha).guide
  obtain ⟨w, k⟩ := (y.token hb).guide
  have t : a + (b.1 - a.1, 0) = b := by
    apply Prod.ext
    · simpa only [Prod.fst_add] using add_sub_cancel a.1 b.1
    · simpa
  have k' : (f v).guide.Ready (bid r) w (a + (b.1 - a.1, 0)) := by rwa [t]
  have H : a + δ ∈ disc (Geod.fee (bid r)) a := by
    change High _ _
    rw [add_sub_cancel_left]
    apply hδ.mono
    unfold Geod.fee
    linarith only [y.fees.lo, y.fees.first]
  have e := (y.matched d).ride h k' _ H
  rw [add_right_comm, t] at e
  rw [y.pos (y.keeps_ink ha (offset hδ)), y.pos (y.keeps_ink hb (offset hδ))]
  simpa only [Geod.Motion.phase, still, Geod.Motion.pos, Matrix.one_mulVec, add_zero]
    using! congrArg Prod.fst e.symm

theorem echo (h : (f v).shot.chart.Same a b) : (f v).Echo a b :=
  (y.groom v).echo (.inl (y.lit h.left)) (.inl (y.lit h.right)) h.pos

theorem dub (h : (f v).shot.chart.Same a b) : (f v).bare.Dub r a.1 b.1 :=
  (y.groom v).dub h.left h.right h.pos

variable [ArcTheory] [Geod.Theory]

theorem slide_of_same (h : (f v).shot.chart.Same a b) {δ} (hδ : High (ask r) δ) :
    (f v).win.pos (a+δ) = (f v).win.pos (b+δ) :=
  y.slide (y.ink_lit h.left) (y.ink_lit h.right) (y.echo h).snd (y.dub h) hδ

theorem coatChart (v) : Hammock.CoatChart (f v).win (f v).light := by
  refine ⟨y.light v, ?_⟩
  intro a b ha hb hab
  have h : (f v).shot.chart.Same a b := ⟨ha,hb,hab⟩
  have E := y.echo h
  refine ⟨E.snd, E.light, ?_, ?_⟩
  · intro s hs
    have hs' : 0 < (f v).light (b.1,s) := E.light s ▸ hs
    have d := y.dub h
    simpa using y.slide (y.ink_lit hs) (y.ink_lit hs') rfl d High.zero
  · funext u
    refine difZ_congr_line ?_
    filter_upwards [(limZ_line 0 u).tendsto.eventually (eventually_high_nhdsZ (ask r))] with _ ht
    exact y.slide_of_same h (by simpa using ht)

theorem deck [Geod.LensTheory] {p} (t : Reserve r p) (h : (f v).shot.chart.Same a b) :
    (f v).shot.Deck (bill r p) a b := by
  have e := y.echo h
  have d := y.dub h
  have M := y.mirrors (y.ink_lit h.left) (y.ink_lit h.right) e.snd d
  refine ⟨?_, e.ink, e.shine, e.canvas, e.hinge, e.plus, e.minus, d.q, d.p, d.theta,
    d.knit, ?_, ?_, ?_, M.tile, M.u, ?_⟩
  · intro δ ha hd
    have hδ := hd.mono t.ask
    change Bright ((f v).light a) at ha
    exact ⟨(y.keeps_light ha hδ).pos,
      (y.keeps_light ((light_eq e) ▸ ha) hδ).pos, y.slide_of_same h hδ⟩
  · have u (l) : (f v).shot.u 0 l = (f v).fringe.base l := by
      change (f v).fringe.u 0 l = _
      simp [Geod.Fringe.u, Geod.Fringe.nu, Geod.Fringe.m]
    rw [u, u]
    exact d.mask
  · intro δ hd
    exact extend y.broad.platform.knit d.knit_shift (hd.mono t.ask)
  · intro δ hd
    exact extend y.broad.platform.fine d.fine_shift (hd.mono t.ask)
  · intro s hs
    change Bright ((f v).ink _) at hs
    have hs' : Bright ((f v).ink (b.1,s)) := e.ink s ▸ hs
    exact (y.mirrors hs hs' rfl d).hit rfl rfl

end Yarn

/-! ## Meeting the lens test -/

namespace Yarn
variable {f : K → Half K} (y : Yarn r f)
include y
variable {v : K} {a : Coord K}

theorem aperture (v) : (f v).shot.Aperture (cleared r) :=
  let z := (y.groom v).aperture
  ⟨z.ink, z.stretch, z.extend, fun h => (z.extent h).mono (neg_le_neg y.fees.next),
   z.shine, z.canvas, z.hinge, z.light, z.between, z.switch, z.mono, z.plus, z.minus,
   z.antitone, z.monotone, z.guard_plus, z.guard_minus⟩

theorem mesh [ArcTheory] {p} (t : Reserve r p) (h : Bright ((f v).light a)) :
    (f v).shot.Mesh (bill r p) a.1 := by
  have g := (y.groom v).grid h
  refine ⟨g.price.mono (sub_le_sub_left t.ask _),
    g.det.mono (sub_le_sub_right t.ask _), ?_, ?_⟩
  · apply (g.price.matrix_invZ g.det).mono
    rw [Fintype.card_fin]
    norm_num [bill]
    linarith only [y.fees.next, t.room, y.fees.high]
  · intro d hd
    exact (hol_shift y.broad.platform.knit v a.1).eqOn_disc_of_eventuallyEq
      ((Hol.const _).add ((Hol.const _).mulVecZ Hol.id))
      (by filter_upwards [eventually_high_nhdsZ r.b] with _ ha; exact g.knit (by simpa using ha))
      (by simpa [disc] using hd.mono t.ask)

theorem center (p) (h : Bright ((f v).ink a)) :
    (f v).shot.Center (cleared r) (bill r p) a :=
  let z := (y.seat h).center
  have lo := y.fees.next
  have lo' := neg_le_neg lo
  have lo'' := neg_le_neg (min_le_min_left r.η lo)
  ⟨z.zero, z.core_low.mono lo, z.opt_low.mono lo, z.ratio_lower, z.ratio_upper,
   z.det_pos, z.diagonal, z.screen.mono lo'', z.screen_inv.mono lo'',
   z.q.mono lo', z.p.mono lo', z.q_symm, z.p_symm, z.charge_pos,
   z.charge_low.mono lo, fun _ => z.tilt bright_one, z.rate_pos, z.rate_low.mono lo,
   z.gain, z.gain_low⟩

theorem meets [ArcTheory] [Geod.Theory] [Geod.LensTheory] {p} (t : Reserve r p) (v) :
    (f v).shot.Meets (cleared r) (bill r p) :=
  let k := y.fit v
  { tau_pos := k.tau_pos
    tau := k.tau
    port_pos := k.port_pos
    port_small := k.port_small
    port_low := k.port_low.mono (min_le_min_right _ y.fees.next)
    port := fun _ => k.port
    aperture := y.aperture v
    deck := y.deck t
    mesh := y.mesh t
    center := y.center p
    patch := fun h => (y.token h).patch (y.fees.first.trans y.fees.next)
    plain := fun h =>
      have ⟨a,b,c,d⟩ := k.plain h
      (y.overlay v).plain a b c d _ }

end Yarn

/-! ## The flat family over an enlarged spectator space -/

abbrev V := Fin 3 → K

section
variable {A B R S : Type} {p : ℝ}

def down (z : V × A) : K × A := (z.1 2,z.2)

theorem down_map [Sub A] [Prices A] (x : V × A) :
    MapsTo down (disc p x) (disc p (down x)) := by
  intro y hy
  change High _ _ at hy ⊢
  exact high_prod_iff.mpr ⟨hy.fst.apply 2, hy.snd⟩

theorem down_lifts [Reps A R] [Reps B S] {g : K × A → B}
    (h : Lifts g) : Lifts (g ∘ down) :=
  LiftsOn.post (f := down) (p := g) ((LiftsOn.id.fst.apply 2).pair LiftsOn.id.snd) h

theorem down_fair [Sub A] [Prices A] [Arcs A] [Prices B] [Arcs B]
    {g : K × A → B} {x} (h : FairZ p (down x) g) : FairZ p x (g ∘ down) where
  nonneg := h.nonneg
  hol := h.hol.comp (f := down) ((Hol.id.fst.apply 2).pair Hol.id.snd) (down_map x)
  bound _ hy := h.bound _ (down_map x hy)

theorem down_uniform [Reps A R] [Reps B S] [Sub A] [Prices A] [Arcs A] [Arcs B]
    {g : K × A → B} (h : UniformZ p g) : UniformZ p (g ∘ down) where
  lifts := down_lifts h.lifts
  hol x := (h.hol _).comp (f := down) ((Hol.id.fst.apply 2).pair Hol.id.snd) (down_map x)

theorem down_rate [AddCommGroup A] [Module K A] [Prices A]
    [AddCommGroup B] [SMul K B] [Prices B] [PriceGroup B]
    {g : K × A → B} {x : V × A}
    (h : ∀ e, Price 0 e → Price p (difZ g (down x) e)) {d} (hd : Price 0 d) :
    Price p (difZ (g ∘ down) x d) := by
  have he : difZ (g ∘ down) x d = difZ g (down x) (down d) :=
    difZ_congr_line (Eventually.of_forall fun _ => rfl)
  rw [he]
  exact h _ (price_prod_iff.mpr ⟨hd.fst.apply 2, hd.snd⟩)

end

def flat (f : K → Half K) (v : V) : Shot K := (f (v 2)).shot

namespace Yarn
variable {f : K → Half K} (y : Yarn r f)
include y
variable {v : V} {a : Coord K}

theorem program :
    Geod.Program (bid r) (flat f)
      (fun v => (f (v 2)).guide) (fun v => (f (v 2)).fringe) where
  nonneg := y.fees.lo
  overlay _ := y.overlay _
  token := y.token
  guide {v a} ha := by
    refine ⟨?_, ?_⟩
    · exact down_fair (x := (v,a.1)) (y.broad.atSeat ha).launch
    · have g := down_uniform y.width
      refine ⟨?_, ?_⟩
      · exact fun _ _ =>
          ⟨y.fees.lo, g.hol _, fun z _ => (y.price _ _).mono (neg_nonpos.mpr y.fees.lo)⟩
      · exact fun v' _ => LiftsOn.post
          (f := fun x => (v', x))
          (p := (fun z => (f z.1).guide.g z.2) ∘ down) ((LiftsOn.const v').pair LiftsOn.id) g.lifts
  fringe {v a} ha := ⟨down_fair (x := (v,a.1)) (y.broad.atSeat ha).fringe.launch⟩
  launch_lifts :=
    (down_lifts (y.broad.platform.guide_q.pair
      (y.broad.platform.guide_lead.pair y.broad.platform.guide_j))).restrict _
  lifts_g := down_lifts y.width.lifts
  tile := down_uniform y.broad.platform.tile
  base := down_uniform y.broad.platform.base
  tilt := down_uniform y.broad.platform.tilt
  focus := down_uniform y.broad.platform.focus
  bias := down_uniform y.broad.platform.bias
  bias_price _ := (y.fit _).bias

theorem widths [Geod.LensTheory] : Geod.Widths (ask r) (flat f) :=
  y.program.widths y.fees.first

theorem space {v : K} (ha : Bright ((f v).ink a)) :
    Price 0 (Fin.tail ((f v).win.pos a)) := by
  rw [y.pos ha]
  exact (y.seat ha).space

theorem hit_space [Geod.Theory] {v : K} (ha : Bright ((f v).ink a))
    {μ : K} (hμ : High (ask r) μ) :
    Price (-ask r) (Fin.tail ((f v).hit μ a)) := by
  have cheap : Geod.fee (bid r) ≤ ask r := by
    unfold Geod.fee
    linarith only [y.fees.first, y.fees.lo]
  obtain ⟨_, k⟩ := (y.token ha).guide
  have d : (μ,a) ∈ disc (Geod.fee (bid r)) (0,a) :=
    high_prod_iff.mpr ⟨by simpa using hμ.mono cheap, by simp⟩
  have h := (((y.token ha).fringe.fair k).bound _ d).snd.fst.fst
  change Price _ ((f v).fringe.hit (f v).guide μ a - (f v).guide.Z a) at h
  rw [← show (f v).hit = _ from (y.token ha).hit] at h
  have hs := (y.seat ha).space
  change Price 0 (Fin.tail ((f v).guide.Z a)) at hs
  intro i
  have hi := (hs i).mono (neg_nonpos.mpr y.fees.mid)
  change Price _ ((f v).guide.Z a i.succ) at hi
  have z := ((h i.succ).mono (neg_le_neg cheap)).add hi
  rw [Pi.sub_apply, sub_add_cancel] at z
  exact z

theorem clear_sharp [ArcTheory] [Geod.LensTheory]
    (s : Half.SharpThrough r f) (ha : 0 < (f (v 2)).light a) :
    Hammock.Window.Clear (r.η / 100) (fun v : V => (f (v 2)).win) v a := by
  have i := y.ink_lit ha
  constructor
  · intro d hd
    have e : (fun z : V × Coord K => (f (z.1 2)).win.pos z.2)
        =ᶠ[nhdsZ (v,a)] (fun z => (f z.1).guide.Z z.2) ∘ down := by
      filter_upwards [disc_mem_nhdsZ (ask r)] with z hz
      exact y.pos (y.keeps_ink i (down_map _ hz))
    rw [difZ_congr e]
    rw [← neg_div]
    exact down_rate (g := fun z => (f z.1).guide.Z z.2) (x := (v,a))
      (fun _ => (s ha).rate) hd
  · change Low _ ((f (v 2)).shot.core a).det
    rw [(y.token i).facts.core]
    exact (s ha).jac

end Yarn

/-! ## Raw compatibility -/

namespace Yarn

theorem window_render {f : Half K} {g : Hy (Half ℝ)} (h : f.Render g) :
    f.win.Renders g.win :=
  ⟨h.bare.pos, h.tag, h.bare.origin, h.bare.window⟩

theorem renders [Geod.LensTheory] {f : K → Half K} (y : Yarn r f) {v}
    {g : Hy (Half ℝ)} (h : (f v).Render g)
    (win : Hammock.WindowOK Hammock.hammock.toMechanism Hammock.renderer (f v).win) :
    (f v).shot.Renders (cleared r) g.shotRaw := by
  have fine : Geod.Fine (bid r) g.tau :=
    ⟨_, _, h.bare.tau, (y.fit v).tau, y.fees.pos,
      y.fees.low.trans (y.fees.ask.trans y.fees.pitch.le)⟩
  have M (a) : (f v).guide.Models (bid r) g.guide a :=
    { q := h.bare.guide_q.restrict _
      lead := h.bare.guide_lead.restrict _
      j := h.bare.guide_j.restrict _
      g := fun _ _ => h.bare.metric.restrict _ }
  have raw : Ev (Geod.Raw.Overlay g.tau g.shotRaw g.guide g.fringe) :=
    h.bare.hit.mono (fun H => ⟨rfl,rfl,rfl,H⟩)
  have done := (y.overlay v).models raw fine (fun _ => y.token) (fun _ _ => M _)
    ⟨h.bare.tile,h.bare.base,h.bare.tilt,h.bare.focus,h.bare.bias⟩
    y.fees.lo (y.fees.first.trans y.fees.next)
  exact ⟨h.bare.metric, h.bare.tau, h.bare.port, win.renders (window_render h) h.light,
    h.ink, done.tile, h.shine, h.canvas, h.hinge, h.plus, h.minus, h.bare.knit, h.bare.fine,
    h.bare.q, h.bare.p, done.u, done.hit⟩

end Yarn

end

section
open Ultra ZoomCalc DSL Stave Lens Filter Rotate

open scoped Matrix

variable [Zoom]

/-! ## Basic rotation facts -/
section
variable (i : Iso)

theorem pos_inj : Function.Injective i.pos := Function.LeftInverse.injective i.pos_symm_pos

-- As in Passport Facing.

theorem price_m : Price 0 i.m := by
  intro j k
  refine Price.one.of_abs_le (sq_le_sq.mp ?_)
  calc
    i.m j k ^ 2 ≤ ∑ a, i.m a k ^ 2 :=
      Finset.single_le_sum (f := fun a => i.m a k ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    _ = (i.mᵀ * i.m) k k := by simp only [pow_two, Matrix.mul_apply, Matrix.transpose_apply]
    _ = 1^2 := by rw [i.orth, Matrix.one_apply_eq, one_pow]

theorem price_rotate {p x} (hx : Price p x) : Price p (i.m *ᵥ x) := by
  simpa only [zero_add] using (price_m i).mulVec hx

theorem inv_mt : i.mᵀ⁻¹ = i.m := Matrix.inv_eq_left_inv i.orth'

theorem quad (A : RM) (x : K4) :
    (i.mᵀ *ᵥ x) ⬝ᵥ ((i.mᵀ * A * i.m) *ᵥ (i.mᵀ *ᵥ x)) = x ⬝ᵥ (A *ᵥ x) := by
  rw [Matrix.mulVec_mulVec, mul_assoc, i.orth', mul_one, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec,
    i.orth', Matrix.one_mulVec]

theorem bil (A V : RM) :
    (i.mᵀ * V)ᵀ * (i.mᵀ * A * i.m) * (i.mᵀ * V) = Vᵀ * A * V := by
  rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  simp only [mul_assoc]
  rw [← mul_assoc _ _ V, i.orth', one_mul, ← mul_assoc i.m, i.orth', one_mul]

theorem det_sign : i.m.det = 1 ∨ i.m.det = -1 := by
  apply sq_eq_one_iff.mp
  simpa only [Matrix.det_mul, Matrix.det_transpose, pow_two, Matrix.det_one] using
    congrArg Matrix.det i.orth

theorem low_det {p x} (hx : Low p x) : Low p (i.m.det * x) := by
  rcases det_sign i with h | h
  · rwa [h, one_mul]
  · rw [h, neg_one_mul]; exact hx.neg

theorem dif_rotate {X : Type} [Add X] [SMul K X] (F : X → K4) (x v) :
    difZ (fun y => i.m *ᵥ F y) x v = i.m *ᵥ difZ F x v := by
  by_cases h : ∃ a, HasDifZ F x v a
  · exact ((hasDifZ_of_exists h).linear i.m.mulVecLin).difZ
  have k : ¬∃ b, HasDifZ (fun y => i.m *ᵥ F y) x v b := by
    rintro ⟨_,hb⟩
    apply h
    have e : (fun y => i.mᵀ.mulVecLin (i.m *ᵥ F y)) = F := by
      funext y
      change i.mᵀ *ᵥ _ = _
      rw [Matrix.mulVec_mulVec, i.orth, Matrix.one_mulVec]
    have a := hb.linear i.mᵀ.mulVecLin
    rw [e] at a
    exact ⟨_,a⟩
  rw [difZ, dite_eq_right k, difZ, dite_eq_right h]

theorem dif_pos [ArcTheory] {X : Type} [AddCommGroup X] [Module K X]
    [Prices X] [Arcs X] [Cart X] {F : X → K4} {x} (h : HolAt F x) (v) :
    difZ (i.pos ∘ F) x v = i.m *ᵥ difZ F x v := by
  have g := ((h.hasDifZ v).linear i.m.mulVecLin).add (HasDifZ.const i.a)
  rw [add_zero] at g
  exact g.difZ

end

/-! ## How the lens tests transform -/

namespace Turn
variable [ArcTheory] (i : Iso) {f : Half K} {a b : Coord K}

section
variable (hc : HolAt f.shot.chart.pos a)
include hc

theorem core : (f.breeze i).shot.core a = i.mᵀ * f.shot.core a :=
  Matrix.ext fun k j => congrFun (dif_pos i.symm hc (Wing.unit j)) k

theorem core_low {p} (h : Low p (f.shot.core a).det) : Low p ((f.breeze i).shot.core a).det := by
  rw [core i hc, Matrix.det_mul, Matrix.det_transpose]
  exact low_det i h

theorem gradient : (f.breeze i).shot.gradient a = i.mᵀ *ᵥ f.shot.gradient a := by
  rw [Shot.gradient, core i hc, Matrix.mul_inv_rev, inv_mt, Matrix.transpose_mul,
    ← Matrix.mulVec_mulVec]
  rfl

theorem norm : (f.breeze i).shot.norm a = f.shot.norm a := by
  unfold Shot.norm
  rw [gradient i hc, Half.breeze_pos, Half.breeze_g, Matrix.mul_inv_rev,
    Matrix.mul_inv_rev, inv_mt, Matrix.inv_eq_left_inv i.orth, ← mul_assoc, quad]

end

section
variable {μ : K} (h : HolAt (Function.uncurry f.shot.hit) (μ,a))
include h

theorem jac : (f.breeze i).shot.jac μ a = i.mᵀ * f.shot.jac μ a :=
  Matrix.ext fun k j => congrFun (dif_pos i.symm h (f.shot.leaf a j)) k

theorem frame : (f.breeze i).shot.frame μ a = i.mᵀ * f.shot.frame μ a := by
  rw [Shot.frame, jac i h, mul_assoc]
  rfl

theorem dual (d : f.shot.Dual μ a) : (f.breeze i).shot.Dual μ a := by
  intro k
  rw [jac i h, Half.breeze_hit, Half.breeze_g, bil]
  exact d k

theorem screen : (f.breeze i).shot.screen μ a = f.shot.screen μ a := by
  unfold Shot.screen
  rw [frame i h, Half.breeze_hit, Half.breeze_g, bil]

theorem head : (f.breeze i).shot.head μ a = i.mᵀ *ᵥ f.shot.head μ a :=
  have hp : HolAt (f.shot.hit μ) a :=
    h.comp (f := fun b => (μ,b)) ((HolAt.const μ).pair HolAt.id)
  dif_pos i.symm hp (0,1)

end

section
variable (h : HolAt (Function.uncurry f.shot.hit) (0,a))
include h

theorem charge : (f.breeze i).shot.charge a = f.shot.charge a := by
  rw [Shot.charge, screen i h]
  rfl

theorem tilt : (f.breeze i).shot.tilt a = f.shot.tilt a := by
  rw [Shot.tilt, screen i h]
  rfl

theorem rate : (f.breeze i).shot.rate a = f.shot.rate a := by
  refine difZ_congr (f := (f.breeze i).shot.tilt) (g := f.shot.tilt) ?_ _
  filter_upwards [((LimZ.const 0).pair LimZ.id).tendsto.eventually h.eventually]
  exact fun _ hb => tilt i hb

theorem gain : (f.breeze i).shot.gain a = f.shot.gain a := by
  unfold Shot.gain
  rw [charge i h, rate i h]

theorem patch {p} (z : f.shot.Patch p a) : (f.breeze i).shot.Patch p a where
  dual := by
    filter_upwards [z.dual, (LimZ.id.pair (LimZ.const a)).tendsto.eventually h.eventually]
    exact fun _ d k => dual i k d
  g hv := by
    rw [Half.breeze_hit, Half.breeze_g]
    have t : Price 0 i.mᵀ := price_m i.symm
    simpa only [zero_add, add_zero] using (t.mul (z.g hv)).mul (price_m i)
  symm hv := by
    rw [Half.breeze_hit, Half.breeze_g]
    unfold Matrix.IsSymm
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      (z.symm hv).eq, mul_assoc]

variable (hc : HolAt f.shot.chart.pos a)
include hc

theorem ratio : (f.breeze i).shot.ratio a = f.shot.ratio a := by
  unfold Shot.ratio
  rw [jac i h, core i hc, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  rcases det_sign i with k | k <;> simp [k]

theorem center {r p} (z : f.shot.Center p r a) : (f.breeze i).shot.Center p r a where
  zero := congrArg i.symm.pos z.zero
  core_low := core_low i hc z.core_low
  opt_low := z.opt_low
  ratio_lower := by rw [ratio i h hc]; exact z.ratio_lower
  ratio_upper := by rw [ratio i h hc]; exact z.ratio_upper
  det_pos := by rw [screen i h]; exact z.det_pos
  diagonal := by rw [screen i h]; exact z.diagonal
  screen := by rw [screen i h]; exact z.screen
  screen_inv := by rw [screen i h]; exact z.screen_inv
  q := z.q
  p := z.p
  q_symm := z.q_symm
  p_symm := z.p_symm
  charge_pos := by rw [charge i h]; exact z.charge_pos
  charge_low := by rw [charge i h]; exact z.charge_low
  tilt ha := by rw [tilt i h]; exact z.tilt ha
  rate_pos := by rw [rate i h]; exact z.rate_pos
  rate_low := by rw [rate i h]; exact z.rate_low
  gain := by rw [gain i h]; exact z.gain
  gain_low := by rw [gain i h]; exact z.gain_low

theorem correction : (f.breeze i).shot.correction a = f.shot.correction a := by
  have hp : HolAt (fun μ => f.shot.hit μ a) 0 :=
    h.comp (f := fun μ => (μ,a)) (HolAt.id.pair (HolAt.const a))
  have hv : difZ (fun μ => (f.breeze i).shot.hit μ a) 0 1 =
      i.mᵀ *ᵥ difZ (fun μ => f.shot.hit μ a) 0 1 := dif_pos i.symm hp _
  simp only [Shot.correction, hv, core i hc, Matrix.mul_inv_rev, inv_mt,
    Matrix.mulVec_mulVec, mul_assoc, i.orth', mul_one]

theorem mismatch : (f.breeze i).shot.mismatch a = i.mᵀ *ᵥ f.shot.mismatch a := by
  have e : (fun μ => (f.breeze i).shot.head μ a) =ᶠ[nhdsZ 0] fun μ => i.symm.m *ᵥ f.shot.head μ a :=
    ((LimZ.id.pair (LimZ.const a)).tendsto.eventually h.eventually).mono (fun _ k => head i k)
  have d : (f.breeze i).shot.head 0 =ᶠ[nhdsZ a] fun b => i.symm.m *ᵥ f.shot.head 0 b :=
    (((LimZ.const 0).pair LimZ.id).tendsto.eventually h.eventually).mono (fun _ k => head i k)
  unfold Shot.mismatch
  rw [difZ_congr e, difZ_congr d, correction i h hc,
    dif_rotate i.symm (fun μ => f.shot.head μ a), dif_rotate,
    Iso.m_symm, Matrix.mulVec_sub]

theorem separation : (f.breeze i).shot.separation a = f.shot.separation a := by
  unfold Shot.separation
  rw [mismatch i h hc, Half.breeze_pos, Half.breeze_g, quad]

theorem breezy (hi : ∀ x, (i.mᵀ *ᵥ x) 0 = x 0) : f.Breezy i a := by
  have t : (f.breeze i).shot.time a = f.shot.time a := by
    unfold Shot.time
    rw [head i h, hi]
  refine ⟨head i h, gradient i hc, ?_, t, norm i hc, rate i h, gain i h,
    tilt i h, separation i h hc⟩
  unfold Shot.dir
  rw [t, head i h, Matrix.mulVec_smul]

end

section
omit [ArcTheory]

theorem same : (f.breeze i).shot.chart.Same a b ↔ f.shot.chart.Same a b :=
  ⟨fun h => ⟨h.left,h.right,pos_inj i.symm h.pos⟩,
   fun h => ⟨h.left,h.right,congrArg i.symm.pos h.pos⟩⟩

theorem deck {r} (z : f.shot.Deck r a b) : (f.breeze i).shot.Deck r a b :=
  ⟨fun ha hd => (same i).mpr (z.shift ha hd),
   z.ink,z.shine,z.canvas,z.hinge,z.plus,z.minus,z.q,z.p,z.theta,z.knit,z.mask,
   z.knit_shift,z.fine_shift,z.tile,z.u,
   fun hs => (z.hit hs).mono (fun _ => congrArg i.symm.pos)⟩

end

theorem meets {r p} (z : f.shot.Meets p r)
    (hc : ∀ a, HolAt f.shot.chart.pos a)
    (h : ∀ {a}, f.shot.Filled a → HolAt (Function.uncurry f.shot.hit) (0,a)) :
    (f.breeze i).shot.Meets p r where
  tau_pos := z.tau_pos
  tau := z.tau
  port_pos := z.port_pos
  port_small := z.port_small
  port_low := z.port_low
  port := z.port
  aperture :=
    let v := z.aperture
    ⟨v.ink, v.stretch, v.extend, v.extent, v.shine, v.canvas, v.hinge, v.light,
     v.between, v.switch, v.mono, v.plus, v.minus, v.antitone, v.monotone,
     v.guard_plus, v.guard_minus⟩
  deck d := deck i (z.deck ((same i).mp d))
  mesh ha :=
    let v := z.mesh ha
    ⟨v.price, v.det_low, v.inv, v.knit⟩
  center ha := center i (h ha) (hc _) (z.center ha)
  patch ha := patch i (h ha) (z.patch ha)
  plain t :=
    let v := z.plain t
    ⟨v.tile, v.u, fun ha hμ => congrArg i.symm.pos (v.hit ha hμ)⟩

open Hammock

omit [ArcTheory] in
theorem coats {L} (h : Coats f.win L) : Coats (f.breeze i).win L where
  bound := h.bound
  cover ha := by
    obtain ⟨b,j,e,t⟩ := h.cover ha
    exact ⟨b,j,congrArg i.symm.pos e,t⟩
  agree e := h.agree (pos_inj i.symm e)

theorem coatChart {L} (hc : ∀ a, HolAt f.win.pos a) (h : CoatChart f.win L) :
    CoatChart (f.breeze i).win L where
  toCoats := coats i h.toCoats
  deck {a b} ha hb e := by
    have z := h.deck ha hb (pos_inj i.symm e)
    refine ⟨z.snd,z.light,fun hs => congrArg i.symm.pos (z.pos hs),?_⟩
    funext v
    change difZ (i.symm.pos ∘ f.win.pos) a v = difZ (i.symm.pos ∘ f.win.pos) b v
    rw [dif_pos _ (hc _), dif_pos _ (hc _), z.dif]

end Turn

/-! ## Applying to yarn over the sky -/

namespace Yarn
open Silo Silo.Passport

variable [ArcTheory] {r : Gear} {f : K → Half K} (y : Yarn r f)
include y

theorem hol_pos {v a} : HolAt (f v).win.pos a :=
  ((y.broad.platform.pos.hol (v,a)).at_disc mem_disc_self).comp
    (f := fun b => (v,b)) ((HolAt.const v).pair HolAt.id)

variable [Geod.LensTheory] {v : V} {a : Coord K}

theorem hol_hit (ha : Bright ((f (v 2)).ink a)) :
    HolAt (Function.uncurry (f (v 2)).shot.hit) (0,a) := by
  have p := (y.widths.hol_hit (v := v) (a := a) ha).at_disc mem_disc_self
  have q : HolAt (fun z : K × Coord K => (z.1,v,z.2)) (0,a) :=
    HolAt.id.fst.pair ((HolAt.const v).pair HolAt.id.snd)
  have s := p.comp (f := fun z : K × Coord K => (z.1,v,z.2)) (x := (0,a)) q
  exact s

theorem breezy (ha : Bright ((f (v 2)).ink a)) : (f (v 2)).Breezy (wind v) a := by
  refine Turn.breezy _ (y.hol_hit ha) y.hol_pos (fun x => ?_)
  rw [wind, Iso.m_az, ← Iso.azMat_neg, Iso.azMat_mulVec]
  rfl

theorem sky_meets [Geod.Theory] {p} (t : Reserve r p) (v : V) :
    ((f (v 2)).breeze (wind v)).shot.Meets (cleared r) (bill r p) :=
  Turn.meets _ (y.meets t _) (fun _ => y.hol_pos) y.hol_hit

end Yarn

/-! ## Covariance of final snapshots -/

namespace Turn

open Hammock

variable (i : Iso)

section
variable {f : Half K} (ok : WindowOK hammock.toMechanism renderer f.win)
include ok

theorem cov (j x) :
    hammock.back (f.breeze i).win j x = hammock.back f.win j (i.pos x) ∧
    hammock.share (f.breeze i).win j x = hammock.share f.win j (i.pos x) := by
  simpa using ok.cov (w' := (f.breeze i).win) (pos_inj i.symm) rfl (fun _ => rfl) j (i.pos x)

theorem push (L x) : hammock.push (f.breeze i).win L x = hammock.push f.win L (i.pos x) := by
  unfold Hammock.Mechanism.push
  exact Finset.sum_congr rfl fun j _ => by rw [(cov i ok j x).1,(cov i ok j x).2]

theorem chart : (f.breeze i).shot.chart = Breeze.chart i f.shot.chart := by
  change hammock.chart (f.breeze i).win f.light = Breeze.chart i (hammock.chart f.win f.light)
  unfold Hammock.Mechanism.chart
  rw [show hammock.back (f.breeze i).win = (fun j x => hammock.back f.win j (i.pos x))
        from funext fun _ => funext fun _ => (cov i ok _ _).1,
      show hammock.share (f.breeze i).win = (fun j x => hammock.share f.win j (i.pos x))
        from funext fun _ => funext fun _ => (cov i ok _ _).2,
      show hammock.push (f.breeze i).win f.light = (fun x => hammock.push f.win f.light (i.pos x))
        from funext (push i ok f.light)]
  rfl

theorem wing [Lens.Theory] {h r} (z : f.shot.Solo h r)
    (w : (f.breeze i).shot.Solo h r) :
    (f.breeze i).wing = Breeze.wing i f.wing := by
  have m (a) : f.shot.Mirrors i.symm.m i.symm.a (f.breeze i).shot a a := by
    refine Eventually.of_forall fun d => ⟨rfl, ?_⟩
    rw [Half.breeze_hit, Half.breeze_g, Iso.m_symm, Matrix.transpose_transpose,
      mul_assoc, mul_assoc, i.orth', mul_one, ← mul_assoc, i.orth', one_mul]
  unfold Half.wing
  rw [(Lens.valid h r).affine z w rfl (fun a _ => m a), chart i ok]
  rfl

end

variable {h : ℝ} {r : Gear} {f : Bool → Half K} (z : Half.Cast h r f)
include z

theorem both (L x) :
    hammock.both (Half.warm (fun e => (f e).breeze i)) L x =
    hammock.both (Half.warm f) L (i.pos x) := by
  simp only [Hammock.Mechanism.both, Half.warm]
  rw [push i (z.window _), push i (z.window _)]

theorem phase (t : r.tiled) (x) :
    hammock.freq (Half.warm (fun e => (f e).breeze i)) x =
      i.mᵀ *ᵥ hammock.freq (Half.warm f) (i.pos x) ∧
    ∀ k, hammock.tile (Half.warm (fun e => (f e).breeze i)) k x =
      hammock.tile (Half.warm f) k (i.pos x) := by
  have d : i.symm.m.det ≠ 0 := by
    rcases det_sign i with e | e <;> simp [e]
  have g := (z.warm t).affine (b := i.symm.a) (c' := Half.warm (fun e => (f e).breeze i))
    d (fun _ => rfl) (fun _ _ => rfl) rfl (i.pos x)
  rw [← Iso.pos, Iso.pos_symm_pos, Iso.m_symm] at g
  refine ⟨?_,g.2⟩
  apply dotProduct_eq_iff.mp
  intro v
  have e := g.1 (i.m *ᵥ v)
  rwa [Matrix.mulVec_mulVec, i.orth, Matrix.one_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose] at e

theorem sail :
    (Half.stave r.tiled (fun e => (f e).breeze i)).sail =
      Breeze.sail i (Half.stave r.tiled f).sail := by
  simp only [Half.stave, Half.makeStave]
  split
  · rename_i t
    unfold Hammock.Mechanism.sail Breeze.sail
    exact congrArg₂ Sail.mk
      (funext (both i z (fun e => (f e).flag))) (funext fun x => (phase i z t x).1)
  · simp [Breeze.sail]
    rfl

theorem mast (s) :
    Half.mast r.tiled s (fun e => (f e).breeze i) =
      Breeze.mast i (Half.mast r.tiled s f) := by
  unfold Half.mast
  split
  · rename_i t
    exact congrArg₂ Mast.mk (funext (both i z (fun e => (f e).mark s)))
      (funext fun k => funext fun x => (phase i z t x).2 k)
  · rfl

theorem stave [Lens.Theory] (w : Half.Cast h r (fun e => (f e).breeze i)) :
    Half.stave r.tiled (fun e => (f e).breeze i) = Breeze.stave i (Half.stave r.tiled f) :=
  congrArg₂ (Stave.mk r.tiled (f false).port) (sail i z)
    (funext fun e => wing i (z.window e) (z.shot e) (w.shot e))

end Turn

/-! ## Dependence on the moving frame -/

namespace Wind
open Silo Silo.Passport

/-- Position change into moving frames. -/
def shift (v : V) (x : K4) : K4 := (wind v).symm.pos x

theorem shift_az (v x) : shift v x = (Iso.az (-(v 0)) (-(v 1))).pos x := by
  rw [shift, wind, Iso.symm_az]

theorem time (v x) : shift v x 0 = x 0 + -(v 0) := by
  rw [shift_az, Iso.pos_az]; rfl

theorem tail (v) {p x} (hx : Price p (Fin.tail x)) : Price p (Fin.tail (shift v x)) := by
  have a : Price p (x 1) := hx 0
  have b : Price p (x 2) := hx 1
  have s := Price.sin (-(v 1))
  have c := Price.cos (-(v 1))
  rw [shift_az, Iso.pos_az]
  intro j
  fin_cases j
  · exact (c.mul a |>.sub (s.mul b)).mono (zero_add p).ge
  · exact (s.mul a |>.add (c.mul b)).mono (zero_add p).ge
  · exact hx 2

theorem lifts {A R : Type} [Reps A R] {v : A → V} {x : A → K4} {U : Set A}
    (hv : LiftsOn v U) (hx : LiftsOn x U) : LiftsOn (fun a => shift (v a) (x a)) U := by
  simp only [shift_az]
  exact Iso.pos_lifts (hv.apply _).neg (hv.apply _).neg hx

variable [ElemTheory]

theorem m (v : V) : Hol (fun u => (wind u).m) (disc 0 v) :=
  fun _ hc hd => Iso.azMat_arc (y := v 1) (hc.apply 1)
    (fun _ ht => (show High 0 (_ - v) from hd ht).apply 1)

theorem hol {A : Type} [Arcs A] {v : A → V} {x : A → K4} {U : Set A} {u : V}
    (hv : Hol v U) (hx : Hol x U) (h : Set.MapsTo v U (disc 0 u)) :
    Hol (fun a => shift (v a) (x a)) U := by
  simp only [shift_az]
  intro c hc hd
  have g := hv.arc hc hd
  refine Iso.pos_arc (y := -(u 1)) (g.apply _).neg (g.apply _).neg (hx.arc hc hd) ?_
  intro t ht
  change High _ (-_ - -_)
  rw [neg_sub_neg, ← neg_sub]
  exact ((show High 0 (_ - u) from h (hd ht)).apply 1).neg

variable [ArcTheory]

theorem fixed {p v x e} (hp : p ≤ 0) (hx : Price p (Fin.tail x)) (he : Price 0 e) :
    Price p (difZ (fun u => shift u x) v e) := by
  have h : Hol (fun u => shift u x) (disc 0 v) := hol Hol.id (Hol.const x) (fun _ => id)
  have cost (u) (hu : u ∈ disc 0 v) : Price p (shift u x - shift v x) := by
    intro j
    refine Fin.cases ?_ (fun k => (tail u hx k).sub (tail v hx k)) j
    rw [Pi.sub_apply, time, time, add_sub_add_left_eq_sub, neg_sub_neg, ← neg_sub]
    exact (((show High 0 _ from hu).apply 0).price.mono hp).neg
  have z := (h.sub (Hol.const (shift v x))).price_difZ_disc cost mem_disc_self he
  rwa [(h.at_disc mem_disc_self).difZ_sub (HolAt.const _), difZ_const, sub_zero,
    add_zero, sub_zero] at z

/-- Rate of positions, including moving observer; the possible price
loss is limited by the spatial part alone. -/
theorem rate {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    {p : ℝ} (hp : p ≤ 0) {v : A → V} {x : A → K4} {a d}
    (hv : HolAt v a) (hx : HolAt x a)
    (sv : Price 0 (difZ v a d)) (sx : Price p (difZ x a d)) (sp : Price p (Fin.tail (x a))) :
    Price p (difZ (fun z => shift (v z) (x z)) a d) := by
  let q : V × K4 → K4 := Function.uncurry shift
  have h₀ : Hol q (disc 0 (v a,x a)) := hol (u := v a) Hol.id.fst Hol.id.snd
    (fun _ hz => (show High 0 _ from hz).fst)
  have h := h₀.at_disc mem_disc_self
  have f (e) : difZ q (v a,x a) (e,0) = difZ (fun u => shift u (x a)) (v a) e :=
    difZ_congr_line (Eventually.of_forall fun _ => by simp [q])
  have g (e) : difZ q (v a,x a) (0,e) = (wind (v a)).symm.m *ᵥ e := by
    calc
      _ = difZ ((wind (v a)).symm.pos ∘ fun y => y) (x a) e :=
        difZ_congr_line (Eventually.of_forall fun _ => by simp [q,shift])
      _ = _ := by rw [dif_pos _ HolAt.id, difZ_id]
  have add (b : V) (c : K4) : (b,c) = (b,0) + (0,c) := by simp [Prod.mk_add_mk]
  change Price p (difZ (fun z => q (v z,x z)) a d)
  rw [h.difZ_comp (f := fun z => (v z,x z)) (hv.pair hx),
    hv.difZ_pair hx, add (difZ v a d), h.difZ_dir_add, f, g]
  exact (fixed hp sp sv).add (price_rotate _ sx)

end Wind

/-! ## Sky shooting estimates -/

open Silo Silo.Passport Set

/-- The half over the enlarged space and in moving frames. -/
def silk (f : K → Half K) (v : V) : Half K := (f (v 2)).breeze (wind v)

/-- Map back an observation, position included. -/
def observe (z : V × K4) : K × K4 := (z.1 2, (wind z.1).pos z.2)

theorem observe_lifts : Lifts observe :=
  (LiftsOn.id.fst.apply 2).pair (Iso.pos_lifts (LiftsOn.id.fst.apply 0)
    (LiftsOn.id.fst.apply 1) LiftsOn.id.snd)

/-- Local width transfer (e.g., for a band) at small radius. -/
theorem observe_hol [ElemTheory] {p : ℝ} (hp : 0 ≤ p) {z : V × K4} {B : Type} [Arcs B]
    (hx : Price 0 (Fin.tail z.2)) {b : K × K4 → B} (h : Hol b (disc p (observe z))) :
    Hol (b ∘ observe) (disc p z) := by
  refine h.comp (f := observe) ?_ ?_
  · intro c hc hd
    exact (hc.fst.apply 2).pair (Iso.pos_arc (y := z.1 1) (hc.fst.apply 0)
      (hc.fst.apply 1) hc.snd (fun _ ht =>
        ((show High p _ from hd ht).fst.apply 1).mono hp))
  · intro w hw
    change High p _ at hw
    exact (hw.fst.apply 2).pair (Iso.pos_high_sub (hw.fst.apply 0)
      (hw.fst.apply 1) hw.snd (hx 0) (hx 1))

namespace Yarn

variable {r : Gear} {f : K → Half K} (y : Yarn r f)
include y

theorem silk_lifts_g : Lifts (fun z : V × K4 => (silk f z.1).shot.g z.2) := by
  have m : Lifts (fun z : V × K4 => (wind z.1).m) :=
    Iso.azMat_lifts (LiftsOn.id.fst.apply 1)
  have mt : Lifts (fun z : V × K4 => (wind z.1).mᵀ) :=
    LiftsOn.matrix fun _ _ => m.entry _ _
  exact (mt.mul (y.width.lifts.comp observe_lifts (mapsTo_univ ..))).mul m

theorem lever (a : K × V × Coord K) :
    MapsTo (fun z => z.2.1) (disc (ask r) a) (disc 0 a.2.1) :=
  fun _ hz => (show High _ _ from hz).snd.fst.mono y.fees.mid

variable [ElemTheory] [Geod.LensTheory] {v : V} {a : Coord K}

theorem silk_hol_g (ha : (silk f v).shot.Filled a) :
    Hol (fun z : K × V × Coord K =>
      (silk f z.2.1).shot.g ((silk f z.2.1).shot.hit z.1 z.2.2)) (disc (ask r) (0,v,a)) := by
  have m := (Wind.m v).comp Hol.id.snd.fst (y.lever (0,v,a))
  have g := (m.transposeZ.mul (y.widths.hol_g ha)).mul m
  simp only [silk, Half.breeze_hit, Half.breeze_g]
  exact g

variable [ArcTheory] [Geod.Theory]

theorem silk_rates_hit (ha : (silk f v).shot.Filled a)
    {μ d} (hμ : High (ask r) μ) (hd : Price 0 d) :
    Price (-(ask r))
      (difZ (fun x : K × V × Coord K => (silk f x.2.1).shot.hit x.1 x.2.2) (μ,v,a) d) := by
  have z : (μ,v,a) ∈ disc (ask r) (0,v,a) :=
    high_prod_iff.mpr ⟨by simpa, by simp⟩
  have t : Price 0 (difZ (fun x : K × V × Coord K => x.2.1) (μ,v,a) d) := by
    rw [HolAt.id.snd.difZ_fst, HolAt.id.difZ_snd, difZ_id]
    exact hd.snd.fst
  exact Wind.rate (neg_nonpos.mpr y.fees.mid) HolAt.id.snd.fst
    ((y.widths.hol_hit (v := v) ha).at_disc z) t
    (y.widths.rates_hit ha hμ hd) (y.hit_space ha hμ)

/-- All the shooting estimates for application through moving frames. -/
theorem silk_widths : Geod.Widths (ask r) (fun u => (silk f u).shot) where
  tile := y.widths.tile
  lifts_g := y.silk_lifts_g
  lifts_hit := Wind.lifts LiftsOn.id.snd.fst y.widths.lifts_hit
  lifts_u := y.widths.lifts_u
  hol_g := y.silk_hol_g
  hol_hit {v _} ha := Wind.hol Hol.id.snd.fst (y.widths.hol_hit (v := v) ha) (y.lever _)
  hol_u := y.widths.hol_u
  rates_tile := y.widths.rates_tile
  rates_hit := y.silk_rates_hit
  rates_u := y.widths.rates_u

end Yarn

end

/-!
# Wardrobe proof II: window and shot quality, warm frequency and assembly

We've done the shooting estimates from the forecast criteria,
already in the moving frames (`silk`). Here:

* Window and coats, sharp conditioning, then shot quality as
  required by the lens.
* Passing to both wings: warming up, assembly of entries.
  In particular we need tile frequencies even on the wider flags
  to test non-characteristicity.
* Covariance (as prepared above), rendering and the Wardrobe license.
-/

section
open Ultra ZoomCalc Set Filter DSL Stave Silo Silo.Passport Lens Hammock
open scoped Matrix

variable [Zoom]

/-! ## One half of the template -/

namespace Yarn

variable {r : Gear} {f : K → Half K} (y : Yarn r f)

theorem time_le (x : K4) : |x 0| ≤ Cart.size x := by
  let := Fintype.ofFinite (Cart.Index K4)
  let j : Cart.Index K4 := ⟨0,()⟩
  exact Finset.le_sup' (f := fun i : Option (Cart.Index K4) =>
    i.elim 0 (fun k => |Cart.coord x k|)) (Finset.mem_univ (some j))

theorem clear_mono {p q w} {v : V} {a} (h : Window.Clear p w v a) (l : p ≤ q) :
    Window.Clear q w v a := ⟨fun hx => (h.rate hx).mono (neg_le_neg l), h.jac.mono l⟩

variable {v : V} {a : Coord K}
include y

theorem origin (v : V) : (f (v 2)).win.origin = 0 := (y.fit _).origin

theorem win_tau (v : V) : (silk f v).win.tau = (f (v 2)).tau := (y.fit _).window

theorem tau (v w : V) : (f (v 2)).tau = (f (w 2)).tau := y.broad.platform.tau _ _

theorem port (v : V) : (silk f v).port = r.port := (y.fit _).port

theorem growth (ha : (silk f v).win.Tagged a) :
    Cart.size a ≤
      (1 + Cart.size ((silk f v).win.pos a - (silk f v).win.origin) + (silk f v).win.tau⁻¹)^2 := by
  have t := time_le ((silk f v).win.pos a - (silk f v).win.origin)
  have e : ((silk f v).win.pos a - (silk f v).win.origin) 0 = (f (v 2)).win.pos a 0 := by
    change Wind.shift v ((f (v 2)).win.pos a) 0 - Wind.shift v (f (v 2)).win.origin 0 = _
    rw [y.origin v, Wind.time, Wind.time, Pi.zero_apply, add_sub_add_right_eq_sub, sub_zero]
  rw [e] at t
  rw [y.win_tau]
  have p : 0 < (f (v 2)).tau := (y.fit _).tau_pos
  exact ((y.groom (v 2)).growth ha).trans
    (pow_le_pow_left₀ (by positivity) (add_le_add_left (add_le_add_right t _) _) _)

/-- Any of our forecast widths over the spectator. -/
theorem wide {A B R S : Type} [Reps A R] [Reps B S] [Sub A] [Prices A] [Arcs A] [Arcs B]
    {g : K × A → B} (h : UniformZ (ask r) g) : UniformZ (cleared r) (g ∘ down) :=
  (down_uniform h).mono' y.fees.next

theorem coat {p} (t : Reserve r p) {L : V → Paint K}
    (h : UniformZ (cleared r) (Function.uncurry L)) :
    CoatWidth (cleared r) p L :=
  ⟨by linarith only [t.room, y.fees.high],
   h.mono' (by linarith only [t.room, y.fees.high])⟩

theorem flag_silk (v) : Coats (silk f v).win (silk f v).flag :=
  Turn.coats _ (y.flag _)

omit y in
theorem haze_check {v : K} {s} (ha : Bright ((f v).haze s a)) :
    (f v).Check a :=
  .inl (.inl ⟨s,ha.pos⟩)

theorem trim (v s) : Spark.Trim s (silk f v) where
  light := Turn.coats _ (y.light _)
  mark := Turn.coats _ (y.mark _ _)
  haze := Turn.coats _ (y.haze _ _)
  of_light := (y.groom _).haze_light _
  of_mark := (y.groom _).haze_mark
  ink ha := ((y.groom (v 2)).check (haze_check ha)).ge.trans' (by norm_num)
  glue e ha hb :=
    let z := (y.groom (v 2)).echo (haze_check ha) (haze_check hb) (pos_inj (wind v).symm e)
    ⟨light_eq z,z.mark s⟩

theorem flag_ink (ha : 0 < (silk f v).flag a) : Bright ((f (v 2)).ink a) :=
  y.checked (.inl (.inr ha))

theorem tiled (ha : 0 < (silk f v).flag a) : r.tiled := by
  change 0 < (f (v 2)).flag a at ha
  cases e : r.tiled
  · rw [((y.groom _).plain e).1] at ha; exact (lt_irrefl _ ha).elim
  · rfl

theorem flag_pos {s} (ha : 0 < (silk f v).mark s a) : 0 < (silk f v).flag a :=
  one_pos.trans_eq ((y.groom _).flag_mark ha).symm

theorem glit_ink (ha : (silk f v).Glit a) : Bright ((f (v 2)).ink a) :=
  ha.elim (fun h => y.ink_lit h.pos) (fun h => y.flag_ink h.pos)

/-! ## Window quality -/

theorem pos_width : UniformZ (cleared r) (fun z : V × Coord K => (f (z.1 2)).win.pos z.2) :=
  y.wide y.broad.platform.pos

variable [ArcTheory] [Geod.LensTheory]

theorem square (ha : 0 < (silk f v).flag a) :
    0 < (silk f v).shot.norm a ∧ Low (cleared r) ((silk f v).shot.norm a) := by
  have i := y.flag_ink ha
  rw [silk, (y.breezy i).norm, (y.groom _).norm i]
  have h := (y.seat i).square (y.tiled ha)
  exact ⟨h.1,h.2.mono y.fees.next⟩

theorem weights (v s) : Spark.Weights (cleared r) s (silk f v) where
  time ha := by
    have i : Bright ((f (v 2)).ink _) := y.ink_lit ha.pos
    rw [silk, (y.breezy i).time, Shot.time, (y.groom _).head i]
    exact (y.seat i).time.mono y.fees.next
  norm ha := (y.square (y.flag_pos ha.pos)).2

omit [Geod.LensTheory] in
theorem pos_eq (ha : Bright ((f (v 2)).ink a)) :
    (fun z : V × Coord K => (f (z.1 2)).win.pos z.2) =ᶠ[nhdsZ (v,a)]
      (fun z => (flat f z.1).hit 0 z.2) := by
  filter_upwards [disc_mem_nhdsZ (ask r)] with z hz
  exact (y.center r.b (y.keeps_ink ha (down_map _ hz))).zero.symm

omit [Geod.LensTheory] in
theorem head (ha : Bright ((silk f v).ink a)) :
    difZ (silk f v).win.pos a (0,1) = (silk f v).shot.head 0 a := by
  refine difZ_congr (g := (silk f v).shot.hit 0) ?_ _
  filter_upwards [((LimZ.const v).pair LimZ.id).tendsto.eventually
    (y.pos_eq (v := v) ha)] with b e using congrArg (wind v).symm.pos e

theorem clear_flat (ha : Bright ((f (v 2)).ink a)) :
    Window.Clear (cleared r) (fun u : V => (f (u 2)).win) v a where
  jac := (y.center r.b ha).core_low
  rate {d} hd := by
    have e : difZ (fun z : V × Coord K => (flat f z.1).hit 0 z.2) (v,a) d =
        difZ (fun z : K × V × Coord K => (flat f z.2.1).hit z.1 z.2.2) (0,v,a) (0,d) :=
      difZ_congr_line (Eventually.of_forall (by simp))
    rw [difZ_congr (y.pos_eq ha), e]
    exact (y.widths.rates_hit (v := v) ha High.zero (Price.zero.pair hd)).mono
      (neg_le_neg y.fees.next)

variable [ElemTheory]

omit [Geod.LensTheory] in
theorem clear_turn {p : ℝ} (hp : 0 ≤ p) (ha : Bright ((f (v 2)).ink a))
    (z : Window.Clear p (fun u : V => (f (u 2)).win) v a) :
    Window.Clear p (fun u => (silk f u).win) v a where
  jac := Turn.core_low _ y.hol_pos z.jac
  rate hd := Wind.rate (neg_nonpos.mpr hp) HolAt.id.fst (y.pos_width.holAt _)
    (by rw [HolAt.id.difZ_fst, difZ_id]; exact hd.fst)
    (z.rate hd) ((y.space ha).mono (neg_nonpos.mpr hp))

theorem clear (ha : Bright ((f (v 2)).ink a)) :
    Window.Clear (cleared r) (fun u => (silk f u).win) v a :=
  y.clear_turn y.fees.high ha (y.clear_flat ha)

theorem win : Window.Quality (cleared r) (fun u => (silk f u).win) where
  nonneg := y.fees.high
  pos := {
    lifts := Wind.lifts LiftsOn.id.fst y.pos_width.lifts
    hol z := Wind.hol Hol.id.fst (y.pos_width.hol z) (u := z.1)
      (fun _ h => (show High _ _ from h).fst.mono y.fees.high) }
  tag j := y.wide (y.broad.tag j)
  origin := by
    change Lifts (fun u => Wind.shift u (f (u 2)).win.origin)
    simp only [y.origin]
    exact Wind.lifts LiftsOn.id (LiftsOn.const 0)
  tau := by
    have e (u : V) : (silk f u).win.tau = (f 0).tau := (y.win_tau _).trans (y.tau _ 0)
    simp only [e]
    exact LiftsOn.const _
  tau_pos u := (y.win_tau u).symm ▸ (y.fit _).tau_pos
  tau_high u := by
    rw [y.win_tau]
    exact (y.fit _).tau.price.high (by linarith only [y.fees.room,y.fees.pitch,y.fees.high])
  dye u j := (y.groom _).tag j
  unique u j {_ _} ha hb e := (y.groom _).unique j ha hb (pos_inj (wind u).symm e)
  clear ha := y.clear (y.checked (.inr ha))
  growth := y.growth

variable [Geod.Theory] [Hammock.Theory]

theorem chart_aux {w} (t : Reserve r w) {p} (hp : 0 ≤ p)
    (h : ∀ {v a}, 0 < (silk f v).light a →
      Window.Clear (p/8) (fun u => (silk f u).win) v a) :
    Chart.Quality w p (fun u => (silk f u).shot.chart) :=
  (Hammock.valid.window y.win).chart (L := fun u => (silk f u).light)
    ⟨y.coat t (y.wide y.broad.light),
     fun _ => Turn.coatChart _ (fun _ => y.hol_pos) (y.coatChart _), hp,h⟩

theorem chart {p} (t : Reserve r p) :
    Chart.Quality p p (fun u => (silk f u).shot.chart) :=
  y.chart_aux t (y.fees.high.trans t.last) fun ha =>
    clear_mono (y.clear (y.ink_lit ha)) (by linarith only [t.room,y.fees.high])

theorem sharp (s : Half.SharpThrough r f) :
    Chart.Quality r.b r.η (fun u => (silk f u).shot.chart) :=
  have h := y.valid.η_nonneg
  y.chart_aux (full y.valid) h fun ha =>
    clear_mono (y.clear_turn (by positivity) (y.ink_lit ha) (y.clear_sharp s ha))
      (by linarith only [h])

/-! ## Shot quality -/

omit [Hammock.Theory] in
theorem rates {p} (t : Reserve r p) (ha : (silk f v).shot.Filled a) :
    Shot.Rates (cleared r) (bill r p) (fun u => (silk f u).shot) v a where
  knit hl {_} hd := (down_rate (g := fun z => (f z.1).knit z.2) (x := (v,a.1))
    (fun _ => (y.broad.thread hl).knit) hd).mono (sub_le_sub_left t.ask _)
  fine hl {_} hd := (down_rate (g := fun z => (f z.1).fine z.2) (x := (v,a.1))
    (fun _ => (y.broad.thread hl).fine) hd).mono (neg_le_neg t.ask)
  tile hd := (y.silk_widths.rates_tile ha hd).mono (neg_le_neg y.fees.next)
  hit h hd := (y.silk_widths.rates_hit ha (h.mono y.fees.next) hd).mono (neg_le_neg y.fees.next)
  u h hd := (y.silk_widths.rates_u ha (h.mono y.fees.next) hd).mono (neg_le_neg y.fees.next)

theorem bonus {p} (t : Reserve r p) :
    Shot.Quality (cleared r) (bill r p) (fun u => (silk f u).shot) where
  valid := t.valid
  nonneg := y.fees.high
  room := t.room
  tau := y.tau
  port u v := (y.port u).trans (y.port v).symm
  meets := y.sky_meets t
  chart := y.chart t
  shine := (y.wide y.broad.shine).mono' t.last
  canvas := (y.wide y.broad.canvas).mono' t.last
  hinge := (y.wide y.broad.hinge).mono' t.last
  knit := (y.wide y.broad.platform.knit).mono' t.last
  fine := (y.wide y.broad.platform.fine).mono' t.last
  plus := y.wide y.broad.plus
  minus := y.wide y.broad.minus
  q := y.wide y.broad.platform.q
  p := y.wide y.broad.platform.p
  ink := y.wide y.broad.ink
  tile := y.silk_widths.tile.mono' y.fees.next
  lifts_g := y.silk_widths.lifts_g
  lifts_hit := y.silk_widths.lifts_hit.mono (fun _ h => ⟨h.1.mono y.fees.next,h.2⟩)
  lifts_u := y.silk_widths.lifts_u.mono (fun _ h => High.mono h y.fees.next)
  hol_g h := (y.silk_widths.hol_g h).mono (disc_anti y.fees.next)
  hol_hit h := (y.silk_widths.hol_hit h).mono (disc_anti y.fees.next)
  hol_u u l := (y.silk_widths.hol_u u l).mono (disc_anti y.fees.next)
  rates := y.rates t

theorem shot : Shot.Quality (cleared r) r (fun u => (silk f u).shot) :=
  y.bonus (full y.valid)

theorem escort (s) : Spark.Escort (cleared r) r s (silk f) where
  shot := y.shot
  window := y.win
  trim u := y.trim u s
  light := y.wide y.broad.light
  mark := y.wide (y.broad.mark s)
  haze := y.wide (y.broad.haze s)
  shine := y.wide y.broad.shine
  canvas := y.wide y.broad.canvas
  hinge := y.wide y.broad.hinge
  knit := y.wide y.broad.platform.knit
  fine := y.wide y.broad.platform.fine
  mesh h := ((y.groom _).grid h).price.mono (sub_le_sub_left y.fees.next _)
  mesh_det h := ((y.groom _).grid h).det.mono (sub_le_sub_right y.fees.next _)
  weights u := y.weights u s

end Yarn

/-! ## Phase rate, gradient and symbol -/

theorem sign_price (e) : ExactPrice 0 (Wing.sign e : K) := by
  cases e
  · exact ExactPrice.one
  · exact ExactPrice.one.neg

theorem scale {p : ℝ} (e) {t : K} (ht : ExactPrice p t) :
    ExactPrice (-p) (Wing.sign e / t) := (zero_sub p) ▸ (sign_price e).div ht

section
variable {r : Gear} {h : ℝ} {g : V → Shot K} (q : Shot.Quality h r g)
include q

theorem phase_eq (e v) :
    (fun z : V × Launch K => Wing.sign e * (g z.1).theta z.2) =
      (fun z => (Wing.sign e / (g v).tau) • (g z.1).tile z.2) := by
  funext z
  rw [Shot.theta, q.tau z.1 v, smul_eq_mul, ← mul_div_assoc, div_mul_eq_mul_div]

theorem phase (e) : UniformZ h (fun z : V × Launch K => Wing.sign e * (g z.1).theta z.2) := by
  rw [phase_eq q e 0]
  exact (UniformZ.const _).smul q.tile

theorem phase_rate [ArcTheory] (e) {v a} (ha : (g v).Filled a) {d} (hd : Price 0 d) :
    Price (-r.pitch - h)
      (difZ (fun z : V × Launch K => Wing.sign e * (g z.1).theta z.2) (v,a.1) d) := by
  rw [phase_eq q e v, (q.tile.holAt _).difZ_const_smul]
  exact (scale e (q.meets v).tau).price.smul ((q.rates ha).tile hd)

/-- Reading the tile gradient even where the marker isn't lit. -/
theorem read_gradient [ArcTheory] (e) {v a} (ha : (g v).Filled a)
    (k : K4) (hk : ∀ u, k ⬝ᵥ difZ (g v).chart.pos a u =
      difZ (fun l => Wing.sign e * (g v).theta l) a.1 u.1) :
    k = (Wing.sign e / (g v).tau) • (g v).gradient a := by
  have p : HolAt (g v).tile a.1 := (q.tile.holAt _).comp (f := fun l => (v,l))
    ((HolAt.const v).pair HolAt.id)
  have f : (fun l => Wing.sign e * (g v).theta l) =
      (fun l => (Wing.sign e / (g v).tau) • (g v).tile l) :=
    funext fun l => congrFun (phase_eq q e v) (v,l)
  rw [f] at hk
  have s : ((g v).core a)ᵀ *ᵥ k =
      (Wing.sign e / (g v).tau) • (fun j => difZ (g v).tile a.1 (Wing.unit j).1) := by
    funext j
    change difZ (g v).chart.pos a (Wing.unit j) ⬝ᵥ k = _
    rw [dotProduct_comm, hk, p.difZ_const_smul]; rfl
  rw [Shot.gradient, ← Matrix.mulVec_smul, ← s, Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
    Matrix.mul_nonsing_inv _ ((q.meets v).center ha).core_low.ne_zero.isUnit,
    Matrix.transpose_one, Matrix.one_mulVec]

end

theorem symbol {r : Gear} {g s} {f : Shot K} {e a}
    (hk : Sail.freq s (f.chart.pos a) = (Wing.sign e / f.tau) • f.gradient a)
    (hg : f.g = g) (ht : ExactPrice r.pitch f.tau)
    (hn : 0 < f.norm a ∧ Low r.b (f.norm a)) :
    0 < s.symbol g (f.chart.pos a) ∧ Low (r.b - 2*r.pitch) (s.symbol g (f.chart.pos a)) := by
  have p := (scale e ht).low
  have he : s.symbol g (f.chart.pos a) = (Wing.sign e / f.tau)^2 * f.norm a := by
    rw [Sail.symbol, hk, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, Shot.norm,
      hg, smul_eq_mul, smul_eq_mul, ← mul_assoc, sq]
  rw [he]
  refine ⟨mul_pos (sq_pos_of_ne_zero p.ne_zero) hn.1, ?_⟩
  rw [sq, show r.b - 2*r.pitch = -r.pitch + -r.pitch + r.b by ring]
  exact (p.mul p).mul hn.2

/-! ## Two wings -/

structure Suit (c : Costume K) (b : K → K4 → K) : Prop where
  fit : c.Fit b
  paid : c.Paid

namespace Suit
variable {c : Costume K} {b : K → K4 → K} (s : Suit c b)
include s

theorem yarn (e) : Yarn c.gear (c.half e) where
  valid := s.paid.valid
  broad := s.fit.broad e
  width := by
    simp only [s.fit.metric]
    exact s.paid.width
  price v x := by rw [s.fit.metric]; exact (s.paid.healthy v x).price

theorem fees : Fees c.gear := Wardwork.fees s.paid.valid

theorem metric (e v) : (c.sky.shot e v).g = c.sky.nom v :=
  congrArg (Breeze.base (wind v)) (s.fit.metric e (v 2))

theorem healthy (v x) : Healthy (c.sky.nom v x) :=
  healthy_base s.paid.healthy v x

theorem width : UniformZ (cleared c.gear) (Function.uncurry c.sky.nom) :=
  s.paid.sky.mono' (s.fees.low.trans s.fees.next)

theorem nominal (v) : Nominal c.gear (c.sky.nom v) :=
  have p := s.fees.high.trans s.fees.last
  ⟨fun x => (s.healthy v x).symm, fun x => (s.healthy v x).det_neg,
   fun x => (s.healthy v x).det_low.mono p,
   fun x => (s.healthy v x).price.mono (neg_nonpos.mpr p),
   fun x => (s.healthy v x).inv_price.mono (neg_nonpos.mpr p)⟩

theorem nominal_inv [ArcTheory] :
    UniformZ c.gear.b (fun z : V × K4 => (c.sky.nom z.1 z.2)⁻¹) := by
  refine (s.width.mono' s.fees.last).inv_matrix (p := 0) fun z => ?_
  have h := s.healthy z.1 z.2
  exact ⟨by simpa only [mul_zero] using! h.price.detZ, h.det_low⟩

/-! ## Warmth -/

abbrev unit (c : Costume K) (v : V) := Half.warm (fun e => c.sky.half e v)

abbrev flags (c : Costume K) (v : V) := fun e => (c.sky.half e v).flag

abbrev marks (c : Costume K) (v : V) := fun e => (c.sky.half e v).mark c.short

theorem aligned (v) : (unit c v).Aligned (flags c v) where
  flag e := (s.yarn e).flag_silk v
  agree p ha hb := (s.fit.duo (v 2)).agree (pos_inj (wind v).symm p) ha hb

theorem flags_width (e) :
    CoatWidth (cleared c.gear) c.gear.b (fun v => flags c v e) :=
  (s.yarn e).coat (full (s.yarn e).valid) ((s.yarn e).wide (s.yarn e).broad.flag)

theorem marks_width (e) :
    CoatWidth (cleared c.gear) c.gear.b (fun v => marks c v e) :=
  (s.yarn e).coat (full (s.yarn e).valid) ((s.yarn e).wide ((s.yarn e).broad.mark _))

variable {v : V}

omit s in
theorem sail_eq (t : c.gear.tiled) :
    (c.sky.stave v).sail = hammock.sail (unit c v) (flags c v) :=
  ite_eq_left t

omit s in
theorem mast_eq (t : c.gear.tiled) :
    c.sky.mast v = hammock.mast (unit c v) (marks c v) :=
  ite_eq_left t

omit s in
theorem sail_plain (t : c.gear.tiled = false) :
    (c.sky.stave v).sail = ⟨0,0⟩ :=
  ite_eq_right (Bool.eq_false_iff.mp t)

omit s in
theorem mast_plain (t : c.gear.tiled = false) :
    c.sky.mast v = ⟨0,0⟩ :=
  ite_eq_right (Bool.eq_false_iff.mp t)

variable [ArcTheory] [ElemTheory] [Geod.Theory] [Geod.LensTheory] [Hammock.Theory]

theorem shot (e) : Shot.Quality (cleared c.gear) c.gear (c.sky.shot e) := (s.yarn e).shot

theorem warm (t : c.gear.tiled) :
    Warm.Quality (cleared c.gear) c.gear (unit c) (flags c) where
  valid := s.paid.valid
  tiled := t
  window e := (s.yarn e).win
  phase e := phase (s.shot e) e
  rate {_ e _} ha := phase_rate (s.shot e) e ((s.yarn e).checked (.inr ha))
  aligned := s.aligned
  flag := s.flags_width

theorem works (t : c.gear.tiled) :
    WarmWorks hammock renderer (cleared c.gear) c.gear (unit c) (flags c) :=
  Hammock.valid.warm (s.warm t)

theorem ok (t : c.gear.tiled) (v) :
    WarmOK hammock renderer c.gear (unit c v) (flags c v) :=
  (s.works t).snap v

variable {x : K4} {a : Coord K} {e : Bool}

theorem lift (h : 0 < (c.sky.stave v).sail.flag x) :
    ∃ e a, (c.sky.half e v).win.pos a = x ∧ (c.sky.half e v).win.Tagged a ∧
      (c.sky.stave v).sail.flag x ≤ 2 * (c.sky.half e v).flag a := by
  cases t : c.gear.tiled
  · rw [sail_plain t] at h
    exact (lt_irrefl _ h).elim
  · rw [sail_eq t] at h ⊢
    exact (s.ok t v).flag.witness h

theorem freq (h : 0 < (c.sky.half e v).flag a) :
    (c.sky.stave v).sail.freq ((c.sky.half e v).win.pos a) =
      (Wing.sign e / (c.sky.shot e v).tau) • (c.sky.shot e v).gradient a := by
  have t := (s.yarn e).tiled h
  rw [sail_eq t]
  exact read_gradient (s.shot e) e ((s.yarn e).flag_ink h) _ ((s.ok t v).lit h).freq

theorem tile (h : 0 < (c.sky.half e v).flag a) {k} (hk : c.gear.Freq k) :
    (c.sky.mast v).tile k ((c.sky.half e v).win.pos a) =
      KC.wave (k * (Wing.sign e * (c.sky.shot e v).theta a.1)) := by
  have t := (s.yarn e).tiled h
  rw [mast_eq t]
  exact ((s.ok t v).lit h).tile hk.1

theorem lift_bright (h : Bright ((c.sky.stave v).sail.flag x)) :
    ∃ e a, (c.sky.half e v).win.pos a = x ∧ Bright ((c.sky.half e v).flag a) := by
  obtain ⟨e,a,p,_,z⟩ := s.lift h.pos
  obtain ⟨r,rp,hr⟩ := h
  refine ⟨e,a,p,r/2,half_pos rp,?_⟩
  rw [map_div₀, map_ofNat, div_le_iff₀' (by norm_num)]
  exact hr.trans z

theorem symbol_law (h : Bright ((c.sky.stave v).sail.flag x)) :
    0 < (c.sky.stave v).sail.symbol (c.sky.nom v) x ∧
    Low (c.gear.b - 2*c.gear.pitch) ((c.sky.stave v).sail.symbol (c.sky.nom v) x) := by
  obtain ⟨e,a,rfl,z⟩ := s.lift_bright h
  have n := (s.yarn e).square z.pos
  exact symbol (r := c.gear) (a := a) (s.freq z.pos) (s.metric e v) ((s.shot e).meets v).tau
    ⟨n.1,n.2.mono s.fees.last⟩

theorem sail (v) : (c.sky.stave v).sail.Legal c.gear (c.sky.nom v) where
  flag x := by
    cases t : c.gear.tiled
    · rw [sail_plain t]; exact ⟨le_rfl,zero_le_one⟩
    · rw [sail_eq t]; exact (s.ok t v).flag.bound x
  freq := by
    cases t : c.gear.tiled
    · rw [sail_plain t]; exact fun _ => Price.zero
    · rw [sail_eq t]; exact fun _ => (s.ok t v).freq _
  symbol_pos h := (s.symbol_law h).1
  symbol_low h := (s.symbol_law h).2
  untiled t := by rw [sail_plain t]; exact ⟨rfl,rfl⟩

/-! ## Band, through gates -/

omit [Geod.Theory] in
theorem window (e v) : WindowOK hammock.toMechanism renderer (c.sky.half e v).win :=
  (Hammock.valid.window (s.yarn e).win).snap v

omit [Geod.Theory] in
theorem lamp (h : Bright (((c.sky.stave v).wing e).chart.pad x)) :
    ∃ a, (c.sky.half e v).win.pos a = x ∧ Bright ((c.sky.half e v).light a) := by
  have g := (s.window e v).push ((s.yarn e).trim v c.short).light
  obtain ⟨a,p,_,z⟩ := g.witness h.pos
  exact ⟨a,p,h.mono z.le⟩

theorem glit {i} (h : 1/16 ≤ Pen.Glass.Gate (c.sky.stave v) i x) :
    ∃ e a, (c.sky.half e v).win.pos a = x ∧ (c.sky.half e v).Glit a := by
  have z := Bright.milli ((show (1 : K)/1000 ≤ 1/16 by norm_num).trans h)
  cases i with
  | none =>
    obtain ⟨e,a,p,q⟩ := s.lift_bright (v := v) z
    exact ⟨e,a,p,.inr q⟩
  | some e =>
    obtain ⟨a,p,q⟩ := s.lamp (v := v) (e := e) z
    exact ⟨e,a,p,.inl q⟩

theorem band : Pen.Glass.GoodBand c.gear.b c.sky.stave (Passport.band b) where
  lifts := s.fit.lifts.comp observe_lifts (mapsTo_univ ..)
  ready v x _ h := by
    obtain ⟨e,a,p,i⟩ := s.glit h
    change Wind.shift v ((c.half e (v 2)).win.pos a) = x at p
    have sp := (s.yarn e).space ((s.yarn e).glit_ink i)
    have tail : Price 0 (Fin.tail x) := p ▸ Wind.tail v sp
    have z := s.fit.band (v := v 2) (e := e) (a := a) i
    have x' : (c.half e (v 2)).win.pos a = (wind v).pos x := by
      rw [← p, Wind.shift, Rotate.Iso.pos_pos_symm]
    rw [x'] at z
    obtain ⟨hp,hb,hl,hz⟩ := z
    exact ⟨hp,hb.mono (neg_le_neg s.fees.ask),hl.mono s.fees.ask,
     (observe_hol s.fees.mid (z := (v,x)) tail hz).mono (disc_anti s.fees.ask)⟩

/-! ## Installing the lens and mast -/

omit [Geod.Theory] in
theorem disjoint (t : c.gear.tiled = false)
    (h : Bright (((c.sky.stave v).wing false).chart.pad x))
    (g : Bright (((c.sky.stave v).wing true).chart.pad x)) : False := by
  obtain ⟨a,p,ha⟩ := s.lamp h
  obtain ⟨d,q,hd⟩ := s.lamp g
  exact (s.fit.duo (v 2)).disjoint t (pos_inj (wind v).symm (p.trans q.symm)) ha hd

variable [Lens.Theory]

theorem wing (e v) : ((c.sky.stave v).wing e).Legal c.gear (c.sky.nom v) :=
  s.metric e v ▸ (Lens.valid _ _).legal ((s.shot e).solo v)

theorem stave : Stave.Quality c.gear c.sky.nom c.sky.stave where
  legal v := {
    valid := s.paid.valid
    nominal := s.nominal v
    tiled := rfl
    port := (s.yarn false).port v
    wing e := s.wing e v
    sail := s.sail v
    disjoint := s.disjoint }
  nominal := s.width.mono' s.fees.last
  nominal_inv := s.nominal_inv
  wing e := (Lens.valid _ _).quality (s.shot e)
  flag := by
    cases t : c.gear.tiled
    · simp only [sail_plain t]; exact UniformZ.const 0
    · simp only [sail_eq t]; exact (s.works t).flag
  freq := by
    cases t : c.gear.tiled
    · simp only [sail_plain t]; exact UniformZ.const 0
    · simp only [sail_eq t]; exact (s.works t).freq

theorem fits (t : c.gear.tiled) (v) :
    Fits hammock.toMechanism (unit c v) (flags c v) (marks c v) (c.sky.stave v) where
  pos _ := rfl
  phase _ _ := rfl
  chart e := (s.wing e v).chart
  sail := sail_eq t
  mark e := ((s.yarn e).trim v c.short).mark
  flag := ((s.yarn _).groom _).flag_mark
  light := ((s.yarn _).groom _).mark_light t _

theorem mast : Mast.Quality c.gear c.sky.stave c.sky.mast := by
  cases t : c.gear.tiled
  · rw [show c.sky.mast = _ from funext (fun v => mast_plain (v := v) t)]
    have l : ¬ c.gear.tiled := Bool.eq_false_iff.mp t
    have k : ¬ Bright 0 := fun h => lt_irrefl _ h.pos
    exact {
      legal _ := {
        mark _ := ⟨le_rfl,zero_le_one⟩
        flag h := (k h).elim
        phase h := (k h).elim
        pad _ _ h := (l h).elim
        tile _ _ _ h := (l h).elim
        untiled _ := rfl }
      mark := UniformZ.const 0
      tile _ := UniformZ.const 0 }
  · rw [show c.sky.mast = _ from funext (fun v => mast_eq (v := v) t)]
    exact (s.works t).mast s.marks_width (s.fits t)

theorem entry : Spark.Entry c.sky where
  escort e := by
    have h := (s.yarn e).escort c.short
    rw [← s.fit.fee] at h
    exact h
  stave := s.stave
  mast := s.mast
  metric := s.metric
  nom := by
    have h := s.width
    rw [← s.fit.fee] at h
    exact h
  price v x := (s.healthy v x).price.mono
    (neg_nonpos.mpr ((show c.sky.h = _ from s.fit.fee).symm ▸ s.fees.high))
  det v x := (s.healthy v x).det_low.mono
    ((show c.sky.h = _ from s.fit.fee).symm ▸ s.fees.high)
  untiled t e v := congrFun (((s.yarn e).groom (v 2)).plain t).2 _
  freq h := s.freq ((s.yarn _).flag_pos h.pos)
  tile h := s.tile ((s.yarn _).flag_pos h.pos)

theorem snap (v) : Half.Cast (cleared c.gear) c.gear (fun e => c.sky.half e v) where
  shot e := (s.shot e).solo v
  window e := s.window e v
  light e := ((s.yarn e).trim v false).light
  flag e := (s.yarn e).flag_silk v
  mark e k := ((s.yarn e).trim v k).mark
  haze e k := ((s.yarn e).trim v k).haze
  warm t := s.ok t v
  lift := s.lift
  freq := s.freq
  dif := (s.yarn _).head

theorem calm (v) : Half.Cast (cleared c.gear) c.gear (fun e => c.half e v) := by
  simpa only [Costume.sky_half_calm] using s.snap (Passport.calm v)

end Suit

/-! ## Raw compatibility -/

theorem sign_reads (e) : Reads (Wing.sign e : K) (Wing.sign e) := by
  cases e
  · exact Reads.one
  · exact Reads.one.neg

theorem render_warm {f : Bool → Half K} {g : Hy (Bool → Half ℝ)}
    (ht : ∀ e, (f e).tau ≠ 0) (h : ∀ e, (f e).Render (g e)) :
    (Half.warm f).Renders (Half.warm g) where
  window e := Yarn.window_render (h e)
  phase e := by
    intro _ _ _ z
    exact (sign_reads e).mul (((h e).bare.tile trivial z).div (h e).bare.tau (ht e))

namespace Suit

variable [ArcTheory] [ElemTheory] [Geod.Theory] [Geod.LensTheory] [Hammock.Theory] [Lens.Theory]
variable {c : Costume K} {b : K → K4 → K}

theorem render (s : Suit c b) {v} {g : Hy (Bool → Half ℝ)}
    (h : ∀ e, (c.half e v).Render (g e)) :
    (c.stave v).Renders (Half.staveRaw c.gear.tiled g) where
  tiled := Reads.bool _
  port := (h false).bare.port
  sail := by
    simp only [Costume.stave, Half.stave, Half.staveRaw, Half.makeStave]
    by_cases t : c.gear.tiled = true
    · simp only [ite_eq_left t]
      exact ((s.calm v).warm t).renders
        (render_warm (fun e => ((s.yarn e).fit v).tau_pos.ne') h) (fun e => (h e).flag)
    · simp only [ite_eq_right t]
      exact ⟨ModelsOn.const Reads.zero, ModelsOn.const Reads.zero⟩
  wing e := (Lens.valid _ _).render ((s.calm v).shot e)
    ((s.yarn e).renders (h e) ((s.calm v).window e))

theorem dressed (s : Suit c b) : c.Dressed b where
  entry := s.entry
  warm t := by rw [s.fit.fee]; exact s.warm t
  snap v := by rw [s.fit.fee]; exact s.snap v
  breezy := (s.yarn _).breezy
  band := s.band
  sharp h e := (s.yarn e).sharp (h e)
  stave := funext fun v => Turn.stave (wind v) (s.calm (v 2)) (s.snap v)
  mast := funext fun v => Turn.mast (wind v) (s.calm (v 2)) _
  render := s.render

end Suit

omit [Zoom] in
theorem provider [ArcTheory] [ElemTheory] [Geod.Theory] [Geod.LensTheory]
    [Hammock.Theory] [Lens.Theory] : Wardrobe where
  dressed h p := Suit.dressed ⟨h,p⟩

omit [Zoom] in
theorem plus [ArcTheory] [ElemTheory] [Geod.Theory] [Geod.LensTheory]
    [Hammock.Theory] [Lens.Theory] : WardrobePlus where
  boost h p t e :=
    let z := Suit.yarn ⟨h,p⟩ e
    ((Lens.valid _ _).quality (z.bonus (half z.valid t))).warp

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Relay.Wardwork.provider
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Relay.Wardwork.plus

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wardwork
