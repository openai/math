module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.Helmet.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.KPulse

/-!
# Movement properties of prisms

Internal to the grammar construction for the ordinary pen. Recall we
have representations on apertures; face implies the representation
even at dead spots of the hard lanes.

* Softness after stripping off the hard phase, via aperture readings
  on moving spots.
* Joint width without stripping. The readings have width even jointly
  in spectators, clocks and spot. We lift spacetime motion to an
  analytic pickup, near any point in the mask aperture (see `Dock`).
  This uses a branch with bright share, and that we can follow one
  branch locally. The masking phase controls how fast the pickup
  moves.
* Physical derivatives in the class. Instead of using pickup for
  this we work directly on spots, where a motion realizing the
  physical tangent is provided (see `Copper.Borne`).
* The mask calculus. Moving the mask clock is equivalent to moving the
  absolute slot time (`run_timer`). We deduce stability under the
  circle mean (and mean is thermal); also under generator,
  convolution and pan.
* Oscillation on a short curve in spacetime (`Glide`). We compute
  the longitudinal velocity via pickup. Record demodulated widths
  for use in transmission (ADS bchirp, "Transmission through an edge").
  In the hard case we strip off a leading frequency computed with the
  nominal paint at this label; in the mask case we move the clock
  itself so absolute time moves much more slowly. We give explicit
  costs in the key tiers; e.g. `phase_close` controls the residual
  phase, using the motion costs as hypotheses and applying the slot
  freezing and payment lemmas.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.Helmet.Desk

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open DSL ZoomCalc Copper
open Score (Cases Board)

-- We keep instance parameters uniform in these internal lemmas.

set_option linter.unusedSectionVars false

variable [Zoom] {t : Tune} {σ β ρ : Type} {s : Staff}
variable [Finite ρ] [SpotTheory] [Stave.ShadeTheory] [Axis.ButtonTheory] [HullTheory]
  [IntegrationTheory]
variable {D : Desk t σ β ρ s}
variable {I : Address s} {q : D.Tk} {d : MI σ}
  {e : Bool} {i : s.Lane} {ℓ : Label} {y y' : Sheet β t.key ρ} {f : Copper.Profile t β ρ}
  {a : Cases β ρ} {θ θ' ψ : Clocks t.key} {x x' : Spot}

local notation "Sheets" => Sheet β t.key ρ
local notation "Clk" => Clocks t.key

/-! ## Softness of aperture readings -/

-- As for retouch_close, targeting the strip width.

private theorem strip_close {k : Key} {r : Stave.Gear} {p : Snap s K}
    (h : p.SpotAPI k r) {e : Bool} {q : Spot} {a : Coord K} {t : K}
    (hq : (p.wing e).Lit q.a) (hx : (a, t) ∈ disc (k.w 101000) (q.a, q.t)) :
    p.retouch e q a t ∈ disc (k.w 100080) q := by
  have ha := High.fst hx
  have hθ := ((h.rich.pen e).motion hq (ha.mono (by penfee [h.badged.b])) ha.price).theta
  have hm : High (k.w 100080) (q.z + ((p.wing e).theta a.1 - (p.wing e).theta q.l) - q.z) := by
    rw [add_sub_cancel_left]
    exact hθ.high (by penfee [h.badged.b, h.badged.pitch])
  exact hm.pair (High.mono hx (by penfee []))

theorem hol_see {r : ℝ} (hf : ∀ b, UniformZ r (f b)) (a θ x) :
    Hol (f.see a θ) (disc r x) := by
  refine ((hf a.1).hol (θ, a.2, x)).comp
    ((Hol.const θ).pair ((Hol.const a.2).pair Hol.id)) ?_
  exact fun z hz => High.pair mem_disc_self (High.pair mem_disc_self hz)

theorem hue_eq (I) (h : θ D.p.hard = θ' D.p.hard) : D.hue I θ = D.hue I θ' := by
  cases I <;> simp only [hue, h]

private theorem Prism.peel (hy : D.Prism q d I y) (hx : (D.snap a).face I.wing x)
    (ht : IntK (θ D.p.tile 0 - (D.snap a).clkT I.wing x)) :
    Hol ((D.snap a).dab I.wing x fun z =>
      D.r.maskField y a θ ((D.snap a).clkM I.wing z) ((D.snap a).hit I.wing z)
        / Copper.rep D.r I a z)
      (disc (D.k.w 101000) (x.a, x.t)) := by
  have b := D.spot a
  have h := (hol_see (hy.station.strip_uniform hy.wave) a θ x).comp
    (b.hol_retouch I.wing x)
    (fun _ hx' => strip_close b (b.face hx).lit hx')
  refine ((Hol.const (D.hue I θ)).mul h).congr ?_
  intro u hu
  let z := (D.snap a).retouch I.wing x u.1 u.2
  let ψ := Function.update θ D.p.mask (Clock.flat ((D.snap a).clkM I.wing z))
  have hw : D.Wild I.wing a ψ z := by
    constructor
    · simpa only [ψ, Function.update_of_ne D.p.mask_lt_tile.ne', z, Snap.clkT_retouch]
        using fun _ => ht
    · simp [ψ, Clock.flat, IntK.zero]
  have hψ : D.Tail ψ θ := (Tail.refl D θ).update D.p.mask_lt_tile.le _
  have hc : D.hue I ψ = D.hue I θ := hue_eq _ (Function.update_of_ne D.p.hard_lt_mask.ne ..)
  have hh := hy.on_face hψ hw (b.retouch_face hx hu)
  rw [hc] at hh
  exact (mul_div_assoc ..).symm.trans (congrArg (· / Copper.rep D.r I a z) hh.symm)

theorem Prism.hpeel (hy : D.Prism q d (.hard e i ℓ) y) (a) (θ : Clk) :
    (D.snap a).HPeel D.k e i ℓ (θ D.p.tile 0) (D.r.maskField y a θ) :=
  fun _ hx ht => hy.peel hx.1 ht

theorem Prism.mpeel (hy : D.Prism q d (.mask e) y) (a) (θ : Clk) :
    (D.snap a).MPeel D.k e (θ D.p.tile 0) (D.r.maskField y a θ) := by
  intro x hx ht
  simpa only [Copper.rep, div_one] using! hy.peel hx ht

/-! ## Short motions -/

variable [ArcTheory] [Stave.Theory]

section

variable {X Y : Type}
  [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]
  [AddCommGroup Y] [Module K Y] [Prices Y] [Arcs Y] [Cart Y]

/-- Costs `r` on the disc `r`, as a map. -/
structure Easy (r : ℝ) (g : X → Y) (z : X) : Prop where
  hol : Hol g (disc r z)
  diff {w} : w ∈ disc r z → Price 0 (g w - g z)

theorem Easy.move {r s : ℝ} {g : X → Y} {z w : X} (h : Easy r g z)
    (hw : w ∈ disc s z) (hs : r ≤ s) : g w ∈ disc (s-r) (g z) := by
  have b := (h.hol.sub (Hol.const (g z))).high_sub_disc (fun _ hu => h.diff hu)
    (disc_anti hs hw) mem_disc_self hw
  simpa only [zero_add, sub_self, sub_zero] using! b

end

theorem entry (D : Desk t σ β ρ s) : D.o.gear.b ≤ D.k.w 0 := D.sound.aligned.entry

theorem pitch (D : Desk t σ β ρ s) : D.o.gear.pitch = D.k.w 20000 := D.sound.aligned.pitch

theorem offset (D : Desk t σ β ρ s) : D.o.gear.offset ≤ D.o.gear.b :=
  D.sound.aligned.valid.offset_le

theorem mill (D : Desk t σ β ρ s) (a) : (D.snap a).mill = D.o.mill :=
  (D.sound.prepared a.1).mill a.2

/-- A pickup. Variables: tile clock, spectator, physical point. -/
abbrev Port (ρ : Type) := K × (ρ → K) × K4

abbrev Port.env (b : β) (z : Port ρ) : Cases β ρ := (b, z.2.1)

variable (D) (b : β) (e : Bool)

abbrev boat (z : Port ρ) := D.snap (z.env b)
abbrev wing (z : Port ρ) := (D.boat b z).wing e

def Harbor (z : Port ρ) : Prop := (D.boat b z).maskFoot e z.2.2 z.1

variable (j : Branch)

structure Dock (z : Port ρ) : Prop where
  harbor : D.Harbor b e z
  share : Stave.Bright ((D.wing b e z).chart.share j z.2.2)

def P (z : Port ρ) := (D.wing b e z).pick e z.1 j z.2.2

def U (z : Port ρ) :=
  (D.wing b e z).u (D.P b e j z).1 (D.P b e j z).2.1

def F (z : Port ρ) :=
  (D.wing b e z).fine (D.P b e j z).2.1

def W (z : Port ρ) :=
  (D.wing b e z).w (D.P b e j z).1 (D.P b e j z).2

def land (z : Port ρ) (cm : K) : Spot :=
  ((D.P b e j z).1, (D.P b e j z).2, cm + (D.o.mill.ratio * D.U b e j z + D.F b e j z))

theorem quality : Wing.Quality D.o.gear (fun v => (D.snap (b, v)).wing e) :=
  (D.sound.prepared b).good.stave.wing e

theorem varies : Wing.Varies D.o.gear (fun v => (D.snap (b, v)).nom)
    (fun v => (D.snap (b, v)).wing e) :=
  Stave.Theory.varies (D.sound.prepared b).good.stave e

theorem rich (a) : ((D.snap a).wing e).Rich D.o.gear (D.snap a).nom :=
  (D.spot a).rich.pen e

variable {D b e j} {z z' : Port ρ}

theorem harbor_iff (h : z' ∈ disc (D.k.w 20001) z) :
    D.Harbor b e z ↔ D.Harbor b e z' :=
  (D.family b).mask_wide
    ((High.snd h).fst.pair ((High.snd h).snd.pair (High.fst h))) e

theorem foot_pad {u : K4} {ct} (h : (D.snap a).maskFoot e u ct) :
    High 0 (((D.snap a).wing e).chart.pad u - 1) := by
  obtain ⟨x, rfl, -, hx⟩ := h
  exact ((D.spot _).face hx).pad

theorem Harbor.pad (h : D.Harbor b e z) :
    Stave.Bright ((D.wing b e z).chart.pad z.2.2) :=
  Stave.bright_one.congr (foot_pad h)

theorem Harbor.dock (h : D.Harbor b e z) : ∃ j, D.Dock b e j z := by
  have lt : ∑ _j : Branch, (1 / 1000 : K) ≤ ∑ j, (D.wing b e z).chart.share j z.2.2 := by
    have eq : ∑ j, (D.wing b e z).chart.share j z.2.2 = 1 :=
      ((D.quality b e).chart.legal _).sum_share h.pad.pos
    rw [eq]
    norm_num [Branch]
  obtain ⟨j, -, hj⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty lt
  exact ⟨j, h, .milli hj⟩

namespace Dock

theorem wide (h : D.Dock b e j z) (hz : z' ∈ disc (D.k.w 20001) z) :
    D.Dock b e j z' := by
  refine ⟨(harbor_iff hz).mp h.harbor, h.share.congr ?_⟩
  have q := (D.quality b e).chart
  have hz' : z'.2 ∈ disc D.o.gear.b z.2 := (High.snd hz).mono (by penfee [D.entry])
  have m := ((q.share j).hol z.2).mapsTo_disc (fun x _ => by
    obtain ⟨hp, hq⟩ := (q.legal x.1).share j x.2
    exact Price.one.of_le hp hq) hz'
  exact m

theorem places (h : D.Dock b e j z) :
    (D.wing b e z).Places e z.1 z.2.2 (D.P b e j z).1 (D.P b e j z).2 :=
  (D.rich e _).pick h.harbor.pad h.share.pos e z.1

theorem hit (h : D.Dock b e j z) (cm) :
    (D.boat b z).hit e (D.land b e j z cm) = z.2.2 :=
  h.places.hit

theorem mask (_h : D.Dock b e j z) (cm) :
    (D.boat b z).clkM e (D.land b e j z cm) = cm := by
  erw [Snap.clkM, D.mill]
  exact add_sub_cancel_right ..

theorem tile (h : D.Dock b e j z) (cm) :
    (D.boat b z).clkT e (D.land b e j z cm) = z.1 := by
  change Wing.sign e * ((D.P b e j z).1 - (D.wing b e z).theta (D.P b e j z).2.1) = _
  rw [← h.places.leaf, Wing.leaf, add_sub_cancel_left]
  cases e <;> simp [Wing.sign]

theorem face (h : D.Dock b e j z) (cm) :
    (D.boat b z).face e (D.land b e j z cm) :=
  ((D.spot (z.env b)).face_iff h.places.lit (h.hit cm).symm (by
    rw [h.tile, sub_self]; exact IntK.zero)).mpr h.harbor

theorem wild (h : D.Dock b e j z) {cm} (ht : θ D.p.tile 0 = z.1)
    (hm : θ D.p.mask 0 = cm) :
    D.Wild e (z.env b) θ (D.land b e j z cm) := by
  constructor
  · intro _
    rw [ht, h.tile, sub_self]
    exact IntK.zero
  · rw [hm, h.mask, sub_self]
    exact IntK.zero

/-- Pickup stability. -/
theorem near (h : D.Dock b e j z) (hz : z' ∈ disc (D.k.w 20001) z) :
    D.P b e j z' ∈ disc (D.k.w 20000) (D.P b e j z) := by
  obtain ⟨u, v⟩ := (D.varies b e).pick_lip h.harbor.pad h.share e
    (p := 2 * D.k.w 20000) (by penfee [])
    ((High.fst hz).mono (by penfee [D.entry]))
    ((High.snd hz).mono (by penfee [D.entry, D.pitch]))
  exact (High.mono u (by penfee [D.sound.aligned.valid.offset_nonneg, D.offset])).pair
    (High.mono v (by penfee [D.pitch]))

theorem easy_P (h : D.Dock b e j z) : Easy (D.k.w 20001) (D.P b e j) z where
  hol := ((D.varies b e).pick_hol h.harbor.pad h.share e _).mono fun _ hu =>
    ⟨(High.fst hu).mono (by penfee [D.entry]), (High.snd hu).mono (by penfee [D.entry, D.pitch])⟩
  diff hz := (High.price (h.near hz)).mono (by penfee [])

theorem pos (h : D.Dock b e j z) (hz : z' ∈ disc (D.k.w 20001) z) :
    (z'.2.1, (D.P b e j z').2) ∈ disc (D.k.w 20000) (z.2.1, (D.P b e j z).2) :=
  ((High.snd hz).fst.mono (by penfee [])).pair (High.snd (h.near hz))

theorem front (h : D.Dock b e j z) (hz : z' ∈ disc (D.k.w 20001) z) :
    (z'.2.1, (D.P b e j z').2.1) ∈ disc D.o.gear.b (z.2.1, (D.P b e j z).2.1) :=
  High.mono ((High.fst (h.pos hz)).pair (High.snd (h.pos hz)).fst) (by penfee [D.entry])

theorem offset (h : D.Dock b e j z) (hz : z' ∈ disc (D.k.w 20001) z) :
    (D.P b e j z').1 ∈ disc D.o.gear.offset (D.P b e j z).1 :=
  (High.fst (h.near hz)).mono (by penfee [D.entry, D.offset])

theorem motion (h : D.Dock b e j z) (hz : z' ∈ disc (D.k.w 20001) z) :
    Wing.Motion D.o.gear (D.wing b e z) (D.P b e j z).2 (D.wing b e z') (D.P b e j z').2
      (D.k.w 20000) :=
  (D.varies b e).motion h.places.lit
    (High.mono (h.pos hz) (by penfee [D.entry])) (High.price (h.pos hz))

theorem easy_F (h : D.Dock b e j z) : Easy (D.k.w 20001) (D.F b e j) z where
  hol := by
    have i : Hol (fun u => u) (disc (D.k.w 20001) z) := .id
    have r := ((D.quality b e).fine.hol _).comp
      (i.snd.fst.pair h.easy_P.hol.snd.fst) (fun _ => h.front)
    exact r
  diff hz := (h.motion hz).fine.mono (by penfee [D.entry])

theorem easy_U (h : D.Dock b e j z) : Easy (D.k.w 20001) (D.U b e j) z where
  hol := by
    have i : Hol (fun u => u) (disc (D.k.w 20001) z) := .id
    have r := ((D.quality b e).u.hol _ _).comp
      (h.easy_P.hol.fst.pair (i.snd.fst.pair h.easy_P.hol.snd.fst))
      (fun _ hz => ⟨h.offset hz, h.front hz⟩)
    exact r
  diff {z'} hz := by
    have p := (h.motion hz).u (D.P b e j z').1
    have q := (D.rich e (z.env b)).u_motion h.places.lit (High.fst (h.near hz)).price
    rw [← sub_add_sub_cancel (D.U b e j z') ((D.wing b e z).u (D.P b e j z').1 (D.P b e j z).2.1)]
    exact (p.mono (by penfee [D.entry])).add (q.mono (by penfee [D.entry, D.pitch]))

theorem price_W (h : D.Dock b e j z) : Price (-D.o.gear.b) (D.W b e j z) :=
  ((D.spot _).face (h.face 0)).posed.w

theorem easy_W (h : D.Dock b e j z) : Easy (D.k.w 20002) (D.W b e j) z := by
  have hh : Hol (D.W b e j) (disc (D.k.w 20001) z) := by
    have i : Hol (fun u => u) (disc (D.k.w 20001) z) := .id
    have r := ((D.quality b e).w.hol _ _).comp
      (h.easy_P.hol.fst.pair (i.snd.fst.pair h.easy_P.hol.snd))
      (fun _ hz => ⟨h.offset hz, High.mono (h.pos hz) (by penfee [D.entry])⟩)
    exact r
  have hs : disc (D.k.w 20002) z ⊆ disc (D.k.w 20001) z := disc_anti (by penfee [])
  refine ⟨hh.mono hs, fun hz => ?_⟩
  have r := hh.high_sub_disc (fun _ hu => (h.wide hu).price_W) (hs hz) mem_disc_self hz
  exact r.price.mono (by penfee [D.entry])

theorem hol_land {X : Type} [Arcs X] {Z : X → Port ρ} {cm : X → K} {S : Set X}
    (h : D.Dock b e j z) (hz : Hol Z S) (hc : Hol cm S)
    (m : Set.MapsTo Z S (disc (D.k.w 20001) z)) :
    Hol (fun w => D.land b e j (Z w) (cm w)) S := by
  have hp := h.easy_P.hol.comp hz m
  have ht := hc.add (((Hol.const D.o.mill.ratio).mul (h.easy_U.hol.comp hz m)).add
    (h.easy_F.hol.comp hz m))
  exact hp.fst.pair (hp.snd.pair ht)

end Dock

theorem exact_ratio (D : Desk t σ β ρ s) :
    ExactPrice (D.k.w 120000 - 2 * D.k.w 400000) D.o.mill.ratio := by
  have f := D.sound.aligned.fine.dials
  have h := f.hc.toExactPrice.div (f.α.toExactPrice.pow 2)
  norm_num only [Nat.cast_ofNat] at h
  exact h

/-! ## Width -/

private theorem Dock.landing (h : D.Dock b e j z) {c c'}
    (hz : z' ∈ disc (D.k.w 500000) z) (hc : c' ∈ disc (D.k.w 500000) c) :
    D.land b e j z' c' ∈ disc (D.k.w 400010) (D.land b e j z c) := by
  have le : D.k.w 20001 ≤ D.k.w 500000 := by penfee []
  have hp := High.mono (h.easy_P.move hz le)
    (show D.k.w 400010 ≤ _ from by penfee [])
  have hu := D.exact_ratio.price.mul_high (h.easy_U.move hz le)
  rw [mul_sub] at hu
  refine High.pair hp.fst (High.pair hp.snd ?_)
  change High _ ((c' + (_ + _)) - (c + (_ + _)))
  rw [add_sub_add_comm, add_sub_add_comm (D.o.mill.ratio * _)]
  exact (High.mono hc (by penfee [])).add
    ((hu.mono (by penfee [])).add (High.mono (h.easy_F.move hz le) (by penfee [])))

variable [ElemTheory]

theorem hol_hue (D : Desk t σ β ρ s) (I θ) :
    Hol (D.hue I) (disc 0 θ) := by
  cases I with
  | mask => exact Hol.const (1 : KC)
  | hard e i ℓ =>
    have c : Hol (fun v => v) (disc 0 θ) := .id
    have l : Hol (fun v => pairZ ℓ.band (v D.p.hard)) (disc 0 θ) :=
      (c.apply D.p.hard).linear (pairZLinear ℓ.band)
    suffices Set.MapsTo _ (disc 0 θ) (disc 0 (pairZ ℓ.band (θ D.p.hard))) from
      (hol_wave _).comp l this
    intro v hv
    have t : High 0 (v D.p.hard - θ D.p.hard) := High.apply hv _
    have r := ℓ.price_band.pairZ_high t
    erw [pairZ_sub_right, zero_add] at r
    exact r

theorem Prism.at_land (hy : D.Prism q d I y) (h : D.Dock b I.wing j z) {cm}
    (hψ : D.Tail θ ψ) (ht : θ D.p.tile 0 = z.1) (hm : θ D.p.mask 0 = cm) :
    y b (θ, z.2) = D.hue I θ *
      (D.clay I.wing y).see (z.env b) ψ (D.land b I.wing j z cm) := by
  have r := hy.on_face hψ (h.wild ht hm) (h.face cm)
  rw [h.hit] at r
  exact r

theorem Prism.in_harbor (hy : D.Prism q d I y) (hne : y b (θ, z.2) ≠ 0)
    (ht : θ D.p.tile 0 = z.1) : D.Harbor b I.wing z := by
  rw [Harbor, ← ht]
  exact foot (a := z.env b) hy.lit hne

theorem Prism.uniform (hy : D.Prism q d I y) (b) :
    UniformZ (D.k.w 500000) (y b) := by
  refine ⟨hy.good b, fun u => ?_⟩
  let Z : Site t.key ρ → Port ρ := fun v => (v.1 D.p.tile 0, v.2)
  let cm : Site t.key ρ → K := fun v => v.1 D.p.mask 0
  let S := disc (D.k.w 500000) u
  have maps : Set.MapsTo Z S (disc (D.k.w 500000) (Z u)) := fun _ hv =>
    (((High.fst hv).apply _).apply _).pair (High.snd hv)
  have small : Set.MapsTo Z S (disc (D.k.w 20001) (Z u)) := fun _ hv =>
    disc_anti (by penfee []) (maps hv)
  by_cases harbor : D.Harbor b I.wing (Z u)
  case neg =>
    refine (Hol.const (0 : KC)).congr fun v hv => ?_
    symm
    by_contra c
    exact harbor ((harbor_iff (small hv)).mpr
      (hy.in_harbor (θ := v.1) c rfl))
  obtain ⟨j, h⟩ := harbor.dock
  have i : Hol (fun v => v) S := .id
  let Φ := fun v => D.land b I.wing j (Z v) (cm v)
  have p : Hol Φ S := h.hol_land
    (((i.fst.apply D.p.tile).apply 0).pair i.snd)
    ((i.fst.apply D.p.mask).apply 0) small
  have hy' := (hy.station.uniform hy.wave b).hol (u.1, u.2.1, Φ u)
  have r := hy'.comp (i.fst.pair (i.snd.fst.pair p)) (fun v hv => by
    have hv' := High.mono hv (show D.k.w 400010 ≤ _ from by penfee [])
    exact hv'.fst.pair (hv'.snd.fst.pair
      (h.landing (maps hv) (((High.fst hv).apply D.p.mask).apply 0))))
  have c := (D.hol_hue I u.1).comp i.fst
    (fun _ hv => (High.fst hv).mono (by penfee []))
  refine (c.mul r).congr fun v hv => ?_
  exact (hy.at_land (h.wide (small hv)) (Tail.refl D v.1) rfl rfl).symm

/-! ## Physical derivatives -/

private theorem dx_zero {u : K4} (k : Fin 4)
    (h : ∀ᶠ v in nhdsZ u, y.slice a (θ, v) = 0) :
    (Sheet.dx k y).slice a (θ, u) = 0 :=
  let hd : HasDifZ (fun v => y.slice a (θ, v)) u (Pi.single k 1) 0 :=
    (HasDifZ.const 0).congr (h.mono fun _ eq => eq.symm)
  hd.difZ

private theorem lit_dx (hy : I.Lit D.r y) (k : Fin 4) : I.Lit D.r (Sheet.dx k y) := by
  cases I with
  | mask e =>
    intro a θ u hn
    by_contra hu
    apply hn
    apply dx_zero
    filter_upwards [disc_mem_nhdsZ (D.k.w 20001)] with v hv
    by_contra hv'
    exact hu (((D.spot a).mask_wide (High.pair hv mem_disc_self) e).mpr (hy _ _ _ hv'))
  | hard e i ℓ =>
    intro a θ u hn
    by_contra hu
    apply hn
    apply dx_zero
    filter_upwards [disc_mem_nhdsZ (D.k.w 400001)] with v hv
    by_contra hv'
    exact hu (((D.spot a).hard_wide (High.pair hv mem_disc_self) e i).mpr (hy _ _ _ hv'))

theorem set_self (D : Desk t σ β ρ s) (θ : Clk) :
    D.set θ (θ D.p.tile 0) (θ D.p.mask 0) = θ := by
  have ht : Clock.flat (θ D.p.tile 0) = θ D.p.tile :=
    funext fun _ => congrArg (θ D.p.tile) (Subsingleton.elim (α := Fin 1) ..)
  have hm : Clock.flat (θ D.p.mask 0) = θ D.p.mask :=
    funext fun _ => congrArg (θ D.p.mask) (Subsingleton.elim (α := Fin 1) ..)
  rw [set, ht, hm, Function.update_eq_self, Function.update_eq_self]

private theorem dif_set (D : Desk t σ β ρ s) (θ)
    {t m : Spot → K} {v} (ht : HasDifZ t x v 0) (hm : HasDifZ m x v 0) :
    HasDifZ (fun z => D.set θ (t z) (m z)) x v 0 := by
  rw [hasDifZ_pi_iff]
  intro i
  by_cases hi : i = D.p.tile
  · subst i
    simp only [D.set_tile]
    exact hasDifZ_pi_iff.mpr fun _ => ht
  by_cases hj : i = D.p.mask
  · subst i
    simp only [D.set_mask]
    exact hasDifZ_pi_iff.mpr fun _ => hm
  simp only [set, Function.update_of_ne hj, Function.update_of_ne hi]
  exact .const _

theorem Prism.dx_full (hy : D.Prism q d I y) (k : Fin 4) (a θ u) :
    (Sheet.dx k y).slice a (θ, u) = difZ (y a.1) (θ, a.2, u) (0, 0, Pi.single k 1) := by
  have g : HasDifZ (fun v => (θ, a.2, v)) u (Pi.single k 1) (0, 0, Pi.single k 1) :=
    (HasDifZ.const θ).pair ((HasDifZ.const a.2).pair .id)
  exact (g.comp ⟨_, (hy.uniform _).hol _⟩).difZ

theorem Prism.dx (hy : D.Prism q d I y) (k : Fin 4) :
    D.Prism q d I (Sheet.dx k y) := by
  refine ⟨hy.gate, lit_dx hy.lit _, _, hy.station.dx hy.wave k, ?_⟩
  intro a θ ψ x ht hw ho
  have hh := (D.spot a).hol ((D.spot a).face ho.face).lit
  let p := D.snap a
  let v := Copper.motion p I.wing x k
  have hd := D.furn.borne ho.face
  -- Move clocks to keep the stamps valid.
  let t0 := θ D.p.tile 0 - p.clkT I.wing x
  let m0 := θ D.p.mask 0 - p.clkM I.wing x
  let L := fun z => D.set θ (t0 + p.clkT I.wing z) (m0 + p.clkM I.wing z)
  have h0 : L x = θ := by
    dsimp only [L, t0, m0]
    rw [sub_add_cancel, sub_add_cancel, D.set_self]
  have hL : HasDifZ L x v 0 := by
    have t' := (HasDifZ.const t0).add ((hh.clkT.at_disc mem_disc_self).hasDifZ v)
    have m' := (HasDifZ.const m0).add ((hh.clkM.at_disc mem_disc_self).hasDifZ v)
    rw [zero_add, hd.tile] at t'
    rw [zero_add, hd.mask] at m'
    exact D.dif_set θ t' m'
  have hY : HasDifZ (fun z => y.slice a (L z, p.hit I.wing z)) x v
      ((Sheet.dx k y).slice a (θ, p.hit I.wing x)) := by
    have hit := (hh.hit.at_disc mem_disc_self).hasDifZ v
    rw [hd.hit] at hit
    rw [hy.dx_full, ← h0]
    have r := (hL.pair ((HasDifZ.const a.2).pair hit)).comp
      ⟨_, (hy.uniform a.1).hol _⟩
    exact r
  have hC := (HasDifZ.const (D.hue I θ)).mul
    (((hol_see (hy.station.uniform hy.wave) a ψ x).at_disc mem_disc_self).hasDifZ v)
  rw [zero_mul, zero_add] at hC
  refine hY.uniq (hC.congr ?_)
  filter_upwards [disc_mem_nhdsZ D.o.gear.b] with z hz
  have ht' : D.Tail (L z) ψ := (D.set_tail _ _ _).trans ht
  have hw' : D.Wild I.wing a (L z) z := by
    constructor
    · intro htiled
      simp only [L, D.set_tile, Clock.flat, p, add_sub_cancel_right]
      exact hw.tile htiled
    · simp only [L, D.set_mask, Clock.flat, p, add_sub_cancel_right]
      exact hw.mask
  have hc : D.hue I (L z) = D.hue I θ := hue_eq I (D.set_hard ..)
  exact hc ▸ (hy.on_face ht' hw' (((D.spot a).face_wide hz _).mp ho.face)).symm

/-! ## Mask calculus -/

variable (D)

def jog (θ : Clk) (τ : K) : Clk :=
  Function.update θ D.p.mask (θ D.p.mask + Clock.flat τ)

theorem jog_mask (θ τ) : D.jog θ τ D.p.mask 0 = θ D.p.mask 0 + τ := by
  rw [jog, Function.update_self]
  rfl

theorem jog_tile (θ τ) : D.jog θ τ D.p.tile = θ D.p.tile :=
  Function.update_of_ne D.p.mask_lt_tile.ne' ..

theorem jog_tail (θ τ) : D.Tail (D.jog θ τ) θ :=
  (Tail.refl D θ).update D.p.mask_lt_tile.le _

def maskAction : Pulse.Action t.key :=
  ⟨0, Function.update (0 : Clk) D.p.mask (Clock.flat 1)⟩

/-- Relative mask time reading. -/
def run (y : Sheets) (a : Cases β ρ) (θ : Clk) (u : K4) (τ : K) :=
  y.slice a (D.jog θ τ, u)

theorem mask_shift (τ) (θ : Clk) (v : ρ → K) (u : K4) :
    D.maskAction.shift τ (θ, v, u) = (D.jog θ τ, v, u) := by
  refine Prod.ext (funext fun i => funext fun j => ?_) rfl
  change θ i j + τ * Function.update (0 : Clk) D.p.mask (Clock.flat 1) i j =
    D.jog θ τ i j
  by_cases hi : i = D.p.mask
  · subst i
    simp [jog, Clock.flat]
  · simp [jog, Function.update_of_ne hi]

theorem mask_act (τ y b θ v u) :
    D.maskAction.act τ y b (θ, v, u) = D.run y (b, v) θ u τ := by
  rw [Pulse.Action.act, mask_shift, show D.maskAction.freq = 0 from rfl, zero_mul,
    KC.wave_zero, one_mul]
  rfl

variable {D}

namespace Prism

theorem run_timer (hy : D.Prism q d (.mask e) y)
    (ht : D.Tail θ ψ) (hw : D.Wild e a θ x) (hx : (D.snap a).face e x) :
    D.run y a θ ((D.snap a).hit e x) =
      fun τ => (D.clay e y).timer a ψ x (x.t + τ) := by
  funext τ
  have hw' : D.Wild e a (D.jog θ τ) (x.z, x.a, x.t + τ) := by
    constructor
    · rw [jog_tile]
      exact hw.tile
    · rw [jog_mask]
      change IntK (_ + _ - (_ + _ - _))
      rw [add_sub_right_comm x.t τ, add_sub_add_right_eq_sub]
      exact hw.mask
  have r := hy.stamp ((D.jog_tail θ τ).trans ht) hw' hx
  rw [hue, one_mul] at r
  exact r

theorem run_zero (hy : D.Prism q d (.mask e) y) {u}
    (hu : ¬(D.snap a).maskFoot e u (θ D.p.tile 0)) :
    D.run y a θ u = fun _ => 0 := by
  funext τ
  by_contra hn
  have r := hy.lit a (D.jog θ τ) u hn
  rw [D.jog_tile] at r
  exact hu r

theorem run_period (hy : D.Prism q d I y) (a θ u) : PeriodicZ (D.run y a θ u) := by
  intro τ δ hδ
  have h := hy.repeats a θ u (θ D.p.mask + Clock.flat τ) (Clock.flat δ)
    (Clock.cartInt_of_intK (cartInt_k.mp hδ))
  dsimp only at h
  rw [add_assoc] at h
  exact h

theorem run_mean_add (hy : D.Prism q d I y) (a θ u δ) :
    (Sheet.mean D.p.mask y).slice a (θ, u) = ∫ᶻ τ, D.run y a θ u (δ + τ) ∂unitZ := by
  let m := θ D.p.mask + Clock.flat δ
  let f := fun τ => Clocks.focus D.p.mask (y.slice a) θ (τ, u)
  have hf : Lifts f := by
    have h : Lifts (fun x : Clock (t.key D.p.mask) => x) := .id
    have r := (h.pair (.const (a.2, u))).post (lifts_focus (hy.good a.1) D.p.mask θ)
    exact r
  have tr := (unitZ_translate m (hy.repeats a θ u) hf).symm
  have hg : Lifts (fun τ => f (τ + m)) := by
    have h : Lifts (fun x : Clock (t.key D.p.mask) => x) := .id
    exact (h.add (.const m)).post hf
  let : Subsingleton (t.key D.p.mask) := inferInstanceAs (Subsingleton (Fin 1))
  refine (tr.trans (Clock.unitZ_flat 0 hg)).trans ?_
  apply congrArg (integralZ unitZ)
  funext τ
  rw [add_comm]
  unfold m
  rw [add_assoc]
  rfl

theorem run_mean (hy : D.Prism q d I y) (a θ u) :
    (Sheet.mean D.p.mask y).slice a (θ, u) = integralZ unitZ (D.run y a θ u) := by
  simpa only [zero_add] using hy.run_mean_add a θ u 0

theorem mean (hy : D.Prism q d (.mask e) y) :
    D.Prism q d (.mask e) (Sheet.mean D.p.mask y) := by
  refine ⟨hy.gate, ?_, _, (D.furn.mask hy.gate).mean hy.wave, ?_⟩
  · intro a θ u hn
    by_contra hu
    rw [hy.run_mean, hy.run_zero hu, integralZ_zero] at hn
    exact hn rfl
  · intro a θ ψ x ht hw hx
    rw [hue, one_mul, hy.run_mean_add _ _ _ (-x.t)]
    have r := hy.run_timer ht hw hx
    erw [r]
    simp only [add_neg_cancel_left]
    rfl

theorem signal (hy : D.Prism q d (.mask e) y) (ho : (Address.mask e).Only D.r y) :
    Pulse.Signal D.maskAction y where
  periodic := by
    rintro b ⟨θ, v, u⟩
    simp only [mask_act]
    exact hy.run_period _ _ _
  mean := by
    rintro b ⟨θ, v, u⟩
    simp only [mask_act]
    rw [← hy.run_mean]
    exact congrFun (ho b).mean_zero _

private theorem motion_rule (hy : D.Prism q d (.mask e) y)
    (L : (K → KC) → KC) (hl : L (fun _ => 0) = 0)
    (h : ∀ a θ u, y'.slice a (θ, u) = L (D.run y a θ u))
    (hf : D.c.wave q d (.mask e) f)
    (eq : ∀ a θ x, L (fun t => (D.clay e y).timer a θ x (x.t + t)) = f.see a θ x) :
    D.Prism q d (.mask e) y' := by
  refine ⟨hy.gate, ?_, _, hf, ?_⟩
  · intro a θ u hn
    by_contra hu
    rw [h, hy.run_zero hu, hl] at hn
    exact hn rfl
  · intro a θ ψ x ht hw hx
    rw [h, hue, one_mul]
    erw [hy.run_timer ht hw hx]
    exact eq ..

theorem gen (hy : D.Prism q d (.mask e) y) :
    D.Prism q d (.mask e) (D.maskAction.gen y) := by
  refine hy.motion_rule (fun f => difZ f 0 1) (HasDifZ.const 0).difZ ?_
    ((D.furn.mask hy.gate).tick hy.wave) ?_
  · rintro ⟨b, v⟩ θ u
    change difZ (fun t => D.maskAction.act t y b (θ, v, u)) 0 1 = _
    simp only [mask_act]
  · intro a θ x
    change difZ _ _ _ = difZ ((D.clay e y).timer a θ x) x.t 1
    refine difZ_congr_line ?_
    exact Filter.Eventually.of_forall fun t => by rw [zero_add]

theorem conv (hy : D.Prism q d (.mask e) y)
    {χ} (hunif : UniformZ D.o.U χ) (hs : ∀ z, χ z ≠ 0 → |z| ≤ 2) (m) :
    D.Prism q d (.mask e) (D.maskAction.conv χ m y) := by
  refine hy.motion_rule (fun f => ∫ᶻ t, χ t * f (m * t)) ?_ ?_
    ((D.furn.mask hy.gate).conv hy.wave hunif hs m) (fun _ _ _ => rfl)
  · simp only [mul_zero, integralZ_zero]
  · rintro ⟨b, v⟩ θ u
    change (∫ᶻ t, χ t * D.maskAction.act (m * t) y b (θ, v, u)) = _
    simp only [mask_act]

theorem turn (hy : D.Prism q d (.mask e) y) :
    D.Prism q d (.mask e) (D.r.turn y) := by
  let c := KC.I * 2 * (K.pi : KC)
  refine hy.motion_rule
    (fun f => c * ∫ᶻ t in (0:K)..1, ((t : KC) - 1/2) * f t) ?_ (fun _ _ _ => rfl)
    (hy.station.stable.smul c ((D.furn.mask hy.gate).pan hy.wave))
    (fun _ _ _ => rfl)
  simp

theorem only_turn [ChirpPair.CloudTheory] (hy : D.Prism q d (.mask e) y) :
    (Address.mask e).Only D.r (D.r.turn y) := by
  intro b
  let : Subsingleton (t.key D.p.mask) := inferInstanceAs (Subsingleton (Fin 1))
  exact Clocks.only_pan (0 : t.key D.p.mask) (hy.good b) (hy.free b)
    (fun θ z => hy.repeats (b, z.1) θ z.2)

end Prism

theorem rotate {r : ℝ} (hle : r ≤ D.o.U) :
    Pulse.Rotate D.maskAction r (D.Prism q d (.mask e)) where
  gen h := h.gen
  conv hy hu hs := hy.conv ⟨hu.lifts, fun x => (hu.hol x).mono (disc_anti hle)⟩
    (fun z hz => (hs z hz).le)

theorem Prism.floor (hy : D.Prism q d I y) : D.S.Foot I.wing y := by
  rintro b ⟨θ, v, u⟩ hn
  let c := ((D.snap (b, v)).wing I.wing).chart.pad u
  have h : High 0 (c - 1) := foot_pad (foot (a := (b, v)) hy.lit hn)
  have h' := (Stave.Bright.milli (x := 1/4) (by norm_num)).gt_high h.neg
  change 3/4 ≤ c
  linarith only [h']

theorem Prism.thermal (hy : D.Prism q d (.mask e) y)
    (hs : ∀ b, Clocks.Skip D.p.mask (y b)) :
    D.T q d y := by
  have eq : D.clay e y = mark D.r e * backdrop D.r e y := by
    unfold clay backdrop
    suffices (fun a θ x => y.slice a (D.unset e a θ x, (D.snap a).hit e x)) =
        (fun a θ x => y.slice a
          (Function.update θ D.p.tile (Clock.flat ((D.snap a).clkT e x)), (D.snap a).hit e x))
        by rw [this]
    funext a θ x
    dsimp only [unset, set, Sheet.slice]
    rw [hs]
    rw [Function.update_comm D.p.hard_lt_tile.ne]
    exact hy.free _ D.p.hard D.p.hard_lt_mask _ _ _
  apply (D.furn.mask hy.gate).thermal hy.good hy.wrap hy.floor
  rw [← eq]
  exact hy.wave

theorem Prism.split (hy : D.Prism q d (.mask e) y) :
    ∃ z, D.T q d z ∧ D.Prism q d (.mask e) (y - z) ∧ (Address.mask e).Only D.r (y - z) := by
  refine ⟨_, hy.mean.thermal (fun _ => Clocks.skip_mean _ _),
    (stable hy.gate).sub hy hy.mean, fun b => ?_⟩
  have h := Clocks.only_proj ((Address.mask e).axis D.r) (y b)
  rw [Clocks.proj, (hy.free b).before_eq] at h
  exact h

/-! ## Hard longitudinal speed -/

local notation "σw(" d "," n ")" => Key.w (Desk.k d) n

local notation "hardFee(" d ")" => (2 * σw(d, 400000) + σw(d, 200000))

def bass (D : Desk t σ β ρ s) (i : s.Lane) (ℓ : Label) : K :=
  momentA (counts (D.o.mill.paint i).wt ℓ.canon)

def tone (D : Desk t σ β ρ s) (i : s.Lane) (ℓ : Label) : K :=
  D.o.mill.n / D.o.mill.α ^ 2 * D.bass i ℓ / (2 * K.pi)

theorem fine (D : Desk t σ β ρ s) : D.o.mill.Fine D.k := D.sound.aligned.fine

private theorem low_bass (g : D.Gate q d (.hard e i ℓ)) :
    Low (D.k.w 160000) (D.bass i ℓ) := by
  have paint := D.fine.paint i
  obtain ⟨hne, heard⟩ := g.license
  cases hs : s.solo i
  · have tr := paint.txn hs
    by_cases hh : (D.o.mill.paint i).optic = true → ¬ℓ.canon.label.Half
    · exact (tr.long (by rw [ℓ.label_canon]; exact hne) hh).low.mono (by penfee [])
    · push Not at hh
      exact (tr.short hh.2 hh.1).low
  · obtain ⟨n, hn⟩ := heard.solo hs
    have h : n ≠ 0 := fun hz => hne (hn.trans (by rw [hz, Label.single_zero]))
    exact (paint.vertex ⟨0, n, h, hn⟩).low.mono (by penfee [])

private theorem exact_tau : ExactPrice 0 (2 * K.pi) := by
  have h := ExactPrice.real (show 2 * Real.pi ≠ 0 from by positivity)
  rw [map_mul, map_ofNat] at h
  exact h

private theorem exact_carr (D : Desk t σ β ρ s) :
    ExactPrice (-hardFee(D)) (D.o.mill.n / D.o.mill.α ^ 2) := by
  rw [neg_add_rev, ← sub_eq_add_neg]
  simpa only [Nat.cast_ofNat] using D.fine.dials.n.toExactPrice.div
    (D.fine.dials.α.toExactPrice.pow 2)

theorem low_tone (g : D.Gate q d (.hard e i ℓ)) :
    Low (-hardFee(D) + D.k.w 160000) (D.tone i ℓ) := by
  have h := (D.exact_carr.low.mul (low_bass g)).div exact_tau.price exact_tau.ne_zero
  rw [sub_zero] at h
  exact h

private theorem price_counts {u} {w : Weights K} (hw : Price u w) (c : Voice) :
    Price u (counts w c) := by
  refine price_pi_iff.mpr fun i => ?_
  simpa only [zero_add] using! (Price.intCast (c i)).mul (hw.apply i)

private theorem price_momentA {u} {w : Weights K} (hw : Price u w) :
    Price u (momentA w) :=
  Price.sum fun i _ => hw.apply i

private theorem price_momentA_sub {u} {w w' : Weights K} (hw : Price u (w - w')) (c : Voice) :
    Price u (momentA (counts w c) - momentA (counts w' c)) := by
  simpa only [momentA, counts, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    using price_momentA (price_counts hw c)

private theorem price_momentT {w : Weights K} {v : Velocity K}
    (hv : Price 0 v) (hw : Price 0 w) : Price 0 (momentT v w) := by
  refine price_pi_iff.mpr fun a => Price.sum fun i _ => ?_
  simpa only [zero_add] using (hw.apply i).mul ((hv.apply i).apply a)

private theorem price_momentL {w : Weights K} {v : Velocity K}
    (hv : Price 0 v) (hw : Price 0 w) : Price 0 (momentL v w) := by
  refine price_matrix_iff.mpr fun a b => ?_
  rw [momentL, Matrix.of_apply]
  refine Price.sum fun i _ => ?_
  simpa only [zero_add] using (hw.apply i).mul (((hv.apply i).apply a).mul ((hv.apply i).apply b))

private theorem dot_sub {p} {t v w : Fin 2 → K} (ht : Price 0 t) (hv : Price p (v - w)) :
    Price p (dotProduct t v - dotProduct t w) := by
  rw [← dotProduct_sub]
  refine Price.sum fun i _ => ?_
  simpa only [zero_add] using (ht.apply i).mul (hv.apply i)

private theorem contract_sub {p} {m n t : Mat K} (hm : Price p (m - n)) (ht : Price 0 t) :
    Price p (contract m t - contract n t) := by
  rw [contract, contract, ← Finset.sum_sub_distrib]
  refine Price.sum fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Price.sum fun j _ => ?_
  rw [← sub_mul]
  simpa only [add_zero, Matrix.sub_apply] using (hm.entry i j).mul (ht.entry i j)

private theorem phase_sub (n a u u' o α d d' c c' : K) :
    n * (a * (u' - o) / α ^ 2 + d' / α + c')
      - n * (a * (u - o) / α ^ 2 + d / α + c)
      = n / α ^ 2 * (a * (u' - u)) + n * ((d' - d) / α + (c' - c)) := by
  rw [← mul_sub, add_sub_add_comm, add_sub_add_comm (_ / α ^ 2),
    ← sub_div, ← mul_sub, sub_sub_sub_cancel_right, ← sub_div, add_assoc,
    mul_add, div_mul_eq_mul_div, mul_div_assoc n]

local notation "net(" d ")" => (hardFee(d) - σw(d, 180001))

private theorem chirp (D : Desk t σ β ρ s) {i ℓ} {a Δ lead c d : K}
    (ha : Price (D.k.w 199999) (a - D.bass i ℓ))
    (hu : Price net(D) Δ)
    (h : Price (hardFee(D) + D.k.w 180000) (Δ - lead))
    (hc : Price net(D) c) (hd : Price net(D) d) :
    High 0 (D.o.mill.n / D.o.mill.α ^ 2 * (a * Δ)
      + D.o.mill.n * (d / D.o.mill.α + c) - 2 * K.pi * D.tone i ℓ * lead) := by
  have hb : Price 0 (D.bass i ℓ) := price_momentA (price_counts (D.fine.paint i).wt _)
  have hp := D.exact_carr.price
  rw [tone, mul_div_cancel₀ _ exact_tau.ne_zero, add_sub_right_comm,
    mul_assoc _ _ lead, ← mul_sub, ← sub_add_sub_cancel (a * Δ) (D.bass i ℓ * Δ),
    ← sub_mul, ← mul_sub, mul_add, mul_add D.o.mill.n]
  have hn := D.fine.dials.n.price
  exact (((hp.mul (ha.mul hu)).high (by penfee [])).add
    ((hp.mul (hb.mul h)).high (by penfee []))).add
    (((hn.mul (hd.div D.fine.dials.α.low)).high (by penfee [])).add
      ((hn.mul hc).high (by penfee [])))

/-- Short variation of an active hard phase, in radians; subtract off
the longitudinal term computed with the *nominal* paint. -/
theorem phase_close (ℓ : Label)
    (hlive : (D.snap a).live e i x)
    (hx : x' ∈ disc (D.k.w 100080) x)
    (ht : (D.snap a).clkT e x' = (D.snap a).clkT e x)
    (hl : Price net(D) (x'.l - x.l))
    (hu : Price net(D) (((D.snap a).wing e).u x'.z x'.l - ((D.snap a).wing e).u x.z x.l))
    (hw : Price net(D) (((D.snap a).wing e).w x'.z x'.a - ((D.snap a).wing e).w x.z x.a))
    {lead} (he : Price (hardFee(D) + D.k.w 180000)
      ((((D.snap a).wing e).u x'.z x'.l - ((D.snap a).wing e).u x.z x.l) - lead)) :
    High 0 ((D.snap a).phase e i ℓ.canon x' - (D.snap a).phase e i ℓ.canon x
      - 2 * K.pi * D.tone i ℓ * lead) := by
  have sp := D.spot a
  have hit := (sp.face hlive.1).lit
  have near := (High.mono hx (show D.k.w 100000 ≤ _ from by penfee [])).snd
  have freeze := sp.freeze hit hlive.2 near.fst.fst near.snd
  have z := freeze.z0
  rw [ht, sub_self, mul_zero, sub_eq_zero] at z
  rw [(sp.charges e i x').expand, (sp.charges e i x).expand]
  rw [freeze.weights, z, freeze.l0, phase_sub, D.mill]
  have pay := sp.payment hit i
  have err := price_momentA_sub pay.weights_sub ℓ.canon
  rw [D.mill] at err
  have pw := price_counts pay.weights ℓ.canon
  have vel := (D.fine.paint i).t
  refine D.chirp err hu he (contract_sub hw (price_momentL vel pw))
    (dot_sub (price_momentT vel pw) ?_)
  refine price_pi_iff.mpr fun j => ?_
  rw [Pi.sub_apply, sub_sub_sub_cancel_right]
  exact hl.apply j.succ

/-! ## A short curve at which the mask aperture is active -/

theorem Easy.taylor {r s : ℝ} {f : K → K} {z} (h : Easy r f 0)
    (hz : z ∈ disc s 0) (hlt : r < s) :
    Price (2 * (s-r)) (f z - f 0 - difZ f 0 1 * z) := by
  let g := fun t => f t - f 0
  have gg : Hol g (disc r 0) := h.hol.sub (.const _)
  have gz : g 0 = 0 := sub_self _
  have gd : difZ g 0 (mon r) = mon r * difZ f 0 1 := by
    have ha := h.hol.at_disc mem_disc_self
    rw [← smul_eq_mul, ← ha.difZ_eq_smul]
    simpa only [sub_zero] using!
      ((ha.hasDifZ (mon r)).sub (HasDifZ.const (f 0))).difZ
  have pz : Price s z := by simpa using (High.price hz)
  have m := ExactPrice.mon r
  have p := (gg.line m.price).price_sub_sum_range
    (fun _ ht => h.diff (mapsTo_line_disc 0 m.price ht)) (sub_pos.mpr hlt) (pz.div m.low) 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero,
    pow_one, coeffZ_one, difZ_line, gd] at p
  simp only [Nat.cast_ofNat, zero_add, coeffZ_zero, zero_smul, gz, one_smul] at p
  rw [smul_eq_mul, div_mul_cancel₀ _ m.ne_zero, smul_eq_mul, ← mul_assoc,
    div_mul_cancel₀ _ m.ne_zero, mul_comm z] at p
  exact p

variable {g : K → K4} {δ : K}

def port (D : Desk t σ β ρ s) (a : Cases β ρ) (θ : Clk) (u : K4) : Port ρ :=
  (θ D.p.tile 0, a.2, u)

/-- Curve, through a mask pickup at the origin of the parameter. -/
structure Glide (D : Desk t σ β ρ s) (a : Cases β ρ) (θ : Clk)
    (e : Bool) (g : K → K4) where
  short : Easy (D.k.w 100) g 0
  j : Branch
  dock : D.Dock a.1 e j (D.port a θ (g 0))

theorem small_port (D : Desk t σ β ρ s) (a θ)
    (h : Easy (D.k.w 100) g 0) (hδ : δ ∈ disc (D.k.w 21000) 0) :
    D.port a θ (g δ) ∈ disc (D.k.w 20002) (D.port a θ (g 0)) :=
  High.pair mem_disc_self (High.pair mem_disc_self
    (High.mono (h.move hδ (by penfee [])) (by penfee [])))

namespace Glide

variable (G : Glide D a θ e g)

def loc (_G : Glide D a θ e g) (δ : K) := D.port a θ (g δ)
def spot (δ cm : K) := D.land a.1 e G.j (G.loc δ) cm
def cm (_G : Glide D a θ e g) := θ D.p.mask 0

def P (δ : K) := D.P a.1 e G.j (G.loc δ)
def U (δ : K) := D.U a.1 e G.j (G.loc δ)
def F (δ : K) := D.F a.1 e G.j (G.loc δ)
def W (δ : K) := D.W a.1 e G.j (G.loc δ)

/-- Optical velocity. -/
def vel := difZ G.U 0 1

theorem hol_loc : Hol G.loc (disc (D.k.w 21000) 0) :=
  (Hol.const _).pair ((Hol.const _).pair (G.short.hol.mono (disc_anti (by penfee []))))

theorem maps_loc : Set.MapsTo G.loc (disc (D.k.w 21000) 0)
    (disc (D.k.w 20001) (G.loc 0)) :=
  fun _ hδ => disc_anti (by penfee []) (D.small_port _ _ G.short hδ)

theorem at_dock (hδ : δ ∈ disc (D.k.w 21000) 0) :
    D.Dock a.1 e G.j (G.loc δ) :=
  G.dock.wide (G.maps_loc hδ)

theorem hol_spot {m : K → K} (hm : Hol m (disc (D.k.w 21000) 0)) :
    Hol (fun δ => G.spot δ (m δ)) (disc (D.k.w 21000) 0) :=
  G.dock.hol_land G.hol_loc hm G.maps_loc

private theorem easy {Y : Type} [Prices Y] [Arcs Y] [AddCommGroup Y] [Module K Y]
    [Cart Y] {f : Port ρ → Y} {r}
    (h : Easy r f (G.loc 0)) (hr : r ≤ D.k.w 20002) :
    Easy (D.k.w 21000) (fun δ => f (G.loc δ)) 0 :=
  have m : Set.MapsTo G.loc (disc (D.k.w 21000) 0) (disc r (G.loc 0)) :=
    fun _ hδ => disc_anti hr (D.small_port _ _ G.short hδ)
  ⟨h.hol.comp G.hol_loc m, fun hδ => h.diff (m hδ)⟩

theorem easy_P : Easy (D.k.w 21000) G.P 0 :=
  G.easy G.dock.easy_P (by penfee [])

theorem easy_U : Easy (D.k.w 21000) G.U 0 :=
  G.easy G.dock.easy_U (by penfee [])

theorem easy_F : Easy (D.k.w 21000) G.F 0 :=
  G.easy G.dock.easy_F (by penfee [])

theorem easy_W : Easy (D.k.w 21000) G.W 0 :=
  G.easy G.dock.easy_W le_rfl

theorem face : (D.snap a).face e (G.spot 0 G.cm) :=
  G.dock.face _

theorem tile (hδ : δ ∈ disc (D.k.w 21000) 0) (cm) :
    (D.snap a).clkT e (G.spot δ cm) = θ D.p.tile 0 :=
  (G.at_dock hδ).tile cm

theorem hit (hδ : δ ∈ disc (D.k.w 21000) 0) (cm) :
    (D.snap a).hit e (G.spot δ cm) = g δ :=
  (G.at_dock hδ).hit cm

open Filter

private theorem hol_u (D : Desk t σ β ρ s) (a e x) :
    HolAt (fun z : Spot => ((D.snap a).wing e).u z.z z.l) x := by
  have i : Hol (fun y => y) (disc D.o.gear.b x) := .id
  exact ⟨_, ((D.rich e a).smooth.u.hol x.z x.l).comp (i.fst.pair i.snd.fst.fst)
    (fun _ hy => ⟨(High.fst hy).mono D.offset, (High.snd hy).fst.fst⟩)⟩

theorem vel_eq {V} (hv : difZ g 0 1 = V (g 0)) :
    G.vel = ((D.snap a).wing e).speed V (D.snap a).nom (G.spot 0 G.cm).z (G.spot 0 G.cm).a := by
  have d := ((G.hol_spot (.const G.cm)).at_disc mem_disc_self).hasDifZ 1
  have sp := D.spot a
  have hh := sp.hol (sp.face G.face).lit
  have ht := d.comp (hh.clkT.at_disc mem_disc_self)
  have hx := d.comp (hh.hit.at_disc mem_disc_self)
  have ev := disc_mem_nhdsZ (x := (0 : K)) (D.k.w 21000)
  refine (d.comp (hol_u D a e _)).difZ.trans ((D.furn.borne G.face).u ?_ ?_)
  · exact ht.uniq ((HasDifZ.const (θ D.p.tile 0)).congr (by
      filter_upwards [ev] with _ hδ using (G.tile hδ _).symm))
  · have hx' := hx.congr (g := g) (by
      filter_upwards [ev] with _ hδ using G.hit hδ _)
    rw [G.hit mem_disc_self]
    exact hx'.difZ.symm.trans hv

local notation "maskFee(" d ")" => (2 * σw(d, 400000) - σw(d, 120000))
local notation "hardR(" d ")" => (hardFee(d) - σw(d, 180000))
local notation "maskR(" d ")" => (maskFee(d) - σw(d, 50000))

private theorem spot_near {cm} (hδ : δ ∈ disc (D.k.w 100090) 0)
    (hu : High (D.k.w 100080)
      ((cm - G.cm) + D.o.mill.ratio * (G.U δ - G.U 0))) :
    G.spot δ cm ∈ disc (D.k.w 100080) (G.spot 0 G.cm) := by
  have le : D.k.w 21000 ≤ D.k.w 100090 := by penfee []
  have hp := High.mono (G.easy_P.move hδ le) (show D.k.w 100080 ≤ _ from by penfee [])
  refine hp.fst.pair (hp.snd.pair ?_)
  change High _ ((cm + (D.o.mill.ratio * G.U δ + G.F δ)) -
    (G.cm + (D.o.mill.ratio * G.U 0 + G.F 0)))
  rw [add_sub_add_comm, add_sub_add_comm (_ * _), ← add_assoc, ← mul_sub]
  exact hu.add (High.mono (G.easy_F.move hδ le) (by penfee []))

def next (δ : K) := -(D.o.mill.ratio * G.vel * δ)

theorem near_mask (hδ : δ ∈ disc maskR(D) 0) :
    G.spot δ (G.cm + G.next δ) ∈ disc (D.k.w 100080) (G.spot 0 G.cm) := by
  refine G.spot_near (disc_anti (by penfee []) hδ) ?_
  rw [add_sub_cancel_left, add_comm, next, ← sub_eq_add_neg, mul_assoc _ _ δ, ← mul_sub]
  exact (D.exact_ratio.price.mul (G.easy_U.taylor hδ (by penfee []))).high (by penfee [])

theorem near_hard (hδ : δ ∈ disc hardR(D) 0) :
    G.spot δ G.cm ∈ disc (D.k.w 100080) (G.spot 0 G.cm) := by
  refine G.spot_near (disc_anti (by penfee []) hδ) ?_
  rw [sub_self, zero_add]
  exact (D.exact_ratio.price.mul_high (G.easy_U.move hδ (by penfee []))).mono (by penfee [])

/-! ## Demodulation along the curve -/

theorem mask (hy : D.Prism q d (.mask e) y) :
    Hol (fun δ => D.maskAction.act (-(D.o.mill.ratio * G.vel * δ)) y a.1 (θ, a.2, g δ))
      (disc maskR(D) 0) := by
  have le : D.k.w 21000 ≤ maskR(D) := by penfee []
  have ht : Hol (fun δ => G.cm + G.next δ) (disc (D.k.w 21000) 0) :=
    (Hol.const _).add (((Hol.const _).mul Hol.id).neg)
  have hp := (G.hol_spot ht).mono (disc_anti le)
  have h := (hol_see (hy.station.strip_uniform hy.wave) a θ (G.spot 0 G.cm)).comp hp
    (fun _ hδ => G.near_mask hδ)
  refine h.congr fun δ hδ => ?_
  have eq := hy.at_land (G.at_dock (disc_anti le hδ)) (D.jog_tail θ (G.next δ))
    (by rw [jog_tile]; rfl) (D.jog_mask ..)
  rw [hue, one_mul] at eq
  rw [mask_act]
  change _ / 1 = _
  rw [div_one]
  exact eq.symm

private def deltaPhase (i : s.Lane) (ℓ : Label) (δ : K) :=
  (D.snap a).phase e i ℓ.canon (G.spot δ G.cm) - 2 * K.pi * D.tone i ℓ * (G.vel * δ)

private theorem hol_chirp (hx : (D.snap a).live e i (G.spot 0 G.cm)) (ℓ) :
    Hol (fun δ => KC.phase (G.deltaPhase i ℓ δ)) (disc hardR(D) 0) := by
  have le : D.k.w 21000 < hardR(D) := by penfee []
  have hs := ((D.spot a).hol ((D.spot a).face G.face).lit).phase i ℓ.canon
  have hp := (G.hol_spot (.const G.cm)).mono (disc_anti le.le)
  have hφ := hs.comp hp (fun _ hδ => disc_anti (by penfee []) (G.near_hard hδ))
  have hd : Hol (G.deltaPhase i ℓ) (disc hardR(D) 0) :=
    hφ.sub ((Hol.const _).mul ((Hol.const _).mul Hol.id))
  refine (hol_phase ((D.snap a).phase e i ℓ.canon (G.spot 0 G.cm))).comp hd ?_
  intro δ hδ
  change High 0 (G.deltaPhase i ℓ δ - _)
  rw [deltaPhase, sub_right_comm]
  have net : net(D) ≤ hardR(D) - D.k.w 21000 := by penfee []
  refine phase_close ℓ hx (G.near_hard hδ)
    (by rw [G.tile (disc_anti le.le hδ), G.tile mem_disc_self])
    ((High.snd (G.easy_P.move hδ le.le)).fst.price.mono net)
    ((High.price (G.easy_U.move hδ le.le)).mono net)
    ((High.price (G.easy_W.move hδ le.le)).mono net)
    ((G.easy_U.taylor hδ le).mono (by penfee []))

theorem hard (hy : D.Prism q d (.hard e i ℓ) y) :
    Hol (fun δ =>
      (Pulse.Action.carrier t.key).act (-(D.tone i ℓ * G.vel * δ)) y a.1 (θ, a.2, g δ))
      (disc hardR(D) 0) := by
  let χ := D.hue (.hard e i ℓ) θ
  have le : D.k.w 21000 ≤ hardR(D) := by penfee []
  have rule (δ) (hδ : δ ∈ disc hardR(D) 0) :
      y a.1 (θ, a.2, g δ) = χ * (D.clay e y).see a θ (G.spot δ G.cm) :=
    hy.at_land (G.at_dock (disc_anti le hδ)) (Tail.refl D θ) rfl rfl
  simp only [Pulse.Action.act_carrier]
  by_cases hx : (D.snap a).live e i (G.spot 0 G.cm)
  case neg =>
    refine (Hol.const (0 : KC)).congr fun δ hδ => ?_
    have dead := mt ((D.spot a).live_wide (disc_anti (by penfee []) (G.near_hard hδ)) e i).mpr hx
    have zero : (D.clay e y).see a θ (G.spot δ G.cm) = 0 :=
      not_ne_iff.mp (mt (hy.station.lit hy.wave _ _ _) dead)
    rw [rule δ hδ, zero, mul_zero, mul_zero]
  have hp := (G.hol_spot (.const G.cm)).mono (disc_anti le)
  have h := (hol_see (hy.station.strip_uniform hy.wave) a θ (G.spot 0 G.cm)).comp hp
    (fun _ hδ => G.near_hard hδ)
  refine ((Hol.const χ).mul ((G.hol_chirp hx ℓ).mul h)).congr fun δ hδ => ?_
  rw [rule δ hδ]
  let rep := Copper.rep D.r (.hard e i ℓ) a (G.spot δ G.cm)
  have eq : KC.phase (G.deltaPhase i ℓ δ) = KC.wave (-(D.tone i ℓ * G.vel * δ)) * rep := by
    rw [deltaPhase, sub_eq_add_neg, add_comm, KC.phase_add, KC.wave, mul_neg,
      mul_assoc (2 * _), mul_assoc (D.tone i ℓ)]
    rfl
  change χ * (_ * ((D.clay e y).see a θ (G.spot δ G.cm) / rep)) = _
  rw [eq, mul_assoc _ rep, mul_div_cancel₀ _ (show rep ≠ 0 from rep_ne _ _ _ _), mul_left_comm]

end Glide

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.Helmet.Desk
