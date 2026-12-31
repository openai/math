module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.BLinkChief
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.BLinkCompilerGold
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Tile.Theory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.KHullTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.OFocusCore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BStaveReindex
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DSL.Chain

/-!
# Use of a pen

Interface for the certification of an ordinary pen. This covers
both raw, snapshot-level uses of the device (including recovery)
and insertion into the whole expanding score. Compare ADS bchirp,
breact.

Here:

* `Static`: certificate at a snapshot. For each pilot (axis + shifts),
  vacuum operator contraction (also localized) and microlocal
  security on an illuminated chamber. Along with the ordinary
  background conditions, we ask for a small 2-jet discrepancy on
  the working area. We give also the use for a value discrepancy
  under suitable width hypotheses.
* `Recovers` is for the return to physical equations: estimate an
  oscillatory density from its divergence.
* `Rig.Slow`, `Rig.Perk` and lemmas lay out the tile-only
  thermal layer and how this interacts with the construction of
  the fast grammar.
* `Rig.Peel` gives mode-reading rules for scalar fields in that
  grammar; `AxisShows` handles the optical multipliers.
* `Rig.Eligible`: conditions for pen insertion.
* `Rig.Bonus`: additional conclusions of insertion.
* `Theory`: contract for pens. Chief equipment may be used for
  snapshots or for insertion with these conditions and bonus.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open DSL ZoomCalc

section
variable [Zoom] {s : Staff}

/-! ## Snapshot-level certificate -/

/-- Symmetric, negative real part of determinant, regular (at some
width). -/
structure Background (g : MF) : Prop where
  symm (x) : (g x).IsSymm
  negative (x) : (g x).det.re < 0
  regular : ∃ w, UniformZ w g

/-- Vanishes at `x` at all shifts. -/
def Away {i : Type} (f : MP i) (x : K4) : Prop := ∀ h, f (h, x) = 0

section
variable {i : Type} [Finite i]

/-- Pilot certification. `read x y` permits accessing data at
`y` for the response at `x`. -/
structure Certified (k : Key) (p : Snap s K) (read : K4 → K4 → Prop)
    (a : Score.Pilot i) : Prop where
  ok {Λ} : Price (-k.w 0) Λ → a.OK Λ (k.w 900000) (k.w 0)
  contractsOn {Λ U} : Price (-k.w 0) Λ → Avg.Wide (k.w 0) U →
    (∀ x ∈ U, ∀ y, read x y → y ∈ U) →
    ∃ wt, a.ops.ContractsOn a.zone Λ U (k.w 900000) (k.w 0) wt
  local_op {f x} : a.zone.saneF f → Away f x → (∀ y, read x y → Away f y) →
    Away (a.ops.C f) x ∧ Away (a.ops.T f) x
  sane {y} : a.zone.saneY y → a.zone.saneF y
  supported {f x} : a.zone.saneF f → x ∉ p.area → Away f x
  gw {g} : a.zone.gw g ↔ p.Weather k g ∧ Background g
  linear (Ω) : Score.LinearOn (a.guard Ω) a.device Ω
  secures {g Ω} : a.zone.gw g → Avg.Wide (k.w 10) Ω → p.Illum k Ω →
    (a.guard Ω).Secures Ω (k.w 900000) (k.w 0) a.device (Score.Q g)

end

/-- Recovery estimate, given an exact fixed-point equation with the given
seed, strict admission of the source, symmetry of the source, and an
a priori bound. -/
def Recovers (k : Key) {i : Type} (a : Score.Pilot i) (U : Set K4)
    (t : ℝ) (seed : MP i) : Prop :=
  ∀ ⦃g y f⦄, a.zone.gw g → a.zone.saneY y → a.zone.saneF f → a.strict f →
    y = seed + a.ops.C y - a.ops.T f →
    (∀ z, (f z).IsSymm) → (∃ q, Raw.Above U q f) →
    Raw.Above U t (Raw.divergence g f) → Raw.Above U (t - k.w 900000) f

/-- Certification at a snapshot.
For recovery, we can use a much bigger range of seeds than in
the construction using the grammar. The recovery criterion doesn't
require closure under movement.

We also get support and playback laws:

* Hard and mask need a mask footprint to have activity;
  tile needs full sail flag.
* On an active nib's live footprint, the glyph on the page
  uses the specified program record, in the sense of `Matches`;
  off that footprint its base is zero. -/
structure Static (k : Key) (p : Snap s K) (d : Device s) : Prop where
  hard (ct cm) : Certified k p (p.Read ct) (d.hard ct cm)
  mask (ct) : Certified k p (p.Read ct) (d.mask ct)
  tile : Certified k p (fun _ _ => False) d.tile
  hard_away {ct cm f x} : (d.hard ct cm).zone.saneF f → ¬ p.maskFace x ct → Away f x
  mask_away {ct f x} : (d.mask ct).zone.saneF f → ¬ p.maskFace x ct → Away f x
  tile_away {f x} : d.tile.zone.saneF f → p.stave.sail.flag x ≠ 1 → Away f x
  hard_recovers {ct cm} {f : Fog s} {v u U t seed} :
    Avg.Wide (k.w 0) U → p.Periodic u → p.Periodic f.trial →
    (∀ x ∈ U, p.Pale (t + k.w 900000) u v x) →
    d.Well ct cm f v u seed → Recovers k (d.hard ct cm) U t seed
  mask_recovers (ct) {U} (t) : Avg.Wide (k.w 0) U → (∀ x ∈ U, p.Clean x) →
    Recovers k (d.mask ct) U t 0
  tile_recovers {U} (t) : Avg.Wide (k.w 0) U → Recovers k d.tile U t 0
  base {n : Nib s} : n.Active → ∀ ct cm h x, Price (-k.w 500000) (d.page ct cm h x n).base
  flare {n : Nib s} : n.Active → ∀ ct cm h x, Price 0 (d.page ct cm h x n).flare
  foot {n : Nib s} {ct cm h x} : n.Active → (d.page ct cm h x n).base ≠ 0 →
    p.hardFoot n.wing n.lane x ct cm
  record {n : Nib s} {ct cm x q} :
    n.Active → p.fit n.wing x ct cm q → p.live n.wing n.lane q →
    ∀ h, (d.page ct cm h x n).Matches (p.record n.wing n.lane q)

/-! ## Estimates for weather -/

section
variable {ρ : Type} [Finite ρ]
variable [ArcTheory]

namespace Prepared

variable {k : Key} {r : Stave.Gear} {m : Mill s K} {P : (ρ → K) → Snap s K}
  {mast : (ρ → K) → Mast}

omit [Finite ρ] [ArcTheory] in
theorem nominal_uniform (h : Prepared k r m P mast) (v) :
    UniformZ (k.w 0) (P v).nominal := by
  have h₁ := h.good.stave.nominal.mono' h.aligned.entry
  have h₂ : UniformZ (k.w 0) (P v).nom :=
    h₁.comp ((UniformZ.const v).pair .id) fun _ _ hy =>
      have h₃ : High (k.w 0) (v - v) := by rw [sub_self]; exact High.zero
      h₃.pair hy
  exact UniformZ.matrix fun i j => (h₂.entry i j).ofK

private theorem bright {f : (ρ → K) × K4 → K} {w : ℝ} (h : UniformZ w f)
    (hp : ∀ y, f y ∈ Set.Icc 0 1) {x y} (hx : Stave.Bright (f x))
    (hy : y ∈ disc w x) : Stave.Bright (f y) := by
  have h₁ : High 0 (f y - f x) :=
    h.mapsTo_disc (fun z => Price.one.of_le (hp z).1 (hp z).2) x hy
  obtain ⟨c, hc, hx⟩ := hx
  refine ⟨c/2, half_pos hc, ?_⟩
  have h₂ := h₁.abs_lt (ExactPrice.real (half_pos hc).ne').low
  have h₃ : 0 < K.real (c / 2) := by rw [← map_zero K.real]; exact K.real_strictMono (half_pos hc)
  rw [abs_of_pos h₃, abs_lt] at h₂
  rw [← add_halves c, map_add] at hx
  linarith only [hx, h₂.1]

theorem area (h : Prepared k r m P mast) :
    Avg.Wide (k.w 0) {y : (ρ → K) × K4 | y.2 ∈ (P y.1).area} := by
  intro x hx y hy
  have h₀ := disc_anti h.aligned.entry hy
  rcases hx with ⟨e, he⟩ | he
  · have hw := (h.good.stave.wing e).chart
    exact Or.inl ⟨e, bright hw.pad (fun z => (hw.legal z.1).pad z.2) he h₀⟩
  · exact Or.inr (bright h.good.stave.flag
      (fun z => (h.good.stave.legal z.1).sail.flag z.2) he h₀)

end Prepared

namespace Snap

variable {k : Key} {p : Snap s K}

omit [ArcTheory] in
theorem Ready.nominal_uniform (h : p.Ready k) : UniformZ (k.w 0) p.nominal := by
  rcases h with ⟨_, _, _, _, _, _, v, h, rfl⟩
  exact h.nominal_uniform v

theorem Ready.area (h : p.Ready k) : Avg.Wide (k.w 0) p.area := by
  rcases h with ⟨_, _, _, _, _, _, v, h, rfl⟩
  intro x hx y hy
  have h₁ : High (k.w 0) (v - v) := by rw [sub_self]; exact High.zero
  exact h.area (v, x) hx (show (v, y) ∈ disc (k.w 0) (v, x) from h₁.pair hy)

/-- Discrepancy control on a disc. -/
structure Close (r w : ℝ) (x : K4) (f g : MF) : Prop where
  left : Hol f (disc r x)
  right : Hol g (disc r x)
  price (y) : y ∈ disc r x → Price w (f y - g y)

theorem Close.derive {r w x} {f g : MF} (h : Close r w x f g) (i : Fin 4) :
    Close r (w - r) x (partialMetric i f) (partialMetric i g) where
  left := h.left.hol_difZ_const (.disc ..) _
  right := h.right.hol_difZ_const (.disc ..) _
  price y hy := by
    have hi : Price 0 (Pi.single i (1 : K) : K4) := by
      intro j
      rw [Pi.single_apply]
      split
      · exact Price.one
      · exact Price.zero
    have h₁ := (h.left.sub h.right).price_difZ_disc h.price hy hi
    have hf : HolAt f y := ⟨_, h.left.mono (disc_subset hy)⟩
    have hg : HolAt g y := ⟨_, h.right.mono (disc_subset hy)⟩
    rwa [add_zero, hf.difZ_sub hg] at h₁

theorem Accepts.weather {g : MF} (hg : p.Accepts k g) (h : p.Ready k)
    (hv : ∀ x ∈ p.area, Hol g (disc (k.w 600000) x)) :
    p.Weather k g := by
  have hm := k.mono (show 0 ≤ 600000 by decide)
  have c (x) (hx : x ∈ p.area) : Close (k.w 600000) (k.w 800000) x g p.nominal :=
    ⟨hv x hx, (h.nominal_uniform.mono' hm).hol x,
     fun y hy => hg y (h.area x hx (disc_anti hm hy))⟩
  have hmild : p.Mild (k.w 800000 - k.w 600000 - k.w 600000) g :=
    have hp : 0 ≤ k.w 600000 := (k.pos _).le
    { value := fun x hx => (hg x hx).mono ((sub_le_self _ hp).trans (sub_le_self _ hp))
      first := fun x hx i =>
        (((c x hx).derive i).price x mem_disc_self).mono (sub_le_self _ hp)
      second := fun x hx i j => (((c x hx).derive j).derive i).price x mem_disc_self }
  apply hmild.mono
  have hgap := k.gap 700000 800000 (by decide) (by decide)
  linarith only [hgap, k.pos 700000, k.mono (show 600000 ≤ 700000 by decide)]

theorem Weather.stable {w : ℝ} {g f : MF} (hg : p.Weather k g)
    (hw : k.w 999000 ≤ w)
    (u : UniformZ w g) (v : UniformZ w f) (h : Price (10^12 * w) (f - g)) :
    p.Weather k f := by
  have c (x) : Close w (10^12 * w) x f g :=
    ⟨v.hol x, u.hol x, fun y _ => h y⟩
  have hw₁ := (k.mono (show 700000 ≤ 999000 by decide)).trans hw
  have hw₂ := (k.pos _).trans_le hw₁
  have h₂ : k.w 700000 ≤ 10^12 * w - w - w := by linarith only [hw₁, hw₂]
  have h₁ := h₂.trans (sub_le_self _ hw₂.le)
  have h₀ := h₁.trans (sub_le_self _ hw₂.le)
  exact {
    value := fun x hx => ((c x).price _ mem_disc_self |>.mono h₀).sub_trans (hg.value x hx)
    first := fun x hx i =>
      (((c x).derive i).price x mem_disc_self |>.mono h₁).sub_trans (hg.first x hx i)
    second := fun x hx i j =>
      ((((c x).derive j).derive i).price x mem_disc_self |>.mono h₂).sub_trans (hg.second x hx i j)
  }

end Snap
end

section
variable {i : Type} [Finite i]
variable {k : Key} {p : Snap s K} {r : K4 → K4 → Prop}
variable {a : Score.Pilot i}

theorem Background.of_uniform {g : MF} {w : ℝ} (h : UniformZ w g)
    (b : ∀ x, Logic.Background w (g x)) :
    Background g :=
  ⟨fun x => (b x).symmetric, fun x => (b x).negative, _, h⟩

theorem Certified.safe [ArcTheory] (ha : Certified k p r a) {w : ℝ} {g : MF}
    (hw : k.w 999000 ≤ w)
    (hg : p.Weather k g) (u : UniformZ w g) (b : ∀ x, Logic.Background w (g x)) :
    a.Safe w g where
  gw := ha.gw.mpr ⟨hg, .of_uniform u b⟩
  robust v c h := ha.gw.mpr ⟨hg.stable hw u v h, .of_uniform v c⟩

theorem Certified.contracts (ha : Certified k p r a) {Λ : KC} (h : Price (-k.w 0) Λ) :
    a.ops.Contracts a.zone Λ (k.w 900000) (k.w 0) a.wt :=
  (ha.ok h).contracts

end

variable {t : Tune} {σ β ρ : Type}

section
variable {i : Type} [Finite i] {k : Key} {p : Snap s K} {a : Score.Pilot i}

theorem Certified.mono {r r'} (h : Certified k p r a) (hr : ∀ x y, r x y → r' x y) :
    Certified k p r' a where
  contractsOn h₁ h₂ h₃ := h.contractsOn h₁ h₂ fun x hx y hxy => h₃ x hx y (hr x y hxy)
  local_op hf hx hy := h.local_op hf hx fun y hxy => hy y (hr _ y hxy)
  __ := h

theorem Certified.ok_weaken {r} (h : Certified k p r a) {Λ w gain}
    (hp : Price (-k.w 0) Λ) (hw : k.w 900000 ≤ w)
    (pos : 0 < gain) (hg : gain ≤ k.w 0) :
    a.OK Λ w gain where
  contracts := (h.contracts hp).weaken hw hg pos
  __ := h.ok hp

theorem Static.pilot {d} (h : Static k p d) (a : t.Seat .pen) (j : Fin 3) (θ) :
    Certified k p (p.Read (θ a.tile 0)) (d.pilot a j θ) := by
  rcases show j = 0 ∨ j = 1 ∨ j = 2 by omega with rfl | rfl | rfl
  · exact h.hard _ _
  · exact h.mask _
  · exact h.tile.mono fun _ _ => False.elim

theorem Static.away {d} (h : Static k p d) {a : t.Seat .pen} {j : Fin 3} {θ f x}
    (hf : (d.pilot a j θ).zone.saneF f)
    (hm : ¬ p.maskFace x (θ a.tile 0)) (ht : p.stave.sail.flag x ≠ 1) : Away f x := by
  rcases show j = 0 ∨ j = 1 ∨ j = 2 by omega with rfl | rfl | rfl
  · exact h.hard_away (cm := θ a.mask 0) hf hm
  · exact h.mask_away hf hm
  · exact h.tile_away hf ht

theorem Snap.Ready.flag_untiled (h : p.Ready k) (ht : p.stave.tiled = false) (x) :
    p.stave.sail.flag x ≠ 1 := by
  rcases h with ⟨_, _, _, _, _, _, v, h, rfl⟩
  have hl := h.good.stave.legal v
  rw [(hl.sail.untiled (hl.tiled.symm.trans ht)).1]
  exact zero_ne_one

theorem Static.pilot_roll {d} (h : Static k p d) (a : t.Seat .pen) (j : Fin 3) (θ) :
    Certified k p p.Roll (d.pilot a j θ) :=
  (h.pilot a j θ).mono fun _ _ hr => ⟨_, hr⟩

end

section
open Score (Cases Reach)
variable {r : Rig t σ β ρ s} {o : Setup t σ β ρ s} {B : Score.Board t σ β ρ}
  {g : Cases β ρ → MF}

/-- At the head of a slow-side grammar meeting the width requirement,
acceptance gives weather and the metric has adequate global width. -/
theorem Rig.Accepts.forecast [ArcTheory] [Finite ρ] {J : B.Page} (ha : r.Accepts g)
    (sound : r.Sound o B)
    (j : B.At (Set.Iic r.seat.packet) J)
    (reach : Reach B.D r.room.entry r.room.area (J ⊤))
    (head : B.Head (B.read J) g) (b) :
    (r.snap b).Weather r.key (g b) ∧ UniformZ B.w (g b) := by
  have hz := (j.theory.sound 0).down.zero
  have maps {w x} {y} (hy : y ∈ disc w (x : K4)) :
      (0, b.2, y) ∈ disc w ((0 : Clocks t.key), b.2, x) :=
    have h₁ : High w ((0 : Clocks t.key) - 0) := by rw [sub_zero]; exact High.zero
    have h₂ : High w (b.2 - b.2) := by rw [sub_self]; exact High.zero
    h₁.pair (h₂.pair hy)
  constructor
  · apply (ha b).weather (sound.ready b)
    intro x hx
    have goal : Hol (g b) (disc r.room.entry x) := by
      refine hol_pi_iff.mpr fun i => hol_pi_iff.mpr fun k => ?_
      exact (reach hz (j.read_top hz (head.ok i k)) b 0 x hx).comp
        ((Hol.const 0).pair ((Hol.const b.2).pair .id)) (fun _ hy => maps hy)
    exact goal.mono (disc_anti (r.key.mono (by decide)))
  · refine UniformZ.matrix fun i k => ?_
    have h := j.vigil_read.uniform hz (head.ok i k) b.1
    exact h.comp ((UniformZ.const 0).pair ((UniformZ.const b.2).pair .id)) fun _ _ hy => maps hy

end

/-! ## Tile layer

A pen's insertion may be studied in two parts.

* First, given the slow page and some conditions particular to
  this pen (no optical assumptions here), we can make a thermal
  layer with the tile axis only. The tile calculation supplies a
  Fourier frame and further tools here.
* Then we make a layer with both hard and mask axes; its thermal
  part must agree with the one already made. Here we record grammar
  bonuses we wish to preserve in this process.
-/

namespace Rig
variable (r : Rig t σ β ρ s) (o : Setup t σ β ρ s) (B : Score.Board t σ β ρ)

def scene : Tile.Scene β ρ where
  gear := o.gear
  stave b v := (r.snap (b, v)).stave
  mast b v := o.mast (b, v)

abbrev heats (J : B.Page) : B.Page :=
  fun q => (r.scene o).heat r.seat (o.offset q) (J q)

abbrev Thermal (J : B.Page) := B.read (r.heats o B J)

-- For notation alongside scene etc.

def width (_r : Rig t σ β ρ s) (o : Setup t σ β ρ s) (B : Score.Board t σ β ρ)
    (d : MI σ) : ℝ :=
  o.offset (Ticket.fresh B.cap (B.count d))

structure Slow (J : B.Page) : Prop where
  sound : r.Sound o B
  ok : B.OK
  post : B.At (Set.Iic r.seat.packet) J
  holds : B.Holds o.book J
  reach : Score.Reach B.D r.room.entry r.room.area (J ⊤)

namespace Slow
variable {r o B} {J : B.Page}

theorem zero (h : r.Slow o B J) : 0 ∈ B.D := h.ok.hall.down.zero

theorem width_cap (h : r.Slow o B J) (d) : r.width o B d ≤ o.gear.cap :=
  h.sound.offset_high _

theorem width_le (h : r.Slow o B J) (d) : r.width o B d ≤ r.key.w 0 :=
  (h.width_cap d).trans (h.sound.aligned.valid.cap_le.trans h.sound.aligned.entry)

theorem air (h : r.Slow o B J) (f) (hf : o.air f) : (J 0).base f :=
  h.holds h.zero (h.sound.air hf)

theorem nominal (h : r.Slow o B J) (i j : Fin 4) :
    J 0 0 (fun b z => (r.snap (b, z.2.1)).nominal z.2.2 i j) :=
  h.air _ (h.sound.commission.stocked.nominal i j)

theorem earlier (h : r.Slow o B J) {c op}
    (h₁ : op ∈ B.earlier (Set.Iio r.seat.packet) c) :
    (r.scene o).Earlier (r.key.w 0) (J 0).base (fun b v => (r.snap (b, v)).nom) op := by
  obtain ⟨P, adm, h₂⟩ := h.sound.commission.earlier h₁.1 h₁.2
  obtain ⟨W, wok, w⟩ := adm.installed
  obtain ⟨H, hok, ha⟩ := adm.against
  exact ⟨P, h₂, adm.band.trans (h.sound.le_band.trans h.sound.commission.entry),
    adm.quality, ⟨W, wok, w.mono h.air⟩, H, hok, ha.mono h.air⟩

theorem opened (h : r.Slow o B J) {d q f} (hd : d ∈ B.D) (hf : J q d f) :
    (r.scene o).Opened (r.key.w 0) f := by
  intro b θ v x hx
  apply h.reach hd (h.post.theory.mono le_top hd hf) (b, v)
  rcases hx with hx | hx
  · have hm : Stave.Bright ((o.mast (b, v)).mark x) :=
      ⟨1/2, by norm_num, hx _ (by norm_num)⟩
    have e := ((h.sound.good b).mast.legal v).flag hm
    exact Or.inr ⟨1, zero_lt_one, (map_one K.real).le.trans e.ge⟩
  · exact Or.inl hx

variable [Finite ρ] [HullTheory]

theorem basis (h : r.Slow o B J) : BasisSet (J 0).base :=
  (h.post.theory.sound 0).basisSet fun _ => (h.post.vigil_at 0).uniform h.zero

theorem ready (h : r.Slow o B J) :
    (r.scene o).Ready (r.key.w 0) (J 0).base (fun b v => (r.snap (b, v)).nom) where
  basis := h.basis
  price := h.sound.aligned.entry
  gap := calc
    _ < 10 ^ 100 * r.key.w 0 := mul_lt_mul_of_pos_right (by norm_num) (r.key.pos 0)
    _ ≤ r.key.w 20000 := r.key.gap _ _ (by decide) (by decide)
    _ = _ := h.sound.aligned.pitch.symm
  valid := h.sound.aligned.valid
  stave b := (h.sound.good b).stave
  mast b := (h.sound.good b).mast
  stocked := h.sound.commission.stocked.mono h.air
  installed e := by
    obtain ⟨W, _, g⟩ := h.sound.commission.installed e
    exact ⟨o.band, W, g.mono h.air⟩

theorem input (h : r.Slow o B J) :
    (r.scene o).Input r.seat (r.key.w 0) B.D (B.earlier (Set.Iio r.seat.packet)) J
      o.offset (J 0).base (fun b v => (r.snap (b, v)).nom) where
  ready := h.ready
  earlier := h.earlier
  theory := {
    edge he hop := h.post.theory.edge he ⟨Set.Iio_subset_Iic_self hop.1, hop.2⟩
    sound := h.post.theory.sound
    mono := h.post.theory.mono }
  base := id
  opened := h.opened
  uniform := ⟨_, fun _ _ _ => (h.post.vigil_at _).uniform⟩
  mono := h.sound.offset_mono
  lower q := (add_nonneg h.sound.base_nonneg h.sound.aligned.valid.offset_nonneg).trans
    (h.sound.offset_low q)
  upper := h.sound.offset_high

variable [Tile.Theory]

theorem output (h : r.Slow o B J) :
    (r.scene o).Output r.seat (r.key.w 0) B.D (B.earlier (Set.Iio r.seat.packet)) J
      o.offset :=
  h.input.fire

theorem frame (h : r.Slow o B J) {d} (hd : d ∈ B.D) :
    (r.scene o).Frame r.seat (r.key.w 0) (r.width o B d) (B.read J d) :=
  h.output.frame _ hd

end Slow

/-- Bonuses of the insertion, slow side of the hard-mask pair:

* Fourier frame at the thermal layer fixed already by the post page.
* This layer is exactly what we recover from the full grammar.
* Footprint: shifts only act nontrivially on indicated regions.
* Twins property (`noPay` regime): locally identical pens on
  indistinguishable input pass on indistinguishability.

These bonuses are stated for counted grammars. -/
structure Perk (G J : B.Page) : Prop where
  frame {d} : d ∈ B.D → (r.scene o).Frame r.seat (r.key.w 0) (r.width o B d) (B.read J d)
  thermal {d f} : d ∈ B.D → (r.Thermal o B J d f ↔
    B.read G d f ∧ ∀ b, Clocks.Free (Set.Iio r.seat.tile) (f b))
  quiet {d f b v x} : d ∈ B.D → B.read G d f →
    (∀ e, ((r.snap (b, v)).stave.wing e).chart.pad x < 1/4) → ∀ θ,
    (∀ h, f b (Function.update θ r.seat.hard h, v, x) = f b (θ, v, x)) ∧
    (∀ c, f b (Function.update θ r.seat.mask c, v, x) = f b (θ, v, x))
  calm {d f b v x} : d ∈ B.D → B.read G d f →
    ¬(o.mast (b, v)).Afloat x →
    ∀ θ c, f b (Function.update θ r.seat.tile c, v, x) = f b (θ, v, x)
  agree {a b x d} : o.noPay → r.veil = 0 → (r.snap a).Twin (r.snap b) x →
    ((o.mast a).Afloat x → (o.mast b).Afloat x →
      ∀ k, o.gear.Freq k → (o.mast a).tile k x = (o.mast b).tile k x) →
    d ∈ B.D → Agree (B.read J d) a b x → Agree (B.read G d) a b x

end Rig

/-! ## Peeling -/

namespace Snap
variable (k : Key) (p : Snap s K)

/-- Passes all peels (hard frequency `h`), as a function of mask clock. -/
structure HReads (ct : K) (h : Label) (f : K → K4 → KC) : Prop where
  periodic : PeriodicZ f
  peel (e i) : s.Takes i h → p.HPeel k e i h ct f

/-- Passes all mask field peels. -/
structure MReads (ct : K) (f : K → K4 → KC) : Prop where
  periodic : PeriodicZ f
  peel (e) : p.MPeel k e ct f

theorem HReads.soft {k : Key} {p : Snap s K} {ct h f} (hf : p.HReads k ct h f) (cm) :
    p.HSoft k ct cm h (f cm) :=
  ⟨_, hf.periodic, rfl, hf.peel⟩

end Snap

namespace Rig
variable (r : Rig t σ β ρ s) (B : Score.Board t σ β ρ)

/-- Hard mode as a function of mask clock and position. -/
def listens (Y : Sheet β t.key ρ) (b : Score.Cases β ρ) (θ : Clocks t.key)
    (h : Label) (cm : K) : K4 → KC :=
  Clock.mode (Clocks.focus r.seat.hard (Y.slice b)
    (Function.update θ r.seat.mask (fun _ => cm))) h.band

/-- Peel bonus: as appropriate by first frequency, all members
of the grammar enjoy peeling softness. -/
structure Peel (G : B.Page) : Prop where
  hard {d Y} : d ∈ B.D → B.read G d Y → (∀ b, Clocks.Only r.seat.hard (Y b)) →
    ∀ b (θ : Clocks t.key) h,
    (r.snap b).HReads r.key (θ r.seat.tile 0) h (r.listens Y b θ h)
  period {d Y} : d ∈ B.D → B.read G d Y → (∀ b, Clocks.Only r.seat.hard (Y b)) →
    ∀ b θ, Clock.Periodic (Clocks.focus r.seat.mask (Y.slice b) θ)
  mask {d Y} : d ∈ B.D → B.read G d Y → (∀ b, Clocks.Only r.seat.mask (Y b)) →
    ∀ b (θ : Clocks t.key),
    (r.snap b).MReads r.key (θ r.seat.tile 0)
      (fun c x => Clocks.focus r.seat.mask (Y.slice b) θ (fun _ => c, x))
  soft {d Y} : d ∈ B.D → B.read G d Y → (∀ b, Clocks.Only r.seat.mask (Y b)) →
    ∀ b (θ : Clocks t.key) (j : Clock (Fin 1)), CartInt j →
    (r.snap b).MSoft r.key (θ r.seat.tile 0) (j 0)
      (Clock.mode (Clocks.focus r.seat.mask (Y.slice b) θ) j)

theorem listens_here (Y : Sheet β t.key ρ) (b) (θ : Clocks t.key) (h) :
    r.listens Y b θ h (θ r.seat.mask 0) =
      Clock.mode (Clocks.focus r.seat.hard (Y.slice b) θ) h.band := by
  unfold listens
  have he : (fun _ : t.key r.seat.mask => θ r.seat.mask 0) = θ r.seat.mask :=
    funext fun i => congrArg (θ r.seat.mask) (show (0 : Fin 1) = i from Subsingleton.elim _ _)
  rw [he, Function.update_eq_self]

theorem Peel.hard_soft {r : Rig t σ β ρ s} {B : Score.Board t σ β ρ} {G : B.Page}
    (hp : r.Peel B G) {d Y} (hd : d ∈ B.D) (hy : B.read G d Y)
    (ho : ∀ b, Clocks.Only r.seat.hard (Y b)) (b) (θ : Clocks t.key) (h : Label) :
    (r.snap b).HSoft r.key (θ r.seat.tile 0) (θ r.seat.mask 0) h
      (Clock.mode (Clocks.focus r.seat.hard (Y.slice b) θ) h.band) := by
  rw [← listens_here]
  exact (hp.hard hd hy ho b θ h).soft _

end Rig

/-! ## Visibility with actual filters

Along with exposure, we record that the foci use exactly the
filters in the pen. Thus, if needed, we can read off the tint
property for any stable foci with these filters.
-/

open Score (Cases)

namespace Focus

def filter {i : Type} [Finite i] (f : Focus i) : FilterData i where
  μ := f.μ
  fine := f.plan.Fine

def Stable (a : t.Note) (f : Cases β ρ → Clocks t.key → Focus (t.key a)) : Prop :=
  ∀ b θ θ', (∀ c, a < c → θ c = θ' c) → f b θ = f b θ'

theorem Tint.transfer {D : Set (MI σ)} {G : Score.Gr t σ β ρ} {a : t.Note} {f f'}
    (h : Tint D G a f) (stable : Stable a f')
    (eq : ∀ b θ, (f' b θ).filter = (f b θ).filter) :
    Tint D G a f' := by
  have hμ (b θ) : (f' b θ).μ = (f b θ).μ := congrArg FilterData.μ (eq b θ)
  have hf (b θ) : (f' b θ).plan.Fine = (f b θ).plan.Fine := congrArg FilterData.fine (eq b θ)
  exact {
    stable := stable
    lifts b e := by simp only [hμ]; exact h.lifts b e
    fine hd hy ho b θ := by rw [hf]; exact h.fine hd hy ho b θ
    paint hd hy ho e := by simp only [hμ]; exact h.paint hd hy ho e }

end Focus

def AxisShows (k : Key) (p : Cases β ρ → Snap s K) (kind : Which)
    (ct : Clocks t.key → K) (D : Set (MI σ)) (G : Score.Gr t σ β ρ) (a : t.Note)
    (pilot : Cases β ρ → Clocks t.key → Score.Pilot (t.key a))
    (filter : Cases β ρ → Clocks t.key → FilterData (t.key a)) : Prop :=
  ∃ f, Focus.Tint D G a f ∧ ∀ b θ, (f b θ).Align k (p b) kind (ct θ) ∧
    (pilot b θ).device = (f b θ).device k (p b) kind ∧
    (pilot b θ).guard = (f b θ).guard k (p b) kind ∧
    (f b θ).filter = filter b θ

namespace AxisShows
variable {k : Key} {p : Cases β ρ → Snap s K} {kind : Which}
  {ct : Clocks t.key → K} {D : Set (MI σ)} {G : Score.Gr t σ β ρ} {a : t.Note}

theorem visible {l d} (h : AxisShows k p kind ct D G a l d) :
    AxisVisible k p kind ct D G a l := by
  obtain ⟨f, t, h⟩ := h
  exact ⟨f, t, fun b θ => ⟨(h b θ).1, (h b θ).2.1, (h b θ).2.2.1⟩⟩

theorem tint {l d f} (h : AxisShows k p kind ct D G a l d) (stable : Focus.Stable a f)
    (eq : ∀ b θ, (f b θ).filter = d b θ) :
    Focus.Tint D G a f := by
  obtain ⟨g, t, h⟩ := h
  exact t.transfer stable fun b θ => (eq b θ).trans (h b θ).2.2.2.symm

end AxisShows

/-! ## The bonus for pen insertion -/

namespace Rig
variable [Chief]
variable (r : Rig t σ β ρ s) (o : Setup t σ β ρ s) (B : Score.Board t σ β ρ)

/-- Full insertion bonus. -/
structure Bonus (G J : B.Page) : Prop extends r.Perk o B G J where
  peel : r.Peel B G
  shows_hard : AxisShows r.key r.snap .hard (fun θ => θ r.seat.tile 0)
    B.D (B.read G) r.seat.hard (r.pilot 0)
    (fun b θ => (r.device b).hardFilter (θ r.seat.tile 0) (θ r.seat.mask 0))
  shows_mask : AxisShows r.key r.snap .mask (fun θ => θ r.seat.tile 0)
    B.D (B.read G) r.seat.mask (r.pilot 1)
    (fun b θ => (r.device b).maskFilter (θ r.seat.tile 0))
  shows_tile : AxisShows r.key r.snap .tile (fun _ => 0)
    B.D (B.read G) r.seat.tile (r.pilot 2)
    (fun b _ => (r.device b).tileFilter)

namespace Bonus
variable {r o B} {G J : B.Page}

theorem hard (h : r.Bonus o B G J) :
    AxisVisible r.key r.snap .hard (fun θ => θ r.seat.tile 0)
      B.D (B.read G) r.seat.hard (r.pilot 0) :=
  h.shows_hard.visible

theorem hard_tint (h : r.Bonus o B G J) {f} (stable : Focus.Stable r.seat.hard f)
    (eq : ∀ b θ, (f b θ).filter =
      (r.device b).hardFilter (θ r.seat.tile 0) (θ r.seat.mask 0)) :
    Focus.Tint B.D (B.read G) r.seat.hard f :=
  h.shows_hard.tint stable eq

theorem mask (h : r.Bonus o B G J) :
    AxisVisible r.key r.snap .mask (fun θ => θ r.seat.tile 0)
      B.D (B.read G) r.seat.mask (r.pilot 1) :=
  h.shows_mask.visible

theorem mask_tint (h : r.Bonus o B G J) {f} (stable : Focus.Stable r.seat.mask f)
    (eq : ∀ b θ, (f b θ).filter =
      (r.device b).maskFilter (θ r.seat.tile 0)) :
    Focus.Tint B.D (B.read G) r.seat.mask f :=
  h.shows_mask.tint stable eq

theorem tile (h : r.Bonus o B G J) :
    AxisVisible r.key r.snap .tile (fun _ => 0)
      B.D (B.read G) r.seat.tile (r.pilot 2) :=
  h.shows_tile.visible

theorem tile_tint (h : r.Bonus o B G J) {f} (stable : Focus.Stable r.seat.tile f)
    (eq : ∀ b θ, (f b θ).filter =
      (r.device b).tileFilter) :
    Focus.Tint B.D (B.read G) r.seat.tile f :=
  h.shows_tile.tint stable eq

theorem visible (h : r.Bonus o B G J) (i : Fin 3) :
    ∃ kind ct, AxisVisible r.key r.snap kind ct B.D (B.read G) (r.seat.note i) (r.pilot i) := by
  rcases show i = 0 ∨ i = 1 ∨ i = 2 by omega with rfl | rfl | rfl
  · exact ⟨_, _, h.hard⟩
  · exact ⟨_, _, h.mask⟩
  · exact ⟨_, _, h.tile⟩

end Bonus
end Rig

/-! ## Making engines -/

namespace AxisVisible

section
variable {k : Key} {p : Cases β ρ → Snap s K} {kind : Which}
  {ct : Clocks t.key → K} {D : Set (MI σ)} {G : Score.Gr t σ β ρ} {a : t.Note}

theorem cut {l} (h : AxisVisible k p kind ct D G a l) (b θ) :
    (l b θ).device.χ = (p b).cut kind := by
  obtain ⟨_, _, hp⟩ := h
  exact congrArg Avg.Device.χ (hp b θ).2.1

theorem traceM {l} (h : AxisVisible k p kind ct D G a l) (b θ) :
    (l b θ).device.M = (p b).traceM kind := by
  obtain ⟨_, _, hp⟩ := h
  exact congrArg Avg.Device.M (hp b θ).2.1

end

theorem optical [Finite σ] [Finite ρ] [FocusTheory]
    {H : Score.Hall σ β ρ}
    {k : Key} {p : Cases β ρ → Snap s K} {kind ct}
    {G : Score.Gr t σ β ρ} {a : t.Note} {l : Score.Line σ β ρ a}
    {g : Cases β ρ → MF}
    (vis : AxisVisible k p kind ct H.D G a l.pilot)
    (ok : H.OK) (ow : k.w 900000 ≤ H.ow) (gain : H.gain ≤ k.w 0)
    (stock : Focus.Stock H.D G a p) (aura : Aura k p H.ether H.Ω)
    (weather : ∀ b, (p b).Weather k (g b))
    (bg : ∀ b, Background (g b)) :
    l.Optical H G g := by
  obtain ⟨f, tint, matches_⟩ := vis
  have d : l.dev = (fun b θ => (f b θ).device k (p b) kind) :=
    funext fun b => funext fun θ => (matches_ b θ).2.1
  have m : l.guard H = (fun b θ => (f b θ).guard k (p b) kind (H.Ω b)) :=
    funext fun b => funext fun θ => congrFun (matches_ b θ).2.2 _
  unfold Score.Line.Optical
  rw [d, m]
  exact FocusTheory.axis ow ok.pos gain stock ok.fluid aura tint
    (fun b θ => ⟨_, (matches_ b θ).1⟩) weather (fun b => (bg b).symm)
    (fun b => (bg b).regular)

end AxisVisible

namespace Rig
variable (r : Rig t σ β ρ s) (o : Setup t σ β ρ s) (B : Score.Board t σ β ρ)

/-- Conditions to use pen insertion. -/
structure Eligible : Prop where
  sound : r.Sound o B
  w : r.key.w 999000 ≤ B.w
  ow : r.key.w 999000 ≤ B.ow
  gain : B.gain ≤ r.key.w 0
  lambda (b) : Price (-r.key.w 0) (B.Λ b)
  aura : Aura r.key r.snap B.ether B.Ω

variable {r o B} {G J : B.Page}

theorem Eligible.room_ok (h : r.Eligible o B) : B.RoomOK r.room :=
  ⟨h.w, Or.inl h.ow⟩

theorem Slow.stock (h : r.Slow o B J) (fast : B.At (Set.Iio r.seat.packet) G)
    (step : B.Step r.seat.packet r.room G J) (i : Fin 3) :
    Focus.Stock B.D (B.read G) (r.seat.note i) r.snap where
  zero_mem := h.zero
  one := (fast.stage h.ok).sound.one
  sub hd := ((fast.stage h.ok).sound.stable hd).sub
  before := step.link.before (isLowerSet_Iio _) (r.seat.packet.pre_note i)
    (Set.Iio_subset_Iic_self.trans (r.seat.packet.note_post i))
  mean := step.link.before (isLowerSet_Iic _)
    ((r.seat.packet.pre_note i).trans Set.Iio_subset_Iic_self) (r.seat.packet.note_post i)
  nominal i j := fast.floor_read h.zero (step.lift h.zero (h.nominal i j))
  broad := fast.vigil_read.broad

namespace Eligible
variable [Finite σ] [Finite ρ] [Chief] [FocusTheory] [ArcTheory]

theorem fit (h : r.Eligible o B) (sta : ∀ b, Static r.key (r.snap b) (r.device b))
    (slow : r.Slow o B J) (fast : B.At (Set.Iio r.seat.packet) G)
    (step : B.Step r.seat.packet r.room G J)
    (bonus : r.Bonus o B G J)
    (close : ∀ i, (r.line o B.D i).Closure B.toHall (B.read G)) :
    (r.line o B.D).Fit B.toHall (B.read G) (B.read J) := by
  have fee := r.key.mono (show 900000 ≤ 999000 by decide)
  intro i
  have cert (b θ) := (sta b).pilot_roll r.seat i θ
  obtain ⟨kind, ct, vis⟩ := bonus.visible i
  refine {
    stable := r.pilot_stable i
    ok := fun b θ => (cert b θ).ok_weaken (h.lambda b) (fee.trans h.w) slow.ok.hall.pos h.gain
    linear := fun b θ => (cert b θ).linear _
    closure := close i
    safe := ?_
    optical := ?_ }
  · intro g hd acc b θ
    obtain ⟨weather, u⟩ := Accepts.forecast acc h.sound slow.post slow.reach hd b
    exact (cert b θ).safe h.w weather u (hd.vac b)
  · intro g hd acc
    have fore := Accepts.forecast acc h.sound slow.post slow.reach hd
    exact AxisVisible.optical vis slow.ok.hall (fee.trans h.ow) h.gain (slow.stock fast step i)
      h.aura (fun b => (fore b).1) (fun b => .of_uniform (fore b).2 (hd.vac b))

/-- For the construction of engines it suffices to preserve the bonus
and obtain vacuum closure (along with the step and theory).
The bonus includes axis visibility, so the focus theorem has taken
care of optical closure. -/
theorem build_engine (h : r.Eligible o B) (sta : ∀ b, Static r.key (r.snap b) (r.device b))
    (make : ∀ J, r.Slow o B J →
      ∃ G, B.Theory (Set.Iio r.seat.packet) G ∧ B.Step r.seat.packet r.room G J ∧
        r.Bonus o B G J ∧ ∀ i, (r.line o B.D i).Closure B.toHall (B.read G)) :
    B.Engine (r.line o B.D) r.room o.book (r.Bonus o B) := by
  intro ok room J post holds reach
  have slow : r.Slow o B J := ⟨h.sound, ok, post, holds, reach⟩
  obtain ⟨G, theory, step, bonus, close⟩ := make J slow
  have fast := step.faster room post theory
  exact ⟨G, fast, step, h.fit sta slow fast step bonus close, bonus⟩

end Eligible
end Rig
end

/-! ## Contract -/

/-- Snapshot and insertion certification of pens. -/
class Theory [Chief] : Prop where
  static [Zoom] {s : Staff} {k : Key} {p : Snap s K} :
    p.Ready k → Static k p (p.device k)
  engine [Zoom] {t : Tune} {σ β ρ : Type} [Finite σ] [Finite ρ] {s : Staff}
      {r : Rig t σ β ρ s} {o B} :
    r.Eligible o B → B.Engine (r.line o B.D) r.room o.book (r.Bonus o B)

namespace Snap.Ready
export Pen.Theory (static)
end Snap.Ready

namespace Rig.Eligible
export Pen.Theory (engine)
end Rig.Eligible

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen
