module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pod.PrismShape
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysBookTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft.Fabric
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldSleeve
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair

/-!
# Prism geometry

Pitch belt and gap geometry. Connects the Catalog bands (`Cane`)
to those for the linear soft station problem, and proves geographic
facts for the Prism solver.

Also handles the pilot-stage estimates via comparison with
the center and with the plane (near the pitch belt). These
small-loss estimates are needed right through the graded
recursion. We derive the precise estimates on the effective
temporal offsets and show the apertures pass back and forth by
modulation. Finally we give the technical reduction of the cast
law to its local branches, to be proved next.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pod.Prism

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped ZoomCalc.Tablet ComplexConjugate FastAdd Matrix

-- Common context retained across the internal lemmas

set_option linter.unusedSectionVars false

variable [Zoom] [Request] [Design] [Forecast]
variable {s : Stage} {b : Book}

structure View (s : Stage) (b : Book) : Prop where
  stage : s.Valid
  book : b.Valid s

theorem Valid.view {π : Prism s b} (v : π.Valid) : View s b :=
  ⟨v.stage, v.book⟩

variable [ArcTheory] [ElemTheory] [IntegrationTheory] [PlaneTheory]
  [BookTheory] [BarkTheory]

namespace View

variable (g : View s b)
include g

theorem laws : b.Laws s := g.book.laws g.stage
theorem bark : b.Bark s := g.book.bark g.stage

/-! ## Core and gap -/

theorem core_disc {X} (h : X ∈ Soft.core s) : disc s.bandR X ⊆ Soft.core s := by
  rw [Soft.core_eq] at *
  exact (disc_anti (by eprice [s.weight_pos])).trans (Soft.bank_disc h)

theorem gap_disc {r} (hr : r ≤ 10 * s.w) {X} (h : X ∈ Soft.gap s r) :
    disc s.bandR X ⊆ Soft.gap s r := by
  rw [Soft.gap_eq] at *
  refine (disc_anti ?_).trans (Soft.bank_disc h)
  apply sub_le_iff_le_add.mpr
  exact (mul_le_mul_of_nonneg_left hr s.weight_pos.le).trans (by eprice [s.weight_pos])

theorem lane_price {X} (h : |Soft.lane s X| ≤ 6) :
    Price 0 (Soft.lane s X) :=
  have h' : Price 0 (6 : K) := .natCast _
  h'.of_abs_le (h.trans (le_abs_self _))

theorem core_lane {X} (h : |Soft.lane s X| ≤ 6) : X ∈ Soft.core s :=
  Soft.core_of_price ((Soft.price_lane g.stage).mp (g.lane_price h))

theorem core_garth {X} (h : X ∈ Soft.core s) : X 2 ∈ s.garth :=
  show X ∈ Soft.gap s (0.1 * s.w) from Soft.core_subset_gap (by eprice []) h

theorem stored {r} (hr : 0.1 * s.w ≤ r) {A : Type} [Zero A] {f : K4 → A}
    (hs : Function.support f ⊆ Soft.gap s r) :
    s.Stored f :=
  fun X hn => Soft.gap_anti hr (hs (show X ∈ Function.support f from hn))

variable {m : Ink b.Wave} {δ : K} {i : Beat}

theorem tine {f : MF} (hl : Live s b m i) (hd : s.seed (s.sound i))
    (hf : b.Cane s m (s.sound i) f) (sym : SymF f) (stored : s.Stored f) :
    Tine s b m i f := by
  refine ⟨hf, sym, UniformZ.matrix (fun a c => ?_), fun _ => hl⟩
  refine (g.bark.uniform (g.bark.matrix.mp hf a c) hd hl.ink ?_).mono' (by eprice [s.weight_pos])
  intro X h
  apply stored
  intro he
  exact h (congrArg (fun M => M a c) he)

/-! ## Soft bands -/

variable {k : Beat} {f : MF}

/-- Soft apertures in the mixed-band condition. -/
def Petal (s : Stage) (b : Book) (h : MF) : Prop :=
  ∀ d u, d ∈ s.garth → s.Rad (b.sites s) d u → Soft.Fine s h d u

theorem band (label : b.tine s m δ = Soft.lab s k)
    (hf : b.Cane s m δ f) (st : s.Stored f) :
    Soft.Band s k f := by
  have lit := hf.toLit
  rw [label] at lit
  have h := g.bark.stage.full lit st
  exact ⟨h.1, fun d => h.2 (Soft.lab_q ..) d _ (g.bark.stage.wide ..)⟩

theorem petal (label : b.tine s m δ = Soft.lab s k)
    (hf : b.Cane s m δ f) : Petal s b f :=
  hf.soft (label ▸ Soft.lab_q ..)

theorem of_petal (sector : b.Sector s m) (label : b.tine s m δ = Soft.lab s k)
    (hf : Soft.Band s k f) (hp : Petal s b f) : b.Cane s m δ f := by
  refine ⟨?_, fun _ => sector⟩
  rw [label]
  exact ⟨hf.reg, hf.flo, fun h => (h (Soft.lab_q ..)).elim, fun _ => hp⟩

theorem petal_filmy (hf : Soft.Filmy s f) : Petal s b f :=
  fun d u _ hr => hf d u (g.bark.stage.easing hr)

theorem petal_of_rough {f' : MF} (hf : Petal s b f')
    (h : Soft.NoRougher s f' f) : Petal s b f :=
  fun d u hi hr => h d u (g.bark.stage.easing hr) (hf d u hi hr)

/-! ## Live frequencies -/

theorem card (hl : Live s b m i) : m.card < s.storeCap :=
  hl.ink.trans_lt (by eprice [])

theorem seed (hi : Soft.Tick s i) : s.seed (s.sound i) :=
  (g.stage.price_sound hi.2).mono (by eprice [s.weight_pos])

theorem full (hi : Soft.Tick s i) : s.Allows s.fullWidth i :=
  hi.mono (by eprice [s.weight_pos])

theorem live_flip (hl : Live s b m i) : Live s b m.flip (-i) :=
  ⟨m.card_flip.trans_le hl.ink, hl.sector.flip, hl.tick.neg⟩

theorem tone_flip (m i) : tone b m.flip (-i) = -tone b m i := by
  rw [tone, tone, g.book.cue_flip g.stage, neg_add]

theorem tone_zero (i) : tone b 0 i = i := by
  rw [tone, g.book.cue_of_word_zero g.stage (Ink.word_zero), add_zero]

theorem soft_flip : SoftInk b m.flip ↔ SoftInk b m := by
  rw [SoftInk, SoftInk, Ink.word_flip, Book.charge_neg, Prod.snd_neg, neg_eq_zero]

theorem soft_zero : SoftInk b 0 := by
  rw [SoftInk, Ink.word_zero, Book.charge_zero]
  rfl

theorem slot_flip (m i) : slot s b m.flip (-i) =
    (slot s b m i).map fun p => ((-p.1.1, p.1.2), -p.2) := by
  have : freq s b m.flip (-i) = -freq s b m i := by
    rw [freq, s.sound_neg]
    exact b.strand_flip m _
  rw [slot, this]
  exact g.laws.slot_neg _

theorem tick_tone (hl : Live s b m i) : Soft.Tick s (tone b m i) :=
  hl.tick.add ((g.book.allows_cue m).mono (by eprice [s.weight_pos]))

theorem soft_clear (hl : Live s b m i) (hm : SoftInk b m) : b.Clear m :=
  g.book.clear_of_sector hl.sector (g.card hl).le hm

theorem soft_freq (hl : Live s b m i) (hm : SoftInk b m) :
    freq s b m i = (s.sound (tone b m i), 0) := by
  rw [freq, tone, s.sound_add, g.book.charge_of_clear (g.soft_clear hl hm)]
  exact Prod.ext (add_comm ..) (add_zero _)

theorem soft_label (hl : Live s b m i) (hm : SoftInk b m) :
    b.tine s m (s.sound i) = Soft.lab s (tone b m i) :=
  congrArg s.frame.lab (g.soft_freq hl hm)

theorem to_sleeve (hl : Live s b m i) (hm : SoftInk b m)
    {r} (hr : 0.1 * s.w ≤ r)
    (hf : b.Cane s m (s.sound i) f)
    (supp : Function.support f ⊆ Soft.gap s r) :
    Soft.Sleeve s r (tone b m i) f :=
  ⟨g.band (g.soft_label hl hm) hf (g.stored hr supp), supp⟩

theorem of_sleeve (hl : Live s b m i) (hm : SoftInk b m)
    {r} (hr : 0.1 * s.w ≤ r) (hf : Soft.Sleeve s r (tone b m i) f)
    (fine : Soft.Filmy s f) (sym : SymF f) :
    Tine s b m i f :=
  g.tine hl (g.seed hl.tick)
    (g.of_petal hl.sector (g.soft_label hl hm) hf.toBand (g.petal_filmy fine))
    sym (g.stored hr hf.support)

theorem hums (hl : Live s b m i) (hm : SoftInk b m)
    {x} (inside : x ∈ s.garth) (far : ¬Price (-s.pitchR) x)
    (hf : b.Cane s m (s.sound i) f) : Soft.Hums s x f :=
  fun u => g.bark.stage.edge hf.toLit (g.soft_label hl hm ▸ Soft.lab_q ..)
    x u inside (.inr far)

theorem edge (hl : Live s b m i) (hm : SoftInk b m)
    {x} (inside : x ∈ s.garth) (far : ¬Price (-s.pitchR) x) {f : K4 → KC}
    (hf : b.Cane s m (s.sound i) f) :
    UniformZ s.bandN (fun t => f (section4 x t)) ∧
    ∀ u k, IntK k →
      f (section4 x (u + 2 * K.pi * k)) =
        KC.wave ((Soft.lab s (tone b m i)).ell * k) * f (section4 x u) := by
  have lit := hf.toLit
  rw [g.soft_label hl hm] at lit
  have hsec : Lifts (section4 x) := by
    apply LiftsOn.pi
    intro j
    fin_cases j
    · exact .const 0
    · exact .const 0
    · exact .const x
    · exact .id
  refine ⟨⟨hsec.post lit.reg.lifts, fun u => ?_⟩, fun u k hk => ?_⟩
  · exact (g.bark.stage.edge lit (Soft.lab_q ..) x u inside (.inr far)).comp (f := fun t => (x,t))
      ((Hol.const x).pair .id) (fun _ h => ⟨mem_disc_self, h⟩)
  · have e := section4_add x u 0 (2 * K.pi * k)
    rw [add_zero] at e
    change _ = section4 x u + shift4 0 0 k at e
    rw [e, lit.flo _ _ _ _ hk, ph, mul_zero, mul_zero, add_zero, zero_add]
    rfl

theorem lifts_soft : Lifts (SoftInk b) := by
  let q (m : Ink b.Wave) := (b.charge m.word).2 / s.axial
  have hn := g.stage.clk.axial_pos.ne'
  have hq : Lifts q :=
    (LiftsOn.id.ink_word.post g.book.lifts_charge).snd.div (.const _) fun _ _ => hn
  have hI (m) : IntK (q m) := (g.laws.charge_mesh _).2
  refine ((hq.zedFloor_of_int (fun m _ => hI m)).eq (.const 0)).congr ?_
  intro m _
  apply propext
  have e : Zed.val (Zed.floor (q m)) = q m :=
    (K.floor_le _).antisymm ((hI m).le_floor_iff.mpr le_rfl)
  dsimp only
  rw [Zed.ext_iff, e, Zed.val_zero]
  exact div_eq_zero_iff.trans (or_iff_left hn)

theorem lifts_tone : Lifts (Function.uncurry (tone b)) :=
  LiftsOn.id.snd.add (LiftsOn.id.fst.post (g.book.lifts_cue g.stage))

theorem hub_low (hl : Live s b m i) (hm : ¬SoftInk b m) :
    Low (-s.belt) (b.hub s m) :=
  (g.laws.exact_hub (g.card hl).le hl.sector hm).low

theorem audible (hl : Live s b m i) (hm : ¬SoftInk b m)
    (hd : s.seed δ) :
    s.Audible (b.tine s m δ) ∧ Price (s.fy 0.2) ((b.tine s m δ).pitch - b.hub s m) :=
  g.laws.shift (g.card hl).le hl.sector hm (hd.mono (by eprice [s.weight_pos]))

/-- Hard fields are near the pitch, hence away from the narrow junction. -/
theorem hard_near (hl : Live s b m i) (hm : ¬SoftInk b m) {f : K4 → KC}
    (hf : b.Cane s m (s.sound i) f) {X} (hne : f X ≠ 0) :
    Price (-s.bandN) (Soft.lane s X - b.hub s m) := by
  have ⟨ha, hp⟩ := g.audible hl hm (g.seed hl.tick)
  have h := (g.bark.spared_iff hl.sector (g.seed hl.tick) hl.ink hf.reg hf.flo).mpr hf
  refine Price.sub_trans ?_ (hp.mono (by eprice [s.weight_pos]))
  by_contra hn
  exact ha.low.mul ((Low.of_not hn).pow 2) ((h.energy X hne).high (by eprice [s.weight_pos]))

theorem hard_support (hl : Live s b m i) (hm : ¬ SoftInk b m) {f : K4 → KC}
    (hf : b.Cane s m (s.sound i) f) {X} (hne : f X ≠ 0) :
    X ∈ Soft.core s ∧ 6 < |Soft.lane s X| := by
  have hq := (g.audible hl hm (g.seed hl.tick)).1.low
  refine ⟨((g.bark.near hf (g.seed hl.tick) hl.ink hq.ne_zero).2 _ hne).mono
    (by eprice [s.weight_pos]), lt_of_not_ge fun h => ?_⟩
  have d := g.hard_near hl hm hf hne
  apply g.hub_low hl hm
  have := ((g.lane_price h).mono (by eprice [s.weight_pos])).sub d
  rw [sub_sub_cancel] at this
  exact this.high (by eprice [s.weight_pos])

theorem core_D (hl : Live s b m i) {f : K4 → KC}
    (hf : b.Cane s m (s.sound i) f) {p} (hp : CorePrice s p f) (j) :
    CorePrice s (p - stock s) (Cal.D j f) := by
  intro X hX
  have h := g.bark.broad hf (g.seed hl.tick) hl.ink _ (g.core_garth hX)
  exact (price_partial_disc h (fun _ h => hp _ (g.core_disc hX h)) mem_disc_self j).mono
    (by eprice [s.weight_pos])

theorem around (hf : Tine s b m i f)
    (X : K4) (hX : X 2 = 0) :
    Hol f (disc s.bandN X) := by
  by_cases hh : f = 0
  · rw [hh]
    exact Hol.const _
  have hl := hf.live hh
  intro z hz hu a c
  have h := g.bark.centered (g.bark.matrix.mp hf.toCane a c)
    (g.seed hl.tick) hl.ink 0 X .zero (hX ▸ Price.zero)
  rw [Plane.centered_zero] at h
  exact h hz hu

/-! ## The collar -/

theorem grid : Soft.Grid s.ξ (s.fy s.geom) :=
  Soft.Grid.ξ g.stage.frame.plane

private theorem slim {t : K} (h : K.smoothTransition (9 - t ^ 2) ≠ 0) :
    Price 0 t := by
  apply Price.of_abs_le (show Price 0 (3 : K) from .natCast _)
  apply le_of_not_gt
  intro hh
  exact h (K.smoothTransition.zero_of_nonpos (by
    have := sq_lt_sq.mpr hh
    linarith only [this]))

private theorem narrow {t : K} {w} (hw : Soft.Admits s t w) :
    Hol (fun x => K.smoothTransition (9 - x ^ 2)) (disc w t) := by
  by_cases ht : Price 0 t
  · refine (hol_smoothTransition (9 - t ^ 2)).comp ((Hol.const _).sub (Hol.id.pow _)) ?_
    intro x hx
    have hu : High 0 (x - t) := disc_anti (hw.nonneg ht) hx
    have hx' := hu.price.add ht
    rw [sub_add_cancel] at hx'
    change High 0 (9 - x ^ 2 - (9 - t ^ 2))
    rw [sub_sub_sub_cancel_left, sq_sub_sq]
    exact ((ht.add hx').mul_high hu.sub_symm).mono (zero_add _).symm.le
  · exact (Hol.const 0).congr fun _ hx =>
      (of_not_not fun h => ht ((hw.price_iff hx le_rfl).mp (g.slim h))).symm

theorem collar_support : Function.support (collar s) ⊆ Soft.core s :=
  fun _ h => Soft.core_of_price ((Soft.price_lane g.stage).mp (g.slim h))

private theorem collar_filmy : Soft.Filmy s (fun X => (collar s X : KC)) := by
  intro d r h u
  have e : Soft.pitched s (fun X => (collar s X : KC)) =
      fun z => (K.smoothTransition (9 - z.1 ^ 2) : KC) := by
    funext z
    change (K.smoothTransition
      (9 - Soft.slope s.ξ (section4 (z.1 * s.ξ z.2) z.2) ^ 2) : KC) = _
    rw [g.grid.slope_section4]
  rw [e]
  intro z hz hu
  exact ((g.narrow h) hz.fst (fun _ h => (hu h).1)).ofK

private theorem collar_belt : Soft.Belt s 0 (fun X => (collar s X : KC)) := by
  apply Soft.Belt.of_fine g.stage
  · have h : Lifts (Soft.lane s) := (LiftsOn.id.apply 2).div
      ((LiftsOn.id.apply 3).post g.grid.uniform.lifts) fun _ _ => (g.grid.pos _).ne'
    exact ((LiftsOn.const 9).sub (h.pow _)).smoothTransition.ofK
  · exact fun _ h => g.collar_support fun e => h ((KC.ofK_eq_zero _).mpr e)
  · rw [Soft.lab_zero]
    have h : Still (Soft.lane s) := by
      intro X _ _ k hk
      change (X 2 + 0) / s.ξ (X 3 + 2 * K.pi * k) = X 2 / s.ξ (X 3)
      rw [add_zero, g.grid.periodic _ _ hk]
    exact (h.post fun t => (K.smoothTransition (9 - t ^ 2) : KC)).flo
  · exact fun t => g.collar_filmy _ _ (.of_nonneg (by eprice [s.weight_pos]))

theorem root
    {A R : Type} [Arcs A] [Reps A R] [Zero A] [SMul KC A] {f : K4 → A}
    (hr : Reg f) (hf : Flo 0 f)
    (hw : ∀ d r, d ∈ s.garth → s.Rad (b.sites s) d r → s.LitAt d r f) :
    b.Cane s 0 0 f := by
  refine ⟨?_, fun _ => .zero⟩
  have lab : b.tine s 0 0 = 0 := by
    rw [Book.tine, b.strand_zero]
    simpa only [Soft.lab, s.sound_zero] using Soft.lab_zero s
  rw [lab]
  exact ⟨hr, hf, fun h => (h rfl).elim, fun _ => hw⟩

theorem collar_cane : b.Cane s 0 0 (fun X => (collar s X : KC)) :=
  g.root g.collar_belt.reg (Soft.lab_zero s ▸ g.collar_belt.flo) fun _ _ _ hr =>
    g.collar_filmy _ _ (g.bark.stage.easing hr)

theorem collar_uniform : UniformZ (era s) (collar s) := by
  simpa only [KC.ofK_re] using
    ((g.bark.uniform g.collar_cane Price.zero (by simp)
      fun _ h => g.core_garth (g.collar_belt.support h)).mono'
      (show s.bandR ≤ era s by eprice [s.weight_pos])).re

theorem collar_one {X} (h : |Soft.lane s X| ≤ 2) : collar s X = 1 :=
  K.smoothTransition.one_of_one_le (by linarith only [sq_le_sq.mpr (h.trans (le_abs_self _))])

/-! ## Stationary sleeves (Field's sleeve convention) -/

theorem broad
    {A R : Type} [Arcs A] [Reps A R] [Zero A] [MulAction KC A]
    {f : K4 → A} (hf : Sleeve s.sill s.bandN f) :
    b.Cane s 0 0 f ∧ UniformZ (era s) f :=
  ⟨g.root hf.reg hf.still.flo
      (fun _ _ hd hr => g.bark.stage.of_shell (fun _ _ _ => hf.hol ..) _ _ hd hr.sill),
   hf.uniform.mono' (max_le (by eprice [s.weight_pos]) (by eprice [s.weight_pos]))⟩

theorem cane_pen {w z} (hw : w ≤ s.bandN) (hz : z ≤ s.bandN)
    (hf : Soft.Awake w z f) :
    b.Cane s 0 0 (penF s.α f) ∧ UniformZ (era s) (penF s.α f) := by
  have h : Sleeve s.sill s.bandN (fun X => f (dil s.α X)) :=
    (Sleeve.of_uniform hf.still ((hf.mono hw hz).uniform le_rfl)).pre_dil
      ((Price.mon _).mono (by eprice [s.weight_pos]))
  apply g.broad
  apply Sleeve.matrix
  intro i j
  exact (Sleeve.const (dilWeight s.α i * dilWeight s.α j / s.α ^ 2)).smul (h.entry i j)

/-- The frequency-independent and geometry modules of the prism theory. -/
theorem mapLaw : MapLaw s b where
  core_gap := Soft.core_subset_gap
  core_lane := g.core_lane
  core_disc := g.core_disc
  gap_disc := g.gap_disc
  collar_cane := g.collar_cane
  collar_rev := by intro X; rw [collar, collar, Soft.lane_rev g.stage]
  collar_one := g.collar_one
  collar_support := g.collar_support
  collar_uniform := g.collar_uniform
  collar_price := fun _ => Price.smoothTransition _
  cane_pen := g.cane_pen
  lifts_soft := g.lifts_soft
  lifts_tone := g.lifts_tone
  core_D := g.core_D
  hard_support := g.hard_support
  live_flip := g.live_flip
  soft_clear := g.soft_clear
  soft_freq := g.soft_freq
  tone_flip := g.tone_flip
  slot_flip := g.slot_flip
  tick_tone := g.tick_tone
  around := g.around
  to_sleeve hl hm _ hr _ hf := g.to_sleeve hl hm hr hf
  of_sleeve hl hm _ hr _ hf := g.of_sleeve hl hm hr hf
  hums hl hm _ hx hf _ hw := g.hums hl hm hx hf hw
  edge := g.edge

end View

/-! ## Pilot estimates -/

namespace Valid
variable [ProfileTheory] {π : Prism s b} (v : π.Valid)
include v

theorem tapeLaw : TapeLaw s.toPlane (s.fy s.b') :=
  v.stage.fieldStage.plane.fieldTape

theorem coat : π.pen.Coat s.sill s.bandN :=
  (v.tapeLaw.coat_pen v.pilot.timber (ExactPrice.mon _)).mono
    (by eprice [s.weight_pos]) (by eprice [s.weight_pos])

theorem valid_pen : π.pen.Valid := v.coat.toValid

private abbrev pad (s : Stage) := s.fy 5

private theorem αzero : Price 0 s.α :=
  (Price.mon _).mono (by eprice [s.weight_pos])

private theorem price_g : Price (-pad s) π.pen.g :=
  (v.tapeLaw.global_pen v.pilot.timber (by eprice [s.weight_pos])
    (ExactPrice.mon _)).mono (by eprice [s.weight_pos])

private theorem price_lam : Price 0 π.pen.lam :=
  ((v.αzero.pow 2).mul v.pilot.timber.lam_price).mono (by rw [mul_zero, zero_add])

private theorem gc (X) : Price (-pad s) (π.pen.gc X) :=
  fun i j => (v.price_g X i j).ofK

private theorem inv (X) : Price (-depot s) (π.pen.gc X)⁻¹ :=
  ((v.gc X).matrix_invZ (v.valid_pen.fieldCost.det X).low).mono
    (by rw [Fintype.card_fin]; eprice [s.weight_pos])

private theorem core {X} (h : X ∈ Soft.core s) :
    Price (-stock s) (π.pen.gc X) ∧ Price (-stock s) (π.pen.gc X)⁻¹ :=
  have t := v.tapeLaw.tape_pen v.pilot.timber (ExactPrice.mon _) le_rfl
    (by eprice [s.weight_pos]) (by eprice [s.weight_pos]) (show Price (-s.bandR) (X 2) from h)
  ⟨t.gc.plus.mono (by eprice [s.weight_pos]),
    t.inv.plus.mono (by eprice [s.weight_pos])⟩

private theorem costAt (X) : π.pen.CostAt (pad s) (pad s) X :=
  ⟨(v.coat.sleeve.uniform.mono'
    (max_le (by eprice [s.weight_pos]) (by eprice [s.weight_pos]))).hol X,
    fun _ _ => v.price_g _, v.price_lam.mono (by eprice [s.weight_pos])⟩

private theorem weight (i) : Price 0 (dilWeight s.α i) := by
  fin_cases i
  · exact v.αzero
  · exact (v.αzero.pow _).mono (by rw [mul_zero])
  · exact v.αzero
  · exact Price.one

private theorem price_ratio (i j) :
    Price (-pad s) (dilWeight s.α i * dilWeight s.α j / s.α ^ 2) :=
  (((v.weight i).mul (v.weight j)).div ((ExactPrice.mon _).low.pow 2)).mono
    (by eprice [s.weight_pos])

omit v in
private theorem inv_sub {a d : KM} (ha : a.det ≠ 0) (hd : d.det ≠ 0) :
    a⁻¹ - d⁻¹ = a⁻¹ * (d - a) * d⁻¹ := by
  rw [mul_sub, sub_mul, mul_assoc, d.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hd),
    a.nonsing_inv_mul (isUnit_iff_ne_zero.mpr ha), one_mul, mul_one]

theorem stocks {π' : Prism s b} (v' : π'.Valid) {z}
    (h : Soft.ClosePilot π.G π'.G (z + overhead s)) : π.Stocks π' z := by
  have room : z ≤ z + 3 * depot s := by eprice [s.weight_pos]
  have hg X : Price (z + 3 * depot s) (π.pen.g X - π'.pen.g X) := by
    intro i j
    have t := (v.price_ratio i j).mul (h.1 (dil s.α X) i j)
    rw [Pi.sub_apply, Matrix.sub_apply, mul_sub] at t
    exact t.mono (by eprice [s.weight_pos])
  have hc X : Price (z + 3 * depot s) (π.pen.gc X - π'.pen.gc X) := by
    intro i j
    have t := (hg X i j).ofK
    rw [Matrix.sub_apply, KC.ofK_sub] at t
    exact t
  have hl : Price (z + 3 * depot s) (π.pen.lam - π'.pen.lam) := by
    have t := (v.αzero.pow 2).mul h.2
    rw [mul_sub] at t
    exact t.mono (by eprice [s.weight_pos])
  have hm X : Price z (π.pen.mu X - π'.pen.mu X) :=
    have hp : 0 ≤ pad s := by eprice [s.weight_pos]
    have base := v.valid_pen.fieldCost.price_base_sub v'.valid_pen hp hp
      (v.costAt X) (v'.costAt X) (fun _ _ => hg _) hl
    (base .vol).mono (by eprice [s.weight_pos])
  refine ⟨fun X => (hc X).mono room, fun X => ?_, hm, fun X => ?_, hl.mono room⟩ <;> dsimp only
  · rw [inv_sub (v.valid_pen.fieldCost.det X).low.ne_zero
      (v'.valid_pen.fieldCost.det X).low.ne_zero]
    exact (((v.inv X).matMul (hc X).sub_symm).matMul (v'.inv X)).mono
      (by eprice [s.weight_pos])
  · have hu := (v.valid_pen.fieldCost.mu X).low
    have hu' := (v'.valid_pen.fieldCost.mu X).low
    rw [inv_sub_inv' hu.ne_zero hu'.ne_zero]
    exact ((hu.inv.mul (hm X).sub_symm).mul hu'.inv).mono (by eprice [])

private theorem warehouse
    {A R : Type} [Arcs A] [Reps A R] [Zero A] [Prices A] [MulAction KC A]
    {f : K4 → A} (hf : Sleeve s.sill s.bandN f)
    (hp : Price (-depot s) f) (hc : CorePrice s (-stock s) f) :
    Store s b f :=
  ⟨⟨hp, hc⟩, (v.view.broad hf).1, (v.view.broad hf).2⟩

theorem baseLaw : π.BaseLaw := by
  have m := v.valid_pen.fieldCost.mu
  have a : -depot s ≤ 0 := by eprice [s.weight_pos]
  have c : -stock s ≤ 0 := by eprice [s.weight_pos]
  have h := v.coat.field
  exact {
    valid_pen := v.valid_pen
    gc := v.warehouse h.gc
      (fun X => (v.gc X).mono (by eprice [s.weight_pos]))
      (fun _ h => (v.core h).1)
    inv := v.warehouse h.inv v.inv (fun _ h => (v.core h).2)
    mu := v.warehouse h.mu (fun X => (m X).price.mono a) (fun X _ => (m X).price.mono c)
    mu_inv := v.warehouse h.mu_inv
      (fun X => (m X).low.inv.mono (by rwa [neg_zero]))
      (fun X _ => (m X).low.inv.mono (by rwa [neg_zero]))
    lam := v.price_lam
    stocks := fun v' => v.stocks v'
  }
end Valid

/-! ## Literal and effective tones -/

variable {π : Prism s b} {L : Lens} {m : Ink b.Wave} {i : Beat}

theorem tick_still (hi : Soft.Tick s i) : Soft.Tick s (still i) :=
  ⟨fun _ => rfl, hi.fst.pair Price.zero⟩

theorem live_still (hl : Live s b m i) : Live s b m (still i) :=
  ⟨hl.ink, hl.sector, tick_still hl.tick⟩

theorem still_neg (i : Beat) : still (-i) = -still i :=
  Prod.ext rfl (neg_zero.symm)

theorem change_neg (L : Lens) (k : Beat) : L.change (-k) = -L.change k := by
  unfold Lens.change
  split
  · exact still_neg _
  · rfl

theorem change_fst (L : Lens) (k : Beat) : (L.change k).1 = k.1 := by
  unfold Lens.change; split <;> rfl

theorem change_dry (hd : L.dry) (k : Beat) : L.change k = still k := ite_eq_left hd

theorem change_hold (hd : L.dry) (m : Ink b.Wave) (i) :
    L.change (tone b m (still i)) = L.change (tone b m i) := by
  rw [change_dry hd, change_dry hd]
  rfl

theorem tick_change (L : Lens) (hi : Soft.Tick s i) : Soft.Tick s (L.change i) := by
  unfold Lens.change
  split
  · exact tick_still hi
  · exact hi

theorem lifts_still : Lifts still :=
  LiftsOn.id.fst.pair (.const _)

open Classical in
theorem lifts_change (L : Lens) : Lifts L.change :=
  (LiftsOn.const _).if_then_else lifts_still .id

theorem View.slow (g : View s b) (hi : Soft.Tick s i) (hh : i.1 = 0) :
    Price (s.fy (s.v 234.699)) (s.sound i) :=
  (g.stage.price_sound_slow hh hi.2).mono (by eprice [s.weight_pos])

theorem View.change_gap (g : View s b) (L : Lens) (hi : Soft.Tick s i) :
    Price (s.fy (s.v 234.699)) (s.sound (L.change i) - s.sound i) := by
  rw [← s.sound_sub]
  exact g.slow ((tick_change L hi).sub hi) (sub_eq_zero.mpr (change_fst ..))

theorem View.still_gap (g : View s b) (hi : Soft.Tick s i) :
    Price (s.fy (s.v 234.699)) (s.sound (still i) - s.sound i) := by
  rw [← s.sound_sub]
  exact g.slow ((tick_still hi).sub hi) (sub_self _)

theorem damp_soft (π : Prism s b) (L : Lens) (hm : SoftInk b m) (i) :
    π.damp L m i =
      s.sound (L.change (tone b m i)) - s.sound (tone b m i) := ite_eq_left hm

theorem damp_hard (π : Prism s b) (L : Lens) (hm : ¬SoftInk b m) (i) :
    π.damp L m i =
      m.word.dot (π.rho + π.delta) + (s.sound (still i) - s.sound i) := ite_eq_right hm

namespace Valid

private theorem dot_price {p} {f : b.Wave → K} (h : Price p f) (w : Word b.Wave) :
    Price p (w.dot f) := by
  induction w using byWord with
  | zero => rw [Word.zero_dot]; exact .zero
  | one i => rw [Word.one_dot]; exact h _
  | add _ _ a d => rw [Word.add_dot]; exact a.add d
  | neg _ a => rw [Word.neg_dot]; exact a.neg

private theorem dot_lifts {f : b.Wave → K} (h : Lifts f) :
    Lifts (fun z : Ink b.Wave × Beat => z.1.word.dot f) :=
  LiftsOn.id.fst.ink_word.word_dot (f := fun _ => f) (LiftsOn.id.snd.post h)

variable (v : π.Valid)
include v

open Classical in
theorem lifts_damp (L : Lens) : Lifts (Function.uncurry (π.damp L)) :=
  (LiftsOn.id.fst.post v.view.lifts_soft).if_then_else
    ((s.lifts_sound (v.view.lifts_tone.post (lifts_change L))).sub
      (s.lifts_sound v.view.lifts_tone))
    ((dot_lifts (v.lifts_rho.add v.lifts_delta)).add
      ((s.lifts_sound (LiftsOn.id.snd.post lifts_still)).sub
        (s.lifts_sound LiftsOn.id.snd)))

theorem damp_flip (L m i) : π.damp L m.flip (-i) = -π.damp L m i := by
  by_cases hm : SoftInk b m
  · rw [π.damp_soft L (v.view.soft_flip.mpr hm), π.damp_soft L hm,
      v.view.tone_flip, change_neg, s.sound_neg, s.sound_neg, neg_sub_neg, neg_sub]
  · rw [π.damp_hard L (v.view.soft_flip.not.mpr hm), π.damp_hard L hm,
      Ink.word_flip, Word.neg_dot, still_neg, s.sound_neg, s.sound_neg, neg_add]
    rw [neg_sub_neg, neg_sub]

theorem damp_hold (hd : L.dry) (m i) :
    π.damp L m (still i) = π.damp L m i + (s.sound i - s.sound (still i)) := by
  by_cases hm : SoftInk b m
  · rw [π.damp_soft L hm, π.damp_soft L hm, change_hold hd]
    rw [tone, tone, s.sound_add, s.sound_add]
    abel
  · rw [π.damp_hard L hm, π.damp_hard L hm, show still (still i) = still i from rfl]
    abel

private theorem tail_soft (L) (hl : Live s b m i) (hm : SoftInk b m) :
    π.tail L m i = -(s.sound (L.change (tone b m i)) - s.sound (tone b m i)) := by
  rw [tail, v.ann m (v.view.soft_clear hl hm), zero_sub, π.damp_soft L hm]

private theorem tail_hard (L) (hm : ¬SoftInk b m) (i) :
    π.tail L m i = -(m.word.dot π.delta + (s.sound (still i) - s.sound i)) := by
  rw [tail, π.damp_hard L hm, Word.dot_add, add_assoc, sub_add_eq_sub_sub, sub_self, zero_sub]

private theorem price_tail (L) (hl : Live s b m i) :
    Price (s.fy (s.v 234.699)) (π.tail L m i) := by
  by_cases hm : SoftInk b m
  · rw [v.tail_soft L hl hm]
    exact (v.view.change_gap L (v.view.tick_tone hl)).neg
  · rw [v.tail_hard L hm]
    exact (((dot_price v.delta _).mono (by eprice [s.weight_pos])).add
      (v.view.still_gap hl.tick)).neg

theorem price_damp (L) (hl : Live s b m i) :
    Price (s.fy 0.5) (π.damp L m i) := by
  have a := dot_price v.rho m.word
  have d := v.price_tail L hl
  rw [← sub_sub_cancel (m.word.dot π.rho) (π.damp L m i)]
  exact (a.mono (by eprice [s.weight_pos])).sub (d.mono (by eprice [s.weight_pos]))

theorem lip_damp (L m i) {π' : Prism s b} {p} (hc : π.Close π' p) :
    Price p (π.damp L m i - π'.damp L m i) := by
  by_cases hm : SoftInk b m
  · rw [π.damp_soft L hm, π'.damp_soft L hm, sub_self]
    exact .zero
  · rw [π.damp_hard L hm, π'.damp_hard L hm, add_sub_add_right_eq_sub,
      ← Word.dot_sub, add_sub_add_comm]
    exact dot_price (hc.2.1.add hc.2.2) _

theorem dampLaw : π.DampLaw where
  lifts_damp := v.lifts_damp
  lifts_tail L := (dot_lifts v.lifts_rho).sub (v.lifts_damp L)
  damp_flip := v.damp_flip
  tail_flip L m i := by
    rw [tail, tail, Ink.word_flip, Word.neg_dot, v.damp_flip, neg_sub_neg, neg_sub]
  damp_hold := v.damp_hold
  price_tail L := v.price_tail L
  price_damp L := v.price_damp L
  lip_damp := v.lip_damp
  lip_tail := by
    intro L m i hl π' v' p hc
    by_cases hm : SoftInk b m
    · rw [v.tail_soft L hl hm, v'.tail_soft L hl hm, sub_self]
      exact .zero
    · rw [v.tail_hard L hm, v'.tail_hard L hm, neg_sub_neg, add_sub_add_right_eq_sub]
      rw [← Word.dot_sub]
      exact dot_price hc.sub_symm m.word

end Valid

/-! ## Moving fields between frequencies -/

variable {δ : K} {f : MF}

theorem van_modulate (s : Stage) (δ : K) (f : MF) (X) :
    s.frame.modulate δ f X = 0 ↔ f X = 0 :=
  smul_eq_zero_iff_right (KC.phase_ne_zero _)

theorem supp_modulate (s : Stage) (δ : K) (f : MF) :
    Function.support (s.frame.modulate δ f) = Function.support f :=
  Set.ext fun _ => (van_modulate ..).not

theorem rows_modulate (s : Stage)
    {A R : Type} [Reps A R] {U : Set A}
    {d : A → K} {f : A → MF} (hd : LiftsOn d U) (hf : Soft.Rows f U) :
    Soft.Rows (fun x => s.frame.modulate (d x) (f x)) U := by
  have ht : LiftsOn (fun z : A × K4 => s.frame.t z.2) (U ×ˢ Set.univ) :=
    ((LiftsOn.const _).mul (LiftsOn.id.snd.apply 0)).add
      ((LiftsOn.const _).mul (LiftsOn.id.snd.apply 3))
  exact (((hd.comp LiftsOn.id.fst (fun _ h => h.1)).mul ht).phase).smul hf

namespace View
variable (g : View s b)
include g

theorem cane_modulate {a a' : K}
    (hf : b.Cane s m a f) (ha : s.seed a) (hd : s.seed δ)
    (hc : m.card ≤ s.shelves) (he : δ + a = a') :
    b.Cane s m a' (s.frame.modulate δ f) := by
  apply g.bark.matrix.mpr
  intro r c
  have h := g.bark.mul (g.bark.wave hd) (g.bark.matrix.mp hf r c) hd ha
    (by rwa [zero_add])
  rw [zero_add, he] at h
  exact h

private theorem uniform_modulate
    (hf : UniformZ (era s) f) (hd : s.seed δ) :
    UniformZ (era s) (s.frame.modulate δ f) := by
  let u (X) := KC.phase (δ * s.frame.t X)
  suffices h : UniformZ s.bandR u from
    (h.mono' (by eprice [s.weight_pos])).smul hf
  have ht : Hol u (disc s.bandR 0) :=
    g.bark.broad (g.bark.wave hd) hd (by simp) 0
      (g.core_garth (Soft.core_of_price Price.zero))
  refine ⟨(g.bark.wave hd).reg.lifts, fun X => ?_⟩
  have hh : Hol (fun Y => u (Y - X)) (disc s.bandR X) :=
    ht.comp (Hol.id.sub (Hol.const X)) fun _ h => by
      change High _ (_ - 0)
      rw [sub_zero]
      exact h
  refine (hh.mul (Hol.const (u X))).congr fun Y _ => ?_
  change u (Y - X) * u X = u Y
  unfold u
  rw [← KC.phase_add, ← mul_add, ← s.frame.t_add, sub_add_cancel]

theorem tine_demod (hf : Tine s b m i f) : Tine s b m (still i) (demod s i f) := by
  unfold demod
  by_cases hz : f = 0
  · rw [hz, Frame.modulate_zero]
    exact Tine.zero g.bark
  have hl := hf.live hz
  have hs := g.seed hl.tick
  have hd := (g.seed (tick_still hl.tick)).sub hs
  exact ⟨g.cane_modulate hf.toCane hs hd hl.ink (sub_add_cancel ..),
    hf.sym.modulate _ _, g.uniform_modulate hf.uniform hd, fun _ => live_still hl⟩

theorem slot_still (hl : Live s b m i) :
    slot s b m (still i) =
      (slot s b m i).map fun p => (p.1, p.2 + (still i - i)) :=
  g.laws.slot_slow (g.card hl) hl.sector (g.full hl.tick)
    (g.full (tick_still hl.tick)) rfl

theorem entry_demod {a} (hf : Entry s b L m i f a) :
    Entry s b L m (still i) (demod s i f) a := by
  refine ⟨g.tine_demod hf.toTine, ⟨?_, fun hb => ?_⟩, fun hn => ?_⟩
  · rw [demod, supp_modulate]; exact hf.gap
  · rw [demod, supp_modulate]; exact hf.core hb
  · have ⟨hl, hm, hh⟩ := hf.goal hn
    rw [g.slot_still hl, Ne, Option.map_eq_none_iff]
    exact ⟨live_still hl, hm, hh⟩

end View

section

variable (π : Prism s b) (L : Lens) (m : Ink b.Wave) (i : Beat)

theorem undress_dress (f) :
    π.undress L m i (π.dress L m i f) = f := by
  rw [undress, dress, Frame.modulate_modulate, neg_add_cancel, Frame.zero_modulate]

theorem dress_undress (f) :
    π.dress L m i (π.undress L m i f) = f := by
  rw [undress, dress, Frame.modulate_modulate, add_neg_cancel, Frame.zero_modulate]

theorem dress_inj : Function.Injective (π.dress L m i) :=
  Function.LeftInverse.injective (π.undress_dress L m i)

-- Label for effective offsets

def offset : K :=
  π.damp L m i + s.sound i

theorem label_eq : π.label L m i = b.tine s m (π.offset L m i) := by
  unfold label Book.tine Book.strand freq offset
  rw [add_assoc]
  exact congrArg (fun p => s.frame.lab (_ + p)) (Prod.ext (add_comm ..) (add_zero _))

theorem dress_zero : π.dress L m i 0 = 0 :=
  s.frame.modulate_zero _

theorem dress_add (f g) :
    π.dress L m i (f + g) = π.dress L m i f + π.dress L m i g :=
  s.frame.modulate_add _ _ _

theorem dress_sub (f g) :
    π.dress L m i (f - g) = π.dress L m i f - π.dress L m i g :=
  s.frame.modulate_sub _ _ _

theorem dress_smul (c : KC) (f) :
    π.dress L m i (c • f) = c • π.dress L m i f :=
  s.frame.modulate_smul _ _ _

theorem price_dress {p} (hf : Price p f) :
    Price p (π.dress L m i f) :=
  s.frame.price_modulate _ hf

theorem sym_dress (hf : SymF f) :
    SymF (π.dress L m i f) :=
  hf.modulate _ _

theorem supp_dress (f) :
    Function.support (π.dress L m i f) = Function.support f :=
  supp_modulate ..

theorem undress_zero : π.undress L m i 0 = 0 :=
  s.frame.modulate_zero _

theorem undress_add (f g) :
    π.undress L m i (f + g) = π.undress L m i f + π.undress L m i g :=
  s.frame.modulate_add _ _ _

theorem undress_sub (f g) :
    π.undress L m i (f - g) = π.undress L m i f - π.undress L m i g :=
  s.frame.modulate_sub _ _ _

theorem undress_smul (c : KC) (f) :
    π.undress L m i (c • f) = c • π.undress L m i f :=
  s.frame.modulate_smul _ _ _

theorem price_undress {p} (hf : Price p f) :
    Price p (π.undress L m i f) :=
  s.frame.price_modulate _ hf

theorem sym_undress (hf : SymF f) :
    SymF (π.undress L m i f) :=
  hf.modulate _ _

theorem supp_undress (f) :
    Function.support (π.undress L m i f) = Function.support f :=
  supp_modulate ..

end

namespace Valid
variable (v : π.Valid)
include v

theorem seed_damp (L) (hl : Live s b m i) : s.seed (π.damp L m i) :=
  (v.price_damp L hl).mono (by eprice [s.weight_pos])

theorem seed_offset (L) (hl : Live s b m i) : s.seed (π.offset L m i) :=
  (v.seed_damp L hl).add (v.view.seed hl.tick)

theorem cane_dress (L) (hl : Live s b m i) (hf : b.Cane s m (s.sound i) f) :
    b.Cane s m (π.offset L m i) (π.dress L m i f) :=
  v.view.cane_modulate hf (v.view.seed hl.tick) (v.seed_damp L hl) hl.ink rfl

theorem cane_undress (hl : Live s b m i) (hf : b.Cane s m (π.offset L m i) f) :
    b.Cane s m (s.sound i) (π.undress L m i f) :=
  v.view.cane_modulate hf (v.seed_offset L hl) (v.seed_damp L hl).neg hl.ink
    (neg_add_cancel_left ..)

theorem soft_label (L) (hl : Live s b m i) (hm : SoftInk b m) :
    π.label L m i = Soft.lab s (L.change (tone b m i)) := by
  rw [label, v.view.soft_freq hl hm, π.damp_soft L hm, Soft.lab]
  exact congrArg s.frame.lab (Prod.ext (add_sub_cancel ..) (add_zero _))

theorem offset_label (L) (hl : Live s b m i) (hm : SoftInk b m) :
    b.tine s m (π.offset L m i) = Soft.lab s (L.change (tone b m i)) :=
  (π.label_eq ..).symm.trans (v.soft_label L hl hm)

theorem dress_rev (L m i f) :
    π.dress L m.flip (-i) (revF f) = revF (π.dress L m i f) := by
  rw [dress, dress, Frame.revF_modulate, v.damp_flip]

theorem dress_bar (L m i f) :
    π.dress L m.flip (-i) (bar f) = bar (π.dress L m i f) := by
  rw [dress, dress, Frame.bar_modulate, v.damp_flip]

theorem rows_dress (L) {A R : Type} [Reps A R] {U : Set A}
    {m : A → Ink b.Wave} {i : A → Beat} {f : A → MF}
    (hm : LiftsOn m U) (hi : LiftsOn i U) (hf : Soft.Rows f U) :
    Soft.Rows (fun x => π.dress L (m x) (i x) (f x)) U :=
  rows_modulate s ((hm.pair hi).post (v.lifts_damp L)) hf

theorem undress_rev (L m i f) :
    π.undress L m.flip (-i) (revF f) = revF (π.undress L m i f) := by
  rw [undress, undress, Frame.revF_modulate, v.damp_flip]

theorem undress_bar (L m i f) :
    π.undress L m.flip (-i) (bar f) = bar (π.undress L m i f) := by
  rw [undress, undress, Frame.bar_modulate, v.damp_flip]

theorem rows_undress (L) {A R : Type} [Reps A R] {U : Set A}
    {m : A → Ink b.Wave} {i : A → Beat} {f : A → MF}
    (hm : LiftsOn m U) (hi : LiftsOn i U) (hf : Soft.Rows f U) :
    Soft.Rows (fun x => π.undress L (m x) (i x) (f x)) U :=
  rows_modulate s ((hm.pair hi).post (v.lifts_damp L)).neg hf

theorem dress_demod (hd : L.dry) (m i f) :
    π.dress L m (still i) (demod s i f) = π.dress L m i f := by
  rw [dress, demod, Frame.modulate_modulate, v.damp_hold hd,
    add_assoc, sub_add_sub_cancel, sub_self, add_zero]
  rfl

theorem undress_demod (hd : L.dry) (m i f) :
    π.undress L m (still i) f = demod s i (π.undress L m i f) := by
  apply π.dress_inj L m (still i)
  rw [π.dress_undress, v.dress_demod hd, π.dress_undress]

end Valid

/-! ## Splitting the cast proof

An organizational/device lemma. We can handle hard and soft aperture
branches separately, prove the cast interface pointwise only for live
frequencies, and get full Lip comparisons from pricing at a single input.
These divisions shouldn't change the width or price loss. In particular
on the liftability part we don't split by liveness: that condition need
not itself be liftable.
-/

structure RowsOut {A R : Type} [Reps A R] (f : A → MF × KC) (U : Set A) : Prop where
  rows : Soft.Rows (fun x => (f x).1) U
  sec : LiftsOn (fun x => (f x).2) U

def ExitOut (π : Prism s b) (L : Lens) (e : ℤˣ) (m : Ink b.Wave) (i : Beat)
    (f : MF) (a : KC) (q : MF × KC) : Prop :=
  π.Exit L e m i f a q.1 q.2

def backOut (q : MF × KC) : MF × KC :=
  (revF q.1, q.2)

def barOut (q : MF × KC) : MF × KC :=
  (bar q.1, conj q.2)

def demodOut (s : Stage) (i : Beat) (q : MF × KC) : MF × KC :=
  (demod s i q.1, q.2)

set_option genSizeOf false
set_option genInjectivity false

structure Cell (π : Prism s b) (L : Lens) (e : ℤˣ)
    (m : Ink b.Wave) (i : Beat) : Prop where
  exit {f a} : Entry s b L m i f a → π.ExitOut L e m i f a (π.cast L e m i f a)
  add {f a g t} : Entry s b L m i f a → Entry s b L m i g t →
    π.cast L e m i (f + g) (a + t) = π.cast L e m i f a + π.cast L e m i g t
  smul (z : KC) {f a} : Entry s b L m i f a →
    π.cast L e m i (z • f) (z * a) = z • π.cast L e m i f a
  rev {f a} : Entry s b L m i f a →
    π.cast L e m.flip (-i) (revF f) a = backOut (π.cast L e m i f a)
  bar {f a} : Entry s b L m i f a →
    π.cast L e m.flip (-i) (bar f) (conj a) = barOut (π.cast L e m i f a)
  still {f a} : L.dry → Entry s b L m i f a →
    π.cast L e m (still i) (demod s i f) a = demodOut s i (π.cast L e m i f a)
  price {f a τ p} : Pays s b L m i τ → Entry s b L m i f a →
    Price p (f, a) →
    Price (p - τ / 10000) (π.cast L e m i f a)
  lip {π' : Prism s b} {f a τ p z} :
    π'.Valid → π.Close π' (z + overhead s) → Pays s b L m i τ →
    Entry s b L m i f a → Price p (f, a) →
    Price (p + z - τ / 10000) (π.cast L e m i f a - π'.cast L e m i f a)

structure Branch (π : Prism s b) (L : Lens) (e : ℤˣ) (P : Ink b.Wave → Prop) : Prop where
  zero {m : Ink b.Wave} : P m → ∀ i, π.cast L e m i 0 0 = 0
  live {m : Ink b.Wave} {i : Beat} : P m → Live s b m i → Cell π L e m i
  rows {A R : Type} [Reps A R] {U : Set A}
      {m : A → Ink b.Wave} {i : A → Beat} {f : A → MF} {a : A → KC} :
    LiftsOn m U → LiftsOn i U → Soft.Rows f U → LiftsOn a U →
    (∀ x ∈ U, Entry s b L (m x) (i x) (f x) (a x)) →
    (∀ x ∈ U, P (m x)) →
    RowsOut (fun x => π.cast L e (m x) (i x) (f x) (a x)) U

section
variable {A R : Type} [Reps A R] {U : Set A}

theorem splitRows
    {D T B S : Type} [Reps D T] [Reps B S]
    {f : A → D → B} {P : A → Prop}
    (hp : LiftsOn P U)
    (ht : Soft.Rows f {x | x ∈ U ∧ P x})
    (hf : Soft.Rows f {x | x ∈ U ∧ ¬ P x}) :
    Soft.Rows f U :=
  (hp.comp LiftsOn.id.fst (fun _ h => h.1)).split
    (ht.mono fun _ h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩)
    (hf.mono fun _ h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩)

theorem RowsOut.split {f : A → MF × KC} {P : A → Prop}
    (hp : LiftsOn P U)
    (ht : RowsOut f {x | x ∈ U ∧ P x})
    (hf : RowsOut f {x | x ∈ U ∧ ¬ P x}) :
    RowsOut f U :=
  ⟨splitRows hp ht.rows hf.rows, hp.split ht.sec hf.sec⟩

theorem RowsOut.congr {f g : A → MF × KC}
    (hf : RowsOut f U) (e : Set.EqOn f g U) :
    RowsOut g U :=
  ⟨hf.rows.rcongr (fun _ hx => congrArg Prod.fst (e hx)),
   hf.sec.congr (fun _ hx => congrArg Prod.snd (e hx))⟩

end

variable {e : ℤˣ}

theorem merge_branch
    {P Q H D : Ink b.Wave → Prop} (d : Lifts D)
    (p : Branch π L e P) (q : Branch π L e Q)
    (hp : ∀ m, H m → D m → P m)
    (hq : ∀ m, H m → ¬ D m → Q m) :
    Branch π L e H where
  zero := by
    intro m hm
    by_cases h : D m
    · exact p.zero (hp m hm h)
    · exact q.zero (hq m hm h)
  live := by
    intro m i hm
    by_cases h : D m
    · exact p.live (hp m hm h)
    · exact q.live (hq m hm h)
  rows := by
    intro A R _ U m i f a hm hi hf ha he hh
    have aux (V) (sV : V ⊆ U) (T : _) (h : Branch π L e T)
        (ht : ∀ x ∈ V, T (m x)) :
        RowsOut (fun x => π.cast L e (m x) (i x) (f x) (a x)) V :=
      h.rows (hm.mono sV) (hi.mono sV) (hf.rmono sV) (ha.mono sV)
        (fun x hx => he x (sV hx)) ht
    exact RowsOut.split (hm.post d)
      (aux _ (fun _ h => h.1) P p (fun x h => hp _ (hh x h.1) h.2))
      (aux _ (fun _ h => h.1) Q q (fun x h => hq _ (hh x h.1) h.2))

namespace Valid

variable [ProfileTheory]

theorem Ld_zero (v : π.Valid) (L m i) : π.Ld L m i 0 = 0 := by
  rw [Ld, dress_zero, v.valid_pen.field.L_zero, undress_zero]

def Combined (s : Stage) (b : Book) (L : Lens) : Prop :=
  ∀ {π : Prism s b}, π.Valid → ∀ e, Branch π L e (fun _ => True)

variable (v : π.Valid) (all : Combined s b L)
include v all

theorem cell (e m i) : Cell π L e m i := by
  by_cases hl : Live s b m i
  · exact (all v e).live trivial hl
  have null {f a} (h : Entry s b L m i f a) : f = 0 ∧ a = 0 :=
    ⟨not_ne_iff.mp (fun hn => hl (h.live hn)), not_ne_iff.mp (fun hn => hl (h.goal hn).1)⟩
  have zero (m i) : π.cast L e m i 0 0 = 0 := (all v e).zero trivial _
  constructor
  · intro f a h
    obtain ⟨rfl, rfl⟩ := null h
    rw [zero]
    change π.Exit L e m i 0 0 0 0
    refine ⟨.zero v.view.bark, .zero, fun hn => (hn rfl).elim,
      fun _ => ⟨Pinned.zero, ?_⟩, fun _ => ⟨Pinned.zero, ?_, listen_zero_right _⟩,
      fun h => (hl h).elim⟩
    · rw [v.Ld_zero, add_zero, keepOff_zero]
      exact fun _ _ => rfl
    · rw [v.Ld_zero, add_zero, keepOff_zero, zero_smul]
  · intro f a g t h k
    obtain ⟨rfl, rfl⟩ := null h
    obtain ⟨rfl, rfl⟩ := null k
    rw [add_zero, add_zero, zero, add_zero]
  · intro z f a h
    obtain ⟨rfl, rfl⟩ := null h
    rw [smul_zero, mul_zero, zero, smul_zero]
  · intro f a h
    obtain ⟨rfl, rfl⟩ := null h
    rw [revF_zero, zero, zero]
    simp only [backOut, Prod.fst_zero, Prod.snd_zero, revF_zero, Prod.mk_zero_zero]
  · intro f a h
    obtain ⟨rfl, rfl⟩ := null h
    rw [bar_zero, map_zero, zero, zero]
    simp only [barOut, Prod.fst_zero, Prod.snd_zero, bar_zero, map_zero, Prod.mk_zero_zero]
  · intro f a _ h
    obtain ⟨rfl, rfl⟩ := null h
    simp only [zero, demodOut, Prod.fst_zero, Prod.snd_zero, demod, Frame.modulate_zero,
      Prod.mk_zero_zero]
  · intro f a _ _ _ h _
    obtain ⟨rfl, rfl⟩ := null h
    rw [zero]; exact .zero
  · intro π' f a _ _ _ v' _ _ h _
    obtain ⟨rfl, rfl⟩ := null h
    rw [zero, (all v' e).zero trivial, sub_self]; exact .zero

theorem casting : π.CastLaw L where
  exit := by
    intro e m i f a hf
    exact (v.cell all e m i).exit hf
  cast_zero e m i := (all v e).zero trivial _
  cast_add := by
    intro e m i
    exact (v.cell all e m i).add
  cast_smul := by
    intro e z m i
    exact (v.cell all e m i).smul z
  cast_rev := by
    intro e m i f a hf
    exact (v.cell all e m i).rev hf
  cast_conj := by
    intro e m i f a hf
    exact (v.cell all e m i).bar hf
  rows_cast := by
    intro e A R _ U m i f a hm hi hf ha he
    have h := (all v e).rows hm hi hf ha he fun _ _ => trivial
    exact ⟨h.rows, h.sec⟩
  price_cast := by
    intro e m i
    exact (v.cell all e m i).price
  lip_cast := by
    intro e π' m i f a g t τ p z v' hc pays hf hg hp diff
    refine ((v.cell all e m i).lip v' hc pays hf hp).sub_trans ?_
    have d := v'.cell all e m i
    have sub := hf.sub v.view.bark hg
    have h := d.add sub hg
    rw [sub_add_cancel, sub_add_cancel] at h
    rw [h, add_sub_cancel_right]
    exact d.price pays sub diff

end Valid

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pod.Prism
