module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Guide.BandPreWick
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.VoucherCalder
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Microwave.Tint
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Pre.Access
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Lyre.Law
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Yard.CutAPIDay
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.RatesCalendar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Guide
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.QuayAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.ShellTheory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Spring
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Shelter
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.ArraySeat
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.BandPreMatchClip
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BAxisFourier

/-!
# Watching full spoke modes

Cf. F.D10. For Buyer (`Pre.Access`). First half: from signals to
admissible bids, the pocket and weather calculations under hypotheses
on the G badge and demodulator (`Flick.Lens`). Second half:

Inputs on both sides, E geometry and G weather on a common yard; output
Buyer. See `Payer.Layout` and `Payer.Silver`.

Through the relevant spot, lift the *panel* (the badge and its ribbon).
One pin lifts, another weathers; they read the same panel.
`Access` for placements follows when soft+hard is realizable on the
shutter. Finally a held-assay test can be turned to rest and read as a
digit of the bid, up to the assay's own impedance.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Pre

set_option synthInstance.maxSize 8192 -- curried Prices on bids

set_option genSizeOf false
set_option genInjectivity false

set_option autoImplicit false

noncomputable section

section
namespace Flick

open ZoomCalc T.Glide Place Engine Engine.Kiln Rotate
open scoped Matrix

variable [Request] [Design] [Forecast] [Zoom] {b : Book}

section
variable [E.Size] {F : Packet b.page}

lemma moving (hf : b.Moving F) {a a' φ} (h : Dance b a a' φ) (k X) :
    Clock.mode (F a') k (φ.pos X) = φ.mat (Clock.mode (F a) k X) := by
  let L : KM →ₗ[KC] KM := {
    toFun := φ.mat
    map_add' := by intros; simp only [Iso.mat, mul_add, add_mul]
    map_smul' := by intros; simp [Iso.mat]
  }
  change _ = L _
  rw [Clock.map_mode]
  unfold Clock.mode
  congr 1
  funext θ
  have e := hf h (rfl (a := θ)) (Set.mem_univ X)
  rw [Map.mat_apply] at e
  refine e.trans (congrArg φ.mat (Matrix.ext ?_))
  intro i j
  simp only [Matrix.map_apply, Map.scalar_apply, Bool.cond_false]

lemma moving_rest (hf : b.Moving F) (a k X) :
    Clock.mode (F (Sky.rest (a 2))) k ((Sky.turn a).pos X) =
      (Sky.turn a).mat (Clock.mode (F a) k X) := by
  apply moving hf
  exact .rest (by simp) (by simp [Sky.turn])

lemma moving_deck (hf : b.Moving F) {v t z} (ht : b.DeckT v t) (hz : b.DeckZ z)
    (v' k X) :
    let φ := Iso.az (t * b.ann.pocketUnit * b.ann.red) (z * b.ann.pocketUnit / 3)
    Clock.mode (F (Sky.rest (v' + v))) k (φ.pos X) =
      φ.mat (Clock.mode (F (Sky.rest v')) k X) := by
  intro φ
  let m : Air := ![-(t * b.ann.pocketUnit * b.ann.red), -(z * b.ann.pocketUnit / 3), v']
  have h : Dance b (Sky.rest v') m φ :=
    .rest (by simp [m]) (by simp [Sky.turn, m, φ])

  have e : Dance b (Sky.rest (v' + v)) m Iso.ident := by
    refine .beat ⟨?_, ?_⟩ rfl
    · simp [m]
      have e : b.cashUnit * z = b.mz * (z * b.ann.pocketUnit / 3) := by unfold Book.cashUnit; ring
      unfold Book.DeckZ Turn at hz
      rwa [← e]
    · unfold Cadence.RoundAt
      simpa [m, Book.DeckT] using ht
  rw [← moving hf h]
  simpa using (moving hf e k (φ.pos X)).symm

end

variable {a : Atlas b}

lemma deck {p} (hp : b.Shutter p) {y} (hy : Turn y) :
    b.Shutter (p + Pi.single 3 (b.ann.a * y)) := by
  constructor
  · simpa using hp.ap.turn hy
  · simpa using hp.depth
  · simpa using hp.floor

lemma deck_iff {p y} (hy : Turn y) :
    b.Shutter (p + Pi.single 3 (b.ann.a * y)) ↔ b.Shutter p := by
  have hn : Turn (-y) := by rw [Turn, neg_div]; exact IntK.neg hy
  exact ⟨fun h => by simpa [add_assoc, ← Pi.single_add] using deck h hn, fun h => deck h hy⟩

lemma deck_chart (s : Shelter a) {p} (hp : b.Shutter p) {y} (hy : Turn y) :
    b.ann.pocketChart (p + Pi.single 3 (b.ann.a * y)) = b.ann.pocketChart p := by
  apply (s.regular.chart_eq (s.shutter_pocket (deck hp hy)) (s.shutter_pocket hp)).mpr
  simp [Deck, Ann.pocket]

  rw [add_div, mul_div_cancel_left₀ _ s.regular.a.pos.ne', add_sub_cancel_left]
  exact ⟨by simp [Turn], hy⟩

open Engine.Aurora

lemma shutter {p q w} (hp : b.Shutter p) (hw : 0 ≤ w.x) (hq : q ∈ box (Widths.pocket w b) p) :
    b.Shutter q ∧ Price b.d (q 3 - p 3) := by
  have h₂ : High (2 * b.d) (q 2 - p 2) := (hq 2).mono (le_add_of_nonneg_right hw)
  have h₃ : Price b.d (q 3 - p 3) := (hq 3).price.mono (le_add_of_nonneg_right hw)
  refine ⟨shutter_iff.mpr ⟨(shutter_iff.mp hp).1.perturb_right
      (shutter_gap b).left.cost.low h₂, ?_, (ap_move (h₃.mono ?_)).mp hp.ap⟩, h₃⟩
  · simpa using h₂.price.add hp.depth
  · linarith only [d_pos b]

lemma zone {p} (hp : b.Shutter p) : p 2 ∈ G.Wx.field b.yr := by
  have m := shutter_mark hp
  apply Fuzzy.of_le
  rw [abs_of_pos m.pos]
  change p 2 ≤ 2.5 * b.dial.Hdiam
  linarith only [m.pos, m.le_H]

lemma width {p} (hp : b.Shutter p) (w : Widths) :
    (G.Wx.dayScope b.yr w.time w.x).width p = w.pocket b := by
  ext i
  fin_cases i
  · rfl
  · rfl
  · change b.d + w.x + G.Wx.kappa b.yr (p 2) / 2 = 2 * b.d + w.x
    rw [G.Wx.kappa_of_price b.yr hp.depth]
    change _ + (2 * b.d) / 2 = _
    ring
  · rfl

lemma probe {v : K → K} {p : K → KV 4} (hp : b.Shutter (p 0))
    (av : Arc v) (ap : Arc p) (w : Widths)
    (mv : Set.MapsTo v delta (disc w.time (v 0)))
    (mp : Set.MapsTo p delta (box (w.pocket b) (p 0))) :
    G.Wx.Probe b.ann (G.Wx.dayScope b.yr w.time w.x) (fun t => Sky.rest (v t)) p where
  fair := {
    arc := arc_pi_iff.mpr fun i => by unfold Sky.rest; split; exact av; exact .const _
    time _ := by simp
    axis _ _ := by simp
    pass ht := mv ht
  }
  arc := ap
  zone := zone hp
  move := by rwa [width hp w]

omit [Request] [Design] [Forecast] in
lemma middle {d : K} (h : central d) : K.real (-1.5) < d ∧ d < K.real 1.5 := by
  have k (x : K) (hx : max x 0 ≺ₖ₀ (1 : K)) : x < 1 := by
    simpa using lt_of_le_of_lt ((le_max_left x 0).trans (le_abs_self _))
      (hx.strict one_ne_zero).lt
  rw [map_neg, real_scientific]
  have H : (1:K) + 0.06 < 1.5 := by norm_num
  refine ⟨(neg_lt_neg H).trans ?_, (sub_lt_iff_lt_add.mp (k _ h.2)).trans H⟩
  have := k _ h.1
  exact (show -(1 + (0.06:K)) = -0.06 - 1 by rw [neg_add_rev, sub_eq_add_neg]).trans_lt
    (sub_lt_comm.mp this)

lemma mark (s : Shelter a) {x} (h : central (date a x)) :
    Fuzzy (shutter_floor b) x ∧ Price (2 * b.d) x := by
  have u : (1.5 : ℝ) < Rung.steps b.page + 2 := by
    linarith only [show (0 : ℝ) ≤ Rung.steps b.page by positivity]
  have g := s.day_gap u (show (-1.5 : ℝ) < 1.5 by norm_num)
  have l := s.depth_anti (middle h).2
  have r := s.depth_anti (middle h).1
  rw [s.depth_date] at l r
  exact ⟨Fuzzy.of_le ((((shutter_gap b).trans (s.floor_day u)).lt.trans l).le),
    (span g.left g.right (.of_le l.le) (.of_le r.le)).cost.price⟩

lemma admitted {X} (ap : b.dial.Admit b.ann 810 X) : b.dial.Admit b.ann 600 X :=
  ap.mono b.yr.nextScale.Δ_pos.le (by norm_num)

lemma lit (s : Shelter a) {X} (ap : b.dial.Admit b.ann 810 X)
    (time : central (a.cartDay X)) : b.Lit X :=
  s.admit_shutter (admitted ap) (mark s time).1 (mark s time).2

open Function

def pad (b : Book) (p : KV 4) :=
  update p 2 (max (-mon b.d) (min (p 2) (mon b.d)))

lemma liftPad : Lifts (pad b) := by
  apply LiftsOn.pi
  intro i
  by_cases h : i = 2
  · simp_rw [pad, h, update_self]
    exact (LiftsOn.const _).max ((LiftsOn.id.apply _).min (.const _))
  · simp_rw [pad, update_of_ne h]
    exact LiftsOn.id.apply _

lemma padPrice (p) : Price (largeCost b) (pad b p 2) := by
  have l : largeCost b ≤ b.d := by linarith only [large_d b, large_pos b]
  refine ((Price.mon b.d).mono l).of_abs_le ?_
  rw [pad, update_self, abs_of_pos (mon_pos _)]
  exact abs_le.mpr ⟨le_max_left .., max_le ((neg_nonpos.mpr
    (mon_pos _).le).trans (mon_pos _).le) (min_le_right ..)⟩

lemma eq_pad {p} (h : b.Shutter p) : pad b p = p := by
  obtain ⟨l, r⟩ := abs_lt.mp
    (h.depth.high (show b.d < _ by linarith only [d_pos b])).abs_lt_mon
  rw [pad, min_eq_left r.le, max_eq_right l.le, update_eq_self]

/-- Always chart through the pocket band, while catching the whole
audible signal. Allows proving liftability starting from an
*unrestricted* raw-mode field (`Lens.liftHear`). -/
def booth (b : Book) (p : KV 4) := b.ann.pocketChart (pad b p)

lemma target (s : Shelter a) (p) (ap : b.dial.Admit b.ann 810 (booth b p))
    (time : central (a.cartDay (booth b p))) : b.Shutter p := by
  obtain ⟨l, c⟩ := mark s time
  have hp := s.pocket (padPrice (b := b) p)
  rw [booth, s.chart_level (padPrice _)] at l c
  have y : b.Shutter (pad b p) := shutter_iff.mpr ⟨l, c,
    (Dial.admit_pocket s.regular hp).mp (admitted ap)⟩
  obtain ⟨lo, hi⟩ := abs_lt.mp
    (c.high (show b.d < _ by linarith only [d_pos b])).abs_lt_mon
  rw [pad, update_self, lt_max_iff, lt_min_iff] at lo
  rw [pad, update_self, max_lt_iff, min_lt_iff] at hi
  simp only [lt_self_iff_false, or_false, false_or] at lo hi
  rwa [pad, min_eq_left hi.2.le, max_eq_right lo.1.le, update_eq_self] at y

lemma liftPocket (s : Shelter a) : LiftsOn b.ann.pocketChart b.ann.pocketBand := by
  refine s.regular.chart_reg.lifts.comp (f := b.ann.pocket) ?_ fun _ h => h
  apply LiftsOn.pi
  intro i
  unfold Ann.pocket Ann.atDepth
  simp only [div_eq_mul_inv]
  fin_cases i <;> simp only <;>
    repeat' first | apply LiftsOn.const | apply LiftsOn.id.apply |
      apply LiftsOn.add | apply LiftsOn.mul

lemma liftBooth (s : Shelter a) : Lifts (booth b) :=
  (liftPocket s).comp liftPad (fun _ _ => s.pocket (padPrice _))

open G.Head
open scoped Engine.ArrayFast

section
variable [E.Size] [Socket]
variable {j : Jar b} {s : Show j} {f : Film b.page}

/-- A scalar component of the full response, with its χ-circle. -/
structure RollCall (s : Show j) (f : Film b.page) : Prop where
  canvas : s.canvas.Holds f
  dye_zero (d) : s.dyeE d 0 = 1
  lift {g} : CartInt g → ∀ a X, Lifts fun ξ => seat f (j.ring a ξ X) (0, g)
  mean {g} : CartInt g → ∀ a X,
    Clock.mode (curry f a) (enc 0 g 0) X =
      ∫ᶻ ξ, seat f (j.ring a ξ X) (0, g) ∂unitZ

namespace RollCall
variable (h : RollCall s f)
include h

lemma admits {g} (ig : CartInt g) {a X}
    (ne : Clock.mode (curry f a) (enc 0 g 0) X ≠ 0) :
    ∃ θ, s.Admits (a, θ, X) (0, g) := by
  by_contra h₀
  apply ne
  rw [h.mean ig]
  refine Eq.trans ?_ (integralZ_zero (unitZ (A := K)))
  refine integralZ_congr fun ξ _ => ?_
  by_contra nz
  exact h₀ ⟨_, h.canvas.carries (cartInt_prod.mpr ⟨.zero, ig⟩) nz⟩

lemma mean_mul {g} (ig : CartInt g) (a X) (z : KC) :
    z * Clock.mode (curry f a) (enc 0 g 0) X =
      ∫ᶻ ξ, z * seat f (j.ring a ξ X) (0, g) ∂unitZ := by
  rw [h.mean ig]
  exact map_integralZ _ _ (LinearMap.mul K KC z)

/-- Follow a pocket weather probe with arbitrary moving sky. Taking the
mean in χ, with this choice of origin at each point of the probe,
extracts the component's G mode without having to estimate the
(externally defined) phase of the origin. -/
lemma tune [IntegrationTheory] {g} (ig : CartInt g) {a p}
    (probe : G.Wx.Probe b.ann s.day a p) :
    Arc fun t =>
      let X := b.ann.pocketChart (p t)
      j.dyeG (a t, 0, X) g * Clock.mode (curry f (a t)) (enc 0 g 0) X := by
  simp_rw [h.mean_mul ig]
  apply arc_integralZ_finite
  · intro ξ _
    let d : K → SeatPoint := fun t => j.field (a t) ξ (p t)
    have pose : s.ZoomPose s.day d := ⟨a, fun _ => ξ, p, probe, .const _,
      fun _ _ => by simp, fun t _ => ⟨rfl, rfl, by simp [d, Jar.ring, Jar.field]⟩⟩
    have mem : s.motion d ∈ s.canvas.scans := Or.inl ⟨d, ⟨_, rfl, pose⟩, rfl⟩
    have paid : Arc (fun t => s.dye (d t) (0, g) * seat f (d t) (0, g)) :=
      h.canvas.tunes mem _ (cartInt_prod.mpr ⟨.zero, ig⟩)
    simpa only [Show.dye, h.dye_zero, one_mul] using! paid
  · intro t _
    exact (LiftsOn.const _).mul ((h.lift ig _ _).mono (Set.subset_univ _))

omit h [Request] [Design] [Forecast] [E.Size] [Socket] in
lemma sign_slow {w : ℝ} {F : K → KC} (h : Slow w F) {e : K} (he : e = 1 ∨ e = -1) :
    Slow w fun t => F (e * t) := by
  rcases he with rfl|rfl
  · simpa
  · simp only [neg_one_mul]
    obtain ⟨G, a, b⟩ := h
    exact ⟨_, a.comp (.neg .id) (by intro t ht; simpa [disc] using ht),
      fun t ht => b ⟨ht.1.neg, ht.2.neg⟩⟩

lemma glide [IntegrationTheory] [ArcTheory] [GenericTheory] (cold : s.cellar = none)
    {a X} (ho : s.Open X)
    (q : Shear b.page) (g : K → G.Head.Score b.page K) (ig : ∀ t, IntK t → CartInt (g t))
    {e : K} (he : e = 1 ∨ e = -1)
    (slide : ∀ t, q.slide (e * t) (0, g 0) = (0, g t)) (r)
    (cost : e * q.cost j.g (0, g 0) = r) :
    Slow (j.toll q.hue q.tag) (fun t =>
      KC.wave (t * r) * j.dyeG (a, 0, X) (g t) * Clock.mode (curry f a) (enc 0 (g t) 0) X) := by
  let v t := KC.wave (t * r) * j.dyeG (a, 0, X) (g t)
  have H (ξ) : Slow (j.toll q.hue q.tag) (fun t =>
        v t * seat f (j.ring a ξ X) (0, g t)) := by
    let d := j.ring a ξ X
    have mem : s.probe q d ∈ s.canvas.scans := Or.inr ⟨cold, q, d, ho, rfl⟩

    have paid : Slow (j.toll q.hue q.tag) (fun n =>
        KC.wave (n * q.cost j.g (0, g 0)) * s.dye d (q.slide n (0, g 0)) *
          seat f d (q.slide n (0, g 0))) :=
      h.canvas.tunes mem (0, g 0) (cartInt_prod.mpr ⟨.zero, ig _ .zero⟩)
    refine (sign_slow paid he).congr fun t _ => ?_
    dsimp only
    rw [slide, mul_comm e, mul_assoc t, cost, Show.dye]
    exact congrArg (fun z => KC.wave (t * r) * z * seat f d (0, g t))
      (by simp [h.dye_zero]; rfl)
  refine (slow_integralZ_finite (μ := unitZ) (fun ξ _ => H ξ) ?_).congr ?_
  · intro t ht
    exact (LiftsOn.const _).mul ((h.lift (ig _ ht.1) _ _).mono (Set.subset_univ _))
  · intro t ht
    exact (h.mean_mul (ig _ ht.1) ..).symm

end RollCall
end

section
omit [Request] [Design] [Forecast]
open Matrix

theorem pair_mat (φ : Iso) (A B : KM) :
    EE.pair (φ.mat A) (φ.mat B) = EE.pair A B := by
  have tr (P Q : KM) : EE.pair P Q = trace (P * Qᵀ) := by
    simp [EE.pair, trace, mul_apply]
  have o := φ.orth_mc
  rw [tr, tr, Iso.mat, Iso.mat, transpose_mul, transpose_transpose, transpose_mul,
    mul_assoc (φ.mc * _), ← mul_assoc φ.mcᵀ, o, one_mul, ← mul_assoc _ Bᵀ, trace_mul_cycle,
    ← mul_assoc, o, one_mul]

lemma tune_pair {d : K → KC} {A B : K → KM} (u : Arc A)
    (h : ∀ i j, Arc (fun t => d t * B t i j)) :
    Arc (fun t => d t * EE.pair (A t) (B t)) := by
  simp only [EE.pair, Finset.mul_sum]
  exact Arc.sum fun i _ => Arc.sum fun j _ =>
    ((arc_matrix_iff.mp u i j).mul (h i j)).congr (fun _ _ => mul_left_comm ..)

lemma glide_pair {w : ℝ} {d : K → KC} {B : K → KM} (A : KM)
    (h : ∀ i j, Slow w (fun t => d t * B t i j)) :
    Slow w (fun t => d t * EE.pair A (B t)) := by
  simp only [EE.pair, Finset.mul_sum]
  exact Slow.sum fun i _ => Slow.sum fun j _ =>
    ((Slow.const (A i j)).mul (h i j)).congr (fun _ _ => mul_left_comm ..)

end

omit [Request] [Design] [Forecast] in
lemma dual {ι : Type} [Finite ι] {F : MP ι} (h : ∀ z i j, star (F z i j) = F z i j) (k X) :
    Clock.mode F (-k) X = (Clock.mode F k X).map star := by
  ext i j : 1
  rw [Matrix.map_apply, Clock.mode_entry, Clock.mode_entry, Clock.mode, Clock.mode]
  rw [← starRingEnd_apply, conj_fourierCoeffZ]
  simp only [starRingEnd_apply, h]

lemma dye_zero {j : Jar b} (s : Show j) (d) : s.dyeE d 0 = 1 := by
  have : s.wage d 0 = 0 := by
    unfold Show.wage
    split
    · simp [Program.wage, Atlas.theme, Program.echo, Atlas.note]
    · rfl
  simp [Show.dyeE, this]

variable [E.Size] [Socket]

lemma readout [FourierTheory] [IntegrationTheory] {j : Jar b} {s : Show j} {f}
    (h : s.canvas.Holds f) : RollCall s f where
  canvas := h
  dye_zero := dye_zero s
  lift _ a x := (lifts_seat_angle h.regular.width.lifts a x _).comp
    (.sub .id (.const _)) (fun _ _ => trivial)
  mean {g} _ a x := by
    refine (mode_enc h.regular.width.lifts a 0 g 0 x).trans ?_
    have eq := fourierCoeffZ_translate (lifts_seat_angle h.regular.width.lifts a x (0, g))
      (periodic_seat h.regular.loop a x _) (-j.yaw a x) .zero
    simpa [fourierCoeffZ_zero_index, Jar.ring, sub_eq_add_neg] using eq.symm

section
omit [E.Size] [Socket]

omit [Request] [Design] [Forecast] in
lemma pixel (v : Fin 24) :
    ∃ (n : Fin 23) (e : K), (e = 1 ∨ e = -1) ∧ ∀ k, e * G.Head.Label.single v k n = k := by
  cases v using Fin.lastCases with
  | last =>
    exact ⟨0, -1, Or.inr rfl, fun k => by
      rw [neg_one_mul]; exact neg_eq_iff_eq_neg.mpr (Label.single_last ..)⟩
  | cast n =>
    exact ⟨n, 1, Or.inl rfl, fun k => by simp [Label.single_castSucc]⟩

lemma shear {m} (t : Target m) (k l z : K) (r : Roll m K) :
    let g n := t.spoke k l (z + n * k)
    ∃ (q : Shear m) (e : K), q.hue = t.hue ∧ q.tag = dims.stamp ∧ (e = 1 ∨ e = -1) ∧
      (∀ n, q.slide (e * n) (0, g 0) = (0, g n)) ∧
      e * q.cost r (0, g 0) = k * r.pool t.pool + l / r.mesh t.hue := by
  simp only [zero_mul, add_zero]
  obtain ⟨i, e, he, h⟩ := pixel t.vertex
  let q : Shear m := ⟨t.hue, t.pool, i, dims.stamp⟩
  let g := t.spoke k l z
  have ek : e * q.knot g = k := by
    change e * (t.spoke k l z t.hue).1.1 t.pool i = k
    simp [t.spoke_hue, t.embed_pool, h]
  have el : e * q.tick g = l := by
    change e * (t.spoke k l z t.hue).1.2 t.pool i = l
    simp [t.spoke_hue, t.embed_pool, h]
  refine ⟨q, e, rfl, rfl, he, fun n => ?_, ?_⟩
  · have hz : Shear.mask q.hue (n * k) = t.spoke 0 0 (n * k) := by
      simp only [Target.spoke, map_zero]
      rfl
    rw [q.slide_G, mul_comm e, mul_assoc n, ek, hz, ← t.spoke_add, add_zero, add_zero]
  · rw [q.cost_apply, q.a_zero, q.b_zero, mul_add, ← mul_assoc, ek, ← mul_div_assoc, el]

lemma hard_here {m} (t : Target m) {k l z} (hn : k ≠ 0) :
    (t.spoke k l z t.hue).hard ≠ 0 :=
  fun e => Hard.play_iff.mp (Hard.play_of_sec (t.hard_sec_spoke hn l z)) (congrArg Hard.knot e)

lemma hard {m} (t : Target m) {k l z} (hn : k ≠ 0) :
    (t.spoke k l z).hard ≠ 0 :=
  fun e => hard_here t hn (congrFun e t.hue)

end

open Engine.Microwave G.Lyre
open scoped Classical
variable {o : Office b} {σ : Skin b.page} {F : Packet b.page}

local notation "W" => (age.widths b)

/-- Domain of the joint-lifting test. -/
abbrev Slot := K × K × K × K × KV 4

namespace Slot
variable (s : Slot)
abbrev k := s.1
abbrev l := s.2.1
abbrev z := s.2.2.1
abbrev v := s.2.2.2.1
abbrev p := s.2.2.2.2
def page : Set Slot := {s | IntK s.k ∧ IntK s.l ∧ IntK s.z}
end Slot

section
variable (o σ)

abbrev ink (t : Target b.page) (s : Slot) :=
  o.dyeG (Sky.rest s.v, 0, b.ann.pocketChart s.p) (t.spoke s.k s.l s.z)

/-- G properties needed to analyze the buyer's ear. In addition to
access for the *placement* problem we know the badge itself is analytic,
and can lift the demodulator jointly on the graded spot domain. We do
**not** suppose that the spot is detectable in either direction. -/
structure Lens : Prop where
  shelter : Shelter o.a
  wick : Wick o.toJar
  access : Access o.toJar σ
  toll (h) : o.toll h dims.stamp = b.f * h.band.pulse
  price (t : Target b.page) {p} : p ∈ Spot o.toJar t.hue →
    Price (-(b.f * b.page.v 219)) (badge σ t (b.ann.pocketChart p))
  hol (t : Target b.page) {p} : p ∈ Spot o.toJar t.hue →
    Hol (badge σ t ∘ b.ann.pocketChart) (box ((W).pocket b) p)
  lift (t) : LiftsOn (badge σ t ∘ b.ann.pocketChart) (Spot o.toJar t.hue)
  ink_lift (t) : LiftsOn (ink o t) {s ∈ Slot.page | s.p ∈ Spot o.toJar t.hue}
  unit (t : Target b.page) {p} : p ∈ Spot o.toJar t.hue →
    ∀ {k l z}, CartInt (t.spoke k l z) → ∀ v,
      ExactPrice 0 (o.dyeG (Sky.rest v, 0, b.ann.pocketChart p) (t.spoke k l z))
  deck (t : Target b.page) {p v T Z} : p ∈ Spot o.toJar t.hue → b.DeckT v T → b.DeckZ Z →
    let X := b.ann.pocketChart p
    let Y := b.ann.pocketChart (slide T Z p)
    let φ := Iso.az (T * b.ann.pocketUnit * b.ann.red) (Z * b.ann.pocketUnit / 3)
    φ.pos X = Y ∧ (∀ i, badge σ t Y i = φ.mat (badge σ t X i)) ∧
    ∀ {k l z}, CartInt (t.spoke k l z) → ∀ a,
      o.dyeG (Sky.rest (a + v), 0, Y) (t.spoke k l z) = o.dyeG (Sky.rest a, 0, X) (t.spoke k l z)
end

lemma canv (hf : Signal o F) (i j) : (age.showing o.toJar).canvas.Holds
    (fun z => F z.1 z.2 i j) :=
  (hf.has i j).1

section
variable [FourierTheory] [IntegrationTheory]

lemma admits (hf : Signal o F) {g} (ig : CartInt g) {a X}
    (ne : Clock.mode (F a) (enc 0 g 0) X ≠ 0) :
    ∃ θ, (age.showing o.toJar).Admits (a, θ, X) (0, g) := by
  by_contra h
  apply ne
  ext i j : 1
  rw [Clock.mode_entry]
  exact not_not.mp (fun h' => h ((readout (canv hf i j)).admits ig h'))

structure Caught (o : Office b) (X : KV 4) (t : Target b.page) (k l z : K) : Prop where
  soft : o.soft X t.hue
  hard : o.hard .cut X t.hue
  time : central (o.a.cartDay X)
  budget : RawBudget b.f o.g 0 (t.spoke k l z)

lemma catch_spoke (hf : Signal o F) {a X} {t : Target b.page} {k l z}
    (hn : k ≠ 0) (ig : CartInt (t.spoke k l z))
    (ne : Clock.mode (F a) (enc 0 (t.spoke k l z) 0) X ≠ 0) :
    Caught o X t k l z := by
  obtain ⟨_, h⟩ := admits hf ig ne
  exact ⟨h.light.soft _ (fun e => hard_here t hn (congrArg Row.hard e)),
    h.light.hard _ (hard_here t hn),
    hf.time ig (hard t hn) ne, h.budget⟩
end

/-- Raw mode gated only on knot. At integral slots the discontinuous gate
is lifted, since k cannot lie strictly between -1 and 1 except for 0. -/
def knob (b : Book) (F : Packet b.page) (t : Target b.page) (s : Slot) : KM :=
  if s.k = 0 then 0 else Clock.mode (F (Sky.rest s.v)) (enc 0 (t.spoke s.k s.l s.z) 0) (booth b s.p)

namespace Lens
variable (h : Lens o σ)
include h

lemma liftKnob [FourierTheory] (hf : Signal o F) (t) : LiftsOn (knob b F t) Slot.page := by
  have u : LiftsOn (fun s : Slot =>
      Clock.mode (F (Sky.rest s.v)) (enc 0 (t.spoke s.k s.l s.z) 0) (booth b s.p)) Slot.page := by
    unfold Clock.mode
    refine liftsOn_fourierCoeffZ ?_ (liftsOn_enc (.const _) ?_ (.const _))
    · refine .matrix (fun i j => (canv hf i j).regular.width.lifts.comp
        (.pair (f := fun z => Sky.rest (Slot.v z.1)) ?_
          (.pair LiftsOn.id.snd ((liftBooth h.shelter).comp
          LiftsOn.id.fst.snd.snd.snd.snd (fun _ _ => trivial)))) (fun _ _ => trivial))
      apply LiftsOn.pi
      intro m
      unfold Sky.rest
      split
      · exact LiftsOn.id.fst.snd.snd.snd.fst
      · exact .const _
    · exact t.lifts_spoke.comp (f := fun s : Slot => (s.k, s.l, s.z))
        (.pair LiftsOn.id.fst (.pair LiftsOn.id.snd.fst
        LiftsOn.id.snd.snd.fst))
        (fun _ _ => trivial)
  have c : LiftsOn (fun s : Slot => min 1 |s.k|) Slot.page :=
    (LiftsOn.const _).min LiftsOn.id.fst.abs
  refine (c.smul u).congr fun s hs => ?_
  unfold knob
  split
  · simp [‹s.k = _›]
  have e : 1 ≤ |s.k| := by
    cases lt_or_gt_of_ne ‹s.k ≠ _› with
    | inl n =>
      rw [abs_of_neg n]
      linarith only [IntK.add_one_le hs.1 .zero n]
    | inr n =>
      rw [abs_of_pos n]
      simpa using IntK.add_one_le .zero hs.1 n
  dsimp only
  rw [min_eq_left e, one_smul]

omit [Socket] in
lemma priceEar {r : ℝ} (t : Target b.page) {k l z} (ig : CartInt (t.spoke k l z))
    (v p) {X} (hX : Price r X) :
    Price (r - (b.f * b.page.v 219)) (ear o.toJar σ t k l z v p X) := by
  dsimp only [ear]
  split
  case isFalse => exact .zero
  rename_i hp
  intro i
  have hB := h.price t hp.2 i
  rw [show r - (b.f * b.page.v 219) = 0 + (-(b.f * b.page.v 219) + r) by ring]
  exact (h.unit t hp.2 ig v).price.mul (.sum fun a _ => .sum fun b _ => (hB a b).mul (hX a b))

lemma priceHear {r : ℝ} {F' : Packet b.page}
    (hp : ∀ g, CartInt g → g.hard ≠ 0 → ∀ a,
      Price r (Clock.mode (F a) (enc 0 g 0) - Clock.mode (F' a) (enc 0 g 0))) :
    Price (r - (b.f * b.page.v 219)) (hear o.toJar σ F - hear o.toJar σ F') := by
  intro t k l z v p
  simp only [Pi.sub_apply, hear]
  split
  case isFalse =>
    rw [sub_zero]; exact .zero
  rename_i hs
  have ig := t.cartInt_spoke.mpr hs
  by_cases hn : k ≠ 0
  · change Price _ (earLin o.toJar σ t k l z v p _ - earLin o.toJar σ t k l z v p _)
    rw [← map_sub]
    exact h.priceEar t ig v p (hp _ ig (hard t hn) (Sky.rest v) (b.ann.pocketChart p))
  · simp only [ear, hn, false_and, ite_false, sub_zero]
    exact .zero

omit h in
lemma shift (t : Target b.page) {s : Slot} (hs : s ∈ Slot.page) :
    hear o.toJar σ F t s.k s.l s.z s.v s.p =
      ear o.toJar σ t s.k s.l s.z s.v s.p (knob b F t s) := by
  dsimp only [hear]
  rw [ite_eq_left (show IntK s.k ∧ IntK s.l ∧ IntK s.z from hs)]
  dsimp only [ear]
  split
  · rename_i hp
    rw [knob, ite_eq_right hp.1, booth, eq_pad hp.2.1]
  · rfl

section
variable [FourierTheory] [IntegrationTheory]

lemma spot (hf : Signal o F) (t) {s : Slot} (hs : s ∈ Slot.page)
    (ne : knob b F t s ≠ 0) : s.k ≠ 0 ∧ s.p ∈ Spot o.toJar t.hue := by
  unfold knob at ne
  split at ne
  · contradiction
  rename_i hn
  have c := catch_spoke hf hn (t.cartInt_spoke.mpr hs) ne
  have shutter := target h.shelter s.p (h.wick.ap c.soft) c.time
  rw [booth, eq_pad shutter] at c
  exact ⟨hn, shutter, c.soft⟩

/-- Lift through the spot gate; lift the weights only on the support
of a *globally lifted* mode, using the uniform price amplification. -/
lemma liftHear (hf : Signal o F) (t) :
    LiftsOn (fun s : Slot => hear o.toJar σ F t s.k s.l s.z s.v s.p) Slot.page := by
  have u := h.liftKnob hf t
  refine clip u ?_ ?_
  · let d : Set Slot := {s ∈ Slot.page | knob b F t s ≠ 0}
    have v {s} (hs : s ∈ d) := h.spot hf t hs.1 hs.2
    have bge := (h.lift t).comp (f := Slot.p) LiftsOn.id.snd.snd.snd.snd
      (fun _ hs => (v hs).2)
    have x : LiftsOn (knob b F t) d := u.mono fun _ hs => hs.1
    have lead : LiftsOn (ink o t) d := (h.ink_lift t).mono fun _ hs => ⟨hs.1, (v hs).2⟩
    exact (LiftsOn.pi fun i => lead.mul (.sum fun a _ => .sum fun b _ =>
      ((bge.apply i).entry a b).mul (x.entry a b))).congr (fun s hs => by
        rw [shift t hs.1, ear]
        dsimp only
        rw [ite_eq_left (v hs)]
        rfl)
  · intro p
    refine ⟨p + 1 + (b.f * b.page.v 219), fun s hs high => ?_⟩
    rw [shift t hs]
    exact (h.priceEar t (t.cartInt_spoke.mpr hs) _ _ high.price).high
      (by rw [add_sub_cancel_right]; linarith only)

/-- Bid weather at a single digit. Move over a spot box; only the
already demodulated G mode is put through the weather probe, not
some independent weather rule for the raw mode. -/
lemma arcCell (hf : Signal o F) (t : Target b.page) {k l z} (hn : k ≠ 0)
    (hs : IntK k ∧ IntK l ∧ IntK z) (v p i) :
    Hol (fun x : K × KV 4 => hear o.toJar σ F t k l z x.1 x.2 i)
      (disc (W).pass v ×ˢ box ((W).pocket b) p) := by
  simp only [hear, ite_eq_left hs, ear]
  have wide := (h.access.pitchfork t.hue)
  by_cases hp : p ∈ Spot o.toJar t.hue
  swap
  · refine (Hol.const 0).congr ?_
    intro x hx
    dsimp only
    split
    · rename_i e
      exact absurd (wide.wide e.2 (by rw [box_eq hx.2]; simp)) hp
    rfl
  intro g ag mg
  have badgeArc := (h.hol t hp).apply i ag.snd (fun _ ht => (mg ht).2)
  have mc := mg zero_mem_delta
  have w := probe (wide.wide hp mc.2).1 ag.fst ag.snd W
    (by change Set.MapsTo _ _ (disc (W).pass _); rw [disc_eq mc.1]; exact fun _ ht => (mg ht).1)
    (by rw [box_eq mc.2]; exact fun _ ht => (mg ht).2)
  refine Arc.congr (tune_pair badgeArc (B := fun s =>
    Clock.mode (F (Sky.rest (g s).1)) (enc 0 (t.spoke k l z) 0) (b.ann.pocketChart (g s).2))
    (d := fun s => o.dyeG (Sky.rest (g s).1, 0, b.ann.pocketChart (g s).2) (t.spoke k l z)) ?_) ?_
  · intro i j
    simp_rw [Clock.mode_entry]
    exact (readout (canv hf i j)).tune (t.cartInt_spoke.mpr hs) w
  · intro s hs'
    dsimp only
    rw [ite_eq_left (And.intro hn (wide.wide hp (mg hs').2))]
    rfl

lemma texts (hf : Signal o F) (t k l z i) :
    Text.Valid b (fun v p => hear o.toJar σ F t k l z v p i) W := by
  have hz : Text.Valid b (fun _ _ => 0) W :=
    ⟨.const _, fun _ _ _ _ => rfl, fun _ _ => .const _⟩
  by_cases hs : IntK k ∧ IntK l ∧ IntK z
  swap
  · simp only [hear, ite_eq_right hs]; exact hz
  by_cases hn : k ≠ 0
  swap
  · simp only [hear, ite_eq_left hs, ear, hn, false_and, ite_false]; exact hz
  refine ⟨?_, ?_, fun v p => h.arcCell hf t hn hs v p i⟩
  · exact ((h.liftHear hf t).apply i).comp (f := fun x => (k, l, z, x))
      (.pair (.const _) (.pair (.const _) (.pair (.const _) .id))) (fun _ _ => hs)
  intro v T Z ht hz a p
  have fork := h.access.pitchfork t.hue
  have iff' : slide T Z p ∈ Spot o.toJar t.hue ↔ p ∈ Spot o.toJar t.hue := by
    refine ⟨fun hp => ?_, fun hp => fork.slide hp ..⟩
    have e : slide (-T) (-Z) (slide T Z p) = p := by
      funext i
      fin_cases i <;> simp [Ext.T.Glide.slide] <;> rfl
    exact e ▸ fork.slide hp (-T) (-Z)
  simp only [hear, ite_eq_left hs, ear, iff']
  split
  case isFalse => rfl
  rename_i hp
  obtain ⟨ex, eb, ed⟩ := h.deck t hp.2 ht hz
  dsimp only
  rw [ed (t.cartInt_spoke.mpr hs), eb, ← ex, moving_deck hf.moving ht hz, pair_mat]

set_option backward.isDefEq.respectTransparency.types false in
/-- Admissibility, including shear on bids. Here we use an ambient
shear test of the through-output; pitchfork or badge analyticity
is not needed **for shear**, but is used in the weather part. -/
lemma hears [ArcTheory] [GenericTheory] (hf : Signal o F) :
    Rx.Valid o.toJar (hear o.toJar σ F) where
  lifts := h.liftHear hf
  text := h.texts hf
  supp {t k l z v p} ne := by
    dsimp only [hear] at ne
    split at ne
    case isFalse => contradiction
    rename_i hs
    have hp : k ≠ 0 ∧ p ∈ Spot o.toJar t.hue := by
      by_contra hz
      exact ne (ite_eq_right hz)
    have c := catch_spoke hf (a := Sky.rest v) (X := b.ann.pocketChart p) hp.1
        (t.cartInt_spoke.mpr hs) (by
      intro zero
      apply ne
      rw [zero]
      exact (earLin o.toJar σ t k l z v p).map_zero)
    exact ⟨hs.1, hs.2.1, hs.2.2, hp.1, c.budget, hp.2, c.hard, by
      rw [← o.a.cartDay_pocket h.shelter.regular (h.shelter.shutter_pocket hp.2.1)]
      exact c.time⟩
  real t k l z v p i := by
    have neg (x : K) : IntK (-x) ↔ IntK x :=
      ⟨fun h => neg_neg x ▸ h.neg, IntK.neg⟩
    simp only [hear, neg]
    split
    case isFalse => simp
    rw [t.spoke_neg, show enc (m := b.page) 0 (-(t.spoke k l z)) 0 = -enc 0 (t.spoke k l z) 0 by
      simpa only [neg_zero] using enc_neg 0 (t.spoke k l z) 0,
      dual (hf.real _), ear_neg]
    simp only [neg_neg, Pi.star_apply]
  period hy t k l z v p := by
    simp only [hear, ear, Spot, Set.mem_ofPred_eq, deck_iff hy]
    by_cases hp : b.Shutter p
    · rw [deck_chart h.shelter hp hy]
      funext i
      split_ifs <;> rfl
    · simp only [hp, false_and, and_false, ite_false]
  slow t {k l z} hk hl hz v p i := by
    have hs n (hn : IntK n) : IntK k ∧ IntK l ∧ IntK (z + n * k) :=
      ⟨hk, hl, hz.add (hn.mul hk)⟩
    simp only [hear, ear]
    split_ifs
    case neg =>
      simp only [ite_self, Pi.zero_apply, mul_zero]
      exact .const _
    obtain ⟨q, e, vh, vt, he, st, cost⟩ := shear t k l z o.g
    let g n := t.spoke k l (z + n * k)
    let r := k * o.g.pool t.pool + l / o.g.mesh t.hue
    have ho : (age.showing o.toJar).Open (b.ann.pocketChart p) :=
      Or.inl (by change Stage.cut ≠ Stage.late; decide)
    rw [← h.toll, ← vt]
    refine Slow.congr (glide_pair (d := fun n => KC.wave (n * r) *
      o.dyeG (Sky.rest v, 0, b.ann.pocketChart p) (g n)) (B := fun n =>
        Clock.mode (F (Sky.rest v)) (enc 0 (g n) 0) (b.ann.pocketChart p))
      (badge σ t (b.ann.pocketChart p) i) ?_) ?_
    · intro i j
      simp_rw [Clock.mode_entry]
      have u := (readout (canv hf i j)).glide (a := Sky.rest v) rfl ho q g
        (fun n hn => t.cartInt_spoke.mpr (hs n hn)) he st r cost
      rwa [vh] at u
    · intro n hn
      dsimp only
      rw [ite_eq_left (hs n hn.1), mul_assoc]

end
end Lens
end Flick
end

/-! ## Reading the badge -/

section
namespace Payer
open ZoomCalc T.Glide Rotate G.Lyre G.Head Place Engine Engine.Aurora Engine.Kiln Igniter
open Flick
open scoped Classical Matrix

variable [Request] [Design] [Forecast] [Zoom] {m : Menu} {b : Book}

/-- Values read off a pin, for one badge velocity. -/
abbrev Panel := KV 4 × (Fin 2 → KV 4) × K × (Fin 2 → KM)

section
variable (σ : Skin m) (h : G.Hue m) (v : Fin 2 → K) (A : Ann K)

def panel (a : DSL.Coord K) : Panel :=
  (σ.kit.du h a, σ.kit.cov h a, σ.kit.amp h a, fun i => σ.kit.badge h v i a)

def azimuth (t z : K) : Rotate.Map := ⟨.az t z, false⟩

structure Rolled (φ : Iso) (P Q : Panel) : Prop where
  du : Q.1 = φ.m *ᵥ P.1
  cov (i) : Q.2.1 i = φ.m *ᵥ (P.2.1 i)
  amp : Q.2.2.1 = P.2.2.1
  badge (i) : Q.2.2.2 i = φ.mat (P.2.2.2 i)

variable [E.Size] {σ h A}

lemma lit (pkg : σ.Package A) {X} (hp : X ∈ σ.footprint h) :
    σ.b.Lit h (pin σ h X) ∧ (σ.b.chart h).pos (pin σ h X) = X :=
  let e := Classical.epsilon_spec hp
  ⟨pkg.attached h e.1, e.2⟩

lemma roll (pkg : σ.Package A) {a a'} (ha : σ.b.Lit h a) (ha' : σ.b.Lit h a')
    {t z} (e : (σ.b.chart h).pos a' = (Iso.az t z).pos ((σ.b.chart h).pos a)) :
    Rolled (.az t z) (panel σ h v a) (panel σ h v a') := by
  have ax : Axial (azimuth t z) := ⟨t, z, rfl⟩
  obtain ⟨d, c, b⟩ := (pkg.ribbon h).slide ax ha ha' e
  refine ⟨d, c, b, fun i => ((pkg.glint h v i).slide ax ha ha' e).trans ?_⟩
  rw [Map.mat_apply]
  refine congrArg _ (Matrix.ext fun i j => ?_)
  simp [Map.scalar_apply, azimuth, panel]

lemma roll_id (pkg : σ.Package A) {a a'} (ha : σ.b.Lit h a) (ha' : σ.b.Lit h a')
    (e : (σ.b.chart h).pos a = (σ.b.chart h).pos a') :
    panel σ h v a = panel σ h v a' := by
  have u := roll v pkg ha' ha (t := 0) (z := 0) (by simpa)
  rw [Iso.az_zero] at u
  exact Prod.ext (by simpa using u.du) (Prod.ext (funext fun i => by simpa using u.cov i)
    (Prod.ext u.amp (funext fun i => by simpa using u.badge i)))

lemma lift (pkg : σ.Package A) :
    LiftsOn (panel σ h v) {a | σ.b.Lit h a} :=
  let ⟨u, c, b⟩ := (pkg.ribbon h).lifts
  u.pair (c.pair (b.pair (.pi fun i => (pkg.glint h v i).lifts.mono (Set.subset_univ _))))

lemma arc [ArcTheory] (pkg : σ.Package A) {a : K → DSL.Coord K}
    (ha : ∀ t ∈ delta, σ.b.Lit h (a t))
    (p : Arc ((σ.b.wing h).pol 0 ∘ a)) (j : Arc (fun t => (σ.b.jac h (a t))⁻¹)) :
    Arc (panel σ h v ∘ a) :=
  let ⟨u, c, b⟩ := (pkg.ribbon h).hol ha p.hol j.hol
  have pin := hol_pi_iff.mpr (fun i => (pkg.glint h v i).hol ha p.hol j.hol)
  (u.pair (c.pair (b.pair pin))) .id (fun _ h => h)

end

variable [E.Size]
abbrev Court (m : Menu) := G.Yard m (Fin 3)

section
variable (j : Jar b) (y : Court b.page)

abbrev board : Igniter.Board j.a := fun c t => j.a.works c (.cut t)

abbrev w (b : Book) := age.widths b
abbrev paint (z : KV 3 × K4 × G.Head.Score b.page K) := j.dyeG (z.1, 0, z.2.1) z.2.2

structure Paintable : Prop where
  lift : LiftsOn (paint j) {z | ∀ q, IntK (z.2.2.write q)}
  unit (a x s) : (∀ q, IntK (s.write q)) → (∀ h, s h ≠ 0 → x ∈ y.patch h) →
    paint j (a, x, s) * star (paint j (a, x, s)) = 1
  deck (a c x s t z) : (∀ q, IntK (s.write q)) → (∀ h, s h ≠ 0 → x ∈ y.patch h) →
    Turn (t + c 0 - a 0) → Turn ((z + c 1 - a 1) * b.mz) →
    paint j (a, x, s) = paint j (c, (Iso.az t z).pos x, s)

structure Layout : Prop where
  ready : b.Ready
  shelter : Band.Shelter j.a
  wick : Wick j
  supply : Supply j (board j)
  stamp (h) : j.toll h dims.stamp = b.f * h.band.pulse
  day : y.Day
  venue : G.Wx.venue b.yr b.ann (w b).time (w b).x ⊆ y.poses
  paint : Paintable j y
  patch {X h} : j.soft X h → X ∈ y.patch h
  finder (h) : ∃ f : KV 4 → DSL.Coord K, LiftsOn f b.ann.pocketBand ∧
    ∀ p ∈ b.ann.pocketBand, Stave.Bright ((y.b.chart h).pad (b.ann.pocketChart p)) →
      y.b.Lit h (f p) ∧ (y.b.chart h).pos (f p) = b.ann.pocketChart p
  vel (t : Target b.page) : Price 0 (y.b.vel t.pool t.vertex)
  pkg : y.skin.Package b.ann
  fee : y.skin.f = b.f
end

namespace Layout

abbrev image (b : Book) (y : Court b.page) (h : G.Hue b.page) (v : Fin 2 → K) :=
  panel y.skin h v ∘ pin y.skin h ∘ b.ann.pocketChart

variable {j : Jar b} {y : Court b.page} {h : G.Hue b.page}
variable (l : Layout j y)
include l

lemma wide {p} (hp : p ∈ Spot j h) :
    box ((w b).pocket b) p ⊆ Spot j h := by
  intro q hq
  have xr := Book.dayX_range (f_pos b) (t := 0.6) ⟨by norm_num, by
    linarith only [show 0 ≤ (Rung.steps b.page : ℝ) by positivity]⟩
  obtain ⟨s, d⟩ := shutter hp.1 (w := w b) ((blank_pos b).le.trans xr.1) hq
  exact ⟨s, (l.wick.span hp.1 s d).1.mp hp.2⟩

lemma slideSpot {p} (hp : p ∈ Spot j h) (t z) : slide t z p ∈ Spot j h :=
  have u : slide t z p 2 = p 2 := by simp [slide]
  have v : slide t z p 3 = p 3 := by simp [slide]
  have s : b.Shutter (slide t z p) :=
    ⟨by rw [v]; exact hp.1.ap, by rw [u]; exact hp.1.depth, by rw [u]; exact hp.1.floor⟩
  ⟨s, (l.wick.span hp.1 s (by rw [v, sub_self]; exact .zero)).1.mp hp.2⟩

lemma atPin {p} (hp : p ∈ Spot j h) :
    y.b.Lit h (pin y.skin h (b.ann.pocketChart p)) ∧
      (y.b.chart h).pos (pin y.skin h (b.ann.pocketChart p)) = b.ann.pocketChart p :=
  lit l.pkg (l.patch hp.2).2.2

lemma liftPanel (v) : LiftsOn (image b y h v) (Spot j h) := by
  obtain ⟨f, lf, hf⟩ := l.finder h
  have sub : Spot j h ⊆ b.ann.pocketBand := fun _ hp => l.shelter.shutter_pocket hp.1
  have e {p} (hp : p ∈ Spot j h) := hf p (sub hp) (l.pkg.pad h (l.patch hp.2).2.2)
  exact ((lift v l.pkg).comp (lf.mono sub) (fun _ hp => (e hp).1)).congr fun p hp =>
    roll_id v l.pkg (e hp).1 (l.atPin hp).1 ((e hp).2.trans (l.atPin hp).2.symm)

lemma holPanel [ArcTheory] (v) {p} (hp : p ∈ Spot j h) :
    Hol (image b y h v) (box ((w b).pocket b) p) := by
  intro g ag mg
  have u {t} (ht : t ∈ delta) := l.wide hp (mg ht)
  have c := u zero_mem_delta
  have w := probe c.1 (.const 0) ag (w b) (by simp [Set.MapsTo])
    (by rw [box_eq (mg zero_mem_delta)]; exact mg)
  let z t := (Sky.rest 0, b.ann.pocketChart (g t))
  obtain ⟨a, m⟩ := l.day.kin (z := z) (l.venue w.trip) zero_mem_delta (l.patch c.2)
  have ha t (ht : t ∈ delta) := l.pkg.attached h (m.witness t ht).1
  refine (arc v l.pkg ha m.pol m.ijac).congr fun t ht =>
    roll_id v l.pkg (ha t ht) (l.atPin (u ht)).1 ((m.witness t ht).2.trans (l.atPin (u ht)).2.symm)

lemma turnPanel (v) {p} (hp : p ∈ Spot j h) (t z) :
    Rolled (Iso.az (t * b.ann.pocketUnit * b.ann.red) (z * b.ann.pocketUnit / 3))
      (image b y h v p) (image b y h v (slide t z p)) := by
  have b' := l.atPin (l.slideSpot hp t z)
  apply roll v l.pkg (l.atPin hp).1 b'.1
  rw [b'.2, (l.atPin hp).2]
  exact Geo.Spring.slide_chart l.shelter.regular (l.shelter.shutter_pocket hp.1) t z

lemma fork [ArcTheory] (h) : Pitchfork j y.skin h where
  slide := l.slideSpot
  wide := l.wide
  lifts :=
    let f := l.liftPanel (h := h) 0
    ⟨f.fst, f.snd.fst, f.snd.snd.fst⟩
  hol hp :=
    let f := l.holPanel 0 hp
    ⟨f.fst, f.snd.fst, f.snd.snd.fst⟩
  amp hp := ((l.pkg.ribbon h).bound (l.atPin hp).1).amp
  turn hp t z :=
    let r := l.turnPanel 0 hp t z
    ⟨r.du, r.cov, r.amp⟩

lemma access [ArcTheory] : Access j y.skin where
  pitchfork := l.fork
  auth := by
    refine ⟨_, l.supply, fun t p hp hh => ⟨?_, fun c hc hw => ?_⟩⟩
    · exact (Dial.admit_pocket l.shelter.regular (l.shelter.shutter_pocket hp.1)).mp
        ((l.wick.ap hp.2).mono b.yr.nextScale.Δ_pos.le (by norm_num))
    refine ⟨l.wick.schedule hc hw hp.1 hp.2 hh, fun q hq hqw => ?_⟩
    have gap : Price b.d (q 3 - p 3) := by simpa using hqw.2.sub hw.2
    exact ((l.wick.span hp.1 hq gap).2 hp.2 _).mp hh

omit l [E.Size] in
lemma keys {s : G.Head.Score m K} (hs : CartInt s) : ∀ q, IntK (s.write q) := by
  rintro ⟨h, q⟩
  cases q with
  | knot p i => exact hs ⟨h, .inl (.inl ⟨p, i, ()⟩)⟩
  | tick p i => exact hs ⟨h, .inl (.inr ⟨p, i, ()⟩)⟩
  | mask => exact hs ⟨h, .inr ()⟩

lemma paints {t : Target b.page} {k i z p} (hp : p ∈ Spot j t.hue) :
    ∀ h, t.spoke k i z h ≠ 0 → b.ann.pocketChart p ∈ y.patch h := by
  intro h hn
  obtain rfl : h = t.hue := by_contradiction fun e => hn (Pi.single_eq_of_ne e _)
  exact l.patch hp.2

omit l [E.Size] [Request] [Design] [Forecast] in
lemma circle {z : KC} (h : z * star z = 1) : ExactPrice 0 z := by
  have q := congrArg KC.abs h
  rw [KC.abs_mul, ← starRingEnd_apply, KC.abs_conj, KC.abs_one] at q
  have e := (mul_self_inj_of_nonneg (KC.abs_nonneg z) zero_le_one).mp (q.trans (one_mul _).symm)
  exact ⟨price_norm_iff.mp (by rw [e]; exact .one),
    low_norm_iff.mp (by rw [e]; exact ExactPrice.one.low)⟩

lemma unit (t : Target b.page) {p} (hp : p ∈ Spot j t.hue) {k i z}
    (ig : CartInt (t.spoke k i z)) (v) :
    ExactPrice 0 (j.dyeG (Sky.rest v, 0, b.ann.pocketChart p) (t.spoke k i z)) :=
  circle (l.paint.unit _ _ _ (keys ig) (l.paints hp))

lemma rate : 0 < y.skin.cost ∧ 8 * y.skin.cost ≤ b.f * b.page.v 219 := by
  unfold Skin.cost
  rw [l.fee]
  eprice [b.yr.pos]

lemma turnTime {v t} (ht : b.DeckT v t) :
    Turn (t * b.ann.pocketUnit * b.ann.red) := by
  have i := l.ready.time_int.mul ht.fast
  rwa [← mul_div_assoc, ← mul_assoc _ b.yr.time.inherited, inv_mul_cancel₀ l.ready.time_pos.ne',
    one_mul] at i

end Layout

variable [ArcTheory] {o : Office b} {y : Court b.page}

lemma Layout.lens (l : Layout o.toJar y) : Lens o y.skin where
  shelter := l.shelter
  wick := l.wick
  access := l.access
  toll := l.stamp
  price t _ hp i := ((l.pkg.glint t.hue _ i).price (l.atPin hp).1 (l.vel t)).mono
    (by linarith only [l.rate.1, l.rate.2])
  hol t _ hp := (l.holPanel _ hp).snd.snd.snd
  lift t := (l.liftPanel _).snd.snd.snd
  ink_lift t := by
    refine l.paint.lift.comp (f := fun s : Slot =>
      (Sky.rest s.v, b.ann.pocketChart s.p, t.spoke s.k s.l s.z)) ?_
        (fun _ hs => Layout.keys (t.cartInt_spoke.mpr hs.1))
    refine .pair (.pi fun i => ?_) (.pair ((liftPocket l.shelter).comp LiftsOn.id.snd.snd.snd.snd
      (fun _ hs => l.shelter.shutter_pocket hs.2.1))
      (t.lifts_spoke.comp (f := fun s : Slot => (s.k, s.l, s.z))
        (.pair LiftsOn.id.fst (.pair LiftsOn.id.snd.fst LiftsOn.id.snd.snd.fst)) (fun _ _ => trivial)))
    unfold Sky.rest
    split
    · exact LiftsOn.id.snd.snd.snd.fst
    · exact .const _
  unit := l.unit
  deck t {p v T Z} hp ht hz := by
    have e := Geo.Spring.slide_chart l.shelter.regular (l.shelter.shutter_pocket hp.1) T Z
    refine ⟨e.symm, (l.turnPanel _ hp _ _).badge, fun ig a => ?_⟩
    rw [e]
    refine (l.paint.deck (Sky.rest a) (Sky.rest (a + v)) _ _ _ _ (Layout.keys ig)
      (l.paints hp) ?_ ?_).symm
    · simpa using l.turnTime ht
    simp
    unfold Book.DeckZ Book.cashUnit at hz
    rwa [show Z * b.ann.pocketUnit / 3 * b.mz = b.mz * (b.ann.pocketUnit / 3) * Z by ring]

open Axis

section
variable [Socket] [FourierTheory] [IntegrationTheory] (l : Layout o.toJar y)
include l
omit [ArcTheory]

/-- The bid at *rest* monitors the raw mode at any rotated position,
in any corresponding lit-badge pairing. -/
lemma listens {F} (hf : Signal o F) {p} (hp : Price p (hear o.toJar y.skin F))
    (a) (t : Target b.page) {k i z} (hn : k ≠ 0)
    (ig : CartInt (t.spoke k i z)) {u} (hu : y.b.Lit t.hue u) (n : Fin 2) :
    Price p (EE.pair
      (y.skin.kit.badge t.hue (y.b.vel t.pool t.vertex) n u)
      (Clock.mode (F a) (enc 0 (t.spoke k i z) 0) ((y.b.chart t.hue).pos u))) := by
  let X := (y.b.chart t.hue).pos u
  let φ := Sky.turn a
  let r := enc 0 (t.spoke k i z) 0
  have e := moving_rest hf.moving a r X
  by_cases ne : Clock.mode (F (Sky.rest (a 2))) r (φ.pos X) = 0
  · have m : Clock.mode (F a) r X = 0 := by
      rw [← φ.unmat_mat (Clock.mode _ r X), ← e, ne]
      simp [Iso.unmat]
    rw [m, (SW.lin_pair _).map_zero]
    exact .zero
  have c := catch_spoke hf hn ig ne
  obtain ⟨q, sh, eq⟩ := Flick.lit l.shelter (l.wick.ap c.soft) c.time
  have spot : q ∈ Spot o.toJar t.hue := ⟨sh, eq.symm ▸ c.soft⟩
  have bge : badge y.skin t (b.ann.pocketChart q) n =
      φ.mat (y.skin.kit.badge t.hue (y.b.vel t.pool t.vertex) n u) :=
    (roll _ l.pkg hu (l.atPin spot).1 (t := a 0) (z := a 1) ((l.atPin spot).2.trans eq)).badge n
  have h := hp t k i z (a 2) q n
  simp only [hear, ite_eq_left (t.cartInt_spoke.mp ig), ear, ite_eq_left (And.intro hn spot)] at h
  have lo := (l.unit t spot ig (a 2)).low
  have h' := h.div lo
  rwa [mul_div_cancel_left₀ _ lo.ne_zero, bge, eq, e, pair_mat, sub_zero] at h'
end

section
variable [Socket]
omit [ArcTheory]

structure Mine (σ : Skin m) (k : Mode m K) : Prop where
  has : σ.plan.Has k
  buzz : σ.kit.buzz k ≠ 0
  eh : eh k = 0
  chi : chi k = 0

lemma Mine.spoke {σ : Skin m} {k} (h : Mine σ k) :
    ∃ (t : Target m) (x i z : K), x ≠ 0 ∧ score k = t.spoke x i z ∧
      k = enc 0 (t.spoke x i z) 0 := by
  have clean : G.Lyre.Kit.pure (score k) (whistle k) := by
    by_contra np
    exact h.buzz (by funext f X; simp [G.Lyre.Kit.buzz, Kernel.localOp, np])
  simp [G.Lyre.Kit.pure] at clean
  have leg : σ.Legal k := h.has.2
  obtain ⟨t, x, i, z, hn, e⟩ :=
    Target.exists_spoke (fun h => (leg.range.hard h).2) clean.1.1 clean.1.2
  exact ⟨t, x, i, z, hn, e, by rw [← e, ← h.eh, ← h.chi]; exact (enc_decode k).symm⟩

omit [Socket] [E.Size] [Request] [Design] [Forecast] in
lemma priceTicket {u : Unboost} {w z b a} (logo : u.Logo w z b a)
    (hz : z ∈ w.S) {r} (bounds : w.Bounds r) (amp : ExactPrice 0 a)
    {f p} (h : ∀ i, Price p (EE.pair (b i) (f (w.chart z)))) :
    Price (p - 6 * r) (Assay.ticket w z f) := by
  have vol : ExactPrice 0 (w.amp z) := logo.amp.symm ▸ amp.ofK
  intro i
  rw [Assay.ticket, logo.test]
  have s :=
    ((bounds.e_inv z hz).mul (Price.detZ (bounds.jac z hz)) |>.mul bounds.scale
      |>.div vol.low).mul (h i)
  exact s.mono (by rw [Fintype.card_fin]; push_cast; linarith only)

lemma dig [FourierTheory] [IntegrationTheory] (l : Layout o.toJar y)
    {F} (hf : Signal o F) {p} (hp : Price p (hear o.toJar y.skin F))
    {k} (h : Mine y.skin k) (a) {z} (hz : z ∈ (y.skin.window k).S) :
    Price (p - b.f * b.page.v 219)
      (Assay.ticket (y.skin.window k) z (Clock.mode (F a) k)) := by
  obtain ⟨t, x, i, n, hn, e, ek⟩ := h.spoke
  have sec : (score k).sec := by rw [e]; exact t.sec_spoke hn i n
  have anch : (score k).anchor = t.hue := by rw [e]; exact t.anchor_spoke hn i n
  have vel : y.skin.kit.vel (score k) = y.b.vel t.pool t.vertex := by
    unfold G.Lyre.Kit.vel
    rw [anch, e]
    simp only [t.pool_spoke hn, t.vertex_spoke hn]
  let u := y.skin.boost (score k) z
  have lit : y.b.Lit (score k).anchor u := l.pkg.attached _ hz.1
  refine (priceTicket (l.pkg.logo _ h.has sec _ hz) hz
    (l.pkg.issued.responds _ h.has).bounds ((l.pkg.ribbon _).bound lit).amp (p := p) ?_).mono
      (by linarith only [l.rate.1, l.rate.2])
  intro j
  change Price _ (EE.pair _ (Clock.mode _ k ((y.b.chart (score k).anchor).pos u)))
  rw [anch] at lit
  rw [anch, vel]
  change Price _ (EE.pair (y.skin.kit.badge _ _ _ u) _)
  have int := h.has.1
  rw [ek] at int ⊢
  exact listens l hf hp a t hn (cartInt_enc.mp int).2.1 lit j

end

variable [Socket]

structure Silver (o : Office b) (y : Court b.page) : Prop where
  held {k} : o.rig.dock.plan.Has k → Assay.Held o.rig.dock .wall k →
    Mine y.skin k ∧ o.rig.dock.plan.windows k = {y.skin.window k}

theorem purchase [FourierTheory] [IntegrationTheory] [GenericTheory]
    (l : Layout o.toJar y) (s : Silver o y) : Buyer o y.skin where
  access := l.access
  price := l.lens.priceHear
  hears := l.lens.hears
  assay hf hp a _ hk w hw _ hz _ held := by
    obtain ⟨mine, e⟩ := s.held hk held
    rw [e, Set.mem_singleton_iff] at hw
    subst w
    exact dig l hf hp mine a hz

omit [ArcTheory] in
lemma retune {σ : Skin b.page} (σ' : Skin b.page)
    (h : Buyer o σ) : Buyer o {σ' with kit :=
      {σ'.kit with b := σ.kit.b, unit := σ.kit.unit, tiny := σ.kit.tiny}} where
  access := {
    pitchfork := fun i =>
      let f := h.access.pitchfork i
      ⟨f.slide, f.wide, f.lifts, f.hol, f.amp, f.turn⟩
    auth := h.access.auth
  }
  price := h.price
  hears := h.hears
  assay := h.assay

omit [ArcTheory] in
lemma shift [Flute] {i : G.Issue} {o : Office (.openSet i.y i.h)} {e}
    (h : Buyer o (i.alter e)) (e') : Buyer o (i.alter e') :=
  (retune (o := o) (σ := i.alter e) (i.alter e') h :)

end Payer
end

namespace Payer
open ZoomCalc G.Head Place Engine Engine.Aurora Igniter Elastic Elastic.Symbol
open scoped Classical

/-! ## At the common geometry -/

variable [Request] [Design] [Forecast]

variable [Touch.Battery] [FrameTheory] [Flute] [Boards] [Quill] [Wicket] [Ingot]

section
open scoped ZoomCalc.KGrow
variable [Zoom] {i : G.Issue} {z : Slip} {r : Oracle} {j : Jar (program i)}

lemma supply [Geo.Camera] [Pen.Press] [G.Heads]
    (g : Guide i z r j) (h : Wick j) (p : Microwave.Pane j.a) :
    Supply j (board j) := by
  have register : j.g.Register (program i).f := by
    rw [g.roll]
    exact g.credible.receipt.well.register
  refine {
    pane := p
    limit := ?_
    price := register.limit_price
    mesh := fun k => mul_ne_zero register.tau_pos.ne' (register.mesh_pos k).ne'
    tick := ?_
    stamp := fun k => (g.stamp k).le
    cheap := fun k _ h => (g.toll k h).le
    lift := fun t => ?_
    works := id
    book := fun h' => (h.works h').1
    soft := fun h' _ hp hw => (h.works h').2 hp hw
  }
  · kgrow [register.limit_pos, register.growing]
  · intro k
    simpa only [zero_add] using register.tau.price.mul (register.mesh_price k).price
  · obtain ⟨_, _, s⟩ := g.sprite
    exact s.read.works.apply (.cut t)

lemma finder (g : Guide i z r j) (h) :
    ∃ f : KV 4 → DSL.Coord K, LiftsOn f (program i).ann.pocketBand ∧
      ∀ p ∈ (program i).ann.pocketBand,
        Stave.Bright ((i.roll.chart h).pad ((program i).ann.pocketChart p)) →
          i.roll.Lit h (f p) ∧ (i.roll.chart h).pos (f p) = (program i).ann.pocketChart p := by
  obtain ⟨s, f, c⟩ := g.sprite
  refine ⟨s.anchor h, c.sprite.anchor h, fun p hp b => ?_⟩
  have t := f.finds hp b.pos
  exact ⟨show Stave.Bright _ from t.light.symm ▸ b, t.pos⟩

lemma layout [Geo.Camera] [Pen.Press] [G.Heads] [E.Size] [G.Shell] [G.Quay]
    (g : Guide i z r j) (h : Wick j) (p : Microwave.Pane j.a)
    (s : Shelter j.a)
    {a : G.Wharf i} (v : a.Valid)
    (venue : G.Wx.venue (program i).yr (program i).ann (w (program i)).time (w (program i)).x ⊆
        a.yard.poses) :
    Layout j a.yard := by
  have day := v.scene
  refine {
    ready := g.ready
    shelter := s
    wick := h
    supply := supply g h p
    stamp := g.stamp
    day := day.proper.day
    venue := venue
    paint := ?_
    patch := fun h => ⟨.inl rfl, (g.soft _ _ a.e).mp h⟩
    finder := finder g
    vel := fun _ => g.credible.receipt.well.ink.vel _ _
    pkg := g.credible.suite.piece _ v.usage
    fee := rfl
  }
  constructor
  · unfold paint Jar.dyeG
    rw [g.roll]
    exact day.dyeGLiftsOn
  · unfold paint Jar.dyeG
    rw [g.roll]
    exact day.unit_star
  · unfold paint Jar.dyeG
    rw [g.roll]
    exact day.deck

end

variable [Geo.Camera] [E.Size] [Socket] [G.Bank] [Charter] [Calder] [G.Calendar]
  [Pen.Press] [G.Heads] [G.Shell] [G.Quay]
  [ArcTheory] [GenericTheory] [IntegrationTheory] [FourierTheory]

public theorem payer : BuyerLaw where
  buy {_ i z o} honest e := by
    have p := honest.package
    have g := p.guide
    obtain ⟨_, _, c⟩ := g.sprite
    have shelter : Shelter o.a := ⟨c.toFieldOK, c.ready.width, c.ready.regular⟩
    have ok : age.Valid (program i) := Age.cut_valid _ (by norm_num)
    have v := p.valid_wharf (ok.showing c.tariff.f o.toJar) Season.warm_valid
    have l := layout g g.wick (Microwave.pane c.toRecord) shelter v (fun _ h => h)
    refine shift (e := o.eChi) (purchase l ⟨?_⟩) e
    intro k has buzz
    obtain ⟨eh, gh, chi, _⟩ := p.held has buzz
    have r := p.coupled.runsG eh gh
    unfold Assay.Held at buzz
    rw [r.buzz] at buzz
    exact ⟨⟨r.has.mp has, buzz, eh, chi⟩, r.windows⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.E.Band.Pre.Payer.payer

end Payer

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Pre
