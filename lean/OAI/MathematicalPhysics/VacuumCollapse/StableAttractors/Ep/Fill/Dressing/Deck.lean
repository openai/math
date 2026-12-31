module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Dressing.Flange
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewRegular
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdFillClockAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# The exterior assembly driver

Trial conditions, slow field and response on the driver's required
field of operation. Initial collar residual; deployment of the driver
to obtain the host.
See `X.Assembly` for the definitions of `deck` and `pilot`.
See `X.DeckAPI` for the generic existence proof.

* `deck`: concrete Driver; `deploy`: it's good (so input
  to the exterior correction scheme).
* Key estimate: trial equation gains over the raw host equation.
  See `TrialOK.envelope`, `TrialOK.extra_band`, `Step.extra_val`.
* `pilot`: winning trial. Its emission and its smoothed host
  (`mellow`) give the X fields. Background classes
  `Course`, `Underway` for assembly and winner guarantees.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Dressing

set_option autoImplicit false
open scoped Accelerate FastAdditive

open scoped Dominance Price
open ER Ribbon Cyl Set Filter

variable [Epoch]

variable {T : ℋ ℝ} {w w' : Trial} {s : Side} {y : ℋ (X 4)}

lemma board_trial (h : deck.Eligible T w) : TrialOK T w :=
  ⟨h.period, h.budget, h.cocycle, h.late, h.change⟩

lemma aperture [Bed] : Cv deck.pad 0 ∧ H.Mag 0 deck.pad ∧ Ev (0 < deck.pad) := by
  obtain ⟨_, _, p⟩ := Bed.mark.point
  exact ⟨Bed.mark.delta_cv, Bed.mark.delta, p.mono fun h => h.delta_pos⟩

lemma small_pad [Bed] : Cv (10 * deck.pad) 0 := by
  simpa only [mul_zero] using! (cv_const (a := (10:ℝ))).mul aperture.1

/-- On deck: solve zone with padding. We'll use the same through
constraint recovery. It's safe like a docked point, and additionally
avoids seeing the terminal end of the tapes. -/
def OnDeck (y : ℋ (X 4)) (s : Side) : Prop := Ev (y ∈ deck.field s)

namespace OnDeck
variable (hy : OnDeck y s)
include hy

lemma cyl : Ev (y ∈ tube 1) := Ev.mono hy fun h => h.1

lemma start : Ev (0.5 ≤ startX s y) := Ev.mono hy fun h => h.2.1

lemma dock : Docked y s := docked hy.cyl hy.start

lemma quay [Bed] : Ev (y ∈ quay s) := hy.dock.quay

lemma room [Tide] {l : ℋ Kit.Lens} {t : ℋ ℝ} (v : Sweep s l t y) :
    Gap t (xAlbum l).hi :=
  v.room small_pad (Ev.mono hy fun h => h.2.2)

end OnDeck

lemma deck_reg [Bed] (s : Side) : (View.of H (deck.field s)).Reg 0 :=
  Bed.mark.zone s _ _ (Ev.all ⟨by norm_num, by norm_num⟩) small_pad

/-! ## Gains -/

/-- Slow payload forcing, before the host correction. -/
def whisper (w : Trial) : ℋ Duo :=
  fun s y => (ratio s (w.g s) y)⁻¹ • noise w s y

section

namespace AtCore
open Topology
variable [WallDay] {l : ℋ Kit.Lens} {x : ℋ (X 4)} (v : AtCore T w s l x y)
  (hy : OnDeck y s)
include v hy

lemma one : Ev (veil w s l =ᶠ[𝓝 y] 1) :=
  v.veil_one (hy.room v.toSweep) v.narrow

lemma playing (f : ℋ (Kit.Lens → TenF)) :
    Ev (hearTen w s f =ᶠ[𝓝 y] pullTen (focusAt s l) (f l)) := by
  evt [v.ten_germ f, v.one hy] with g e
  filter_upwards [g, e] with z gz ez
  rw [gz, ez, Pi.one_apply, one_smul]

lemma peeled_emit [Ladder] (c : ℝ) :
    H.Sym 5 c (emit w s - (w.g s + hymn w s l)) y :=
  (v.skin hy.dock 5 c).congr ((v.playing hy (rootWave w)).mono
    fun e => EventuallyEq.rfl.sub (EventuallyEq.rfl.add e.symm))

end AtCore

variable [WallDay] [Ladder]
namespace TrialOK
variable (h : TrialOK T w) (hy : OnDeck y s)
include h hy

lemma factor_blot : H.Sym 5 0 (factor w s) y :=
  (h.raw_five s hy.cyl).inv_blot.ksmul₀ (h.emit_seat s hy.cyl).ratio_blot

lemma factor_near : H.g.Dom (factor w s y - 1) ‖emit w s y - w.g s y‖ := by
  have b := h.raw_seat s hy.cyl
  have d := (h.emit_seat s hy.cyl).ratio_change b.toClear
  have v := Scale.Bd.zero_iff.mp b.inv_blot.kval
  apply ((v.mul d).congr_right (.all (one_mul _))).congr
  evt [b.ratio_ne] with n
  rw [Pi.inv_apply, mul_sub, inv_mul_cancel₀ n]
  rfl

lemma whisper_blot : H.Sym w.slope (-0.798) (whisper w s) y :=
  (h.raw_seat s hy.cyl).inv_blot.ksmul₀ (h.uniform hy.quay).2

variable [Postage]

lemma extra_blot : H.Sym 5 (due 5) (deck.extra w s) y :=
  ((h.factor_blot hy).ksmul₀ (h.emit_seat s hy.cyl).force).sub (h.raw_five s hy.cyl).force

/-- Trial equation minus host equation, both mixed-clock normalization:
exactly the noise, up to negligible. If active use the untapered
ribbon equation; if not active all waves and noises negligible. -/
lemma envelope : H.Negl (strainF s (emit w s) y - strainF s (w.g s) y - noise w s y) := by
  have t := h.emit_seat s hy.cyl
  by_cases ho : Active T w s y
  · obtain ⟨_, _, v⟩ := ho
    apply ((v.wave_seat.change_F t (v.peeled_emit hy)).add (v.pulled_F hy.dock)).congr
    evt [v.playing hy (rootNoise w)] with e
    rw [noise, e.self_of_nhds]
    abel
  · exact ((h.raw_five s hy.cyl).change_F t (h.off_emit hy.dock ho)).sub
      fun c => (h.remote hy.quay ho c).2.kval

lemma extra_quiet : H.Negl (deck.extra w s y - whisper w s y) := by
  have e := h.envelope hy
  have b := h.raw_seat s hy.cyl
  intro c
  apply ((b.inv_blot.kval.smul (e c)).mono (zero_add _).le).congr
  evt [b.ratio_ne] with n
  rw [Pi.inv_apply, smul_sub, smul_sub, strainF, strainF, smul_smul, inv_smul_smul₀ n]
  rfl

omit hy in
/-- The extra term after factoring is therefore slow: whisper to all
powers ≈ values, so also ≈ jets by renewal on the deck. -/
lemma extra_band (s : Side) :
    (View.of H (deck.field s)).Band 0 w.slope (-0.2) (deck.extra w s) := by
  have f := (View.band_zero_of h.slope_pos.le).mpr
    (fun y hy => h.whisper_blot (s := s) (y := y) hy)
  have g := (View.band_zero_of (by norm_num : (0:ℝ) ≤ 5)).mpr
    (fun y hy => h.extra_blot (s := s) (y := y) hy)
  have n : (View.of H (deck.field s)).Null (deck.extra w s - whisper w s) := by
    apply ((deck_reg s).mono (by norm_num : (0:ℝ) ≤ 5)).null
      (g.cap.sub (f.widen (by price only [h.slope_cap])).cap)
    exact fun c => View.bd_of.mpr fun _ hy => h.extra_quiet hy c
  exact ((f.grow (by norm_num)).add_null n).congr (.all (add_sub_cancel _ _))

omit hy in
theorem works : deck.Works T w where
  smooth := h.emit_ok.smooth
  band := h.emit_ok.band
  periodic s := by
    evt [h.emit_ok.periodic s, h.cocycle] with f b
    refine ⟨f, fun x => ?_⟩
    change factor w s _ = factor w s _
    simp only [factor, ratio, byWall, byMix, f.time x, b.periodic s x, mix_periodic _ _ _]
  close s := ((h.emit_close s).grow (by norm_num)).bd.restrict
    (View.of_sub (.all (fun hx => hx.1)))
  overlap := h.emit_overlap
  ratio _ _ hy := h.factor_near hy
  slow := h.extra_band

end TrialOK

namespace Step
variable {c : ℝ} (h : Step T w w' c) (hy : OnDeck y s)
include h hy

lemma emit_val :
    H.Bd (c+6) (emit w' s y - emit w s y) :=
  (h.stable_emit hy.dock).mono (by price only)

/-- Decisive response gain: by stability for noise, with the host
normalization also varying slowly. Hence same for the extra term. -/
lemma whisper_val :
    H.Bd (c-0.1) (whisper w' s y - whisper w s y) := by
  have u := h.left.raw_seat s hy.cyl
  have v := h.right.raw_seat s hy.cyl
  have d : H.Bd c (w'.g s y - w.g s y) := (h.change s).bd.all_val y
  have r := Scale.Bd.of_dom ((v.inv_change u.toClear).trans d.dom.norm)
  have q : H.Bd (c + -0.59) (noise w' s y - noise w s y) :=
    h.stable hy.quay .slow
  apply (((v.inv_blot.kval.smul q).mono (by price only)).add
    ((r.smul (h.left.uniform hy.quay).2.kval).mono (by price only))).congr
  evt []
  simp only [smul_sub, sub_smul, Pi.inv_apply, sub_add_sub_cancel]
  rfl

lemma extra_val [Postage] :
    H.Bd (c-0.1) (deck.extra w' s y - deck.extra w s y) := by
  apply (((h.right.extra_quiet hy _).sub (h.left.extra_quiet hy _)).add (h.whisper_val hy)).congr
  evt []
  rw [sub_sub_sub_comm, sub_add_cancel]

end Step

omit [WallDay] [Ladder] in
lemma null_from_blot {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : ℋ (Set (X 4))} {f : ℋ (X 4 → F)}
    (h : ∀ y : ℋ (X 4), Ev (y ∈ S) → ∀ c, H.Sym 0 c f y) :
    (View.of H S).Null f := by
  intro n c y hy
  simpa only [View.of, Real.rpow_zero, one_mul] using!
    ((h y hy c).lower (show (n : ℕ∞) ≤ ⊤ from le_top))

end

/-! ## Collar: station feedback is inactive -/

open Topology

def BareDock : Prop := Ev (∀ y, 0.4 ≤ startX .inner y → ∀ g : TenF,
  ((stationX .inner).F g =ᶠ[𝓝 y] (station.law .inner).F g) ∧
  ((stationX .inner).C g =ᶠ[𝓝 y] (station.law .inner).C g))

/-- Assembly background, now also ready for precision transfer. -/
class Course : Prop extends WallDay, Postage, UReady where
  nom : Nominal
  bare : BareDock

/-! ## Collar: precision -/

section
variable [Ladder]

@[price_unfold] def depth : ℕ := 2 * lowX
@[price_unfold] def crate : ℝ := -200000 * lowX

lemma depth_fits : (depth : ℕ∞) + 2 ≤ ↑precision := by
  exact_mod_cast (by price only : depth + 2 ≤ precision)

private lemma shift_scale {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : ℋ (X 4 → F)}
    (h : (View.of K (work 60)).Low (root / 8) (-80 * theta) u)
    (hy : Ev (y ∈ work 60)) :
    Trace depth 8 crate u y := by
  have p := h.lower (by price only : depth ≤ root / 8) y hy
  apply Gauge.Sym.cost (c := fun _ => 1) _ (fun _ => by dominance only)
  simp only [View.of, one_mul] at p
  exact (symKH p).mono (by dominance only)

variable [Course]

lemma dock_nominal (hy : Docked y .inner) (early : Ev (startX .inner y ≤ 30)) :
    Trace depth 8 crate ((stationX .inner).F gStar) y ∧
    Trace depth 8 crate ((stationX .inner).C gStar) y := by
  have q : Ev (y ∈ work 60) := by
    obtain ⟨_, _, m⟩ := Bed.mark.point
    evt [m, hy.cyl, early] with m k early
    refine ⟨k, ?_⟩
    rw [← div_le_iff₀ m.delta_pos, ← m.start_annulus]
    exact early.trans (by norm_num)
  have b := Course.bare
  unfold BareDock at b
  have e := (b.and (hy.start rfl).le).mono fun h => h.1 _ h.2 gStar
  exact ⟨(shift_scale Course.nom.f q).congr ((Ev.and_iff.mp e).1),
    (shift_scale Course.nom.c q).congr ((Ev.and_iff.mp e).2)⟩

/-- Transfer from filled nominal, given high precision metric return. -/
lemma dock_transfer (h : TrialOK T w) (hy : Docked y .inner)
    (early : Ev (startX .inner y ≤ 30))
    (hd : Trace precision 8 freight (emit w .inner - gStar) y) :
    Trace depth 8 crate ((stationX .inner).F (emit w .inner)) y ∧
    Trace depth 8 crate ((stationX .inner).C (emit w .inner)) y := by
  have u : Ticketed depth y .inner 8 (emit w .inner) :=
    ((h.emit_seat _ hy.cyl).widen (by norm_num)).ticket
  have n : Ticketed depth y .inner 8 gStar := by
    refine ⟨u.change (a := freight) ?_ (by price only), ?_, u.nn⟩
    · exact (.congr (.of_dom hd.neg.val) (.all (neg_sub _ _)))
    · apply (u.pay.sub ((hd.lower depth_fits).mono (by dominance only))).congr
      exact Ev.all (EventuallyEq.of_eq (sub_sub_cancel _ _).symm)
  have r : H.g.Dom (H.val ^ (freight + due 8)) (H.val ^ crate) := by dominance only
  obtain ⟨f, c⟩ := n.residual_change u (hd.lower depth_fits)
  obtain ⟨f', c'⟩ := dock_nominal hy early
  exact ⟨(f.mono r).along_add f', (c.mono r).along_add c'⟩

lemma first_stamp (hy : Docked y .inner) (early : Ev (startX .inner y ≤ 30)) :
    Trace precision 8 freight (emit first .inner - gStar) y :=
  dock_precision Course.nom hy (Ahead.gap (.inl early) (Gap.real (by norm_num)))

theorem deploy : deck.Good where
  room := aperture
  anchor := root_foot.anchor
  band := root_foot.band
  near s := (root_foot.near s).lower (by price only)
  collar := by
    apply View.bd_of.mpr
    intro y hy
    have h := OnDeck.dock (hy.mono fun h => h.1)
    have e := hy.mono fun h => h.2
    have b := (dock_transfer first_ok h e (first_stamp h e)).1.val
    change H.Bd _ ((stationX .inner).F (emit first .inner) y)
    exact (Scale.Bd.of_dom b).mono (by price only)
  works h := (board_trial h).works
  response := by
    intro T w w' hw hw' c hc hb step s
    have h : Step T w w' c := ⟨board_trial hw, board_trial hw', hb, hc, step⟩
    exact ⟨View.bd_of.mpr fun _ hy => h.emit_val hy,
      View.bd_of.mpr fun _ hy => h.extra_val hy⟩
  retarded := by
    intro T w w' hw hw' s a b ha gap hl
    have a' : Ev (a ∈ Icc 1 30) := ha.mono fun h => ⟨h.1.trans h.2.1, h.2.2⟩
    have g : Gap b a := .of_H (ha.mono fun h => h.2.1) gap
    constructor
    · apply null_from_blot
      intro y hy
      exact inner_recall (board_trial hw) (board_trial hw') a' hl
        (OnDeck.dock (hy.mono fun h => h.1))
        (Ahead.gap (.inl (hy.mono fun h => h.2)) g) 0
    · apply null_from_blot
      intro y hy
      have h : OnDeck y s := hy.mono fun h => h.1
      exact recall_side (board_trial hw) (board_trial hw') a' hl h.dock
        (Ahead.gap (.inl (hy.mono fun h => h.2)) g)

end

/-! ## The solution host -/

class Underway : Prop extends Course where
  win : deck.Winner pilot

variable [Underway]

lemma pilot_ok : TrialOK Δ pilot :=
  board_trial Underway.win.toEligible

lemma pilot_slope : pilot.slope = hostX :=
  Underway.win.full

lemma pilot_clear : Ev (Late .inner 26 (pilot.g - first.g)) :=
  Underway.win.collar

variable [Ladder]

lemma pilot_full :
    Finish cuffOrder pilot.slope Δ pilot.g (mellow pilot) :=
  pilot_ok.finish_through (deep_cuff pilot_slope.le)

/-- Sector where the winning emission returns to filled nominal
to high precision. -/
def sector [Cur] : Set (X 4) :=
  {y | y ∈ tube 1 ∧ startX .inner y ∈ Icc 0.5 25}

lemma pilot_inlet (hy : Ev (y ∈ sector)) :
    Trace depth 8 crate (emit pilot .inner - gStar) y ∧
    Trace depth 8 crate ((stationX .inner).C (emit pilot .inner)) y := by
  have d : Docked y .inner := docked (hy.mono fun h => h.1) (hy.mono fun h => h.2.1)
  have g : Gap (startX .inner y) 26 :=
    Ahead.gap (.inl (hy.mono fun h => h.2.2)) (Gap.real (by norm_num))
  have h := inner_recall first_ok pilot_ok (Ev.all ⟨by norm_num, by norm_num⟩)
    pilot_clear d g 8 freight
  have e := g.le.mono fun p => p.trans (by norm_num : (26:ℝ) ≤ 30)
  have b : Trace precision 8 freight (emit pilot .inner - gStar) y :=
    (h.lower le_top).along_trans (first_stamp d e)
  exact ⟨(b.lower (le_self_add.trans depth_fits)).mono (by dominance only),
    (dock_transfer pilot_ok d e b).2⟩

lemma inlet_low :
    (View.of H sector).Low depth (-2 * lowX) (emit pilot .inner - gStar) ∧
    (View.of H sector).Low depth (-2 * lowX) ((stationX .inner).C (emit pilot .inner)) := by
  have le : crate + depth * 8 ≤ -2 * lowX := by price only
  exact ⟨fun _ hy => pay_through (pilot_inlet hy).1 (by norm_num) le,
    fun _ hy => pay_through (pilot_inlet hy).2 (by norm_num) le⟩

/-! ## Sheet estimates -/

omit [Underway] [Ladder] in
lemma Finish.done {n : ℕ} {r : ℝ} {g h : ℋ Duo} (f : Finish n r Δ g h) (s : Side) :
    Smooth (h s) := by
  obtain ⟨_, k⟩ := f.shelf
  exact ⟨f.smooth s, f.periodic s, k.mono fun h _ => (h s _).1,
    _, k.mono fun h _ => (h s _).2⟩

omit [Underway] in
lemma cuff_sufficient : Epoch.num 26_500_000 ≤ cuffOrder := by price only

lemma mellow_band (s : Side) :
    (View.all H _).Band (Epoch.num 26_500_000) hostX 0 (mellow pilot s) :=
  ((pilot_full.band s).widen pilot_slope.le).lower cuff_sufficient

lemma mellow_compare (s : Side) :
    (View.of H (tube 1)).Low (Epoch.num 26_500_000) (-0.03) (mellow pilot s - station.g s) := by
  have n := pilot_ok.near_through (deep_cuff pilot_slope.le) s
  exact ((pilot_full.change s _ _).add (n.mono cuff_sufficient (by norm_num))).congr
    (.all (sub_add_sub_cancel _ _ _))

lemma emit_compare (s : Side) :
    (View.of H (tube 1)).Bd (-0.03) (emit pilot s - station.g s) :=
  View.bd_of.mpr fun y hy =>
    ((((pilot_ok.emit_close s).bd.of_val _ hy).mono (by norm_num)).add
      ((pilot_ok.near_val s y hy).mono (by norm_num))).congr (.all (sub_add_sub_cancel _ _ _))

lemma mellow_blot (s : Side) (hy : Ev (y ∈ tube 1)) (r c : ℝ) :
    H.Sym r c (mellow pilot s - pilot.g s) y :=
  View.Null.bare_sym (d := View.of H (tube 1)) (pilot_full.change s) y hy r c

lemma strain_compare (hy : Docked y s) :
    H.Bd (-0.03) ((stationX s).C (emit pilot s) y - (stationX s).C (mellow pilot s) y) := by
  have b := hy.cyl
  have n := (pilot_ok.raw_seat s b).change_strain (pilot_ok.finish_seat s b)
    (mellow_blot s b _)
  exact (((pilot_ok.small_C hy).mono (by norm_num)).sub (n _)).congr
    (.all (sub_sub_sub_cancel_right _ _ _))

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Dressing
