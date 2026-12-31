module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthSendBrushKit
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Send.Lab
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthSendRasterKit
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTunePhoto

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHSum
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcInterpolate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamEventAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthBeamReach
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthBeamSupport
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthBump
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FifthCarrierRules
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.FifthPlotCap
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.FifthPlotPolar
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthProfileOps
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Duct.ThirdLensDuctUse
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthSendRaster

/-!
# Printing and ideal emissions

From the laboratory fields (`panel` etc.) to
* the price-stripped proper fields;
* the extended ideal emissions (`gleam`, `spray` and aggregates);
* the coarse demodulation estimate for proper fields.

`water_gleam`, `water_raster`, `water_brush` prove the corresponding
kits; `Radiation` is the API. The bridge `portray` will serve when
pricing the actual senders.

In more detail:
* `page` identifies mixed fields with panel times boost. Thus 8500
  quota (panel cost 15, boost 2100 powers per slot). Vanishing of
  low remainder on proper lists is inherited; neutrality of the top
  (all four slots) eliminates all realized wave there.
* Extend the top lows, using that for non-negligible contribution the
  tubes have to cross. Thus `gleamField` etc. are supported, in powers,
  near the spot center. Sum the two sign choices and conjugates to
  recover the real calculation. `deposit` restores price.
* `Develop` proves the coarse demodulation bound for single-atom spots
  on the mixed displacement fields (realized wave + bound field).
  Work charge-by-charge. On each such component `strip`, the high
  part of the demodulation cancels the carrier phase (at contributing
  points), and the low part (atom phase) gives the desired cap gain by
  a translation test: it compensates for the rotor in the sharp motion
  law, up to an analytic plot factor since the label Taylor error is
  much smaller than the modulation wavelength. Finally we transform
  from Eulerian to centered coordinates as required in the statement.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Send

set_option autoImplicit false
open scoped Accelerate FastAdditive Like

open scoped Dominance EvRW Price
open Ep ER
open Far (Charge Word)

variable [Epoch]

@[expose] public section

/-- Collected hypotheses for Watermark and later use.
Although `Ladder` is inferred through `BeamOK`, in some sections
we ask for `[Ladder]` as well, so that `price` can use it. -/
class Glass : Prop where
  beam : BeamOK
  flash : FlashKit
  slide : SlideKit
  afterglow : Afterglow
  patch : PatchKit
  dab : DabKit
  photo : Photo

attribute [scoped instance] Glass.beam Glass.flash Glass.slide
  Glass.afterglow Glass.patch Glass.dab Glass.photo

/-! ## Scaling back out of the disk -/

section
omit [Epoch]

def boost (R : Finset BrushSlot) : ℋ ℝ :=
  (K.val ^ (2100 : ℝ)) ^ R.card

theorem boost_bd (R : Finset BrushSlot) : K.Bd 8400 (boost R) := by
  have hc : R.card ≤ 4 := (Finset.card_le_card R.subset_univ).trans (by decide)
  unfold boost
  dominance

theorem boost_top : Ev (boost Finset.univ = K.val ^ (8400 : ℝ)) := by
  unfold boost
  have hc : (Finset.univ (α := BrushSlot)).card = 4 := by decide
  evt []
  rw [hc, ← Real.rpow_mul_natCast]
  · norm_num
  · exact K.pos.le

end

theorem page [Cur] (s : Spot) (v : Low) (n : ℤ) (sign : Bool)
    (R : Finset BrushSlot) (tag : FieldTag) (q : Charge) :
    brushPage v s n sign R tag q =
      boost R • panel (brushCell s n) s v (brushPos sign) R tag q := by
  simp only [brushPage, boost, Pi.smul_apply, Scale.mix_apply, panel, cut_entry,
    run_print (C := brushCell s n) (k := s.loom.sender) rfl rfl]
  rfl

variable {c : Tint} {s : ℋ Spot} {v : ℋ Low} {n : ℋ ℤ} {y : ℋ (X 4)}
  {q : ℋ Charge}

namespace Job

variable [Glass] (h : Job c s v n)
include h

theorem lab : Lab c s v (brushCell s n) :=
  ⟨h, (patch h.ready n false).ok, h.ready.sender.mono fun he => congrArg _ he⟩

theorem proper (sign : Bool) {R : Finset BrushSlot} (hne : R ≠ ∅) (hp : R ≠ Finset.univ) :
    (Cell.view (brushCell s n)).Null (brushPage v s n sign R .rem .lf) := by
  simp only [page]
  exact (h.lab.panel_proper _ hne hp).const_smul (boost_bd R).modt

theorem neutral (sign : Bool) :
    (Cell.view (brushCell s n)).Null (brushPage v s n sign Finset.univ .act).wave := by
  unfold Entry.wave
  refine View.EnvNull.realize ?_ (Cell.view_carrier _)
  intro q hq
  simp only [Entry.high, page]
  by_cases he : Ev (q = .lf)
  · exact View.Null.zero.congr (he.mono fun he => (ite_eq_left he).symm)
  · replace he := Ev.not_iff.mpr he
    exact ((h.lab.panel_neutral (balanced sign) _ hq he).const_smul
      (boost_bd _).modt).congr (he.mono fun he => (ite_eq_right he).symm)

theorem page_band (sign : Bool) (R : Finset BrushSlot) (tag : FieldTag)
    (hq : Ev (q ∈ carrier.charges)) :
    (Cell.view (brushCell s n)).Band 0 c.x 8500 (brushPage v s n sign R tag q) := by
  simp only [page]
  exact ((h.lab.panel_band _ _ _ hq).const_smul (boost_bd R)).grow (by norm_num)

end Job

/-! ## Extending the ideal emissions -/

open Filter Topology

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x b : ℝ} {f : ℋ (X 4 → E)}

theorem cell_band {C : ℋ Cell} (hx : 0 ≤ x) :
    (Cell.view C).Band 0 x b f ↔
      ∀ y : ℋ (X 4), (Cell.view C).has y → K.Sym x b f y :=
  View.band_zero_bare (d := Cell.view C) hx

omit [Epoch] in
theorem all_band (hx : 0 ≤ x) :
    (View.all K (X 4)).Band 0 x b f ↔ ∀ y : ℋ (X 4), K.Sym x b f y := by
  rw [Scale.band_all_iff_sym, max_eq_left hx]

end

theorem mask_sym (s : ℋ Spot) (n : ℋ ℤ) (y : ℋ (X 4)) :
    K.Sym (0.7*l) 0 (brushMask s n) y :=
  Scale.Bump.sym K _ _ _ _

theorem mask_modt (s : ℋ Spot) (n : ℋ ℤ) (y : ℋ (X 4)) :
    K.Modt (brushMask s n y) := by dominance only [(mask_sym s n y).val]

variable [Ladder]

theorem outside [Glass] (hs : Spot.Ready c s) (hy : ¬ (Cell.view (brushCell s n)).has y) :
    Ev (∀ᶠ x in 𝓝 y, brushMask s n x = 0) := by
  have hf : ¬ K.Bd (-(0.7*l)) (y - (brushCell s n).loc) := by
    intro hf
    have hz := DabKit.law hs n
    refine hy (Cell.view_ball hz.center_view ?_)
    exact ((hf.mono (by price)).sub (hz.center_close.mono (by price))).congr
      (Ev.all (sub_sub_sub_cancel_right ..))
  exact Scale.Bump.zero brushBump hf

namespace Job

variable [Glass] (h : Job c s v n)
  {sign : Bool} {isD : Bool}
include h

theorem close (hy : (Cell.view (brushCell s n)).has y)
    (hne : ¬ K.Negl (brushPage v s n sign Finset.univ (brushTag isD) .lf y)) :
    K.Bd (-l) (y - (brushCell s n).loc) ∧
    K.Bd (-1.5*r) (toPrint c.sender n y - s.center) := by
  simp only [page, Pi.smul_apply] at hne
  have hz := DabKit.law h.ready n
  obtain ⟨hy, ht⟩ := hz.contact (w := 1.5*r) (by price) hy fun b =>
    (h.lab.panel_top (D := brushPos sign) (brushTag isD) lf_mem hy
      (fun h0 => hne (by dominance only [boost_bd Finset.univ, h0])) b).2
  refine ⟨((hy.mono (by price)).add hz.center_close).congr (Ev.all (sub_add_sub_cancel ..)), ?_⟩
  rw [neg_mul]
  evrw [← h.ready.sender]
  exact ht

theorem gleam_support (hne : ¬ K.Negl (gleamField isD v s n sign y)) :
    (Cell.view (brushCell s n)).has y ∧ K.Bd (-l) (y - (brushCell s n).loc) ∧
    K.Bd (-1.5*r) (toPrint c.sender n y - s.center) := by
  by_cases hy : (Cell.view (brushCell s n)).has y
  · refine ⟨hy, h.close (sign := sign) (isD := isD) hy ?_⟩
    exact fun hn => hne (by unfold gleamField; dominance only [mask_modt s n y, hn])
  exfalso
  refine hne (Scale.Negl.zero.congr ?_)
  evt [outside h.ready hy] with hz
  rw [gleamField, hz.self_of_nhds, zero_smul]

variable (isD sign)

theorem gleam_sym (y : ℋ (X 4)) : K.Sym c.x 8500 (gleamField isD v s n sign) y := by
  by_cases hy : (Cell.view (brushCell s n)).has y
  · have hm : K.Sym c.x 0 (brushMask s n) y :=
      (mask_sym _ _ _).cost (fun _ => by dominance only [c.margin])
    exact (hm.smul ((cell_band (by price only [c.margin])).mp
      (h.page_band _ _ _ lf_mem) y hy)).mono (by dominance only)
  refine Gauge.Sym.zero.congr ?_
  evt [outside h.ready hy] with hz
  filter_upwards [hz] with x hx
  rw [gleamField, hx, zero_smul]

theorem gleam_band :
    (View.all K (X 4)).Band 0 c.x 8500 (gleamField isD v s n sign) :=
  (all_band (by price only [c.margin])).mpr (h.gleam_sym _ _)

theorem top : (Cell.view (brushCell s n)).Null
    (brushPage v s n sign Finset.univ (brushTag isD) .lf - gleamField isD v s n sign) := by
  refine cell_null ((h.page_band _ _ _ lf_mem).cap.sub
    ((cell_band (by price only [c.margin])).mpr fun y _ => h.gleam_sym _ _ y).cap) fun y hy => ?_
  simp only [Pi.sub_apply, gleamField]
  by_cases hn : K.Negl (brushPage v s n sign Finset.univ (brushTag isD) .lf y)
  · dominance only [mask_modt s n y, hn]
  evrw [show Ev (brushMask s n y = 1) from Scale.Bump.one _ ((h.close hy hn).1.fine (by price))]
  simp only [one_smul, sub_self]
  exact .zero

end Job

section
variable [Glass]

omit [Ladder] [Glass] in
private theorem gleam_eval [Cur] (isD : Bool) (v : Low) (s : Spot) (n : ℤ)
    (sign : Bool) (y : X 4) :
    gleamField isD v s n sign y = (brushMask s n y * boost Finset.univ) •
      panel (brushCell s n) s v (brushPos sign) Finset.univ (brushTag isD) .lf y := by
  rw [gleamField, page, mul_smul]; rfl

/-- gleam inherits identities of panel on-view, provided we
have the literal algebraic compatibility with extension and boost. -/
private theorem transfer (hs : Spot.Ready c s) {sign isD : Bool}
    {B B' : ℋ (Ten ℂ)}
    (h : (Cell.view (brushCell s n)).has y →
      panel (brushCell s n) s v (brushPos sign) Finset.univ (brushTag isD) .lf y ≈ₖ B)
    (he : Ev ((brushMask s n y * boost Finset.univ) • B = B')) :
    K.Negl (gleamField isD v s n sign y - B') := by
  simp only [gleam_eval]
  evrw [← he]
  simp only [mul_smul]
  by_cases hy : (Cell.view (brushCell s n)).has y
  · exact ((h hy).smul (boost_bd _).modt).smul (mask_modt ..)
  refine Scale.Negl.zero.congr ?_
  evt [outside hs hy] with hz
  simp only [hz.self_of_nhds, zero_smul, sub_self]

omit [Ladder] [Glass] in
private theorem job (n : ℋ ℤ) (hs : Spot.Ready c s) (hv : Low.Good v) : Job c s v n := ⟨hs, hv⟩

theorem gleam_law (isD : Bool) (hs : Spot.Ready c s) (n : ℋ ℤ) (sign : Bool) :
    GleamLaw isD c s n sign where
  sym hv := (job n hs hv).gleam_sym _ _
  support hv _ hn := ((job n hs hv).gleam_support hn).2.2
  plots := by
    intro k v hv hp y
    simp only [gleam_eval, mul_smul]
    by_cases hy : (Cell.view (brushCell s n)).has y
    · exact (Scale.Plot.const (mask_modt ..)).smul
        ((Scale.Plot.const_bd (boost_bd _)).smul (Lab.panel_plot _ _ _
          (fun _ ht => (job n hs (hv _ ht)).lab) hp lf_mem hy))
    refine Scale.Plot.zero.congr fun _ _ => ?_
    evt [outside hs hy] with hz
    rw [hz.self_of_nhds, zero_smul]
  sync := by
    intro v v' hv hv' τ hn lf drive y
    refine transfer hs (fun hy => (job n hs hv).lab.panel_sync _ _ _ lf_mem hy hv'
      (Cell.view_of_out_epoch τ hy hn) hn lf drive) ?_
    evt []
    simp only [gleam_eval, brushMask, event_add,
      RefTime.offset, RefTime.seconds, add_sub_add_right_eq_sub]
    rfl
  drive_smul := by
    intro hc v v' hv hv' he z hz hd y
    simp only [Pi.sub_apply, Pi.smul_apply]
    refine transfer hs (fun hy => (job n hs hv).lab.panel_drive_smul _ _ _ lf_mem hy
      (Finset.mem_univ _) hc hv' he hz hd) ?_
    evt []
    have hn : brushPos sign (true, false) = false := by cases sign <;> rfl
    rw [gleam_eval, hn, smul_comm (star z)]
    rfl
  drive_add := by
    intro hc v v' w hv hv' hw he he' hd y
    simp only [Pi.sub_apply, Pi.add_apply]
    refine transfer hs (fun hy => (job n hs hv).lab.panel_drive_add _ _ _ lf_mem hy
      (Finset.mem_univ _) hc hv' hw he he' hd) ?_
    evt []
    simp only [gleam_eval, smul_add]
  superpose := by
    intro v hv b ι T ht z S hz hs' hfix hg hg' y
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply]
    refine transfer hs (fun hy => (job n hs hv).lab.panel_superpose _ _ _ lf_mem hy
      (Finset.mem_univ _) ht hz hs' hfix hg hg') ?_
    evt [hfix] with hf
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have he : hue (brushPos sign (b, true)) (z j) =
        if sign || b then z j else star (z j) := by cases sign <;> cases b <;> rfl
    rw [gleam_eval, ← he, smul_comm (hue ..)]
    simp only [brushCell, brushMask, (hf _ hj).1]

theorem water_gleam : GleamKit where
  law isD _ _ hs n sign := by
    obtain ⟨_, he⟩ := Ev.exists_const sign
    evrw [he]
    exact gleam_law isD hs n _

end

/-! ## Real sprays and their aggregate -/

omit [Epoch] [Ladder] in
private theorem pair_negl {u : ℋ (Ten ℂ)} (hu : K.Negl u) : K.Negl (u + star u) :=
  hu.add (fun b => (hu b).mono_left (Ev.all (norm_star _).le))

section
omit [Ladder]
variable [Cur]

/-- Unpriced ideal spray, as a complex field. -/
def flare (s : Spot) (v : Low) (n : ℤ) : CTenF :=
  fun y => ∑ p : Bool, (gleam v s n p y + star (gleam v s n p y))

/-- Ideal spray restored to physical units. -/
def deposit (s : Spot) (v : Low) (n : ℤ) : CTenF :=
  K.val ^ (-s.tint.price) • flare s v n

theorem flare_real (s : Spot) (v : Low) (n : ℤ) :
    unC (flare s v n) = spray v s n := by
  funext y i
  simp [unC, flare, spray_gleam]
  ring

theorem deposit_real (s : Spot) (v : Low) (n : ℤ) :
    unC (deposit s v n) = K.val ^ (-s.tint.price) • spray v s n := by
  rw [← flare_real]
  funext y i
  simp [unC, deposit]

theorem raster_tab (T : Finset Spot) (v : Low) (n : ℤ) :
    rasterAt T.val v n = unC (∑ s ∈ T, deposit s v n) := by
  change ∑ s ∈ T, _ = _
  simp only [← deposit_real]
  funext y i
  simp only [Finset.sum_apply, unC, Complex.re_sum]

end

variable [Glass]

namespace Job
variable (h : Job c s v n)
include h

theorem flare_band :
    (View.all K (X 4)).Band 0 c.x 8500 (flare s v n) :=
  View.Band.sum _ fun _ _ => (h.gleam_band _ _).add (h.gleam_band _ _).star

theorem deposit_band :
    (View.all K (X 4)).Band 0 c.x (-theta) (deposit s v n) := by
  unfold deposit
  evrw [h.ready.tint]
  have hb : K.Bd (-c.price) (K.val ^ (-c.price)) := by dominance only
  refine (h.flare_band.const_smul hb).grow ?_
  cases c <;> simp only [Tint.price, Tint.x] <;> price only

theorem deposit_close (hne : ¬ K.Negl (deposit s v n y)) :
    (Cell.view (brushCell s n)).has y ∧ K.Bd (-l) (y - (brushCell s n).loc) := by
  have hex : ∃ p : Bool, ¬ K.Negl (gleam v s n p y) := by
    by_contra! hn
    simp only [deposit, Pi.smul_apply, flare, Fintype.sum_bool] at hne
    evrw [h.ready.tint] at hne
    exact hne (by dominance only [pair_negl (hn false), pair_negl (hn true)])
  obtain ⟨p, hp⟩ := hex
  obtain ⟨ha, hb, _⟩ := h.gleam_support hp
  exact ⟨ha, hb⟩

/-- Bridge to the real coefficient calculation in the sender. -/
theorem portray (hy : (Cell.view (brushCell s n)).has y) :
    (boost Finset.univ • portrait (brushCell s n) s v .rem y) ≈ₖ flare s v n y := by
  refine ((h.lab.portrait_balanced (Ev.all rfl) _ hy).smul (boost_bd _).modt).trans ?_
  simp only [Finset.smul_sum, smul_add, flare]
  refine Like.sum _ fun p _ => ?_
  have hp := cell_negl (h.top p false) hy
  simp only [page, Pi.sub_apply, Pi.smul_apply] at hp
  refine Like.add hp ?_
  have hs := Like.star hp
  simp only [star_smul, star_trivial] at hs
  exact hs

end Job

/-- The spots as a set. -/
def tabs (t : Album) : Finset Spot := by classical exact t.toFinset

section
omit [Ladder] [Glass]

omit [Epoch] in
theorem tabs_mem {s : Spot} {t : Album} : s ∈ tabs t ↔ s ∈ t := by
  classical
  unfold tabs; exact Multiset.mem_toFinset

variable {t : ℋ Album}

theorem tabs_val (ht : Album.Valid t) : Ev ((tabs t).val = t) := by
  classical
  evt [ht.nodup] with hn; rw [tabs, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hn]

theorem tabs_card (ht : Album.Valid t) : K.Bd 0 ((tabs t).card : ℋ ℝ) := by
  refine ht.card.congr ?_
  evt [tabs_val ht] with he
  rw [Finset.card, he]

omit [Epoch] in
theorem unC_norm (f : CTenF) (x : X 4) : ‖unC f x‖ ≤ ‖f x‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun _ =>
    (Complex.abs_re_le_norm _).trans (norm_le_pi_norm ..)

end

section
variable {t : ℋ Album} (ht : Album.Valid t) (hv : Low.Good v)
include ht hv

private theorem raster_band (n : ℋ ℤ) :
    (View.all K (X 4)).Band 0 p (-theta) (rasterAt t v n) := by
  have hb (s : ℋ Spot) (hs : Ev (s ∈ tabs t)) :
      (View.all K (X 4)).Band 0 p (-theta) (deposit s v n) := by
    obtain ⟨c, h⟩ := ht.spot s (hs.mono tabs_mem.mp)
    exact (Job.deposit_band ⟨h, hv⟩).widen c.margin.2.1
  have hu := View.Band.hsum (a := fun s => deposit s v n) (tabs_card ht) hb
  rw [add_zero] at hu
  evrw [← tabs_val ht]
  simp only [raster_tab, Finset.sum_fn (α := X 4)]
  exact View.Band.pi fun i => (hu.eval i).re

private theorem raster_spot (hne : ¬ K.Negl (rasterAt t v n y)) :
    ∃ s : ℋ Spot, Ev (s ∈ t) ∧
      (Cell.view (brushCell s n)).has y ∧ K.Bd (-l) (y - (brushCell s n).loc) := by
  have hex : ∃ s : ℋ Spot, Ev (s ∈ t) ∧ ¬ K.Negl (deposit s v n y) := by
    by_contra! hn
    have hz : K.Negl ((∑ s ∈ tabs t, deposit s v n) y) := by
      simp only [Finset.sum_apply]
      exact Scale.Negl.hsum (tabs_card ht).modt fun _ hs => hn _ (hs.mono tabs_mem.mp)
    apply hne
    evrw [← tabs_val ht]
    simp only [raster_tab]
    exact fun b => (hz b).mono_left (Ev.all (unC_norm ..))
  obtain ⟨s, hs, hn⟩ := hex
  obtain ⟨_, h⟩ := ht.spot s hs
  exact ⟨s, hs, Job.deposit_close ⟨h, hv⟩ hn⟩

end

theorem water_raster : RasterKit where
  band ht _ hv := tile_band (raster_band ht hv)
  bandAt ht _ hv := raster_band ht hv
  byEpoch ht _ hv n y _ hn := by
    by_contra hne
    obtain ⟨s, _, hy, _⟩ := raster_spot ht hv hne
    have hl : K.Bd 0 (Real.exp (mark n - y 0)) := Cell.view_lower (c := brushCell s n) hy
    have hu : K.Bd 0 (Real.exp (y 0 - mark n)) := Cell.view_upper (c := brushCell s n) hy
    refine hn ⟨1, ?_⟩
    evt [hl 1 zero_lt_one, hu 1 zero_lt_one] with hl hu
    simp only [Real.norm_eq_abs, Real.rpow_one, abs_of_pos (Real.exp_pos _),
      ← Real.le_log_iff_exp_le K.pos] at hl hu
    rw [Real.norm_eq_abs, one_mul]
    exact (abs_sub_le_iff.mpr ⟨hu, hl⟩).trans (le_abs_self _)
  supportAt ht _ hv n y hne k hk := by
    obtain ⟨s, hs, _, hd⟩ := raster_spot ht hv hne
    obtain ⟨_, h⟩ := ht.spot s hs
    have he : Ev (s.loom.sender = k) := by evt [hk, hs] with hk hs; exact hk _ hs
    evrw [← he]
    exact ⟨hd, _, (patch h n false).has⟩

end

/-! ## Demodulation

We prove the coarse estimate. In the following `A` specifies the
two atoms (`Mono`), D assigns signs, R is the slot set. -/

variable {c : Tint} {s : ℋ Spot} {v : ℋ Low} {n : ℋ ℤ} {y : ℋ (X 4)}
  {q : ℋ Charge}

namespace Develop
open scoped Est

open scoped EstAuto

section
variable [Cur]

abbrev label (s : Spot) (n : ℤ) (b : Bool) : X 4 → X 3 :=
  ((brushCell s n).tube (s.loom.beam b).port).labels

/-- Derivative of fast label form; the speed to use for motion by V. -/
def speed (s : Spot) (n : ℤ) (y V : X 4) (b : Bool) : ℝ :=
  s.fastDir b ⬝ᵥ (jac (label s n b) y).mv V

variable (c : Tint) (s : Spot) (A : Spectrum) (n : ℤ) (D : Signs)

def high (i : BrushSlot) (y : X 4) : ℝ :=
  (tone (D i) * K.val) * label s n i.1 y 2

def rate (i : BrushSlot) : ℝ :=
  if i.2 then tone (D i) * FlashAtom.rate c (A i.1) else 0

def low (i : BrushSlot) (y : X 4) : ℝ :=
  rate c A D i * (s.fastDir i.1 ⬝ᵥ label s n i.1 y)

variable (R : Finset BrushSlot)

/-- Physical-space version of `brushPhase`. -/
def total (y : X 4) : ℝ :=
  ∑ i ∈ R, (high s n D i y + low c s A n D i y)

/-- Slow demodulator only. -/
def slow (y : X 4) : ℂ := Carrier.cis (-∑ i ∈ R, low c s A n D i y)

/-- Component of the demodulated field, before boost. -/
def strip (v : Low) (tag : FieldTag) (q : Charge) (y : X 4) : Ten ℂ :=
  Carrier.cis (-total c s A n D R y) • carrier.wave q y •
    panel (brushCell s n) s v D R tag q y

end

section
variable [Glass] (hs : Spot.Ready c s) (hy : (Cell.view (brushCell s n)).has y)
include hs hy

theorem label_drift (b : Bool) : K.Wander z (-z) (label s n b) y := by
  have hp := (patch hs n b).has
  have hi := Cell.view_inside hy hp
  evrw [← hi.eq]
  exact Gauge.Drift.pi fun i => ((Cell.clear hp).sound hi.here).back_drift.apply i.succ

theorem label_sym (b : Bool) : K.Sym z 0 (label s n b) y :=
  letI : Ladder := inferInstance
  ((label_drift hs hy b).kmono (by price)).ksym
    ((Cell.view_labels hy (patch hs n b).has).mono (by price))

theorem speed_fine {V : ℋ (X 4)} (hv : K.Fine c.joint V) (b : Bool) :
    K.Fine c.joint (speed s n y V b) := by
  have hp (j : Fin 4) : K.Bd 0 (pd j (label s n b) y) :=
    ((label_drift hs hy b).kpd j).kval.mono (by price)
  obtain ⟨w, hw, hv⟩ := hv.exists_bd
  refine Scale.Bd.fine ?_ (neg_lt_neg hw)
  unfold speed Mat.mv
  simp only [jac_apply]
  est [(hs.dir b).bd]

end

section
variable [Ladder] [Glass] (hs : Spot.Ready c s) (hy : (Cell.view (brushCell s n)).has y)
  {V : ℋ (X 4)}

include hy

theorem near {x : ℋ (X 4)} (hx : K.Fine c.joint (x-y)) :
    (Cell.view (brushCell s n)).has x :=
  Cell.view_ball hy (hx.bd.mono (by price only [c.margin]))

theorem shift (hv : K.Bd (-c.joint) V) {u : ℋ ℝ} (hu : K.Bd 0 u) :
    (Cell.view (brushCell s n)).has (y + u • V) := by
  apply Cell.view_ball hy
  simp only [add_sub_cancel_left]
  dominance only [hv, hu, c.margin]

include hs

theorem label_step (hv : K.Bd (-c.joint) V) (b : Bool) :
    K.Bd ((z-c.joint)*2)
      (label s n b (y + V) - (label s n b y + (jac (label s n b) y).mv V)) := by
  have hv' : K.g.Box (fun _ => K.val ^ z) V (K.val ^ (z-c.joint)) := by
    intro i
    suffices h : K.Bd (z-c.joint) (K.val ^ z * V i) from h.dom
    est
  have unit (t : ℋ ℝ) (ht : Ev (t ∈ Set.Icc 0 1)) : K.Bd 0 t := by
    have ho : K.Bd 0 (1 : ℋ ℝ) := by dominance only
    refine ho.mono_left ?_
    evt [ht] with ht
    simpa only [Real.norm_eq_abs, abs_of_nonneg ht.1, abs_one] using ht.2
  have ht := Gauge.TopBound.taylor (n := 2) (f := label s n b) (x := y)
    (fun t ht => ((label_sym hs (shift hy hv (unit _ ht)) b).lower le_top).topBound) hv'
  simp only [radPoly, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
    Nat.factorial_zero, Nat.cast_one, inv_one, iteratedFDeriv_zero_apply, one_smul,
    Nat.factorial_one, iteratedFDeriv_one_apply, Real.rpow_zero, one_mul] at ht
  simp only [jac_mv]
  clear unit
  exact Scale.of_dom_bd ht (by est)

omit [Ladder] in
theorem high_sym (D : Signs) (i : BrushSlot) :
    K.Sym z 1 (high s n D i) y := by
  unfold high
  est [label_sym hs hy i.1]

end

variable {A : ℋ Spectrum}

theorem rate_bd (hs : Spot.Ready c s) (ha : Mono s A) (D : Signs) (i : BrushSlot) :
    K.Bd c.x (rate c A D i) := by
  unfold rate
  split
  · est [(ha.valid hs i.1).rate_mag.bd]
  · exact .zero

section
variable [Ladder] [Glass] (hs : Spot.Ready c s) (hy : (Cell.view (brushCell s n)).has y)
    (ha : Mono s A) (D : Signs)
include hs hy ha

omit [Ladder] in
theorem low_sym (i : BrushSlot) :
    K.Sym z c.x (low c s A n D i) y := by
  unfold low
  est [Gauge.Sym.kconst (d := z) (x := y) (rate_bd hs ha D i),
    Gauge.Sym.kconst (d := z) (x := y) (hs.dir i.1).bd, label_sym hs hy i.1]

theorem total_sym (R : Finset BrushSlot) :
    K.Sym 2 0 (fun x => Carrier.cis (-total c s A n D R x)) y := by
  have ht : K.Sym z 1 (total c s A n D R) y :=
    Gauge.Sym.sum _ fun _ _ => (high_sym hs hy _ _).add
      ((low_sym hs hy ha _ _).kmono (by price only [c.margin]))
  exact (ht.neg.drift.kpay (by price) (by price)).kcis

end

section
variable [Cur] (c : Tint) (s : Spot) (A : Spectrum) (n : ℤ) (D : Signs)

/-- Slow demodulation along the line amounts to the rotor,
plus this phase slip (constant plus small Taylor error). -/
def slip (y V : X 4) (i : BrushSlot) (t : ℝ) : ℝ :=
  rate c A D i * (t * speed s n y V i.1) - low c s A n D i (y + t • V)

theorem rotor_eq (d : Bool → ℝ) (t : ℝ) (i : BrushSlot) :
    rotor c A D d t i = Carrier.cis (-(rate c A D i * (t * d i.1))) := by
  unfold rotor rate FlashAtom.spin
  split
  · cases D i
    · simp [hue, tone, Carrier.cis_neg]
    · simp [hue, tone]
  · simp [Carrier.cis]

theorem compensate (R : Finset BrushSlot) (y V : X 4) (t : ℝ) :
    (∏ i ∈ R, Carrier.cis (slip c s A n D y V i t)) *
      (∏ i ∈ R, rotor c A D (speed s n y V) t i) =
      slow c s A n D R (y + t • V) := by
  rw [← Finset.prod_mul_distrib]
  simp only [rotor_eq, ← Carrier.cis_add, slip, sub_eq_add_neg,
    add_right_comm _ (-low ..), add_neg_cancel, zero_add]
  simp only [slow, ← Finset.sum_neg_distrib, Carrier.cis, Complex.ofReal_sum,
    Finset.mul_sum, Complex.exp_sum]

theorem slip_sub (y V : X 4) (t : ℝ) (i : BrushSlot) :
    slip c s A n D y V i t - -low c s A n D i y =
      -(rate c A D i * (s.fastDir i.1 ⬝ᵥ
        (label s n i.1 (y+t • V) -
          (label s n i.1 y + (jac (label s n i.1) y).mv (t • V))))) := by
  simp only [slip, speed, low, jac_mv, map_smul, dotProduct_sub, dotProduct_add,
    dotProduct_smul, smul_eq_mul]
  ring

end

theorem slip_plot [Ladder] [Glass] (hs : Spot.Ready c s)
    (hy : (Cell.view (brushCell s n)).has y)
    (ha : Mono s A) (D : Signs) (i : BrushSlot)
    {V : ℋ (X 4)} (hv : K.Fine c.joint V) :
    K.Plot .arc (fun t => Carrier.cis (slip c s A n D y V i t)) := by
  simp only [Carrier.cis, mul_comm Complex.I]
  refine Scale.plot_phase (c := -low c s A n D i y) ?_ ?_
  · refine Scale.Plot.sub (Scale.Plot.sub ?_ ?_) (.const_bd (low_sym hs hy ha D i).kval.neg)
    · exact (Scale.Plot.const_bd (rate_bd hs ha _ _)).mul
        ((K.plot_id _).mul (.const_bd (speed_fine hs hy hv _).bd))
    · exact Scale.plot_shift (fun _ hx =>
        (low_sym hs (near hy hx) ha _ _).kcost (by price only [c.margin])) hv
  · intro t ht
    have ht : K.Bd 0 t := ht
    simp only [slip_sub]
    have hd : K.Bd (-c.joint) (t • V) := by est [hv.bd]
    refine Scale.Bd.fine (a := c.x+(z-c.joint)*2) ?_ (by price only [c.margin])
    est [label_step hs hy hd i.1, rate_bd hs ha D i, (hs.dir i.1).bd]

section
variable [Ladder] [Glass]
    (h : Job c s v n) (ha : Mono s A) (D : Signs) (R : Finset BrushSlot) (tag : FieldTag)
    (hq : Ev (q ∈ carrier.charges)) (hy : (Cell.view (brushCell s n)).has y)
include h ha hq hy

/-- After slow demodulation, translation plots in all directions. -/
theorem move_slow {V : ℋ (X 4)} (hv : K.Fine c.joint V) :
    K.Plot .arc (fun t => slow c s A n D R (y + t • V) •
      panel (brushCell s n) s v D R tag q (y + t • V)) := by
  have hm := h.lab.panel_moving ha (speed_fine h.ready hy hv)
    (y := y) (V := V) (G := fun _ => 0)
    ⟨hy, hv, .zero, fun _ _ => .zero, fun b _ _ _ => by
      simp only [speed, label, sub_self]; exact .zero⟩
    (fun _ ht => by simp only [add_zero]; exact shift hy hv.bd ht) D R tag hq
  simp only [add_zero] at hm
  simp only [← compensate, mul_smul]
  exact (Scale.Plot.prod _ fun _ _ => slip_plot h.ready hy ha _ _ hv).smul hm

end

section
variable [Glass] (h : Job c s v n) (D : Signs) (R : Finset BrushSlot) (tag : FieldTag)
    (hq : Ev (q ∈ carrier.charges)) (hy : (Cell.view (brushCell s n)).has y)
include h hq hy

theorem match_phase (hn : ¬ K.Negl (panel (brushCell s n) s v D R tag q y)) :
    Ev (carrier.phase q y = ∑ i ∈ R, high s n D i y) := by
  have hk : Ev ((brushCell s n).key q = tally s D R) := by
    by_contra hk; exact hn (h.lab.panel_degree tag hq hy (Ev.not_iff.mpr hk))
  have ha : K.Allowed carrier q y := by
    by_contra ha
    exact hn fun b => View.Bd.bare_val
      (d := (Cell.view (brushCell s n)).restrict fun y => ¬ K.Allowed carrier q y)
      ((h.lab.panel_support D R tag hq).bd b) _ ⟨hy, ha⟩
  evt [(SceneOK.charges h.lab.ok _ hy).phase_word ha, hk, h.lab.vertex,
    (patch h.ready n false).port, (patch h.ready n true).port] with hp hk hv hf ht
  rw [hp.eq_of_nhds, ← print_key hv, hk, tally, Far.eval_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : ∀ b, (brushCell s n).port (s.loom.beam b).gate = (s.loom.beam b).port :=
    fun | false => hf | true => ht
  rw [stroke, Far.eval_single, he, high]
  cases D i <;> simp [tone, Duct.phase, label]

/-- On full demodulation the carrier cancels. -/
theorem strip_like (A : ℋ Spectrum) :
    strip c s A n D R v tag q y ≈ₖ
      (slow c s A n D R y • panel (brushCell s n) s v D R tag q y) := by
  simp only [strip, Carrier.wave, slow, ← mul_smul, ← Carrier.cis_add]
  by_cases hn : K.Negl (panel (brushCell s n) s v D R tag q y)
  · have aux (x : ℋ ℝ) : K.Negl (Carrier.cis x • panel (brushCell s n) s v D R tag q y) := by
      dominance only [bd_cis x, hn]
    exact .of_negl (aux _) (aux _)
  apply Like.of_eq
  evt [match_phase h D R tag hq hy hn] with he
  rw [he, total, Finset.sum_add_distrib, neg_add_rev, neg_add_cancel_right]

variable [Ladder] (ha : Mono s A)
include ha

theorem rough : K.Sym 2 (-15) (strip c s A n D R v tag q) y := by
  have hw := ((cell_band (by norm_num)).mp ((Cell.view_carrier _).wave_global hq) y hy)
  have hp := (cell_band (by price only [c.margin])).mp (h.lab.panel_band D R tag hq) y hy
  exact ((total_sym h.ready hy ha D R).ksmul
    ((hw.kcost (by norm_num)).ksmul (hp.kcost (by price only [c.margin])))).kmono (by norm_num)

theorem strip_sym : K.Sym c.joint (-15) (strip c s A n D R v tag q) y :=
  Scale.sym_of_plot
    (fun _ hx => rough h D R tag hq (near hy hx) ha)
    (fun _ hx => (rough h D R tag hq (near hy hx) ha).kval)
    (fun _ _ hx hv => (move_slow h ha D R tag hq (near hy hx) hv).congr_negl fun _ ht =>
      (strip_like h D R tag hq (shift (near hy hx) hv.bd ht) A).symm)

omit hy in
theorem strip_band :
    (Cell.view (brushCell s n)).Band 0 c.joint (-15) (strip c s A n D R v tag q) :=
  (cell_band (by price only [c.margin])).mpr fun _ hy => strip_sym h D R tag hq hy ha

end

/-- Same as `brushAmp`, but entirely Eulerian. -/
def reveal [Cur] (c : Tint) (s : Spot) (A : Spectrum) (v : Low) (n : ℤ) (p : Bool)
    (R : Finset BrushSlot) (y : X 4) : Ten ℂ :=
  Carrier.cis (-total c s A n (brushPos p) R y) • brushWave v s n p R y

theorem reveal_band [Ladder] [Glass] (h : Job c s v n) (ha : Mono s A)
    (p : Bool) (R : Finset BrushSlot) :
    (Cell.view (brushCell s n)).Band 0 c.joint 8500 (reveal c s A v n p R) := by
  let u : ℋ (FieldTag → Charge → CTenF) := strip c s A n (brushPos p) R v
  -- Bound field comes from low frequency slot, where carrier wave is just 1;
  -- remaining field is already a sum over charges.
  have hc := Cell.view_carrier (brushCell s n)
  have hl := strip_band h (brushPos p) R .bound lf_mem ha
  have hh (q : ℋ Charge) (hq : Ev (q ∈ carrier.charges)) :
      (Cell.view (brushCell s n)).Band 0 c.joint (-15) ((Entry.high (u .act)) q) := by
    simp only [Entry.high]
    by_cases he : Ev (q = .lf)
    · exact View.Band.zero.congr (he.mono fun he => (ite_eq_left he).symm)
    · exact (strip_band h _ _ _ hq ha).congr
        ((Ev.not_iff.mpr he).mono fun he => (ite_eq_right he).symm)
  have hb := View.Band.hsum (a := Entry.high (u .act)) hc.count hh
  rw [add_zero] at hb
  refine (((hl.add hb).const_smul (boost_bd R)).grow (by norm_num)).congr ?_
  have he : Ev (carrier.phase .lf = 0) := hc.phase_lf
  evt [he] with he
  funext x
  have hw : carrier.wave .lf x = 1 := by simp [Carrier.wave, he, Carrier.cis]
  simp only [reveal, brushWave, Pi.add_apply, smul_add]
  congr 1
  · rw [strip, Entry.low, page, hw, one_smul, Pi.smul_apply, smul_comm]
  · rw [Entry.wave, Carrier.realize, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [Entry.high, u]
    split
    · simp
    · rw [page, Pi.smul_apply, strip, smul_comm (boost R), smul_comm (boost R)]

theorem window [Glass] (hs : Spot.Ready c s) (n : ℋ ℤ) (x : ℋ (X 4))
    (hx : K.Bd (-0.8 * l) x) :
    (Cell.view (brushCell s n)).has (fromPrint c.sender n x) := by
  have hy := (patch hs n false).view x hx
  simp only [Loom.sender_beam] at hy
  evrw [← hs.sender]
  exact hy

theorem phase_patch [Glass] (hs : Spot.Ready c s) (A : ℋ Spectrum) (n : ℋ ℤ)
    (p : Bool) (R : Finset BrushSlot) (x : ℋ (X 4)) (hx : K.Bd (-0.8*l) x) :
    Ev (total c s A n (brushPos p) R (fromPrint c.sender n x) = brushPhase c s A p R x) := by
  have hl (b : Bool) : Ev (label s n b (fromPrint c.sender n x) = printY (s.loom.beam b) x) := by
    evrw [← hs.sender]
    simpa only [Loom.sender_beam] using (patch hs n b).labels x hx
  evt [hl false, hl true] with hf ht
  have hl : ∀ b, label s n b (fromPrint c.sender n x) = printY (s.loom.beam b) x :=
    fun | false => hf | true => ht
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [high, low, rate, hl, FlashAtom.rate, FlashAtom.phase, tone]
  split_ifs <;> ring

theorem coarse [Ladder] [Glass] (h : Job c s v n) (ha : Mono s A)
    (p : Bool) (R : Finset BrushSlot) (x : ℋ (X 4)) (hx : K.Bd (-0.8*l) x) :
    K.Sym c.joint 8500 (brushAmp c s A v n p R) x := by
  have hw : K.Wander c.joint (-c.joint) (fromPrint c.sender n) x :=
    (Photo.from_reg _ _ _).kpay (by price only [c.margin]) (by price)
  refine (hw.kthen ((cell_band (by price only [c.margin])).mp (reveal_band h ha p R)
    _ (window h.ready n x hx))).congr ?_
  have he : Ev (∀ y : X 4, ‖y - x‖ < K.val ^ (-0.8*l) →
      total c s A n (brushPos p) R (fromPrint c.sender n y) = brushPhase c s A p R y) := by
    refine Ev.forall_iff.mpr fun y => Ev.imp_iff.mpr fun hy =>
      phase_patch h.ready A n p R y ?_
    have hd : K.Bd (-0.8*l) (y-x) := by dominance only [hy]
    exact (hd.add hx).congr (Ev.all (sub_add_cancel ..))
  evt [he] with he
  filter_upwards [Metric.ball_mem_nhds x (Real.rpow_pos_of_pos K.pos (-0.8*l))] with y hy
  rw [brushAmp, reveal, he y (by simpa [Metric.mem_ball, dist_eq_norm] using hy)]
  rfl

end Develop

public theorem water_brush [Ladder] [Glass] : BrushKit := by
  constructor
  intro c s hs A ha v hv n sign
  have h : Job c s v n := ⟨hs, hv⟩
  obtain ⟨p, he⟩ := Ev.exists_const sign
  evrw [he]
  exact {
    ok := h.lab.ok
    duration := h.lab.bench.duration
    lf := h.lf_beam
    slot := fun b => (patch hs n b).input.and (patch hs n b).port
    fed := fun i => (h.lamp_stock i (brushPos p i)).mono (by price only [c.margin]) le_rfl
    rapid := fun i => (h.lamp_rapid i).mono (by price only [c.margin]) le_rfl
    patch := Develop.window hs n
    proper := fun _ => h.proper p
    neutral := h.neutral p
    top := h.top p
    coarse := Develop.coarse h ha p
  }

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Send
