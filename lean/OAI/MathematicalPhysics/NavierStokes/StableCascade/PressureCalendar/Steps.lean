module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PressureCalendar.Chart
public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Notation
public import OAI.Analysis.Harmonic.SolidHarmonic.NearlyInternalCalculus
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LocalProgram.Office
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Tests.WeightDepth
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Slot.SpatialPortEstimates
import OAI.Analysis.AsymptoticField.Glue
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LocalProgram.PressureInputsAndLowPassSignal
import OAI.Analysis.AsymptoticField.Integral
import OAI.Analysis.AsymptoticField.Tropical.NormRules


open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SmoothRepresentative OAI.Analysis.Harmonic.SolidHarmonic
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace StableCascade.PressureCalendar
open Slot
open Analysis.AsymptoticField Set
open PressureFeedback ChamberPackets.Cargo LocalProgram FrameRegistration Tests
open scoped FastCol

/-! ## Regularity of proxy winds -/

section
variable [Scale]

open Slot Invitation Metric Filter Topology

variable [Params]

abbrev breeze := (Fee 704)⁻¹
abbrev box (r : ℝ) : Set (𝓡 × AsymptoticVector3) :=
  {t | ‖t‖ ≤ r} ×ˢ {x | ‖x‖ ≤ breeze}

abbrev bay : Set (𝓡 × AsymptoticVector3) := {z | ‖z.2‖ ≤ 1}
abbrev gulf : Set (𝓡 × AsymptoticVector3) := {z | ClearAt z.1 z.2}

theorem gulf_bay : gulf ⊆ bay := fun _ h => h.1

structure Shipshape (E : Set (𝓡 × AsymptoticVector3)) (w : Stream) : Prop where
  reg : RegularOn w E
  jet : ∃ r > 0, ∃ C, ∀ z ∈ E, JetBound (box r) w z C
  pot : ∀ z ∈ E, Slot.Pot (MovingDomain.freeze w z.1) z.2

variable {E F : Set (𝓡 × AsymptoticVector3)} {v w : Stream}

theorem Shipshape.mono (h : Shipshape E w) (hs : F ⊆ E) : Shipshape F w := by
  obtain ⟨r, pos, C, j⟩ := h.jet
  exact ⟨h.reg.mono hs, ⟨r, pos, C, fun _ hz => j _ (hs hz)⟩, fun _ hz => h.pot _ (hs hz)⟩

private theorem mono_box {r s} (h : r ≤ s) : box r ⊆ box s :=
  fun _ hz => ⟨hz.1.trans h, hz.2⟩

theorem Shipshape.add (h : Shipshape E v) (k : Shipshape E w) : Shipshape E (v + w) := by
  obtain ⟨r, a, C, j⟩ := h.jet
  obtain ⟨s, b, D, l⟩ := k.jet
  refine ⟨h.reg.add k.reg, ⟨min r s, lt_min a b, max C D, fun z hz => ?_⟩,
    fun z hz => (h.pot z hz).add (k.pot z hz)⟩
  exact ((j z hz).mono_set (mono_box (min_le_left ..))).add
    ((l z hz).mono_set (mono_box (min_le_right ..)))

omit [Scale] in
theorem breeze_pos : 0 < breeze := by unfold breeze Fee PressureLaw.cost; positivity

theorem Shipshape.broadcast (h : Shipshape E w) : Broadcast E w := by
  obtain ⟨r, rp, C, j⟩ := h.jet
  refine ⟨h.reg, C, ?_⟩
  rintro ⟨t, x⟩ hx
  have m : PositiveOrderJetBound (closedBall 0 breeze) (fun y => (t, y)) x (box r) :=
    PositiveOrderJetBound.prod (.const t (show ‖(0 : 𝓡)‖ ≤ r from (norm_zero.trans_le rp.le)))
      (.id (P' := {y | ‖y‖ ≤ breeze}) (norm_zero.trans_le breeze_pos.le)
        (fun _ a => mem_closedBall_zero_iff.mp a))
  exact (j _ hx).comp (f := fun y => (t, y)) m

private theorem box_map {r} (hr : 0 < r) (z) : PositiveOrderJetBound (box r) id z (box r) :=
  .id ⟨norm_zero.trans_le hr.le, norm_zero.trans_le breeze_pos.le⟩ (Subset.refl _)

/-- Regular incident at a chosen normalization radius.
At `rm`, `slimWind`; at `Rc`, `wideWind`. -/
def draft (ρ : 𝓡) (b : AssayBounds.Proxy) : Stream := fun z => Slot.spreadField ρ (b z.1) z.2

variable {b : AssayBounds.Proxy} {ρ : 𝓡} [HarmonicTransfer.FarApart]
variable [VJet.ColFunctions]

theorem shipshape_draft (hr : 1 ≤ ‖ρ‖) (hb : AssayBounds.Fine b) :
    Shipshape bay (draft ρ b) := by
  unfold draft
  obtain ⟨r, rp, C, j⟩ := hb.jet
  refine ⟨?_, ⟨r, rp, C, fun z hz => ?_⟩, fun z _ => Slot.pot_spread ρ (b z.1) z.2⟩
  · exact Slot.reg_spread ρ
      (hb.reg.comp (f := Prod.fst) RegularOn.id.fst (mapsTo_univ ..)) RegularOn.id.snd
  · refine Slot.jet_spread (r := ρ) (J := fun z : 𝓡 × AsymptoticVector3 => b z.1) (Y := Prod.snd)
      ((j z.1).comp (f := Prod.fst) ((box_map rp z).fst)) ?_
    exact ((box_map rp z).snd.mono (fun _ a => le_trans a (le_trans (by trop) hr))).cjet
      (le_trans hz hr)

omit [HarmonicTransfer.FarApart] in
theorem draft_norm (hr : 1 ≤ ‖ρ‖) (b : AssayBounds.Proxy) {z} (hz : z ∈ bay) :
    ‖draft ρ b z‖ ≤ ‖b z.1‖ :=
  Slot.norm_spread _ (le_trans hz hr)

theorem shipshape_wide (hb : AssayBounds.Fine b) : Shipshape bay (wideWind b) :=
  shipshape_draft (ρ := HarmonicTransfer.Rc) (by trop) hb

section

open StableCascade Slot

omit [FarApart] [VJet.ColFunctions] in
private theorem apart {z} (hz : z ∈ gulf) (ht : z.1 ∈ cavity) :
    z.2 - Slot.center z.1 ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le (by trop) (hz.2 ht))

omit [FarApart] in
private theorem regular_sing (hb : Regular b) (hs : EqOn b 0 cavityᶜ) :
    RegularOn (singWind b) gulf := by
  let e (z : 𝓡 × AsymptoticVector3) := z.2 - Slot.center z.1
  have ofar : OpenRep (e ⁻¹' {0}ᶜ) :=
    (OpenRep.compl_singleton _).preimage (by unfold e Slot.center; fun_prop)
  have otime : OpenRep (Prod.fst ⁻¹' cavityᶜ : Set (𝓡 × AsymptoticVector3)) :=
    kSet_Icc.cSet.openRep_compl.preimage NearlyInternalOn.id.fst
  unfold singWind
  refine (RegularOn.union ?_ ?_ ofar otime).mono ?_
  · exact Slot.reg_singFieldR (hb.comp (f := Prod.fst) RegularOn.id.fst (mapsTo_univ ..))
      RegularOn.id.fst RegularOn.id.snd (fun _ hz => sub_ne_zero.mp hz)
  · refine (RegularOn.const 0).congr fun z hz => ?_
    simp [hs hz, Slot.singFieldR_zero_apply]
  · intro z hz
    exact if ht : z.1 ∈ cavity then Or.inl (apart hz ht) else Or.inr ht

theorem shipshape_sing (hb : AssayBounds.Fine b) (hs : EqOn b 0 cavityᶜ) :
    Shipshape gulf (singWind b) := by
  obtain ⟨r, rp, C, j⟩ := hb.jet
  have mp : 0 < min r Slot.portWidth := lt_min rp (by trop)
  unfold singWind
  refine ⟨regular_sing hb.reg hs, ⟨_, mp, ‖Nscl‖ * C, fun z hz => ?_⟩, ?_⟩
  · by_cases ht : z.1 ∈ cavity
    · refine Slot.jet_singFieldR (J := fun z : 𝓡 × AsymptoticVector3 => b z.1)
        (Y := Prod.snd) (s := Prod.fst)
        ?_ ?_ ?_ (hz.2 ht)
      · exact (j z.1).comp (f := Prod.fst) ((box_map mp z).fst.mono
          (fun _ (h : ‖_‖ ≤ min r Slot.portWidth) => (le_min_iff.mp h).1))
      · exact ((box_map mp z).snd.toOffset breeze_pos.le).mono (by trop)
      · exact ((box_map mp z).fst.toOffset mp.le).mono (min_le_right ..)
    · refine ((JetBound.const 0).mono ?_).congr ?_
      · exact norm_zero.trans_le (mul_nonneg (norm_nonneg _) (j 0).nonneg)
      · have neigh : ∀ᶠ z' in 𝓝 z, z'.1 ∈ cavityᶜ :=
          continuous_fst.continuousAt.eventually (isClosed_Icc.isOpen_compl.mem_nhds ht)
        filter_upwards [neigh] with v hv
        simp [hs hv, Slot.singFieldR_zero_apply]
  · intro z hz
    refine Slot.pot_singFieldR (t := z.1) (j := b z.1) ?_
    exact if ht : z.1 ∈ cavity then .inl (sub_ne_zero.mp (apart hz ht)) else .inr (hs ht)
end

omit [VJet.ColFunctions]

theorem move {t} {y z : AsymptoticVector3} (hy : ClearAt t y) (h : ‖z - y‖ ≤ breeze) :
    ClearAt t z := by
  refine ⟨um_transfer hy.1 h (by trop), fun ht => ?_⟩
  by_contra! l
  refine (hy.2 ht).not_gt ?_
  exact um_trans_lt ((um_symm h).trans_lt (by trop)) l

open ChamberPackets.VX Theater
variable [Theater] [Relay.Helm] [Caution]

theorem prefix_bay : tube scene.actual scene.prefixTime scene.active ⊆ bay := by
  rintro z ⟨t, x, hx, θ, h⟩
  exact um_transfer (Caution.true_place _ t _ hx θ) h (by trop)

theorem Shipshape.air (h : Shipshape gulf w)
    {P} (hs : ∀ t, t ≤ scene.pivot → ∀ y, w (t, y) = 0)
    (receipt : Receipt scene here (.air w) P) : Serves scene here (.air w) P := by
  refine ⟨?_, ⟨fun t y ht => hs t ht y, fun _ _ _ => rfl⟩, receipt⟩
  obtain ⟨b, g⟩ := Caution.virtual
  have s : tube scene.virtual (scene.g.sea b) scene.g.W ⊆ gulf := by
    rintro z ⟨t, x, hx, θ, u⟩
    exact move (g _ t _ hx θ) u
  obtain ⟨r, rp, C, j⟩ := h.jet
  refine ⟨b, (h.mono s).broadcast, ⟨C, min r breeze, lt_min rp breeze_pos,
    fun z hz => (j _ (s hz)).mono_set ?_⟩, ?_⟩
  · intro u hu
    rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, le_min_iff, le_min_iff] at hu
    exact ⟨hu.1.1, hu.2.2⟩
  · intro t ht x hx θ y f
    have a := h.pot (t, y) (g t ht x hx θ)
    exact ⟨a.div, a.curl, fun l => hs t l.2 y⟩

end

attribute [local simp] Slot.spread_zero Slot.regField_zero_apply Slot.singFieldR_zero_apply

/-! ## Across and back -/

section
variable [Scale]

open Filter Relay Invitation ChamberPackets.VX Theater

variable [Params] [Theater] [Helm]

/-- The post and cargo share emitted velocity on the aft voyage. -/
structure Carry (p : Post) (M : Stream) : Prop where
  aft : ∀ t ∈ scene.aft, ∀ y, p.out (t, y) = emit M (t, y)

variable {w M : Stream} {p : Post} {δ d : ℝ} {t : 𝓡}

theorem Carry.away (h : Carry p M) (ht : t ∈ scene.aft) :
    out M t = outward p t :=
  congrArg Repinning.send (funext (fun y => (h.aft t ht y).symm))

theorem Carry.toward (h : Carry p M) (ht : t ∈ scene.aft) :
    inlet M t = inward p t :=
  congrArg (Repinning.receive t) (funext (fun y => (h.aft t ht y).symm))

variable {β : AssayBounds.Proxy} {q : PacketField} {extra : ℝ}

/-- Use a campaign to obtain bills on the actual post. -/
theorem crossing {r : Desk} {k ε} (h : Campaign r k β d q ε)
    (hδ : 0 ≤ δ) (ra : Relayable scene w q M δ)
    (price : (Fee 814)⁻¹ * d ⊔ Fee 879 * δ ⊔ Fee 879 * ε ≤ extra) :
    ∃ p : Post, p.inc = w ∧ Carry p M ∧
      ∀ ⦃B⦄, Challenge r here p d k β B →
        Exterior r here p (Fee 813 * d ⊔ extra) ∧ B extra := by
  obtain ⟨_, ra, h⟩ := (ra.and h).exists
  obtain ⟨_, ⟨p, _, c, v, e, a⟩, f⟩ := (ra.and h).exists
  exact ⟨p, e, ⟨a⟩, fun _ b => f c hδ v b extra price⟩

variable [Clock] [HarmonicTransfer.FarApart] [Cuts] [Weight] [Dates]

/-- Full crossing with cargo exterior bill at common price for Coarse.
Through the aft segment, one also inherits the case-specific receipts. -/
theorem escort (h : Campaign across full β d q 0) (hd : d ≤ Fee 691)
    (hδ : δ ∈ Icc 0 (Fee 899)⁻¹) (r : Relayable scene w q M δ) :
    ∃ p : Post, p.inc = w ∧ Carry p M ∧
      ∀ ⦃B⦄, Challenge across here p d full β B →
        Coarse scene here M ∧ B (Fee 750)⁻¹ := by
  obtain ⟨p, e, c, v⟩ := crossing (extra := (Fee 750)⁻¹) h hδ.1 r (by trop [hd, hδ.2])
  refine ⟨p, e, c, fun _ b => ?_⟩
  obtain ⟨g, b⟩ := v b
  refine ⟨fun t ht y hy => ?_, b⟩
  rw [← c.aft _ ht y]
  exact (g _ (aft_across ht) y hy).trans (by trop [hd])

variable [Panelist] [Rated]

theorem ballast (r : Relayable scene 0 0 M (Fee 880.9)) : Coarse scene here M := by
  obtain ⟨p, e, c, v⟩ := crossing (extra := Fee 882)
    (Rated.blank (d := 0) le_rfl) (by trop) r (by trop)
  obtain ⟨g, -⟩ := v (.general (shelter_zero _ _ e))
  intro t ht y hy
  rw [← c.aft _ ht y]
  exact (g _ (aft_across ht) y hy).trans (by trop)

theorem serves_echo : Serves scene here .echo (fun _ => True) :=
  ⟨trivial, ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩, fun _ a => ⟨ballast a.2, trivial⟩⟩
end

/-! ## Clear to rent -/

section
variable [Scale]

open ChamberPackets.VX Theater

variable [Params] [Theater] [Relay.Helm]

theorem Serves.imp {i : Invitation} {P Q}
    (s : Serves scene here i P) (h : ∀ M, P M → Q M) :
    Serves scene here i Q :=
  ⟨s.valid, s.faces, fun b c => (s.receipt b c).imp_right (h _)⟩

variable [HarmonicTransfer.FarApart]

omit [Theater] [Relay.Helm] in
theorem cheap_rent {d : ℝ} (hd : d ≤ Fee 548) (t) :
    LocalProgram.rent t d ⊔ (Fee 750)⁻¹ ≤ rent t := by
  unfold LocalProgram.rent rent
  split <;> trop [hd]

omit [Theater] [Relay.Helm] in
theorem cheap_rent_zero (t) : (Fee 598)⁻¹ ⊔ (Fee 750)⁻¹ ≤ rent t := by
  unfold rent; split <;> trop

end

/-! ## Clean receipts for cast and air -/

section
variable [Scale]

open Relay Invitation ChamberPackets.VX Theater

variable [Params] [HarmonicTransfer.FarApart] [Theater] [Helm] [Clock]
variable [Cuts] [Weight] [Dates] [Cuts.OK] [Clears]

variable {h j β : AssayBounds.Proxy} {d m ζ : ℝ}

private theorem honor {M w : Stream} {q} {m'}
    (c : Campaign across full β d q 0)
    (hd : d ≤ Fee 548) (cl : Clean Clock.parcel h j β d m)
    (price : Fee 552 * m ≤ Fee 553 * m')
    (hz : ζ ∈ Icc 0 (Fee 899)⁻¹) (r : Relayable scene w q M ζ)
    (hw : ∀ p : Post, p.inc = w → Sends across here p h j) :
    Coarse scene here M ∧ Clear scene M (β - lp h) m' ∧ QuietLP h d := by
  obtain ⟨p, e, f, v⟩ := escort c (hd.trans (by trop)) hz r
  obtain ⟨coarse, b⟩ := v (.clean cl (hw p e))
  refine ⟨coarse, ⟨?_, ?_⟩, b.lowpass⟩
  · intro t ht
    rw [f.away ht]
    apply (b.away _ (aft_across ht)).trans
    rw [max_assoc]
    exact max_le_max price (cheap_rent hd _)
  · intro t ht
    rw [f.toward (cavity_aft ht), Pi.sub_apply, sub_sub_eq_add_sub, add_sub_right_comm]
    exact (b.toward t ht).trans (cheap_rent hd _)

variable [Panelist] [Rated] [Caution] [VJet.ColFunctions]

/-- Receipt for combined winds. -/
public theorem air
    (cl : Clean Clock.parcel h j 0 1 m)
    (rh : AssayBounds.Fine h) (rj : AssayBounds.Fine j)
    (sh : EqOn h 0 PressureLaw.spanᶜ) (sj : EqOn j 0 cavityᶜ) :
    Serves scene here (.air (wideWind h + singWind j))
      (fun M => Clear scene M (-lp h) m ∧ QuietLP h 1) := by
  have z (t : 𝓡) (ht : t < PressureLaw.start) (y) :
      (wideWind h + singWind j) (t, y) = 0 := by
    have zh := sh (show t ∈ PressureLaw.spanᶜ from fun ht' => ht.not_ge ht'.1)
    have zj := sj (show t ∈ cavityᶜ from fun ht' => (ht.trans start_one).not_ge ht'.1)
    simp [wideWind, singWind, zh, zj, FrameRegistration.evalWide]
  refine (((shipshape_wide rh).mono gulf_bay).add (shipshape_sing rj sj)).air
    (fun t ht => z t (ht.trans_lt pivot_start)) ?_
  intro ζ M hz r
  rw [← zero_sub]
  refine honor (Rated.blank zero_le_one) (by trop) cl
    (mul_le_mul_of_nonneg_right (by trop) cl.floor) hz r.2 ?_
  intro p e t _ y _
  rw [e]
  split
  · exact z _ (by assumption) y
  · rfl
end

/-! ## Hailing -/

section
variable [Scale]

open Relay Invitation ChamberPackets.VX Theater

variable [Params] [Theater] [Helm] [Clock]
variable [HarmonicTransfer.FarApart] [Cuts] [Weight] [Dates] [Clears] [Panelist] [Rated]

private theorem hushed {M : Stream} {β : AssayBounds.Proxy} {ζ : ℝ}
    (play : LocalProgram.Play β (Fee 548))
    (hz : ζ ∈ Icc 0 (Fee 899)⁻¹) (r : Relayable scene 0 (pulse β) M ζ) :
    ∀ t ∈ splice, ‖out M t‖ ≤ (Fee 898)⁻¹ := by
  obtain ⟨p, e, c, v⟩ := crossing (extra := (Fee 898)⁻¹)
    (Rated.quiet play) hz.1 r (by trop [hz.2])
  have s : Shelter skim here p (PressureLaw.peak 0.66 * 0) := by
    rw [mul_zero]
    exact shelter_zero _ _ e
  have w : Weighted Clock.weight skim here p 0 (fun _ => 0) :=
    ⟨.const _, fun _ _ => le_rfl, by simp [e], by simp [intervalIntegral_const]⟩
  intro t ht
  rw [c.away (splice_aft ht)]
  have st := splice_skim ht
  exact (le_mul_of_one_le_left (norm_nonneg _) (Clears.price t st)).trans
    (((v (.wash s w)).2 t st).trans (by trop))

variable [Cuts.OK] [VJet.ColFunctions]

/-- Actuator receipt. -/
public theorem activate (k kv) {β} (play : LocalProgram.Play β (Fee 548)) :
    Receipt scene here (.cast k kv (pulse β))
      (fun M => Clear scene M β 1 ∧ ∀ t ∈ Icc scene.pivot tailI, ‖out M t‖ ≤ (Fee 898)⁻¹) := by
  intro ζ M hz r
  obtain ⟨coarse, clear, -⟩ := honor (m' := 1)
    (Rated.call play) le_rfl (play.clean _) (by trop) hz r.2
    (fun p e t _ y _ => by simp [e])
  rw [lp_zero, sub_zero] at clear
  exact ⟨coarse, clear, hushed play hz r.2⟩
end

/-! ## Washing -/

section
variable [Scale]

open ChamberPackets.VX Theater Relay Invitation

variable [Params] [Theater] [Helm] [Clock] [Clears]
variable [HarmonicTransfer.FarApart] [VJet.ColFunctions]
variable {ρ : 𝓡} {b : AssayBounds.Proxy}

omit [Theater] [HarmonicTransfer.FarApart] [VJet.ColFunctions] in
private theorem room {t} (ht : t ∈ across.span) {y} (hy : y ∈ region across here t) :
    (t, y) ∈ bay := by
  obtain ⟨x, hx, rfl⟩ := hy
  exact (Clears.place t ht x hx).1

omit [Theater] in
private theorem draft_shelter (hr : 1 ≤ ‖ρ‖)
    (hb : ∀ t, ‖b t‖ ≤ AssayBounds.crest) {p : Post} (e : p.inc = draft ρ b)
    {r : Desk} (span : r.span ⊆ across.span) (space : r.W ⊆ across.W) :
    Shelter r here p (PressureLaw.peak 0.66 * 1) := by
  constructor
  · intro t ht y hy
    rw [e]
    exact (draft_norm hr b (room (span ht) (image_mono space hy))).trans ((hb t).trans (by trop))
  · intro t ht y hy
    rw [e]
    exact (Slot.pot_spread ρ (b t) y).div
  · intro t ht y hy
    rw [e]
    exact (Slot.pot_spread ρ (b t) y).curl

variable [Cuts] [Weight] [Dates] [Cuts.OK]
variable [Panelist] [Rated] [Caution]

variable (weight_on : EqOn Clock.weight (D scene) splice)
include weight_on

private theorem serves_wash_draft (hr : 1 ≤ ‖ρ‖) {a}
    (h : AssayBounds.Ticket tv right a b) (w : 𝓡 → 𝓡)
    (ni : NearlyInternalOn w AssayBounds.duration) (nn : ∀ t ∈ AssayBounds.duration, 0 ≤ w t)
    (pays : ∀ t ∈ AssayBounds.duration, D scene t * ‖b t‖ ≤ ‖w t‖)
    (mass : ∀ s ∈ AssayBounds.duration, ∀ t ∈ AssayBounds.duration, ‖intervalIntegral s t w‖ ≤ 1) :
    Serves scene here (.air (draft ρ b)) (Washed scene) := by
  have s : Shipshape gulf (draft ρ b) := (shipshape_draft hr h.fine).mono gulf_bay
  have z (t) (ht : t ≤ scene.pivot) : b t = 0 :=
    packed_before h.packed (ht.trans_eq Dates.pivot)
  refine s.air (fun t ht y => by simp [draft, z t ht]) ?_
  intro ζ M hz r
  constructor
  · obtain ⟨p, e, -, v⟩ := escort
      (Rated.blank (d := PressureLaw.peak 0.66 * 1) (by trop)) (by trop) hz r.2
    exact (v (.general (draft_shelter hr h.bound e
      (Subset.refl _) (Subset.refl _)))).1
  obtain ⟨p, e, c, v⟩ := crossing (extra := 1) (Rated.wash zero_le_one) hz.1 r.2 (by trop [hz.2])
  have sd := skim_across.trans across_duration
  have weight : Weighted Clock.weight skim here p 1 w := by
    refine ⟨ni.mono sd, fun t ht => nn _ (sd ht), ?_, mass _
      (sd (left_mem_Icc.mpr skim_order)) _ (sd (right_mem_Icc.mpr skim_order))⟩
    intro t ht y hy
    have m : (t, y) ∈ bay := room (skim_across ht) hy
    rw [e]
    refine (mul_le_mul_of_nonneg_left (draft_norm hr b m)
      (zero_le_one.trans (Clears.price _ ht))).trans ?_
    change Clock.weight t * ‖b t‖ ≤ _
    rcases le_total t scene.pivot with u | u
    · simp [z t u]
    · rw [weight_on ⟨u, ht.2⟩]
      exact pays t (sd ht)
  intro t ht
  rw [← weight_on ht, c.away (splice_aft ht)]
  exact ((v (.wash (draft_shelter hr h.bound e skim_across (Subset.refl _)) weight)).2
    t (splice_skim ht)).trans (by trop)

theorem serves_wash {a} (h : AssayBounds.Wash (D scene) tv a b) :
    Serves scene here (.air (wideWind b)) (Washed scene) := by
  obtain ⟨w, r⟩ := h.envelope
  exact serves_wash_draft weight_on (ρ := HarmonicTransfer.Rc)
    (by trop) h.ticket w r.ni r.nonneg r.pays
    (fun s hs t ht => (r.budget _ hs _ ht).trans (min_le_left ..))

theorem serves_sleeve {a} (h : AssayBounds.Sewn (D scene) tv right a b) :
    Serves scene here (.air (slimWind b)) (Washed scene) := by
  refine serves_wash_draft weight_on (ρ := rm) (by trop) h.ticket (fun _ => 1) (.const _)
    (fun _ _ => zero_le_one) (fun t _ => (h.pay t).trans_eq norm_one.symm) ?_
  have n {t} (ht : t ∈ AssayBounds.duration) : ‖t‖ ≤ 1 := by
    exact (norm_mono ht.1 ht.2).trans_eq norm_last
  intro s hs t ht
  rw [intervalIntegral_const, smul_eq_mul, mul_one]
  exact um_sub (n ht) (n hs)

omit [Clears] weight_on in
theorem serves_curb_sewn [Weight.OK] {a} (h : AssayBounds.Sewn (D scene) ti tv a b) :
    Serves scene here (.curb (slimWind b)) (fun _ => True) := by
  have hr : 1 ≤ ‖rm‖ := by trop
  have faces : Faces scene (.curb (slimWind b)) := by
    refine ⟨fun _ _ _ => rfl, fun t y ht => ?_⟩
    have z : b t = 0 :=
      packed_off h.ticket.packed (fun k => k.2.not_ge (Dates.pivot.symm.trans_le ht))
    change draft rm b (t, y) = 0
    simp [draft, z]
  refine ⟨?_, faces, fun _ a => ⟨ballast a.2, trivial⟩⟩
  refine ⟨((shipshape_draft hr h.ticket.fine).mono prefix_bay).broadcast, fun z hz => ?_⟩
  have pos := zero_lt_one.trans_le (depth_prefix hz.1)
  refine (draft_norm hr b (prefix_bay hz)).trans ((le_div_iff₀ pos).mpr ?_)
  rw [mul_comm]
  exact (h.pay _).trans (by trop)
end

/-! ## Clean air and fire -/

section
variable [Scale]

variable [Params] [HarmonicTransfer.FarApart]

theorem tone {b : AssayBounds.Proxy} {l r : 𝓡} {m}
    (hlr : l ≤ r) (sub : Icc l r ⊆ AssayBounds.duration) (fund : AssayBounds.Funded b m)
    (reg : Regular b) : Tone l r b 1 m := by
  obtain ⟨w, env⟩ := fund
  have pay (t) (ht : t ∈ Icc l r) := env.pays _ (sub ht)
  refine ⟨reg, fun t ht => (pay t ht).trans ((env.size _ (sub ht)).trans (by trop)),
    w, env.ni.mono sub, fun t ht => env.nonneg _ (sub ht), pay, ?_, ?_⟩
  · intro s hs t ht
    rw [mul_one]
    exact (env.budget _ (sub hs) _ (sub ht)).trans (min_le_right ..)
  · exact (env.budget _ (sub (left_mem_Icc.mpr hlr))
      _ (sub (right_mem_Icc.mpr hlr))).trans (min_le_left ..)

private theorem tag {b} (h : AssayBounds.Cool b) {t} (ht : PressureLaw.Active t) : ‖b t‖ ≤ 1 := by
  obtain ⟨_, i, ii, n, d⟩ := ht
  exact h t ⟨i, ii, n, d.trans (by trop)⟩

omit [HarmonicTransfer.FarApart] in
private theorem fine_zero : AssayBounds.Fine 0 :=
  ⟨.const _, 1, zero_lt_one, ‖(0 : FrameRegistration.FieldsAt)‖, fun _ => .const _⟩

open ChamberPackets.VX Theater

variable [Cuts] [Cuts.OK] [Theater] [Relay.Helm] [Clock] [Panelist]
variable [Weight] [Dates] [Clears] [Rated] [Caution]
variable [VJet.ColFunctions]

theorem serves_air [Anchor] [Anchored] {a b} (h : AssayBounds.Air a b) :
    Serves scene here (.air (wideWind b))
      (fun M => Clear scene M (-lp b) 1 ∧ QuietLP b 1) := by
  have now : Clean Clock.parcel b 0 0 1 1 := {
    floor := zero_le_one
    price := le_rfl
    actuator := .zero zero_le_one
    solo := fun l => (lt_irrefl _ l).elim
    regular := tone PressureLaw.start_lt_finish.le span_duration h.funded h.ticket.fine.reg
    singular := .zero zero_le_one zero_le_one
    onset := packed_before h.ticket.packed start_fall.le
    jzero := by simp
    tag := fun _ _ ht => ⟨tag h.cool ht, by simp⟩
    anchor := fun t ht => by rw [Anchored.placed t ht]; exact h.anchor t
  }
  have sh : EqOn b 0 PressureLaw.spanᶜ := by
    refine (packed_off h.ticket.packed).mono (compl_subset_compl.mpr ?_)
    rw [col_last]
    exact Ioo_subset_Icc_self.trans (Icc_subset_Icc_left start_fall.le)
  have s := air now h.ticket.fine fine_zero sh (fun _ _ => rfl)
  have z : singWind 0 = 0 := by funext z; simp [singWind]
  rwa [z, add_zero] at s

theorem serves_fire {a b m} (hm : m ∈ Icc 0 1) (h : AssayBounds.Fire a b m) :
    Serves scene here (.air (singWind b)) (fun M => Clear scene M 0 m) := by
  have now : Clean Clock.parcel 0 b 0 1 m := {
    floor := hm.1
    price := hm.2
    actuator := .zero zero_le_one
    solo := fun _ => ⟨rfl, rfl⟩
    regular := .zero zero_le_one zero_le_one
    singular := tone PressureLaw.start_lt_finish.le span_duration h.funded h.ticket.fine.reg
    onset := rfl
    jzero := fun _ _ ht => packed_before h.ticket.packed (by simpa using ht)
    tag := fun _ _ ht => ⟨by simp, tag h.cool ht⟩
    anchor := fun _ _ => Slot.regField_zero_apply _
  }
  have sj : EqOn b 0 cavityᶜ := by
    refine (packed_off h.ticket.packed).mono (compl_subset_compl.mpr ?_)
    rw [col_last, Hyper.col_one]
    exact Ioo_subset_Icc_self
  have s := air now fine_zero h.ticket.fine (fun _ _ => rfl) sj
  have z : wideWind 0 = 0 := by funext z; exact Slot.regField_zero_apply _
  rw [z, zero_add] at s
  apply s.imp
  intro M info
  simpa using info.1
end

/-! ## Spray, or the cascade of canceling primitives -/

section
variable [Scale]

open Filter Topology

variable [p : Params] {l : PressureLaw.Loop} [Cuts]

/-- Transfer a high primitive cascade into invisibility on the pressure loop. -/
private theorem cascade [HarmonicTransfer.FarApart] {q} (hq : AssayBounds.Cascade tb q)
    (ha : l.a = tb.col) (hb : l.b = tailI)
    (hw : l.width = Real.exp (-p.S 206)) :
    l.Beat (q 0) := by
  refine PressureLaw.Loop.Beat.of_tower (fun n => (hq.fine n).reg.mono (subset_univ _))
    (fun n t _ => hq.prim n t) (fun n => packed_before (hq.packed _) ha.le) ?_
    (r := Real.exp (-p.S 204.1)) ?_ (by rw [hw]; trop)
  · intro n
    rw [hb]
    exact packed_off (hq.packed _) (fun ht => ht.2.not_ge tail_tail.le)
  · intro n t _
    rw [← Real.exp_nat_mul, mul_neg, mul_comm (n : ℝ)]
    exact hq.high n t

variable [HarmonicTransfer.FarApart] [Cuts.OK]

theorem as_spray {a b} (h : AssayBounds.Spray tb a b)
    (nn : 0 ≤ tb.col) : Spray tb.col b 1 := by
  obtain ⟨q, c, rfl⟩ := h.jet
  refine ⟨zero_le_one, ?_, ?_, fun _ ha hb hw => cascade c ha hb hw⟩
  · exact tone (b_start.trans start_tail).le (Icc_subset_Icc nn tail_finish.le)
      c.funded h.ticket.fine.reg
  · intro t ht
    by_contra n
    apply ht
    exact packed_off h.ticket.packed (fun k => n ⟨k.1.le, k.2.le.trans tail_tail.le⟩)

open ChamberPackets.VX Theater
variable [Theater] [Relay.Helm] [Weight] [Dates] [Clock] [Clears] [Caution]
  [Panelist] [Rated]

variable [VJet.ColFunctions]

theorem serves_spray (begin_eq : Clock.beginI = tb.col) {a b} (h : AssayBounds.Spray tb a b) :
    Serves scene here (.air (wideWind b)) (fun M => Clear scene M 0 1) := by
  refine ((shipshape_wide h.ticket.fine).mono gulf_bay).air ?_ ?_
  · intro t ht y
    simp [wideWind, packed_before h.ticket.packed (ht.trans pivot_b), evalWide]
  intro ζ M hz r
  obtain ⟨p, e, c, v⟩ := escort (Rated.blank zero_le_one) (by trop) hz r.2
  have s : Spray Clock.beginI b 1 := begin_eq.symm ▸
    as_spray h (Clears.start.trans (Dates.start.trans pivot_b))
  obtain ⟨coarse, bill⟩ := v (.spray s (fun t _ y _ => by rw [e]; rfl))
  refine ⟨coarse, ?_, ?_⟩
  · intro t ht
    rw [c.away ht]
    exact (bill.away t (aft_across ht)).trans (le_trans (by trop) (le_max_left ..))
  · intro t ht
    rw [c.toward (cavity_aft ht), Pi.zero_apply, sub_zero]
    apply le_trans _ (cheap_rent_zero t)
    simpa only [mul_one] using bill.toward t ht
end

/-! ## Mast issuance -/

section
open Cadence ChamberPackets.VX Theater

public theorem raise [HarmCol] :
    WStep (HarmonicTransfer.FarApart Rated Cuts.OK Weight.OK Caution Dates Clears
      Anchored Depth₂ Synced Cuts.Gates Weight.Gates) (: Captain) := by
  filter_upwards
  intros
  -- Align short weight with parent depth on the splice.
  have weight : EqOn Clock.weight (D scene) splice := by
    intro t ht
    have h : t ∈ Hyper.col '' uIcc tv right := by
      rw [moderate_tv.image_col_uIcc moderate_right, col_right, ← Dates.pivot]
      exact Icc_subset_uIcc ht
    rw [uIcc_of_le tv_right.le] at h
    obtain ⟨t, h, rfl⟩ := h
    have after := Icc_subset_Icc_left ti_lt_tv.le h
    have hm : t.Moderate := moderate_right.of_le
      (ti_pos.le.trans after.1) h.2
    rw [Dates.depth _ after, Synced.weight, Weight.Gates.depth after.1 hm,
      (Depth₂.line true).same (Nat.zero_le nodeV) (Nat.sub_le ..)]
    have s : t2.gate nodeV ≤ t.col := Cuts.Gates.v.symm.trans_le (moderate_tv.col_le hm h.1)
    exact ⟨_, s, by simpa using (show 0 < Cadence.collar from Real.exp_pos _)⟩
  exact {
    activate := activate
    echo := serves_echo
    curb := serves_curb_sewn
    air := serves_air
    fire := serves_fire
    spray := serves_spray (Synced.beginI.trans Cuts.Gates.b.symm)
    wash := serves_wash weight
    sleeve := serves_sleeve weight
  }
end

end StableCascade.PressureCalendar

end

end OAI.MathematicalPhysics.NavierStokes
