module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Cargo.Canvas
public import OAI.Analysis.AsymptoticField.JetScale
import OAI.Analysis.AsymptoticField.FrequencyBand
import OAI.Analysis.AsymptoticField.Point


open OAI.Analysis.AsymptoticField SeparatedParameters
open Tropical OAI.Analysis.PotentialTheory.BiotSavart
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.ChamberPackets.Cargo

open Analysis.AsymptoticField Set Filter
open Relay hiding Ang probe
open scoped FastCol Matrix Matrix.Norms.Elementwise
open MovingDomain
open scoped DiffRules MatRules

variable [Scale]
variable {s : Scene} {p : Placement} {T : Set 𝓡} {t : 𝓡} {k : PacketField}
variable [param : Params] {x : AsymptoticVector3} {θ : Relay.Ang}

/-! ## Actual bills and the blackout bound -/

section

/-- Prefix primitive from the entrance. -/
def Intro (s : Scene) (k : PacketField) (w : Stream) (e : ℝ) : Prop :=
  ∀ t ∈ s.warm.span, ∀ x ∈ s.active, ∀ θ,
    ‖scar s.actual k (song s s.actual k w) s.enter t x θ‖ ≤ e

/-- Both primitive charges (possibly different ambient fields). -/
structure Visit (s : Scene) (k : PacketField) (v w : Stream) (e : ℝ) : Prop
    extends Surf s k where
  early_bill : Intro s k v e
  runs : Runs s k w e

/-- Launch price at the active labels. -/
abbrev Launch (s : Scene) (k : PacketField) (e : ℝ) :=
  Holds s s.enter e k

variable {l : PacketField} {v w : Stream} {e z : ℝ}

lemma Intro.stove (u : Intro s k v e)
    (f : Boat s s.actual s.warm k)
    (hz : 0 ≤ z) (ez : e ≤ z / wax) (b : Launch s k (z / wax))
    (n : Line s (pull s.actual v) s.warm.span)
    (a : ∀ t ∈ s.warm.span, Holds s t (z / rod s t) (pull s.actual v)) :
    Stove s s.actual 1 k (pull s.actual v) z := by
  refine ⟨Or.inl rfl, f, hz, soft, n, a, fun t ht x hx θ => ?_⟩
  rw [rest_one]
  have i := (u t ht x hx θ).trans ez
  unfold scar song at i
  trop [i, b x hx θ]

lemma Intro.still (u : Intro s k 0 e)
    (h : House s) (f : Boat s s.actual s.warm k)
    (hz : 0 ≤ z) (ez : e ≤ z / wax) (b : Launch s k (z / wax)) :
    Stove s s.actual 1 k 0 z :=
  u.stove f hz ez b Line.zero (fun _ ht _ _ _ => norm_zero.trans_le (by trop [hz, h.rod_one ht]))

lemma Intro.still_tiny (u : Intro s k 0 e)
    (h : House s) (f : Boat s s.actual s.warm k) (he : 0 ≤ e) (b : Launch s k e) :
    Stove s s.actual 1 k 0 (wax * e) :=
  u.still h f (by trop [he]) (by trop [he])
    (fun x hx θ => (b x hx θ).trans (by trop [he]))

/-- Trace budget for a canvas with unspecialized pricing. -/
abbrev traceBill (e : ℝ) := fee 878 * (wax * e)
/-- Bound on canvas price. -/
abbrev drawer (e : ℝ) := fee 880 * pool * e

omit [Params] in
lemma reach_zero (p : Placement) (a b : 𝓡) x θ : reach p 0 a b x θ = 0 := by
  unfold reach shaft
  simp only [Pi.zero_apply, turn_zero, intervalIntegral_const, smul_zero]

variable [NearlyInternal.ColKernelTheory]

lemma House.curtain (h : House s) : Opening s 0 0 :=
  ⟨(h.rigDeck.mono h.early_deck).empty_piece, fun _ _ _ _ _ => rfl,
    fun _ _ _ _ _ => by rw [vel_zero, reach_zero, add_zero]; rfl⟩

variable [Separated param]

namespace Visit

/-- Canvas at the unspecialized prices, given the trace estimate. -/
lemma close (f : Visit s k v w e) (h : House s) (he : 0 ≤ e)
    (g : Harp s w) {pulse} (o : Opening s l pulse)
    (trace : ∀ t ∈ s.both.span, Holds s t (traceBill e) (k - l)) :
    Canvas s l k pulse w (drawer e) :=
  f.tight h o g (by trop [he]) (by trop [he]) trace f.runs (by trop [he])

variable (f : Visit s k 0 w e) (h : House s) (he : 0 ≤ e) (a : Launch s k e)
include f h he a

omit [NearlyInternal.ColKernelTheory] [Separated param] in
lemma stove : Stove s s.actual 1 k 0 (wax * e) :=
  f.early_bill.still_tiny h (f.toBoat.mono f.warm_rough) he a

/-- Canvas with zero opening, from a small launch. -/
lemma tiny (g : Harp s w) : Canvas s 0 k 0 w (drawer e) :=
  f.close h he g h.curtain fun _ ht => by
    rw [sub_zero]
    exact (f.stove h he a).label h (f.both_warm ht)

lemma cheap : Invitation.Cheap s (showMass s k) (fun _ => wax * e) :=
  fun _ ht _ => ((f.stove h he a).emit_bound h ht _ _).trans (by trop [he, h.rod_one ht])

end Visit

/-- Blackout bound: small launch and small charges, both with
zero ambient velocity. Overlap mismatch paid from the prefix estimate;
invokes the bare bound for the resulting leaf packet. -/
lemma Visit.blackout (f : Visit s k 0 0 e) (h : House s)
    (he : 0 ≤ e) (a : Launch s k e) (b : Bail s) (ht : t ∈ s.rough.span) :
    Holds s t (fee 901.1 * e) k := by
  intro x hx θ
  rcases le_total t s.pivot with lo | hi
  · exact ((f.stove h he a).label h ⟨ht.1, lo⟩ x hx θ).trans (by trop [he])
  · exact ((f.tiny h he a .zero).bare b ⟨hi, ht.2⟩ hx θ).trans (by trop [he])

lemma Visit.mass_blackout (f : Visit s k 0 0 e) (h : House s)
    (he : 0 ≤ e) (a : Launch s k e) (b : Bail s) (ht : t ∈ s.rough.span) (y) :
    ‖showMass s k (t, y)‖ ≤ fee 901.2 * e :=
  ((f.still ht).slice_le (by trop [he]) (f.density_le ht (f.blackout h he a b ht)) 0 y).trans
    (by trop [he])

end

/-! ## Subtracting a Known model; standing in for an Actor -/

section

variable {w : Stream} {l q pulse : PacketField} {r : Watch} {e : ℝ}

lemma Invitation.Readable.line (a : Readable s T w) : Line s (pull s.actual w) T :=
  fun _ hx _ => (a.reg.holdRight ⟨hx, trivial⟩).ni

lemma Invitation.Role.boat (f : Role s r.stop k w)
    (start : r.start = s.enter) (h : Rig s s.actual r) :
    Boat s s.actual r k := by
  rcases r with ⟨i, j⟩
  change i = _ at start
  subst i
  obtain ⟨b, _, a, u⟩ := f.reg
  exact ⟨h, b, symbol_mild a, u⟩

variable [NearlyInternal.ColKernelTheory]

omit [NearlyInternal.ColKernelTheory] [Params] in
lemma song_zero : song s p k 0 = selfVel s p k := add_zero _

lemma scar_difference (f : Boat s p r k) (g : Boat s p r l)
    (n : Line s (pull p w) r.span)
    {a} (ha : a ∈ r.span) (ht : t ∈ r.span) (hx : x ∈ s.active) (θ) :
    scar p (k - l) (song s p (k - l) 0) a t x θ =
      scar p k (song s p k w) a t x θ - scar p l (song s p l w) a t x θ := by
  rw [song_zero, scar, scar, scar, Pi.sub_apply, Pi.sub_apply,
    reach_sub (u := song s p k w) (v := song s p l w)
      (f.line.add n) (g.line.add n) f.toRig ha ht hx]
  · abel
  · intro u hu
    simp only [song, Pi.add_apply, add_sub_add_right_eq_sub]
    have i := uIcc_subset_Icc ha ht hu
    exact (f.still i).vel_sub (g.still i) x θ

namespace Invitation

omit [NearlyInternal.ColKernelTheory] in
lemma Role.enter {day : 𝓡} (f : Role s day k w) (ht : t ∈ Icc s.enter day)
    (hx : x ∈ s.active) (θ) :
    k (t, x, θ) = k (s.enter, x, θ) + reach s.actual (song s s.actual k w) s.enter t x θ :=
  f.law t ht x hx θ

/-- Subtract a model to restore zero wind, preserving primitive bills. -/
lemma Role.reduce (g : Role s r.stop l w) (start : r.start = s.enter)
    (f : Boat s s.actual r k)
    {a} (ha : a ∈ r.span) (ht : t ∈ r.span) (hx : x ∈ s.active) (θ) :
    scar s.actual (k - l) (song s s.actual (k - l) 0) a t x θ =
      scar s.actual k (song s s.actual k w) a t x θ := by
  have b := g.boat start f.toRig
  have i : r.span ⊆ Icc s.enter r.stop := Icc_subset_Icc_left start.ge
  have enter : s.enter ∈ r.span := ⟨start.le, (i ha).1.trans ha.2⟩
  have n := g.ambient.line.mono i
  have v : Line s (song s s.actual l w) r.span := b.line.add n
  have z : scar s.actual l (song s s.actual l w) a t x θ = 0 := by
    rw [scar, g.enter (i ha) hx, g.enter (i ht) hx,
      v.join f.toRig enter ha ht hx]
    abel
  rw [scar_difference f b n ha ht hx, z, sub_zero]

omit [NearlyInternal.ColKernelTheory] in
lemma Known.surf (g : Known s l w) (h : House s) : Surf s l :=
  ⟨g.role.boat (r := s.rough) rfl h.rig, g.script.piece (h.rigDeck.mono h.tail_deck)⟩

lemma Known.cancel (g : Known s l w) (h : House s) (f : Visit s k w w e) :
    Visit s (k - l) 0 0 e := by
  refine ⟨f.difference (g.surf h), ?_, ?_⟩
  · intro t ht x hx θ
    rw [g.role.reduce (r := s.rough) rfl f.toBoat
      (a := s.enter) (left_mem_Icc.mpr f.rough.long.le) (f.warm_rough ht) hx]
    exact f.early_bill t ht x hx θ
  · intro t ht x hx θ
    rw [g.role.reduce (r := s.rough) rfl f.toBoat
      (f.warm_rough (right_mem_Icc.mpr f.warm.long.le))
      (f.tail_rough (f.aft_tail ht)) hx]
    exact f.runs t ht x hx θ

omit [NearlyInternal.ColKernelTheory] in
lemma Actor.opens (g : Actor s l q pulse) (h : House s) : Opening s q pulse :=
  ⟨g.script.piece (h.rigDeck.mono h.early_deck), g.pulse, g.law⟩

/-- Throughout the overlap, actual actor and virtual actor
agree, and the prefix estimate compares to the actual actor.
So we can sew to the virtual actor. -/
lemma Actor.on_stage [Separated param] (g : Actor s l q pulse)
    (h : House s) (f : Visit s k 0 0 e) (he : 0 ≤ e) (b : Launch s (k - l) e) :
    Canvas s q k pulse 0 (drawer e) := by
  have a := f.toBoat.mono f.warm_rough
  have i : Intro s (k - l) 0 e := by
    intro t ht x hx θ
    rw [g.role.reduce (r := s.warm) rfl a (left_mem_Icc.mpr f.warm.long.le) ht hx]
    exact f.early_bill t ht x hx θ
  have c := i.still_tiny h (a.difference (g.role.boat rfl a.toRig)) he b

  refine f.close h he .zero (g.opens h) ?_
  intro t ht x hx θ
  rw [Pi.sub_apply, ← g.agree t ht x hx]
  exact c.label h (f.both_warm ht) x hx θ

lemma Actor.cheap [Separated param] (g : Actor s l q pulse)
    (h : House s) (f : Visit s k 0 0 e) (b : Launch s (k - l) e)
    (le : e ≤ fee 900 ^ (-0.49 : ℝ)) :
    Cheap s (showMass s k) (fun _ => fee 900 ^ (-0.48 : ℝ)) := by
  have z : Launch s k (fee 900 ^ (-0.48 : ℝ) / wax) := by
    intro x hx θ
    have i := b x hx θ
    rw [Pi.sub_apply] at i
    trop [g.tiny x hx θ, i, le]
  have c := f.early_bill.still h (f.toBoat.mono f.warm_rough) (by trop) (by trop [le]) z
  exact fun _ ht _ => (c.emit_bound h ht _ _).trans (by trop [h.rod_one ht])

end Invitation

end

/-! ## Canvases with sharp probe price -/

section

variable {z e : ℝ} {w : Stream}

/-- No costly probe oscillation off active labels. -/
abbrev Quiet (s : Scene) (k : PacketField) :=
  ∀ t ∈ s.warm.span, BlankAt s (selfVel s s.actual k) t

/-- Strength of the launch, including probe difference. -/
abbrev First (s : Scene) (k : PacketField) (C : ℝ) :=
  ∀ x ∈ s.active, Duo (fun θ => k (s.enter, x, θ)) C

/-- Probe wind difference. -/
abbrev Gust (s : Scene) (w : Stream) :=
  ∀ t ∈ s.warm.span, ∀ ξ, Holds s t spark (blink (pull s.actual w) ξ)

variable [Separated param]

/-- Equip the prefix estimate with the data for sharp probe pricing. -/
lemma Visit.flare (f : Visit s k w 0 e)
    (q : Quiet s k) (le : e ≤ spark)
    (a : Stove s s.actual 1 k (pull s.actual w) z)
    (r : z ≤ fee 880.4)
    (b : First s k (fee 880.3))
    (g : Gust s w) :
    Flare s k (pull s.actual w) z := by
  refine ⟨a, r, q, g, fun t ht x hx θ ξ => ?_⟩
  dsimp only
  rw [rest_one, rest_one]
  refine um_trans ((f.early_bill t ht x hx _).trans le) ?_
  refine um_trans (y := k (s.enter, x, θ)) (((b x hx).osc θ ξ).trans (by trop)) ?_
  rw [norm_sub_rev]
  exact (f.early_bill t ht x hx θ).trans le

variable [NearlyInternal.ColKernelTheory]

namespace Visit

variable (f : Visit s k w 0 e) (h : House s) (le : e ≤ spark)
include f h le

/-- Canvas with zero opening; overlap paid sharply using the flare. -/
lemma flashed (a : Flare s k (pull s.actual w) z) :
    Canvas s 0 k 0 0 (fee 880.7) := by
  refine ⟨h, .zero, h.curtain, f.ready, by trop, ?_, ?_, f.stitch h f.runs (by trop [le])⟩
  · intro t ht x hx
    simp only [Pi.zero_apply, sub_zero]
    exact ⟨fun _ => (a.label h (f.both_warm ht) x hx _).trans (by trop [a.range]),
      fun _ ξ => a.label_blink h (f.both_warm ht) ξ x hx _⟩
  · intro t ht x hx
    simp only [vel_zero, Pi.zero_apply, sub_zero, ← f.same_vel h (f.both_tail ht) hx]
    exact ⟨fun _ => (a.self_bound h (f.both_warm ht) _ _).trans (by trop [a.range]),
      fun _ ξ => a.vel_blink h (f.both_warm ht) ξ x hx _⟩

/-- Resulting relay price. -/
lemma flash_bill (q : Quiet s k)
    (a : Stove s s.actual 1 k (pull s.actual w) z)
    (r : z ≤ fee 880.4) (b : First s k (fee 880.3))
    (g : Gust s w) :
    Invitation.Relayable s 0 0 (showMass s k) (fee 880.9) :=
  f.receipt h (f.flashed h le (f.flare q le a r b g)) (by trop)

end Visit

lemma Visit.echo (f : Visit s k 0 0 e) (h : House s)
    (q : Quiet s k) (le : e ≤ spark) (b : First s k (fee 880.3)) (ζ) :
    Invitation.Price s ζ (showMass s k) .echo := by
  have a := f.early_bill.still h (f.toBoat.mono f.warm_rough)
    (z := fee 880.4) (by trop) (by trop [le])
    (fun x hx θ => ((b x hx).cost θ).trans (by trop))
  refine ⟨fun _ ht _ => (a.emit_bound h ht _ _).trans (by trop [h.rod_one ht]),
    f.flash_bill h le q a le_rfl b ?_⟩
  intro _ _ _ _ _ _
  change ‖(0 : AsymptoticVector3) - 0‖ ≤ _
  trop

lemma Visit.curb (f : Visit s k w 0 e) (h : House s)
    (q : Quiet s k) (le : e ≤ pool⁻¹) (b : Launch s k e)
    (n : Line s (pull s.actual w) s.warm.span)
    (cost : ∀ t ∈ s.warm.span, Holds s t (fee 553 / rod s t) (pull s.actual w))
    (g : Gust s w) (ζ) :
    Invitation.Price s ζ (showMass s k) (.curb w) := by
  have ez : e ≤ fee 553 / wax := by trop [le]
  have a := f.early_bill.stove (f.toBoat.mono f.warm_rough) (by trop) ez
    (fun x hx θ => (b x hx θ).trans ez) n cost
  exact ⟨fun _ ht _ => a.emit_bound h ht _ _,
    f.flash_bill h (by trop [le]) q a (by trop)
      (fun x hx => .small fun θ => (b x hx θ).trans (by trop [le])) g⟩

end

/-! ## Ambient fields -/

section

open Metric

namespace Invitation

abbrev berthWidth := (fee 704)⁻¹

variable {X : Set AsymptoticVector3} {w : Stream}

lemma inTube (ht : t ∈ T) (hx : x ∈ X) (θ) :
    (t, p.Y (t, x, θ)) ∈ tube p T X :=
  ⟨ht, x, hx, θ, by rw [sub_self, norm_zero]; trop⟩

lemma inTube_near (ht : t ∈ T) (hx : x ∈ X) {y}
    (hy : y ∈ ball (p.Y (t, x, θ)) berthWidth) :
    (t, y) ∈ tube p T X :=
  ⟨ht, x, hx, θ, (mem_ball_iff_norm.mp hy).le⟩

lemma Broadcast.has (a : Broadcast (tube p T X) w) (ht : t ∈ T) (hx : x ∈ X) (θ) :
    RegularOn (MovingDomain.freeze w t) (ball (p.Y (t, x, θ)) berthWidth) :=
  a.reg.comp (.prod (.const _) .id) (fun _ hy => inTube_near ht hx hy)

variable [Separated param]

/-- Horizontal readability of an ambient field, using small steps of position. -/
lemma Broadcast.pull_jet (a : Broadcast (tube p T X) w)
    {r : Watch} (f : Rig s p r) (i : r.span ⊆ T) (sub : X ⊆ s.g.W)
    (near : Steps p r.span X) :
    ∃ C, ∀ t ∈ r.span, ∀ x ∈ X, ∀ θ,
      JetBound hops (MovingDomain.freeze (pull p w) t) (x, θ) C := by
  obtain ⟨_, wjet⟩ := a.spatial
  obtain ⟨_, j⟩ := f.Y.jet
  refine ⟨_, fun t ht x hx θ => (wjet _ (inTube (i ht) hx θ)).comp
    (f := MovingDomain.freeze p.Y t) (x := (x, θ))
    (hopMap (f.room.1.prod isOpen_univ) (f.float ht).Y
      (fun _ hv => j t ht _ (f.room.hop (sub hx) hv) _)
      (fun _ hv => ⟨f.room.hop (sub hx) hv, trivial⟩) ?_)⟩
  intro v hv
  have l := near t ht x hx θ _ hv
  rw [add_sub_cancel] at l
  exact l.trans (by trop)

namespace Curb

variable (a : Curb s w) (h : House s)
include a h

lemma readable : Readable s s.warm.span w where
  reg := a.1.reg.comp (RegularOn.id.fst.prod
    (h.rig.Y.reg.mono (fun _ hz => ⟨h.warm_rough hz.1, h.inner hz.2.1, hz.2.2⟩)))
    (fun _ hz => inTube hz.1 hz.2.1 _)
  jet := a.1.pull_jet (h.rig.mono h.warm_rough) subset_rfl h.inner h.steps

/-- Probe oscillation via Lipschitz estimate in the ambient field. -/
lemma gust : Gust s w := by
  obtain ⟨_, j⟩ := a.1.spatial
  intro t ht ξ x hx θ
  let y := s.actual.Y (t, x, θ)
  have r := a.1.has ht hx θ
  have hi := h.rod_one ht
  have thick : JetThick (ball y berthWidth) (closedBall 0 berthWidth) :=
    by rw [cdome_ball]; exact JetThick.ball y _
  have k := r.interp (A := fee 552 / rod s t) isOpen_ball subset_rfl thick.step
    (fun v hv => j (t, v) (inTube_near ht hx hv))
    (fun v hv => a.2 (t, v) (inTube_near ht hx hv))
  have wig := (h.wiggle t (h.warm_rough ht) x (h.inner hx) θ ξ).1
  change ‖MovingDomain.freeze w t (s.actual.Y (t, x, θ + ping ξ)) - MovingDomain.freeze w t y‖ ≤ spark
  refine (r.lip_of_cjet isOpen_ball ?_ (by trop) k).trans (by trop [hi, wig])
  intro u hu
  rw [mem_ball_iff_norm, add_sub_cancel_left]
  have lu : ‖u‖ ≤ 1 := col_unit_le hu
  trop [lu, wig]

lemma cost (t) (ht : t ∈ s.warm.span) : Holds s t (fee 553 / rod s t) (pull s.actual w) :=
  fun _ hx _ => (a.2 _ (inTube ht hx _)).trans (by trop [h.rod_one ht])

end Curb

/-- Use the pressure incident on the virtual deck. -/
lemma Air.harp (a : Air s w) (h : House s) : Harp s w := by
  obtain ⟨b, g, ⟨C, r, hr, j⟩, c⟩ := a
  refine ⟨⟨⟨?_, g.pull_jet h.rigDeck (s.deck.span_subset_sea b) subset_rfl h.stepsReplay,
    fun t ht x hx θ i => congrArg (MovingDomain.freeze w t) (h.rigDeck.Y.periodic t ht x hx θ i),
    fun t ht x hx θ η => congrArg (MovingDomain.freeze w t) (h.rigDeck.Y.quiet t ht x hx θ η)⟩, ?_⟩,
    (eventually_ge_atTop b).mono ?_,
    (fun t ht x hx θ =>
      (c t (s.deck.span_subset_sea b (h.early_deck ht)) x hx θ).2.2 ht)⟩

  -- Overall regularity.
  · obtain ⟨d, y, l⟩ := (h.rigDeck.Y.eventually.and (eventually_ge_atTop b)).exists
    have mw : Mild w (tube s.virtual (s.deck.sea b) s.g.W) := by
      simp only [cdome_ball] at j
      exact ⟨g.reg, C, r, hr, j⟩
    exact ⟨d, mw.comp (Modest.id.fst.prod y.modest)
      (fun _ hz => inTube (s.deck.sea_anti l hz.1) hz.2.1 _)⟩

  -- Probe spectrum.
  · intro t ht x hx θ i
    obtain ⟨d, _, _, v, _⟩ := h.replay
    obtain ⟨_, k⟩ := g.spatial
    have t' := s.deck.span_subset_sea b ht
    exact StdBandR.evaluate (by trop) (by trop)
      ((g.has t' hx θ).apply i)
      (fun y hy => (k (t, y) (inTube_near t' hx hy)).apply i)
      (v.posTame (t, x, θ) ⟨s.deck.span_subset_sea d ht, hx, trivial⟩)
      (v.small t ht x hx θ)

  -- Source-free at the deck.
  · intro _ l t ht β
    have t' := s.deck.sea_anti l ht
    refine ⟨g.reg.comp (.prod (.const t) .id) ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩; exact inTube t' hx _
    · rintro _ ⟨x, hx, rfl⟩; exact ⟨(c t t' x hx _).1, (c t t' x hx _).2.1⟩

/-- Also readable on active labels of the actual tail, by the match. -/
lemma Air.readable (a : Air s w) (h : House s) : Readable s s.tail.span w := by
  have e t ht x hx θ :=
    show pull s.actual w (t, x, θ) = pull s.virtual w (t, x, θ) from
    congrArg (MovingDomain.freeze w t) (h.agree t ht x hx θ)
  have b := (a.harp h).hem
  obtain ⟨C, j⟩ := b.jet
  refine ⟨(b.reg.mono (prod_mono h.tail_deck (prod_mono h.inner subset_rfl))).congr
    (fun _ hz => e _ hz.1 _ hz.2.1 _), C, fun t ht _ hx θ =>
      (j t (h.tail_deck ht) _ (h.inner hx) θ).congr ?_⟩
  filter_upwards [(h.active.1.prod isOpen_univ).mem_nhds ⟨hx, trivial⟩] with _ hy
  exact e t ht _ hy.1 _

omit [Separated param] in
lemma Readable.zero : Readable s T 0 :=
  ⟨RegularOn.const _, _, fun _ _ _ _ _ => JetBound.const _⟩

omit [Separated param] in
lemma Readable.mono {S} (g : Readable s T w) (i : S ⊆ T) : Readable s S w :=
  let ⟨_, j⟩ := g.jet
  ⟨g.reg.mono (prod_mono i subset_rfl), _, fun _ ht => j _ (i ht)⟩

end Invitation

end

/-! ## Low-mode conclusion, once active pricing and the passive tails are available -/

lemma Invitation.Valid.front_read [Separated param] {i : Invitation} (a : i.Valid s) (h : House s) :
    Readable s s.warm.span i.front := by
  cases i
  case curb => exact Curb.readable a h
  case known => exact (Known.role a).ambient.mono h.warm_rough
  all_goals exact Readable.zero

lemma Invitation.Valid.back_read [Separated param] {i : Invitation} (a : i.Valid s) (h : House s) :
    Readable s s.tail.span i.back := by
  cases i
  case air => exact Air.readable a h
  case known => exact (Known.role a).ambient.mono h.tail_rough
  all_goals exact Readable.zero

/-- Momentum launch certificate, low-mode pricing. -/
def Start (s : Scene) (k : PacketField) (e : ℝ) : Invitation → Prop
  | .echo => First s k (fee 880.3)
  | .known l _ | .cast l _ _ => Launch s (k - l) e
  | _ => Launch s k e

/-- Charge tolerance, given cash U. -/
abbrev due (U : ℝ) := (U ^ 4)⁻¹
/-- Forecast tolerance. -/
abbrev voucher (U : ℝ) := (U ^ 2)⁻¹

/-- A paid visit, except that we must still pick the forecast M and verify
the price. -/
structure Paid (s : Scene) (k : PacketField) (U : ℝ) (i : Invitation) : Prop
    extends Visit s k i.front i.back (due U) where
  valid : i.Valid s
  cash : fee 997 ≤ U
  first : Start s k (due U) i
  quiet : Quiet s k

/-- A good forecast, approximating the actual mass at physical section. -/
def Collected (s : Scene) (k : PacketField) (U : ℝ) (i : Invitation) : Prop :=
  ∃ M, Forecast s i (voucher U) M ∧
    ∀ t ∈ s.rough.span, ∀ y, ‖showMass s k (t, y) - M (t, y)‖ ≤ voucher U

namespace Paid

variable {i : Invitation} {U : ℝ}
variable (f : Paid s k U i)
include f

lemma positive : 0 ≤ due U := by trop [f.cash]

/-- When price is achieved with the actual mass, take it as the forecast. -/
lemma issue [NearlyInternal.ColKernelTheory]
    (a : i.Price s (voucher U) (showMass s k)) : Collected s k U i :=
  ⟨_, ⟨f.mass_reg 0,
    fun _ ht _ => (f.still ht).support, a⟩, fun _ _ _ => by rw [sub_self]; trop [f.cash]⟩

variable [Separated param]

lemma can_pay : fee 878 * bill (drawer (due U)) ≤ voucher U := by trop [f.cash]

lemma tiny_bill : fee 901.2 * due U ≤ voucher U := by trop [f.cash]

variable [NearlyInternal.ColKernelTheory]

/-- Approximate instead: price achieved at comparison model; apply blackout. -/
lemma near_award (h : House s) (b : Bail s) {l}
    (a : i.Price s (voucher U) (showMass s l))
    (g : Surf s l) (v : Visit s (k - l) 0 0 (due U)) (p : Launch s (k - l) (due U)) :
    Collected s k U i := by
  have d t (ht : t ∈ s.rough.span) y :
      ‖showMass s k (t, y) - showMass s l (t, y)‖ ≤ voucher U := by
    change ‖(slice s s.actual k t 0 - slice s s.actual l t 0) y‖ ≤ _
    rw [← slice_sub]
    exact (v.mass_blackout h f.positive p b ht y).trans f.tiny_bill
  exact ⟨_, ⟨g.mass_reg 0, fun _ ht _ => (g.still ht).support, a⟩, d⟩

/-- Low-mode conclusion: collect from a paid visit. -/
theorem collected (h : House s) (b : Bail s) : Collected s k U i := by
  cases i with
  | echo => exact f.issue (Visit.echo f.toVisit h f.quiet (by trop [f.cash]) f.first _)
  | curb w =>
    have a : Invitation.Curb s w := f.valid
    exact f.issue (Visit.curb f.toVisit h f.quiet (by trop [f.cash]) f.first
      (a.readable h).line (a.cost h) (a.gust h) _)
  | known l _ =>
    have a : Invitation.Known s l _ := f.valid
    exact f.near_award h b rfl (a.surf h) (a.cancel h f.toVisit) f.first
  | cast l q pulse =>
    have a : Invitation.Actor s l q pulse := f.valid
    exact f.issue ⟨a.cheap h f.toVisit f.first (by trop [f.cash]),
      f.receipt h (a.on_stage h f.toVisit f.positive f.first) f.can_pay⟩
  | air w =>
    have v : Visit s k 0 w _ := f.toVisit
    have a : Invitation.Air s w := f.valid
    exact f.issue ⟨fun _ ht _ => (v.cheap h f.positive f.first _ ht _).trans (by trop [f.cash]),
      f.receipt h (v.tiny h f.positive f.first (a.harp h)) f.can_pay⟩
  | dark =>
    refine f.near_award h b (l := 0) ?_ ⟨h.rig.empty, (h.rigDeck.mono h.tail_deck).empty_piece⟩ ?_ ?_
    · show showMass s 0 = 0
      ext ⟨t, y⟩ : 1
      exact congrFun slice_zero y
    · rw [sub_zero]; exact f.toVisit
    · rw [sub_zero]; exact f.first

end Paid

end PressureFeedback.ChamberPackets.Cargo

end

end OAI.MathematicalPhysics.NavierStokes
