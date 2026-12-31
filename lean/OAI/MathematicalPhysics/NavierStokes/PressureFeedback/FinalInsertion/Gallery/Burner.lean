module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.Gallery.Lamp
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.Gallery
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Activation.Exposure
import OAI.Analysis.AsymptoticField.SpacetimeFrames
import OAI.Analysis.AsymptoticField.Pushforward
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Atlas.Split
import OAI.Analysis.AsymptoticField.Glue
import OAI.Analysis.AsymptoticField.Derivative


open OAI.Analysis.AsymptoticField SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

namespace PressureFeedback.FinalInsertion.Gallery

open Analysis.AsymptoticField Set Filter MovingDomain Cadence NonlinearStack
open BufferedCylinder (Day Hall)
open LaunchLabels (Address)
open ChamberPackets Inventory LayerGeneration View Cage
open scoped FastCol Matrix Matrix.Norms.Elementwise Topology

noncomputable section

/-!
## Registering through the ink

The placement coils the longitude. Read at *any* longitude lift:
the ticket still has Jacobian of determinant one and preserves
the axial covector. Thus the registered vertical impulse (one-form)
and registered vorticity (two-form) pull back as required.
There is no cutting of potentials across holes in the ink.
-/

section
open LaunchLabels (AddressOK)
open Ticket Nominal
open Matrix

variable [Scale] {x y : AsymptoticVector3}

section
variable [Ticket]

theorem shift (h : Same (hat x) y) (z) : Same (hat z) (hat z + (y - hat x)) := by
  obtain ⟨e, k, hk, h⟩ := h
  exact ⟨by simp only [map_add, map_sub, e, sub_self, add_zero], k, hk,
    by rw [Pi.add_apply, Pi.sub_apply, h, add_sub_cancel_left]⟩

end

section
variable [Address] [BufferedCylinder.Day] [Act] [Marker] [Material.Farm]
theorem ink_arena : ink ⊆ arena :=
  fun _ h => yard_mono (by norm_num : (7.2 : ℝ) ≤ 8) h.1

wvariable ReferenceMotion.Plate.OnScreen
theorem ink_disk : ink ⊆ disk := ink_arena.trans arena_disk
end

wvariable Ticket.Seat

section
wvariable AddressOK

theorem seat_reg (hx : x ∈ disk) : RegularAt hat x :=
  Seat.reg.regAt (AddressOK.region.isOpen.mem_nhds hx)

theorem pull_vertical (hx : x ∈ disk) :
    (jacobianWithin univ hat x)ᵀ *ᵥ asymptoticUnitVec 2 = asymptoticUnitVec 2 := by
  have r : RegularAt (fun z => z) x := .id
  rw [asymptoticUnitVec, mulVec_single_one]
  funext j
  change dirDerivWithin univ (asymptoticUnitVec j) hat x 2 = _
  rw [← (seat_reg hx).cdr.dirDerivWithin_apply]
  simp only [Ticket.axial_hat]
  rw [dirDerivWithin_add_const, r.cdr.dirDerivWithin_apply, dirDerivWithin_id_univ]
  simp [asymptoticUnitVec, Pi.single_apply, eq_comm]

theorem shifted_reg (hx : x ∈ disk) (v) : RegularAt (fun z => hat z + v) x :=
  (seat_reg hx).add (.const _)

wvariable Stage Register FourierSynthesis.Machine

theorem Reading.curl {ψ} (r : Reading ψ) (hx : x ∈ disk) (h : Same (hat x) y) :
    ccurl univ (fun p => Register.split ψ p • asymptoticUnitVec 2) y =
      jacobianWithin univ hat x *ᵥ flux ψ 0 x := by
  let v := y - hat x
  have hy : hat x + v = y := add_sub_cancel ..
  have e : (fun z => atPhase ψ 0 z • asymptoticUnitVec 2) =ᶠ[𝓝 x]
      (fun z => (jacobianWithin univ (fun p => hat p + v) z)ᵀ *ᵥ
        (Register.split ψ (hat z + v) • asymptoticUnitVec 2)) := by
    filter_upwards [AddressOK.region.isOpen.mem_nhds hx] with z hz
    rw [mulVec_smul, jacobianWithin_add_const, pull_vertical hz, r.at_hat hz (shift h z)]
  rw [flux, ccurl_congr e, ccurl_pull (shifted_reg hx v)
        ((r.reg.regAt univ_mem).smul (.const _)), jacobianWithin_add_const,
      mulVec_mulVec, mul_adjugate, Seat.jac hx, one_smul, one_mulVec, hy]

end

wvariable Scene

theorem hat_warm (hx : x ∈ disk) : hat x ∈ S.D :=
  Scene.stove.sub (Scene.hat_mem hx)

wvariable GridOK WindingPlacement.Ready₂ ReferenceMotion.Plate.OnScreen Zoned LeadIn

omit [Premiere] [Ticket.Seat] in
theorem pose (hx : x ∈ ink) :
    S.T S.s (hat x) = action (S.s, x) := by
  rw [Scene.pose _ (ink_disk hx), Scene.s]
  have t : ‖t2.launch - t2.start 0‖ < Cadence.collar := by
    rw [GridOK.timed₂.laws.start_zero, sub_self, norm_zero]; exact Real.exp_pos _
  exact (WindingPlacement.Ready₂.route.before (Nat.zero_le _) t (ink_disk hx)).trans
    (LeadIn.anchor (Zoned.in_active hx)).symm

theorem on_pose (hx : x ∈ ink) (h : Same (hat x) y) :
    S.T S.s y = action (S.s, x) :=
  let ha := hat_warm (ink_disk hx)
  ((Scene.eq_iff ha (Scene.periodic ha h) _).mpr h).symm.trans (pose hx)

theorem off_pose (hy : y ∈ S.D) (h : ¬ ∃ x ∈ ink, Same (hat x) y) :
    S.T S.s y ∉ MovingDomain.freeze action S.s '' ink := by
  rintro ⟨x, hx, e⟩
  exact h ⟨x, hx, (Scene.eq_iff (hat_warm (ink_disk hx)) hy S.s).mp ((pose hx).trans e)⟩

wvariable AddressOK

theorem pose_frame (hx : x ∈ ink) (hy : y ∈ S.D) (h : Same (hat x) y) :
    MovingDomain.frame action (S.s, x) = jacobianWithin univ
      (S.T S.s) y * jacobianWithin univ hat x := by
  let v := y - hat x
  have p : hat x + v = y := add_sub_cancel ..
  have e : MovingDomain.freeze action S.s =ᶠ[𝓝 x] S.T S.s ∘ (fun z => hat z + v) :=
    mem_of_superset (Zoned.ink.op.isOpen.mem_nhds hx) fun z hz => (on_pose hz (shift h z)).symm
  have r : RegularAt (S.T S.s) (hat x + v) :=
    (Scene.reg.regAt ((isOpen_univ.prod Scene.stove.isOpen).mem_nhds
      (x := (S.s, hat x + v)) ⟨trivial, p.symm ▸ hy⟩)).comp ((RegularAt.const _).prod RegularAt.id)
  exact (jacobianWithin_congr e).trans (by
    rw [jacobianWithin_comp (f := fun z => hat z + v) r.diff (shifted_reg (ink_disk hx) v).diff,
       jacobianWithin_add_const, p])

wvariable Readable

/-- Nominal vorticity loading. -/
theorem load_vorticity [Nominal] [Scripted] {w : AsymptoticVector3 → AsymptoticVector3}
    (supp : Function.support w ⊆ MovingDomain.freeze action S.s '' ink)
    (through : ∀ x ∈ ink, w (action (S.s, x)) =
      MovingDomain.frame action (S.s, x) *ᵥ flux picture.potential 0 x) (hy : y ∈ S.D) :
    w (S.T S.s y) = jacobianWithin univ (S.T S.s) y *ᵥ
      ccurl univ (fun p => Register.split picture.potential p • asymptoticUnitVec 2) y := by
  have r := Readable.read Scripted.writes
  by_cases h : ∃ x ∈ ink, Same (hat x) y
  · obtain ⟨x, hx, h⟩ := h
    rw [on_pose hx h, through x hx, pose_frame hx hy h, r.curl (ink_disk hx) h, mulVec_mulVec]
  rw [show w (S.T S.s y) = 0 from by_contra fun n => off_pose hy h (supp n)]
  by_cases s : ∃ x ∈ disk, Same (hat x) y
  · obtain ⟨x, hx, s⟩ := s
    have z : flux picture.potential 0 x = 0 := by_contra fun n => h ⟨x, Scripted.flux n, s⟩
    rw [r.curl hx s, z, mulVec_zero, mulVec_zero]
  · have e : (fun p => Register.split picture.potential p • asymptoticUnitVec 2)
      =ᶠ[𝓝 y] fun _ => (0:AsymptoticVector3) :=
      (r.away s).mono fun _ ha => by simp only [ha, Pi.zero_apply, zero_smul]
    rw [ccurl_congr e, ccurl_const, mulVec_zero]

/-- Impulse loading. -/
theorem load_impulse {ψ} (l : Letter ψ) {w : AsymptoticVector3 → AsymptoticVector3}
    (supp : Function.support w ⊆ MovingDomain.freeze action S.s '' ink)
    (through : ∀ x ∈ ink, (MovingDomain.frame action (S.s, x))ᵀ *ᵥ w (action (S.s, x)) =
      atPhase ψ 0 x • asymptoticUnitVec 2) (hy : y ∈ S.D) :
    (jacobianWithin univ (S.T S.s) y)ᵀ *ᵥ w (S.T S.s y) =
      Register.split ψ y • asymptoticUnitVec 2 := by
  have r := Readable.read l.toScript
  by_cases h : ∃ x ∈ ink, Same (hat x) y
  · obtain ⟨x, hx, h⟩ := h
    have d := ink_disk hx
    have u : IsUnit (jacobianWithin univ hat x)ᵀ := by
      rw [isUnit_iff_isUnit_det, det_transpose, Seat.jac d]; exact isUnit_one
    apply mulVec_injective_of_isUnit u
    rw [on_pose hx h, mulVec_mulVec, ← transpose_mul, ← pose_frame hx hy h, through x hx,
      r.at_hat d h, mulVec_smul, pull_vertical d]
  rw [show w (S.T S.s y) = 0 from by_contra fun n => off_pose hy h (supp n), mulVec_zero]
  by_cases s : ∃ x ∈ disk, Same (hat x) y
  · obtain ⟨x, hx, s⟩ := s
    have z : atPhase ψ 0 x = 0 := by
      by_contra n
      obtain ⟨a, b⟩ := l.support n
      exact h ⟨x, ⟨a, Or.inl b⟩, s⟩
    rw [r.at_hat hx s, z, zero_smul]
  · rw [(r.away s).eq_of_nhds, Pi.zero_apply, zero_smul]

end

/-! ## Opening activation through the lamp -/

public theorem openLamp : WStep (Bulb Scripted Readable Tender)
    (: StableCascade.Activation.LampHeld) := by
  filter_upwards
  intros
  constructor
  rw [VX.Opens, Tender.ideal, Bulb.ψ]
  intro Z hZ Y y hY _
  exact (Readable.read Scripted.writes).rep hZ hY

/-! ## Prices, ignition and passage -/

open VX.Spotlight Tracery
open Real (exp)
open VR (bill)

variable [Scale] [p : Params] {t : 𝓡}

section

wvariable GridOK Scene Routes Depth₂

/-- Stove clock is within one depth mesh of the early sleeve price. -/
theorem heat (ht : t ∈ S.I) :
    let d := mainDepth t
    let m := exp (p.S 270)
    bill 870 ≤ d ∧ ‖S.R t‖ ≤ d * m ∧ d ≤ ‖S.R t‖ * m := by
  refine ⟨GridOK.f.lo.trans
    ((Depth₂.line true).toGate (Nat.zero_le _) GridOK.f.lt.le (stove_F ht)), ?_⟩
  have e := (Depth₂.line true).early (Nat.zero_le _)
    (Routes.routes₂.to_mono GridOK.f.lt.le le_rfl (stove_F ht))
  have c := Scene.clock ht
  rw [← e] at c
  exact ⟨c.1.trans (mul_le_mul_of_nonneg_left GridOK.timed₂.mesh
      (zero_le_one.trans ((Depth₂.line true).one_le (Nat.zero_le _) t))),
    c.2.trans (mul_le_mul_of_nonneg_left GridOK.timed₂.mesh (norm_nonneg _))⟩

wvariable HarmonicTransfer.FarApart

theorem burn_rate (ht : t ∈ S.I) :
    bill 810 / mainDepth t ≤ ‖S.R t‖ ^ (-0.99 : ℝ) := by
  obtain ⟨d, m, hi⟩ := heat ht
  trop [d, m, hi]

end

section
wvariable Scene Printed Marker

theorem traces {g : Impulse}
    (reg : S.Collar fun J => RegularOn (Function.uncurry g) (J ×ˢ univ))
    (through : ∀ t ∈ S.I, Function.support (g t) ⊆ MovingDomain.freeze action t '' ink) :
    S.Traces g := by
  have supp t (ht : t ∈ S.I) : Function.support (g t) ⊆ S.T t '' S.A := by
    intro z nz
    obtain ⟨x, hx, rfl⟩ := through t ht nz
    change y.Y (t, x, 0) ∈ _
    rw [Printed.y]
    exact Printed.sees.position ht (ink_arena hx)
  refine ⟨reg, supp, ?_⟩
  intro t ht
  have e : S.zone t = Metric.closedBall 0 1 :=
    (Scene.zone t).trans (ext fun _ => mem_closedBall_zero_iff.symm)
  rw [e, (IsUltrametricDist.isOpen_closedBall
    _ one_ne_zero).interior_eq]
  apply closure_minimal ((supp t ht).trans _) Metric.isClosed_closedBall
  rintro _ ⟨x, hx, rfl⟩
  exact mem_closedBall_zero_iff.mpr (Scene.size t (Scene.stove.sub hx))

end

wvariable GridOK Scene LiveSound Flame

section
wvariable Dancers

theorem corridor :
    S.Collar fun J => RegularOn (Function.uncurry fire.w) (J ×ˢ univ) := by
  obtain ⟨a, b, lo, hi, sub⟩ := widen_Icc Dancers.times Scene.stove.lt.le stove_show
  rw [Flame.same]
  exact ⟨a, b, Icc_subset_Ioo lo hi, LiveSound.reg.mono (prod_mono sub subset_rfl)⟩
end

theorem payload {x} (ht : t ∈ S.I) (hx : x ∈ arena) :
    fire.w t (action (t, x)) = carried 0 t x :=
  Flame.same.symm ▸ LiveSound.flux (stove_show ht) hx

section

wvariable LeadIn

theorem velocity (ht : t ∈ S.I) :
    ∀ x ∈ arena, MovingDomain.dot action (t, x) = S.v fire t (action (t, x)) := by
  intro x hx
  rw [LiveSound.rides (stove_show ht) hx, Pi.add_apply,
    LeadIn.ambient (stove_show ht) (stove_V ht), Entry.Stove.v, Flame.same, Scene.H]
  rfl

theorem driven (ht : t ∈ S.I) : Driven fire.w t (S.v fire t) :=
  Flame.same.symm ▸ LiveSound.steers (stove_show ht) _ (velocity ht)

end

wvariable Scripted Review

theorem wick (ht : t ∈ S.I) :
    Function.support (fire.w t) ⊆ MovingDomain.freeze action t '' ink := by
  rw [Flame.same]
  intro z nz
  obtain ⟨x, hx, rfl⟩ := LiveSound.cover (stove_show ht) nz
  refine ⟨x, Scripted.flux (β := 0) (fun h => nz ?_), rfl⟩
  exact (LiveSound.flux (stove_show ht) hx).trans (by
    rw [carried, Review.flux, h, Matrix.mulVec_zero])

wvariable Routes Depth₂ Credits HarmonicTransfer.FarApart Dancers LeadIn Printed Ticket.Seat
  Bulb Readable WindingPlacement.Ready₂ ReferenceMotion.Plate.OnScreen Zoned LaunchLabels.AddressOK

omit [Dancers] [Review] [Scripted] in
theorem ignitable : Ignitable where
  cauchy ht _ hx := payload ht hx
  rides ht := velocity ht
  dim t ht hi x hx := by
    have d := (Depth₂.line true).one_le (Nat.zero_le _) t
    have lo := (heat ht).2.2
    have f := Credits.frame (stove_show ht) (stove_V ht) (Zoned.in_active hx) 0
    change ‖y.F (t, x, 0)‖ ≤ _
    apply (Atlas.norm_unbar d _).trans
    trop [d, lo, f, hi]
  lights {ψ g} l c := by
    have read := Readable.read l.toScript
    have hs := left_mem_Icc.mpr Scene.stove.lt.le
    refine ⟨⟨traces c.reg (fun _ => c.through), read.reg.mono (subset_univ _),
      fun _ => load_impulse l (c.through hs) c.start, fun _ => c.eqn⟩, ?_, ?_⟩
    · exact fun _ h _ _ r _ => read.rep h r
    rw [Bulb.locker]
    exact fun _ h => c.through (right_mem_Icc.mpr Scene.stove.lt.le) h

theorem burns : Entry.Burns S fire where
  toTraces := traces corridor (fun _ => wick)
  payload := Bulb.ψ.symm ▸ (Readable.read Scripted.writes).reg.mono (subset_univ _)
  load z hz := by
    have hs := left_mem_Icc.mpr Scene.stove.lt.le
    rw [Bulb.ψ]
    refine load_vorticity (wick hs) ?_ hz
    intro x hx
    rw [payload hs (ink_arena hx), carried, Review.flux]
    rfl
  div _ ht := (driven ht).sol
  eqn _ ht := (driven ht).eqn
  bound t ht z := by
    by_cases zero : fire.w t z = 0
    · rw [zero, norm_zero]; exact Real.rpow_nonneg (norm_nonneg _) _
    obtain ⟨x, hx, rfl⟩ := wick ht zero
    have ha := ink_arena hx
    rw [MovingDomain.freeze, payload ht ha]
    exact (Credits.early (stove_show ht) (stove_V ht) ha 0).trans (burn_rate ht)

wvariable StageSet Drawn ReelClock.Scheduled

theorem passage : Passage where
  burns := burns
  path x hx := by
    rw [StageSet.screen] at hx
    have ha := Drawn.patch.on (hx.trans (by norm_num))
    rw [ReelClock.Scheduled.entrance, ← Scene.f, Printed.y]
    apply Printed.sees.path ha
    dsimp only
    rw [← Printed.y]
    intro t ht
    have r := (Dancers.place 0).regAt (p := (t, x)) ⟨stove_show ht, ha⟩
    exact (velocity ht x ha) ▸ r.hasDerivAt_dot
  locker h := by
    rw [Bulb.locker] at h
    rw [ReelClock.Scheduled.entrance, ← Scene.f, StageSet.screen]
    obtain ⟨x, hx, rfl⟩ := h
    refine ⟨x, ?_, rfl⟩
    rcases hx with ⟨h, a|b⟩
    · exact Or.inl ((Drawn.angle ⟨h, a⟩).le.trans (by norm_num))
    · exact Or.inr ((Drawn.quiet ⟨h, b⟩).le.trans (by norm_num))

end

public theorem burner : WStep
    (HarmonicTransfer.FarApart GridOK Routes Depth₂ LaunchLabels.AddressOK
      WindingPlacement.Ready₂ ReferenceMotion.Plate.OnScreen
      Ticket.Seat Scene Zoned Drawn ReelClock.Scheduled Scripted Readable Printed
      Review StageSet Flame Bulb Dancers LiveSound LeadIn Credits)
    (Ignitable : Passage) := by
  filter_upwards
  intros
  exact ⟨ignitable, passage⟩

end PressureFeedback.FinalInsertion.Gallery

end OAI.MathematicalPhysics.NavierStokes
