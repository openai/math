module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Linearity
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Ports.Timing
public import OAI.Analysis.Harmonic.SolidHarmonic.VJet.ColRead

import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast

/-! # Listening to emissions and billing arithmetic

* Visibility and station clearance
* Linear identities for the bills
* Redemptions, pin identities
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.Harmonic.SolidHarmonic
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.Repinning

open Analysis.AsymptoticField HarmonicTransfer Ports Set
open scoped FastCol Fast

variable [Scale] [p : Params]

/-! ## Listening to emissions -/

section

open TwoRegionControl Return Slot VJet

/-- Reader output conversion. -/
def sendScale : Jet →L[𝓡] Jet := cscaleOut (Rc / radius)

/-- Reader input conversion. -/
def receiveScale : Jet →L[𝓡] Jet :=
  Nscl⁻¹ • cscale (rStar / (radius / Nscl))

theorem send_eq (b) :
    send b = sendScale (Reader.shell.apply highPort (b ∘ sendAt)) :=
  rfl

theorem receive_eq (t b) :
    receive t b = receiveScale (Reader.ball.apply highPort (b ∘ receiveAt t)) :=
  rfl

section
variable [HarmFrame] {u v : AsymptoticVector3 → AsymptoticVector3} {t : 𝓡}

theorem send_congr (h : EqOn u v (sendAt '' cshell)) :
    send u = send v := by
  rw [send_eq, send_eq]
  exact congrArg sendScale (Reader.shell.apply_congr _ fun x hx => h ⟨x, hx, rfl⟩)

theorem send_add (hu : NearlyInternalOn (u ∘ sendAt) cshell)
    (hv : NearlyInternalOn (v ∘ sendAt) cshell) :
    send (u + v) = send u + send v := by
  rw [send_eq, send_eq, send_eq, ← map_add,
    ← Reader.shell.apply_add _ hu hv]
  rfl

theorem send_smul (hu : NearlyInternalOn (u ∘ sendAt) cshell) (a : 𝓡) :
    send (a • u) = a • send u := by
  rw [send_eq, send_eq, ← map_smul, ← Reader.shell.apply_smul _ hu]
  rfl

theorem send_zero : send 0 = 0 := by
  simpa only [zero_smul] using send_smul (u := 0) (.const _) 0

theorem receive_congr (h : EqOn u v (receiveAt t '' cball)) :
    receive t u = receive t v := by
  rw [receive_eq, receive_eq]
  exact congrArg receiveScale (Reader.ball.apply_congr _ fun x hx => h ⟨x, hx, rfl⟩)

theorem receive_add (hu : NearlyInternalOn (u ∘ receiveAt t) cball)
    (hv : NearlyInternalOn (v ∘ receiveAt t) cball) :
    receive t (u + v) = receive t u + receive t v := by
  rw [receive_eq, receive_eq, receive_eq, ← map_add,
    ← Reader.ball.apply_add _ hu hv]
  rfl

theorem receive_smul (hu : NearlyInternalOn (u ∘ receiveAt t) cball) (a : 𝓡) :
    receive t (a • u) = a • receive t u := by
  rw [receive_eq, receive_eq, ← map_smul, ← Reader.ball.apply_smul _ hu]
  rfl

theorem receive_zero (t) : receive t 0 = 0 := by
  simpa only [zero_smul] using receive_smul (t := t) (u := 0) (.const _) 0

end

namespace Visible
variable {u v : Wind}

theorem zero : Visible 0 := ⟨fun _ _ => .const _, fun _ _ => .const _⟩

theorem add (hu : Visible u) (hv : Visible v) : Visible (u + v) where
  send t ht := (hu.send t ht).add (hv.send t ht)
  receive t ht := (hu.receive t ht).add (hv.receive t ht)

theorem neg (hu : Visible u) : Visible (-u) where
  send t ht := (hu.send t ht).neg
  receive t ht := (hu.receive t ht).neg

theorem sub (hu : Visible u) (hv : Visible v) : Visible (u - v) :=
  sub_eq_add_neg u v ▸ hu.add hv.neg

theorem smul (hu : Visible u) (a : 𝓡) : Visible (a • u) where
  send t ht := NearlyInternalOn.smul (.const a) (hu.send t ht)
  receive t ht := NearlyInternalOn.smul (.const a) (hu.receive t ht)

theorem of_ni (h : ∀ t ∈ hours, NearlyInternal (u t)) : Visible u where
  send _ ht :=
    (h _ ht).comp (NearlyInternalOn.smul (.const radius) .id) (mapsTo_univ _ _)
  receive t ht :=
    (h _ (phi_hours.image_subset ht)).comp
      (NearlyInternalOn.add (.const (center t))
        (NearlyInternalOn.smul (.const (radius / Nscl)) .id)) (mapsTo_univ _ _)

theorem of_regular (h : ∀ t ∈ hours, Regular (u t)) : Visible u :=
  of_ni fun _ ht => (h _ ht).ni

end Visible

theorem swTime_hours : swTime ⊆ hours :=
  (Icc_subset_Icc
    (enter_pos.trans watch.enter_turn).le (watch.back_one.trans one_lt_last).le).trans
      Icc_subset_hours

theorem parentTimes_hours : parentTimes ⊆ hours :=
  parent_subset_Icc.trans Icc_subset_hours

variable [Baseline] {t : 𝓡}

theorem watch_send : MapsTo sendAt cshell (watch t) :=
  fun _ hx => .inl ⟨_, hx, rfl⟩

theorem watch_receive (ht : t ∈ phi '' hours) : MapsTo (receiveAt t) cball (watch t) :=
  fun _ hx => .inr (.inl ⟨ht, _, hx, rfl⟩)

theorem watch_side (ht : t ∈ swTime) : MapsTo ofSide swBall (watch t) :=
  fun _ hx => .inr (.inr (.inl ⟨ht, _, hx, rfl⟩))

theorem watch_parent (ht : t ∈ parentTimes) : parentPad t ⊆ watch t :=
  fun _ hx => .inr (.inr (.inr ⟨ht, hx⟩))

namespace Same
variable {u v w : Wind}

theorem refl (u) : Same u u := fun _ _ => eqOn_refl ..

theorem trans (h : Same u v) (h' : Same v w) : Same u w :=
  fun t ht => (h t ht).trans (h' t ht)

theorem symm (h : Same u v) : Same v u := fun t ht => (h t ht).symm

theorem visible (h : Same u v) (hv : Visible v) : Visible u where
  send t ht := (hv.send t ht).congr fun _ hx => h t ht (watch_send hx)
  receive t ht := (hv.receive t ht).congr fun _ hx =>
    h t (phi_hours.image_subset ht) (watch_receive ht hx)

end Same

variable [HarmFrame] {u v : Wind}

theorem emit_congr (h : Same u v) : emit u = emit v := by
  refine Prod.ext (indicator_congr ?_) (Prod.ext (indicator_congr ?_) ?_)
  · exact fun s hs => receive_congr
      fun _ hx => h _ (phi_hours hs) (.inr (.inl ⟨mem_image_of_mem phi hs, hx⟩))
  · exact fun t ht => send_congr fun _ hx => h _ ht (.inl hx)
  · refine Prod.ext (trimWind_congr ?_) (Prod.ext (trimWind_congr ?_) rfl)
    · exact fun t ht _ hx => congrArg (rSide⁻¹ • ·)
        (h t (swTime_hours ht) (watch_side ht hx))
    · exact fun t ht _ hx => h t (parentTimes_hours ht) (watch_parent ht hx)

theorem emit_add (hu : Visible u) (hv : Visible v) : emit (u + v) = emit u + emit v := by
  rw [emit, emit, emit, ← Bill.trim_add]
  refine Prod.ext (indicator_congr ?_) (Prod.ext (indicator_congr ?_) ?_)
  · intro s hs
    have k := mem_image_of_mem phi hs
    exact receive_add (hu.receive _ k) (hv.receive _ k)
  · exact fun _ ht => send_add (hu.send _ ht) (hv.send _ ht)
  · exact congrArg Clip.trim (Prod.ext (side_add u v) (Prod.ext rfl (add_zero _).symm))

theorem emit_smul (hu : Visible u) (a : 𝓡) : emit (a • u) = a • emit u := by
  rw [emit, emit, ← Bill.trim_smul]
  refine Prod.ext (indicator_congr ?_) (Prod.ext (indicator_congr ?_) ?_)
  · exact fun _ hs => receive_smul (hu.receive _ (mem_image_of_mem phi hs)) a
  · exact fun _ ht => send_smul (hu.send _ ht) a
  · exact congrArg Clip.trim (Prod.ext (side_smul a u) (Prod.ext rfl (smul_zero _).symm))

theorem emit_zero : emit 0 = 0 := by
  simpa only [zero_smul] using emit_smul .zero 0

theorem emit_neg (hu : Visible u) : emit (-u) = -emit u := by
  simpa only [neg_one_smul] using emit_smul hu (-1)

theorem emit_sub (hu : Visible u) (hv : Visible v) : emit (u - v) = emit u - emit v := by
  rw [sub_eq_add_neg, emit_add hu hv.neg, emit_neg hv, sub_eq_add_neg]

omit [HarmFrame] in
theorem emit_trim (b) : (emit b).trim = emit b := Bill.trim_twice _

end

/-! ## Reader clearance -/

section

open VJet Slot TwoRegionControl Return Metric

theorem norm_sendAt {x} (hx : x ∈ cshell) : ‖sendAt x‖ = ‖radius‖ := by
  rw [sendAt, norm_smul, norm_cshell hx, mul_one]

theorem norm_side {x} (hx : x ∈ swBall) : ‖ofSide x‖ = ‖rSide‖ :=
  Assembly.norm_of_disk (mem_ball_zero_iff.mp hx)

variable [FarApart]

theorem radius_far : 1 < ‖radius‖ := by tfast

theorem send_clear {x} (hx : x ∈ cshell) {y : AsymptoticVector3} (hy : ‖y‖ ≤ 1) :
    ‖sendAt x - y‖ = ‖radius‖ := by
  rw [← norm_sendAt hx]
  apply um_sub_eq_left
  rw [norm_sendAt hx]
  exact hy.trans_lt radius_far

theorem receive_clear {t} {x} (hx : x ∈ cball) {y : AsymptoticVector3}
    (hy : ‖rStar‖ ≤ ‖y - center t‖) : ‖receiveAt t x - y‖ = ‖y - center t‖ := by
  rw [norm_sub_rev y] at hy ⊢
  rw [receiveAt, add_sub_right_comm]
  exact um_add_eq_left
    ((um_smul_right le_rfl (norm_cball hx)).trans_lt (lt_of_lt_of_le (by tfast) hy))

theorem side_clear {x} (hx : x ∈ swBall) {y : AsymptoticVector3} (hy : ‖y‖ ≤ 1) :
    ‖ofSide x - y‖ = ‖rSide‖ := by
  rw [← norm_side hx]
  apply um_sub_eq_left
  rw [norm_side hx]
  exact hy.trans_lt Assembly.norm_rSide

variable [Baseline] {t : 𝓡} {x y : AsymptoticVector3}

omit [FarApart] in
theorem Safe.parent_clear (h : Safe t y) (ht : t ∈ parentTimes) (hx : x ∈ parentPad t) :
    pad < ‖x - y‖ := by
  obtain ⟨z, hz, g⟩ := hx
  rw [norm_sub_rev, ← dist_eq_norm]
  exact lt_of_not_ge fun u =>
    h.away ht ⟨z, hz, (IsUltrametricDist.dist_triangle_max ..).trans (max_le u g)⟩

/-- Uniform pad clearance (the cavity estimate is much stronger). -/
theorem Safe.clear (h : Safe t y) (hx : x ∈ watch t) : pad < ‖x - y‖ := by
  have hp : pad ≤ 1 := by tfast
  rcases hx with ⟨_, hx, rfl⟩ | ⟨ht, _, hx, rfl⟩ | ⟨_, _, hx, rfl⟩ | ⟨ht, hx⟩
  · rw [send_clear hx h.here]
    exact hp.trans_lt radius_far
  · have g := h.cavity (.inl ht)
    rw [receive_clear hx g]
    exact lt_of_lt_of_le (by tfast) g
  · rw [side_clear hx h.here]
    exact hp.trans_lt Assembly.norm_rSide
  · exact h.parent_clear ht hx

theorem Safe.not_watch (h : Safe t y) : y ∉ watch t := by
  intro hy
  have g := h.clear hy
  rw [sub_self, norm_zero] at g
  exact g.not_ge (inv_nonneg.mpr (Real.exp_pos _).le)

theorem Safe.near (h : Safe t x) (hy : ‖y - x‖ ≤ pad) : Safe t y where
  here := um_transfer h.here hy (by tfast)
  away ht a := hy.not_gt (h.parent_clear ht a)
  cavity ht := by
    have e := hy.trans_lt (lt_of_lt_of_le (by tfast) (h.cavity ht))
    rw [← sub_add_sub_cancel y x (Slot.center t), um_add_eq_right e]
    exact h.cavity ht

end

/-! ## Basic station accounting -/

section

open Return TwoRegionControl
variable {d : Dial}

namespace Repin

theorem zero : Repin 0 := fun _ h => (h rfl).elim

variable {r s : Line}

theorem add (h : Repin r) (k : Repin s) : Repin (r + s) :=
  (Function.support_add _ _).trans (union_subset h k)

theorem neg (h : Repin r) : Repin (-r) := by
  unfold Repin
  rwa [Function.support_neg]

theorem smul (h : Repin r) (a : 𝓡) : Repin (a • r) := fun t ht =>
  h (show r t ≠ 0 from fun e => ht (by rw [Pi.smul_apply, e, smul_zero]))

theorem hours (h : Repin r) : Function.support r ⊆ hours := by
  intro t ht
  apply Icc_subset_hours
  rcases h ht with ⟨lo, hi⟩ | ⟨lo, hi⟩
  · exact ⟨(enter_pos.trans lo).le,
      (hi.trans (lt_trans (by norm_num [tUnpack]) Slot.one_lt_last)).le⟩
  · exact ⟨le_trans (by norm_num [tReset]) lo.le,
      (hi.trans (watch.back_one.trans Slot.one_lt_last)).le⟩

theorem trim (h : Repin r) : Ports.hours.indicator r = r := indicator_eq_self.2 h.hours

end Repin

variable {x y : Pack}

namespace Pin

theorem zero : Pin d 0 := eqOn_refl _ _

theorem add (h : Pin d x) (k : Pin d y) : Pin d (x + y) :=
  fun _ ht => congrArg₂ (· + ·) (h ht) (k ht)

theorem sub (h : Pin d x) (k : Pin d y) : Pin d (x - y) :=
  fun _ ht => congrArg₂ (· - ·) (h ht) (k ht)

theorem smul (h : Pin d x) (a : 𝓡) : Pin d (a • x) :=
  fun _ ht => congrArg (a • ·) (h ht)

theorem effective (h : Pin d x) {t} (ht : t ∈ d.pin) : x.effective t = 0 :=
  sub_eq_zero.mpr (h ht)

theorem incident_eq_zero [VJet.ColFunctions] (h : Pin d x) {t} (ht : t ∈ d.pin)
    (lt : t < 1) : x.incident t = 0 := by
  rw [Pack.incident, Ports.incident, h.effective ht, exterior, child, ite_eq_right lt.not_ge,
    Slot.singFieldR_zero, Slot.regField_zero, add_zero]

end Pin

variable [Baseline] {a : Bill}

theorem request_h (x : Pack) {t} (ht : t ∈ hours) :
    (request x).1 t = x.h t - inward x.h t :=
  congrArg (x.h t - ·) (indicator_of_mem ht (inward x.h))

theorem request_j (x : Pack) {t} (ht : t ∈ hours) :
    (request x).2.1 t = x.j t - outward x.j t :=
  congrArg (x.j t - ·) (indicator_of_mem ht (outward x.j))

theorem request_clip (x : Pack) :
    (request x).2.2 = x.clip - Clip.trim (regClip x.h) := rfl

theorem emit_h (v) {t} (ht : t ∈ hours) :
    (emit v).1 t = receive (Slot.phi t) (v (Slot.phi t)) :=
  indicator_of_mem ht (fun s => receive (Slot.phi s) (v (Slot.phi s)))

theorem emit_j (v) {t} (ht : t ∈ hours) :
    (emit v).2.1 t = send (v t) :=
  indicator_of_mem ht (fun s => send (v s))

theorem emit_clip (v) : (emit v).2.2 = Clip.trim (side v, v, 0) := rfl

theorem diagnose_eq (h v) : diagnose h v = Clip.trim (regClip h) + (emit v).2.2 :=
  Clip.trim_add ..

namespace Redeems

variable [VJet.ColFunctions]

theorem zero : Redeems d 0 0 := ⟨.zero, request_zero⟩

theorem smul (hx : Redeems d x a) (s : 𝓡) : Redeems d (s • x) (s • a) :=
  ⟨hx.pin.smul s, by rw [request_smul, hx.request_eq]⟩

end Redeems

end

end PressureFeedback.Repinning

end

end OAI.MathematicalPhysics.NavierStokes
