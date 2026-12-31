module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ArcBeam.Beam
public import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.Scope.ScopeRead
import OAI.NumberTheory.Langlands.FundamentalCurve.Arc.Walk.ArcSeam
import OAI.NumberTheory.Langlands.FundamentalCurve.Arc.ArcTrial
import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.ReadBasic

/-!
# From integral comparison to arc law
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Arc

open MeasureTheory Filter
open scoped Ac

variable {C : Ac.{0}} [Tensor C] {S : WireSys C}
variable {Ω Ψ : Type} [MeasurableSpace Ω] [MeasurableSpace Ψ]
variable {T : NNReal → C} {X : C} {μ : Measure Ω} {ν : Measure Ψ}
  {addr : Ψ → Ω} {w : NNReal} {a b d : Ω → ℝ} {q : Ψ → WinRead S}

/-- An arc hits the target predicates of a beam. -/
structure Hits (j : Arc S T Ω)
    (B : ArcBeam S (T w) μ ν addr j.mult w d q) : Prop where
  packet {c} : Earlier c d → j.Packet μ w c
  lands {c} : Earlier c d → ∀ {X} (x : S.pred X), B.Lands (j.wCut w c x) c x

namespace Hits

variable {j : Arc S T Ω} {B : ArcBeam S (T w) μ ν addr j.mult w d q} (h : j.Hits B)
include h

theorem realizes (ha : Earlier a d) (x : S.pred X) :
    B.Realizes (j.wCut w a x) a x where
  earlier := ha
  lands := h.lands ha x
  rank := by rw [(h.packet ha).rk_wCut, (h.packet ha).rk_den]

theorem den (ha : Earlier a d) (X) : B.Realizes (j.den w a X) a ⊥ := by
  rw [← (h.packet ha).wCut_bot]
  exact h.realizes ha _

theorem ready : j.Ready μ w d where
  toPacket := h.packet B.date.self
  packet := h.packet
  restrict ha hb _ x :=
    ((h.realizes hb x).sharp.sup (h.den (ha.trans hb) _).mark).unique_ae
      (h.realizes (ha.trans hb) x).sharp (Eventually.of_forall fun e => by
        rw [sup_assoc, sup_eq_right.mpr ((B.good e).anti (ha.le (addr e)) _)])

variable {p : Ω → ℝ → WinRead S}
variable (hp : WinRead.Scope μ p)
variable (same : ∀ᵐ e ∂ν, (p (addr e) (d (addr e))).Same (q e))

include hp same

/-- Get the simulation for any family of readings agreeing with the target. -/
theorem walk (ha : Earlier a d) :
    Nonempty (j.Walk μ w a d (fun z => p z (d z - a z))) := by
  suffices h0 : Nonempty (j.Walk μ w 0 d (fun z => p z (d z))) by
    obtain ⟨W⟩ := h0
    exact W.onPrefix h.ready ha (fun z => (hp.lines z).seam (ha.nonneg z) (ha.le z))
  apply h.ready.walk_of_trial B.date.zero
  have bot (X) : B.tide.Sharp (j.den w d X) (fun _ => ⊥) := by
    simpa only [B.mark_bot] using (h.den B.date.self X).mark
  have top (X) : B.tide.Sharp (⊤ : S.pred (X ⊗ₒ T w)) (fun _ => ⊤) := by
    simpa only [h.ready.wCut_top, fun e => (B.good e).sp_top (X := X)] using
      (h.realizes B.date.self (⊤ : S.pred X)).cut
  intro X t
  simp only [Pi.zero_apply, sub_zero]
  let score z := (p z (d z)).val t id (fun c => c.val z)
  have s : B.tide.Sharp (j.trial w 0 d t id Subtype.val)
      (fun e => (q e).trial t id (fun c => c.val (addr e))) := by
    unfold trial
    induction t with
    | var i =>
      cases i with
      | inl x =>
        change B.tide.Sharp (j.gCut w 0 d x) _
        rw [h.ready.gCut_zero]
        exact (h.realizes B.date.self x).cut
      | inr c => exact (h.den c.property.2 _).mark
    | bot => exact bot _
    | top =>
      rw [run, h.ready.den_zero]
      exact top _
    | sup _ _ a b => exact a.sup b
    | inf _ _ a b => exact a.inf b
    | map f _ a => exact a.map f (bot _)
    | pre f _ a =>
      rw [run, h.ready.den_zero, inf_top_eq]
      exact a.pre f (top _)
  have nonneg (z) : 0 ≤ score z := (p z (d z)).val_nonneg ..
  have bound (z) : score z ≤ d z * S.mass X :=
    ((hp.lines z).good (d z) |>.val_le ..).trans (by rw [max_eq_left (show 0 ≤ d z from B.date.nonneg z)])
  have i : Integrable score μ :=
    (B.date.integrable.mul_const _).mono_nonneg
      (hp.val _ _ Subtype.val B.date.measurable (fun c => c.property.2.measurable))
      (Eventually.of_forall nonneg) (Eventually.of_forall bound)
  have e := B.screen.transfer i (fun z hz => le_antisymm
    ((bound z).trans (by rw [hz, zero_mul])) (nonneg z))
  have sr := s.rank
  rw [B.base, B.factor] at sr
  refine ⟨i, ?_⟩
  rw [h.ready.rk_den, ← sub_eq_iff_eq_add]
  refine sr.trans (congrArg (_ * ·) (Eq.trans ?_ e))
  exact integral_congr_ae (same.mono fun e se => (se t id _).symm)

end Hits

variable {j : Arc S T Ω}

/-- If a beam can be constructed at every earlier date, the full
simulation is available. -/
theorem shows_of_beam {p : Ω → ℝ → WinRead S} (hp : WinRead.Scope μ p)
    (hd : EndDate μ w d)
    (h : ∀ ⦃b⦄, Earlier b d →
      ∃ (q : Ψ → WinRead S) (B : ArcBeam S (T w) μ ν addr j.mult w b q),
        j.Hits B ∧ ∀ᵐ e ∂ν, (p (addr e) (b (addr e))).Same (q e)) :
    j.Shows μ w d p where
  toReady := by
    obtain ⟨_,_,h,_⟩ := h hd.self
    exact h.ready
  walk ha hb := by
    obtain ⟨_,_,h,s⟩ := h hb
    exact h.walk hp s ha

end OAI.NumberTheory.Langlands.FundamentalCurve.Arc
