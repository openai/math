module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Cavity.Vacuum
public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Notation
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Cavity.TestingOnAnalyticDiscs
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Cavity.MovingTrace
import OAI.Analysis.AsymptoticField.AnalyticDisc.Solve


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

/-!
## The two boxes for the vacuum recentering

The unknown charge lives in a clean jump box. We also measure
the returned traces in a bore-side box. Use the disc Schwarz
lemma between them.
-/

namespace HarmonicTransfer
open Analysis.AsymptoticField Set MovingLoop Gap LayerCharging BankJump Cavity
open scoped FastPack FastCol

variable [Scale] [Params] [FarApart] [MovingLoop]
variable {M N : ℝ} {q v : Charge}

namespace LayerCharging.BankJump

theorem JumpSmall.add (h : JumpSmall q M) (k : JumpSmall v M) :
    JumpSmall (q + v) M where
  psi := by rw [Prod.fst_add]; trop [h.psi, k.psi]
  tan p hp := by rw [Prod.fst_add, map_add, TrigonometricField.add_apply]; trop [h.tan p hp, k.tan p hp]
  flux p hp := by rw [Prod.snd_add, TrigonometricField.add_apply]; trop [h.flux p hp, k.flux p hp]

theorem JumpSmall.smul (h : JumpSmall q M) (d : 𝓡) :
    JumpSmall (d • q) (‖d‖ * M) where
  psi := by rw [Prod.smul_fst]; trop [h.psi]
  tan p hp := by
    have e : stride (d • q.1) = d • stride q.1 :=
      map_smul (stride.restrictScalars 𝓡) d q.1
    rw [Prod.smul_fst, e, TrigonometricField.smul_apply]
    trop [h.tan p hp, h.psi, MovingLoop.weight_pos p]
  flux p hp := by rw [Prod.smul_snd, TrigonometricField.smul_apply]; trop [h.flux p hp, h.psi, MovingLoop.weight_pos p]

theorem JumpSmall.zero (h : 0 ≤ M) : JumpSmall 0 M where
  psi := by simpa
  tan p _ := by simpa using mul_nonneg (MovingLoop.weight_pos p).le h
  flux p _ := by simpa using mul_nonneg (MovingLoop.weight_pos p).le h

theorem JumpSmall.nonneg (h : JumpSmall q M) : 0 ≤ M := (norm_nonneg _).trans h.psi

theorem JumpSmall.mono (h : JumpSmall q M) (hm : M ≤ N) : JumpSmall q N where
  psi := h.psi.trans hm
  tan p hp := (h.tan p hp).trans (by trop [MovingLoop.weight_pos p, hm, h.nonneg])
  flux p hp := (h.flux p hp).trans (by trop [MovingLoop.weight_pos p, hm, h.nonneg])

theorem JumpSmall.norm (h : JumpSmall q M) : ‖q‖ ≤ M :=
  max_le h.psi (TrigonometricField.norm_le (fun p hp => (h.flux p hp).trans
    (mul_le_of_le_one_left h.nonneg (MovingLoop.weight_le p))))

variable [Wind] [Room]

/-- Recover the stride estimate from a weighted pointwise estimate. -/
theorem jump_of_values {slow} (h : Clean slow q.1) (hM : 0 ≤ M)
    (hp : ∀ p ∈ skin.dom, ‖q.1 p‖ ≤ weight p * M)
    (hf : ∀ p ∈ skin.dom, ‖q.2 p‖ ≤ weight p * M) :
    JumpSmall q M where
  psi := TrigonometricField.norm_le (fun p hx =>
    (hp p hx).trans (mul_le_of_le_one_left hM (MovingLoop.weight_le p)))
  flux := hf
  tan p hx := h.stride_bound hx fun z hz => by
    have hn : horizNear slow p (p.1, z) := ⟨(horizNear_self hx).1, hz⟩
    rw [Frame.setZ_base, ← hn.weight_eq hx]
    exact hp _ (mem_skin.mpr (mem_skin.mp hx))

end LayerCharging.BankJump

namespace Cavity
open scoped Pointwise

/-- The (clean) charge box; the time regularity regime is fixed. -/
def chargeBox (slow : Bool) := {q | Charged slow q}

variable [Wind] [Room] {slow : Bool}

theorem charge_box (slow) : IsBox (chargeBox slow) where
  zero := ⟨Clean.zero, Clean.zero, JumpSmall.zero fee_pos.le⟩
  add := by
    rintro a d ⟨h, k, l⟩ ⟨h', k', l'⟩
    exact ⟨h.add h', k.add k', l.add l'⟩
  smul := by
    intro d a hd
    rintro ⟨h, k, l⟩
    exact ⟨h.smul d, k.smul d, (l.smul d).mono (by trop [hd, fee_pos])⟩
  isBounded := Metric.isBounded_closedBall.subset (t := Metric.closedBall 0 fee)
    (fun q h => by simpa using (show Charged slow q from h).size.norm)
  isClosed := by
    refine isClosed_of_closure_subset fun q h => ?_
    have k {p : Charge → Prop} (hp : IsClosed {v | p v})
        (hall : ∀ {v}, Charged slow v → p v) : p q :=
      closure_minimal (fun _ hv => hall hv) hp h
    exact ⟨k (isClosed_clean.preimage continuous_fst) Charged.potential,
      k (isClosed_clean.preimage continuous_snd) Charged.normal,
      k (isClosed_le continuous_fst.norm continuous_const) (fun h => h.size.psi),
      fun p hp => k (isClosed_le ((TrigonometricField.continuous_apply p).comp
        (stride.continuous.comp continuous_fst)).norm continuous_const)
        (fun h => h.size.tan _ hp),
      fun p hp => k (isClosed_le ((TrigonometricField.continuous_apply p).comp continuous_snd).norm
        continuous_const) (fun h => h.size.flux _ hp)⟩

omit [Wind] [Room] in
theorem small_charge {d : 𝓡} (hd : d ≠ 0) (hp : Clean slow q.1)
    (hf : Clean slow q.2) (hs : JumpSmall q (‖d‖ * fee)) :
    q ∈ d • chargeBox slow := by
  refine ⟨d⁻¹ • q, ⟨hp.smul _, hf.smul _, ?_⟩, smul_inv_smul₀ hd q⟩
  simpa only [norm_inv, inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr hd)] using hs.smul d⁻¹

/-- An analytic output within the bore-side estimate is non-amplifying
between the gauges (Schwarz along a line). -/
theorem box_compare {f : Charge → Charge} (hf : RigOn f (chargeBox slow))
    (hi : ∀ x ∈ chargeBox slow, InnerSmall (f x) fee)
    (hq : Charged slow q) (hv : Charged slow v)
    (hm : JumpSmall (q - v) M) :
    InnerSmall (f q - f v) M := by
  rcases hm.nonneg.eq_or_lt with hz | hp
  · subst M
    have he := sub_eq_zero.mp (norm_le_zero_iff.mp hm.norm)
    rw [he, sub_self]
    exact ⟨by simp, by simp⟩
  rcases le_or_gt fee M with hh | hh
  · have a := hi _ hq
    have b := hi _ hv
    constructor
    · rw [Prod.fst_sub]; trop [hh, a.tan, b.tan]
    · intro p hp
      rw [Prod.snd_sub, TrigonometricField.sub_apply]
      trop [hh, a.flux p hp, b.flux p hp, fee_pos]
  -- When M is strictly smaller than the charge budget, apply Schwarz
  -- on the full ray paid by scaling the difference.
  have hr := div_pos hp fee_pos
  have ht := (div_lt_one fee_pos).mpr hh
  have hm' (t : 𝓡) (h : ‖t‖ ≤ (M / fee)⁻¹) : t • (q - v) + v ∈ chargeBox slow :=
    (charge_box slow).add ⟨(hq.potential.sub hv.potential).smul _,
      (hq.normal.sub hv.normal).smul _, (hm.smul _).mono (by trop [hp, h, fee_pos])⟩ hv
  rw [← div_mul_cancel₀ M fee_pos.ne']
  constructor
  · exact hf.fst.norm_sub_le (fun _ h => (hi _ h).tan) hr ht hm'
  · intro p hp
    rw [Prod.snd_sub, TrigonometricField.sub_apply, mul_left_comm]
    exact (TrigonometricField.rigOn_iff.mp hf.snd p hp).norm_sub_le
      (fun _ h => (hi _ h).flux _ hp) hr ht hm'

end Cavity
end HarmonicTransfer

/-!
## Delivery error

For a charge `q`, the jumps delivered at actual banks
differ from `q` by an error small in the jump gauge.
-/

namespace HarmonicTransfer.Cavity
open Analysis.AsymptoticField Set MovingLoop Gap LayerCharging BankJump
open scoped FastPack FastCol

section
variable [Scale] [MovingLoop] [Wind] [Params] [FarApart]

/-- Data actually delivered from a charge and the two bank positions. -/
def delivered (s : ShapePair) (q : Charge) :=
  draw .outer q (rightEdge s) - draw .inner q s.1

/-- Correction needed to the identity operator on jumps. -/
def error (s : ShapePair) (q : Charge) :=
  delivered s q - q

/-- Inner traces of tangential velocity and flux as reported to the
through solver. -/
def returnPair (y : Skin) (q : Charge) :=
  (stride (draw .inner q y).1, (draw .inner q y).2)

variable [Room]

theorem error_disc {q : 𝓡 → Charge} {s : 𝓡 → ShapePair} {slow}
    (hq : Disc q) (hc : ∀ z, ‖z‖ < 1 → Charged slow (q z))
    (hs : Disc s) (hp : ∀ z, ‖z‖ < 1 → Placed slow (s z)) :
    Disc (fun z => error (s z) (q z)) :=
  ((draw_disc hq hc (hs.fst.add hs.snd) (fun z hz => (hp z hz).right) .outer).sub
    (draw_disc hq hc hs.fst (fun z hz => (hp z hz).left) .inner)).sub hq

namespace Charged
variable {slow s q} (h : Charged slow q) (hs : Placed slow s)
include h hs

theorem error_psi : Clean slow (error s q).1 :=
  ((h.plays_phi hs.right .outer).clean.sub (h.plays_phi hs.left .inner).clean).sub h.potential

theorem error_normal : Clean slow (error s q).2 :=
  ((h.plays_vol hs.right .outer).clean.sub (h.plays_vol hs.left .inner).clean).sub h.normal

theorem error_flux {p} (hp : p ∈ skin.dom) :
    ‖(error s q).2 p‖ ≤ weight p * ‖r p‖ ^ 2 * fee * gain := by
  rw [← real_norm (h.error_normal hs)]
  simp only [error, delivered, Prod.snd_sub, TrigonometricField.sub_apply, map_sub,
    (h.plays_vol hs.right .outer).eval hp, (h.plays_vol hs.left .inner).eval hp]
  have ht := mem_skin.mp hp
  exact h.raw.error_vol ((standard slow).anchor ht) hs.left.ramp hs.right.ramp
    (fun y => hs.diff (p := (p.1, y)) (mem_skin.mpr ht)) p.2

/-- The error fits in a strictly smaller box. Even better smallness
on its flux component as seen above. -/
theorem error_size : JumpSmall (error s q) (gain * fee) := by
  apply jump_of_values (h.error_psi hs) (mul_nonneg gain_pos.le fee_pos.le)
  · intro p hp
    rw [← real_norm (h.error_psi hs), mul_comm gain, ← mul_assoc]
    simp only [error, delivered, Prod.fst_sub, TrigonometricField.sub_apply, map_sub,
      (h.plays_phi hs.right .outer).eval hp, (h.plays_phi hs.left .inner).eval hp]
    have ht := mem_skin.mp hp
    exact h.raw.error_phi ((standard slow).anchor ht) hs.left.ramp hs.right.ramp
      (fun y => hs.diff (p := (p.1, y)) (mem_skin.mpr ht)) p.2
  · intro p hp
    trop [h.error_flux hs hp, Room.r_upper p, MovingLoop.weight_pos p]

theorem charged_error : Charged slow (error s q) :=
  ⟨h.error_psi hs, h.error_normal hs,
    (h.error_size hs).mono (by trop [gain_lt, fee_pos])⟩

theorem charged_delivered : Charged slow (delivered s q) := by
  have k : Charged slow (error s q + q) :=
    (charge_box slow).add (h.charged_error hs) h
  simpa [error] using k

omit hs

theorem inner_pair {y} (hy : Positioned slow y) :
    InnerSmall (returnPair y q) fee where
  tan := h.draw_stride_bound hy .inner
  flux p hp := by
    rw [returnPair, (h.plays_vol hy .inner).norm hp]
    exact h.raw.inner_flux hy.ramp ((standard slow).anchor (mem_skin.mp hp)) p.2

theorem draw_close (he : Extra q) {y z} (hy : Positioned slow y)
    (hz : Positioned slow z) {M : ℝ} (hm : 0 ≤ M)
    (hw : ∀ p ∈ skin.dom, ‖y p - z p‖ ≤ weight p * M) :
    JumpSmall (draw .outer q y - draw .outer q z) (scalePowerNorm 0.01 * M) := by
  have hs p (hp : p ∈ skin.dom) :
      ‖bankHeight y p - bankHeight z p‖ ≤ weight p * M / ‖r p‖ := by
    trop [hy.diff hz hp, hw p hp, r_norm_pos p, hm, MovingLoop.weight_pos p]
  have ha := h.plays_phi hy .outer
  have hb := h.plays_phi hz .outer
  apply jump_of_values (ha.clean.sub hb.clean) (by trop [hm])
  · intro p hp
    rw [Prod.fst_sub, ← real_norm (ha.clean.sub hb.clean), TrigonometricField.sub_apply, map_sub,
      ha.eval hp, hb.eval hp]
    have ht := (standard slow).anchor (mem_skin.mp hp)
    refine (h.raw.funded_change hz.ramp hy.ramp .outer ht p.2 (h.funded he ht)).trans ?_
    change bound * ‖bankHeight y p - bankHeight z p‖ ≤ _
    trop [hs p hp, r_lo p, hm, MovingLoop.weight_pos p]
  · intro p hp
    have a := h.plays_vol hy .outer
    have b := h.plays_vol hz .outer
    rw [Prod.snd_sub, ← real_norm (a.clean.sub b.clean), TrigonometricField.sub_apply, map_sub,
      a.eval hp, b.eval hp]
    have ht := (standard slow).anchor (mem_skin.mp hp)
    refine (h.raw.vol_change hz.ramp hy.ramp .outer ht p.2
      (M := weight p * M / ‖r p‖) ?_).trans ?_
    · intro x hx
      change close p.1 p.2 x at hx
      have d := hs (p.1, x) (mem_skin.mpr (mem_skin.mp hp))
      rw [hx.weight, hx.radius] at d
      exact d
    · change fee * ‖r p‖ * (weight p * M / ‖r p‖) ≤ _
      trop [r_norm_pos p, hm, MovingLoop.weight_pos p]

include hs

/-- Change of delivered data for the *same* charge when keeping the
inner position but moving the outer. `Extra` is important here:
`draw_close` uses it (via `Funded`) to control the potential shift. -/
theorem delivered_close (he : Extra q) {u} (hu : Placed slow u)
    (e : s.1 = u.1) {M : ℝ} (hm : 0 ≤ M)
    (hw : ∀ p ∈ skin.dom, ‖s.2 p - u.2 p‖ ≤ weight p * M) :
    JumpSmall (delivered s q - delivered u q) (scalePowerNorm 0.01 * M) := by
  rw [delivered, delivered, e, sub_sub_sub_cancel_right]
  apply h.draw_close he hs.right hu.right hm
  intro p hp
  simpa only [rightEdge, e, TrigonometricField.add_apply, add_sub_add_left_eq_sub] using hw p hp

end Charged
end

/-!
## Bounds for nominal lake fields before recentering
-/

section
variable [Scale] [MovingLoop] [Wind]

theorem brine_mono {V B D} (h : Brine B V) (hd : D ⊆ B) : Brine D V where
  physical := h.physical.mono (fun _ hs => ⟨hd hs.1, hs.2⟩)
  branch i := (h.branch i).mono (fun _ hs => ⟨hd hs.1, hs.2⟩)
  per i {_ _ _} hp := h.per i (hd hp)
  agree hp := h.agree (hd hp)

variable [Params] [Room]

/-- The exported joint physical and tube estimates, for any batch of
funded solves. Allow shrinking the batch domain. -/
theorem batch_joint {b : Batch} {σ w} (h : Raw b σ w)
    (hf : ∀ p ∈ b.base, Funded b σ p bound)
    {D} (hd : D ⊆ b.base) : Joint b.slow b.R D (waterSet w) where
  toBrine := brine_mono h.brine hd
  phi {p x W} hp hx hw k :=
    (h.fresh.phi (s := (p, x)) ⟨hd hp, hx⟩
      (Batch.focus (hd hp) hw.le (.inl k))).mono
      (div_le_div_of_nonneg_right (phi_amp _) (show 0 ≤ max 1 ‖x‖ from by positivity))
  vel {p x W} hp hx hw k :=
    h.fresh.funded (s := (p, x)) ⟨hd hp, hx⟩
      (Batch.focus (hd hp) hw.le (.inl k)) (hf _ (hd hp))
  tube_phi i {p x} hp hx := (h.phi i (s := (p, x)) ⟨hd hp, hx⟩).mono (phi_amp _)
  tube_vel i {p x} hp hx := h.funded i (s := (p, x)) ⟨hd hp, hx⟩ (hf _ (hd hp))
  jump_vel hp z :=
    (h.delta_bound (hd hp) z fee_le ((hf _ (hd hp)).jet z.1).norm).trans_eq
      (mul_comm _ _)

variable [FarApart]

theorem Charged.lake_gentle {slow q} (h : Charged slow q)
    (he : Extra q) {t} (ht : t ∈ hours.dom) (hk : Tight t (signal q t)) :
    Gentle (lake q t) t :=
  h.raw.gentle ((standard slow).anchor ht) (h.funded he ((standard slow).anchor ht)) hk

/-- Joint bounds on unit windows imply open-disc analyticity at
every reference point (also on the continued branches). -/
theorem disc_of_joint (slow : Bool) {v : Vacuum}
    (h : Joint slow 1 (alone slow).base v)
    {t x} (ht : t ∈ hours.dom) :
    (exterior t x → Disc (fun z => v.1 ((t, z), x))) ∧
    (∀ i, Wide t x → Disc (fun z => v.2 i ((t, z), x))) := by
  let line (z : 𝓡) := ((t, z), x)
  have hd {d} (hd : ‖d‖ ≤ 1) : (0, d) ∈ control slow 1 t :=
    ⟨by simpa using inv_nonneg.mpr (tempo_pos (slow := slow) ht).le, hd⟩
  have pull {y : Water} {s P A} (hr : RegularOn y s) (hm : MapsTo line {z | ‖z‖ < 1} s)
      (hj : ∀ z, ‖z‖ < 1 → JetBound P y (line z) A)
      (hP : ∀ d, ‖d‖ ≤ 1 → ((0, d), 0) ∈ P) : Disc (fun z => y (line z)) := by
    refine disc_of_jet (A := A) (hr.comp (by unfold line; fun_prop) hm)
      fun z hz => (hj z hz).comp (f := line) ?_
    exact affJet _ (fun _ _ => by unfold line; jets; rfl) (.inl (by simp)) hP
  constructor
  · intro hx
    have hw : 0 < scalePowerNorm (-1) := Real.exp_pos _
    exact pull h.physical.reg (fun _ hz => ⟨⟨ht, hz⟩, hx⟩)
      (P := physCap slow 1 t (scalePowerNorm (-1)))
      (A := max (psiAmp t / max 1 ‖x‖) (bound / max 1 ‖x‖ ^ 2))
      (fun z hz => (h.phi (p := (t, z)) ⟨ht, hz⟩ hx hw (fun _ => r_lo _)).prod
        (h.vel ⟨ht, hz⟩ hx hw (fun _ => r_lo _))) fun _ e => ⟨hd e, by simp [hw.le]⟩
  · exact fun i hx => pull (h.branch i).reg (fun _ hz => ⟨⟨ht, hz⟩, hx⟩)
      (P := tubeCap slow 1 t (x 0)) (A := max (psiAmp t) bound)
      (fun z hz => (h.tube_phi i (p := (t, z)) ⟨ht, hz⟩ hx).prod
        (h.tube_vel i ⟨ht, hz⟩ hx)) fun _ e => ⟨hd e, by simp⟩

end

/-!
## Recentered vacuum solver

Use a fixed point on the charge box to correct the delivery
error. The rigidity results make the contraction automatic.

The precision comparison with two sets of banks is reduced to
precision in the prescribed jumps alone (a Schwarz estimate) by
keeping the charge fixed across the position change. This avoids
paying for two lifts. Nominal offers actually match under a stronger
flux bound, and it is this strength that makes changes of position
affordable. But the rig/Schwarz argument is in the **weaker** box
(no nominal-strength requirement).
-/

open Filter Topology
open scoped Pointwise

variable [Scale] [MovingLoop] [Params] [FarApart]

/-- Like `Valid`, dropping nominal flux strength. -/
structure Tender (slow : Bool) (a : Offer) : Prop where
  placed : Placed slow a.1
  jumps : Charged slow a.2

theorem tender {slow a} (h : Valid slow a) : Tender slow a :=
  ⟨⟨⟨h.yi, h.yi_le⟩, h.width, h.width_le⟩, ⟨h.psi, h.flux, h.jump⟩⟩

variable [Wind]

/-- Given prescribed jumps `a.2`, iterate to remove the delivery error. -/
def updateCharge (a : Offer) (q : Charge) := a.2 - error a.1 q

/-- The recentered charge (limit starting from zero). -/
def recenter (a) := boxLimit (updateCharge a)

/-- Recenter, then read off the inner traces. -/
def result (a : Offer) := returnPair a.1.1 (recenter a)

variable [Room]

/-- Existence, analytic dependence and attraction (giving uniqueness):
for the error gain condition use `error_size`. -/
theorem solve_box (slow) :
    RigOn recenter {a | Tender slow a} ∧
    ∀ a, Tender slow a →
      Charged slow (recenter a) ∧
      updateCharge a (recenter a) = recenter a ∧
      ∀ q, Charged slow q →
        Tendsto (fun n => (updateCharge a)^[n] q) atTop (𝓝 (recenter a)) := by
  obtain ⟨d, hd⟩ := NormSurj.exists_eq (K := 𝓡) gain_pos
  have b := charge_box slow
  refine b.boxLimit_general (s := {a | Tender slow a})
    updateCharge ?_ (hd.trans_lt gain_lt) ?_ ?_
  · intro p hp hm
    exact hp.fst.snd.sub (error_disc hp.snd (fun z hz => (hm z hz).2) hp.fst.fst
      (fun z hz => ((hm z hz).1 : Tender slow _).placed))
  · intro a ha q hq
    change Tender slow a at ha
    change Charged slow q at hq
    exact b.sub ha.jumps (hq.charged_error ha.placed)
  · intro a ha q hq
    change Tender slow a at ha
    have hne : d ≠ 0 := norm_pos_iff.mp (hd.symm ▸ gain_pos)
    have k {v} (hv : Charged slow v) : error a.1 v ∈ d • chargeBox slow :=
      small_charge hne (hv.error_psi ha.placed) (hv.error_normal ha.placed)
        (hd.symm ▸ hv.error_size ha.placed)
    rw [updateCharge, updateCharge, sub_sub_sub_cancel_left]
    exact (b.scale d).sub (k b.zero) (k hq)

theorem recenter_rig (slow) : RigOn recenter {a | Tender slow a} :=
  (solve_box slow).1

namespace Tender
variable {slow a} (h : Tender slow a)
include h

theorem charged : Charged slow (recenter a) := ((solve_box slow).2 a h).1

theorem fixed : a.2 - error a.1 (recenter a) = recenter a :=
  ((solve_box slow).2 a h).2.1

theorem delivered_eq : delivered a.1 (recenter a) = a.2 := by
  have e := h.fixed
  rwa [error, sub_sub_eq_add_sub, add_sub_right_comm, add_eq_right,
    sub_eq_zero, eq_comm] at e

theorem unique {q} (hq : Charged slow q) (e : delivered a.1 q = a.2) :
    recenter a = q := by
  have t := ((solve_box slow).2 a h).2.2 q hq
  have f : updateCharge a q = q := by rw [updateCharge, error, e, sub_sub_cancel]
  simp only [Function.iterate_fixed f] at t
  exact tendsto_nhds_unique t tendsto_const_nhds

theorem small_result : InnerSmall (result a) fee := h.charged.inner_pair h.placed.left

end Tender

/-- Nominal extra smallness passes to the charge a posteriori. -/
theorem nominal {slow a} (hv : Valid slow a) : Extra (recenter a) := by
  intro p hp
  have h := tender hv
  rw [← h.fixed, Prod.snd_sub, TrigonometricField.sub_apply]
  trop [hv.flux_le p hp, h.charged.error_flux h.placed hp,
    Room.r_upper p, MovingLoop.weight_pos p]

theorem inner_rig (slow) :
    RigOn (fun a => draw .inner (recenter a) a.1.1) {a | Tender slow a} := by
  intro a hd ha
  change ∀ z, ‖z‖ < 1 → Tender slow (a z) at ha
  exact draw_disc (recenter_rig slow hd ha) (fun z hz => (ha z hz).charged)
    hd.fst.fst (fun z hz => (ha z hz).placed.left) .inner

theorem result_rig (slow) : RigOn result {a | Tender slow a} :=
  ((inner_rig slow).fst.cmap stride).prodMk (inner_rig slow).snd

/-- Fixed positions: apply Schwarz to the already-recentered result.
Here we need prior boundedness of the inner traces, i.e.
`Tender.small_result` ultimately from `inner_pair`: this in turn
used `inner_flux`, the special bore-side gain on inner normal velocity at
the reference surface further propagated to the inner bank. -/
theorem same_compare {slow s} (hs : Placed slow s)
    {q v} (hq : Charged slow q) (hv : Charged slow v)
    {m} (hm : JumpSmall (q - v) m) :
    InnerSmall (result (s, q) - result (s, v)) m :=
  box_compare (f := fun d => result (s, d))
    (fun _ hd h => result_rig slow ((Disc.const s).prodMk hd)
      (fun z hz => ⟨hs, h z hz⟩))
    (fun d hd => (show Tender slow (s, d) from ⟨hs, hd⟩).small_result)
    hq hv hm

/-- Comparison with position change as well. -/
theorem result_compare {slow a b} (ha : Valid slow a) (hb : Valid slow b)
    (e : a.1.1 = b.1.1) {m}
    (hw : ∀ p ∈ skin.dom, ‖a.1.2 p - b.1.2 p‖ ≤ weight p * m)
    (hj : JumpSmall (a.2 - b.2) m) :
    InnerSmall (result a - result b) (scalePowerNorm 0.01 * m) := by
  have h := tender ha
  have k := tender hb
  -- Transfer b's solution to a's geometry, with data cost controlled
  -- by `delivered_close`. Only the outer bank moves.
  let d := delivered a.1 (recenter b)
  have hd := k.charged.charged_delivered h.placed
  have t : Tender slow (a.1, d) := ⟨h.placed, hd⟩
  have er : result (a.1, d) = result b := by
    rw [result, t.unique k.charged rfl]
    exact congrArg (fun y => returnPair y (recenter b)) e
  rw [← er]
  refine same_compare h.placed h.jumps hd ?_
  have k' := k.charged.delivered_close k.placed (nominal hb) h.placed e.symm hj.nonneg
    (fun p hp => (norm_sub_rev ..).trans_le (hw p hp))
  rw [k.delivered_eq] at k'
  simpa using (hj.mono (by trop [hj.nonneg])).add k'

/-! ## Realize the solver interfaces -/

local instance solver : BankJump where
  respond := result
  potential a := (draw .inner (recenter a) a.1.1).1

local instance source : Reference where
  site a := lake (recenter a)

theorem bank_good : BankGood where
  reply hv := by
    have h := tender hv
    have hp := h.charged.plays_phi h.placed.left .inner
    exact ⟨hp.clean, hp.clean.stride, (h.charged.plays_vol h.placed.left .inner).clean,
      h.charged.draw_bound h.placed.left .inner, h.small_result, rfl⟩
  respond_rig slow := (result_rig slow).mono (fun _ => tender)
  potential_rig slow := (inner_rig slow).fst.mono (fun _ => tender)
  compare ha hb e hw hj := result_compare ha hb e hw hj

theorem matches_solution {slow a} (h : Tender slow a)
    {t} (ht : t ∈ hours.dom) : Matches (site a t) a t := by
  have e : draw .inner (recenter a) (bank a .inner) + a.2 =
      draw .outer (recenter a) (bank a .outer) := by
    rw [← h.delivered_eq]
    exact add_sub_cancel _ _
  refine h.charged.matches_draw a ?_ ht
  rintro (_|_)
  · exact ⟨h.placed.left, rfl, rfl, rfl⟩
  · rw [← e, Prod.fst_add, map_add]
    exact ⟨h.placed.right, rfl, rfl, rfl⟩

theorem tight_solution {slow a} (h : Tender slow a)
    {t} (ht : t ∈ hours.dom) (hs : Strong a t) :
    Tight t (signal (recenter a) t) := by
  intro x
  refine (norm_cre_le _).trans ?_
  change ‖(recenter a).2 (t, x)‖ ≤ _
  rw [← h.fixed, Prod.snd_sub, TrigonometricField.sub_apply]
  have hp : (t, x) ∈ skin.dom := mem_skin.mpr ht
  trop [hs x, h.charged.error_flux h.placed hp,
    MovingLoop.weight_pos (t, x), MovingLoop.weight_le (t, x)]

theorem solution_joint (w : Window) {a : 𝓡 → Offer} {B}
    (hd : w.Test a)
    (hv : ∀ z ∈ w.ball, Valid w.slow (a z))
    (hb : B ⊆ w.batch.base) : Joint w.slow w.R B (family a) := by
  have h : w.Test (fun z => recenter (a z)) :=
    recenter_rig w.slow hd (fun z hz => tender (hv (w.c * z) (by
      change ‖_‖ < _
      trop [w.eq, w.pos, w.le, hz])))
  have hs z hz := (tender (hv z hz)).charged
  exact batch_joint (w.raw h hs)
    (fun _ => w.funded h hs (fun z hz => nominal (hv z hz))) hb

theorem solution_unit {slow} {a : 𝓡 → Offer} (hd : Disc a)
    (hv : ∀ z, ‖z‖ < 1 → Valid slow (a z)) :
    Joint slow 1 (alone slow).base (family a) :=
  solution_joint (standard slow) (by simpa [Window.Test, standard]) hv subset_rfl

theorem recenter_solution : RefGood where
  bank := bank_good
  match_bank hv ht := matches_solution (tender hv) ht
  gentle hv ht hs := (tender hv).charged.lake_gentle (nominal hv) ht
    (tight_solution (tender hv) ht hs)
  spins {slow} _ _ hv ht := (tender hv).charged.raw.spins ((standard slow).anchor ht)
  joint {R c a slow _} hr hc hd hv hb :=
    solution_joint ⟨slow, c, R, hr, _, rfl, hc.le⟩ hd hv fun _ h =>
      ⟨(hb h).1, lt_of_le_of_lt (hb h).2 hc⟩
  rig slow {t x} ht hx := by
    intro a hd hv
    exact (disc_of_joint slow (solution_unit hd hv) ht).1 hx
  branch_rig slow i {t x} ht hx := by
    intro a hd hv
    exact (disc_of_joint slow (solution_unit hd hv) ht).2 i hx

end HarmonicTransfer.Cavity

/-!
## Steps: charging vacuum
-/

namespace HarmonicTransfer.Cavity
open Analysis.AsymptoticField Filter LayerCharging MovingLoop

public theorem solve :
    WStep (Room FarApart)
      (BankJump Reference : RefGood) := by
  filter_upwards with _
  intros
  exact ⟨solver, source, recenter_solution⟩

public theorem bank_step : WStep (RefGood) (: BankGood) := by
  filter_upwards with _
  intros
  exact RefGood.bank

end HarmonicTransfer.Cavity

end

end OAI.MathematicalPhysics.NavierStokes
