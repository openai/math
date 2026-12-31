module

public import OAI.Analysis.Harmonic.SolidHarmonic.NearlyInternalCalculus
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TwoRegionControl.Rule
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Asymptotic.CW.Patch.Statement
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TwoRegionControl.MovingLoop
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TwoRegionControl.Active
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TwoRegionControl.Workshop
import OAI.Analysis.AsymptoticField.MatrixCD
import OAI.Analysis.AsymptoticField.Tropical.NormRules

/-!
# Inputs to a patch solve

All ingredients in patch coordinates, and sending the patch pulse back.
Used both to upgrade a sequence and to reset after the sweep.

`tau` is the smallness parameter for patching (input target displacement
for a patch steer bounded by the square).
-/

open OAI.Analysis AsymptoticField.AnalyticDisc AsymptoticField.Flow
open AsymptoticField.SeparatedParameters Harmonic.SolidHarmonic
open scoped NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.TwoRegionControl

open AsymptoticField Program Set Function
open scoped FastCol FastVJet

variable [Scale] [p : Params]

/-- Spatial radius and phase times to play a patch, in side coordinates. -/
structure Scene (a z r : 𝓡) : Prop where
  rlo : (e 194)⁻¹ ≤ ‖r‖
  rhi : ‖r‖ ≤ wi 0.005
  lt : a < z
  time : Icc a z ⊆ swTime
  len : (e 184)⁻¹ ≤ ‖z - a‖

namespace Scene

open Asymptotic.CW

abbrev tau := (e 192)⁻¹

section
variable (a z r : 𝓡)

/-- Velocity from side units (actual time) to patch coordinates (unit time). -/
def toPatch (b : Wind) : Wind :=
  fun t x => ((z - a) / r) • b (tick a z t) (r • x)

/-- Pulse coefficients in the reverse direction. -/
def out : Coef 2 →L[𝓡] Coef 2 :=
  (r / (z - a)) • VJet.cscale r⁻¹

def push (c : Wave 2) : Wave 2 :=
  fun t => out a z r (c (untick a z t))

end

/-! ## Background to patch -/

section
omit p
variable {x : AsymptoticVector3} {r : 𝓡} {f : AsymptoticVector3 → AsymptoticVector3}

open Workshop in
lemma cjet_zoom {R Q A : ℝ} (hq : 0 ≤ Q) (h : ‖r‖ * Q ≤ R)
    (hf : JetBound (Metric.closedBall 0 R) f (r • x) A) (m : 𝓡) :
    JetBound (Metric.closedBall 0 Q) (fun y => m • f (r • y)) x (‖m‖ * A) :=
  (JetBound.const m).smul (hf.comp (ball_map (((CJetOffset.id_closedBall x hq).const_smul r).mono h)))

end

variable {a z r : 𝓡}

lemma unit (h : Scene a z r) : ‖r‖ < 1 := by trop [h.rhi, lin% p.S_pos 1040]

lemma rn (h : Scene a z r) : r ≠ 0 := norm_pos_iff.mp (by trop [h.rlo])

lemma tmap (h : Scene a z r) {t} (ht : t ∈ Patch.I) :
    tick a z t ∈ swTime := h.time (tick_mem h.lt.le ht)

lemma smap (h : Scene a z r) {x} (hx : x ∈ Patch.E) : r • x ∈ swBall :=
  mem_ball_zero_iff.mpr (by trop [h.unit, mem_closedBall_zero_iff.mp hx])

lemma short (h : Scene a z r) : ‖z - a‖ ≤ 1 := by
  have hl := (h.time (left_mem_Icc.mpr h.lt.le)).1
  have hr := (h.time (right_mem_Icc.mpr h.lt.le)).2
  have ha := (enter_pos.trans watch.enter_turn).le.trans hl
  rw [← norm_one (α := 𝓡)]
  exact AsymptoticField.norm_mono (sub_nonneg.mpr h.lt.le)
    ((sub_le_self _ ha).trans (hr.trans watch.back_one.le))

lemma background [FarApart] (h : Scene a z r) {b} (hb : Breeze b) :
    Patch.Background (toPatch a z r b) tau where
  spec t ht := by
    have hr := h.tmap ht
    refine ⟨?_, fun x hx => ?_, fun x hx => ?_⟩
    · unfold toPatch
      exact (RegularOn.const _).smul ((hb.reg _ hr).comp (by fun_prop) (fun _ => h.smap))
    · exact (cjet_zoom zero_le_one (by trop [h.unit])
        (hb.jet _ hr _ (h.smap hx)) ((z - a) / r)).mono (by trop [h.rlo, h.short])
    · unfold toPatch
      rw [← trace_jacobianWithin, jacobianWithin_smul_left,
        jacobianWithin_comp_smul, Matrix.trace_smul,
        Matrix.trace_smul, trace_jacobianWithin, hb.div _ hr _ (h.smap hx), smul_zero, smul_zero]
  ni := (NearlyInternalOn.const _).smul (hb.ni.comp (S := Patch.I ×ˢ Patch.E)
    (f := fun q => (tick a z q.1, r • q.2)) (by unfold tick; fun_prop)
    (fun _ hq => ⟨h.tmap hq.1, h.smap hq.2⟩))

lemma background_lip (h : Scene a z r) {b b' A} (hb : BreezeDist b b' A)
    {t} (ht : t ∈ Patch.I) {x} (hx : x ∈ Patch.E) :
    ‖toPatch a z r b t x - toPatch a z r b' t x‖ ≤ e 194 * A := by
  rw [toPatch, toPatch, ← smul_sub]
  trop [hb _ (h.tmap ht) _ (h.smap hx), h.short, h.rlo]

lemma background_disc (h : Scene a z r) {b} (hb : BreezeDisc b) :
    ∀ t ∈ Patch.I, ∀ x ∈ Patch.E, Disc (fun v => toPatch a z r (b v) t x) := by
  intro t ht x hx
  exact (Disc.const _).smul (hb _ (h.tmap ht) _ (h.smap hx))

/-! ## Patch control back out -/

lemma out_cost [FarApart] [HarmColShift] (h : Scene a z r) :
    ‖out a z r‖ ≤ e 183 := by
  unfold out
  trop [VJet.norm_cscale_le 2 r⁻¹, h.rlo, h.unit, h.len]

lemma push_lip [FarApart] [HarmColShift] (h : Scene a z r)
    {c c' : Wave 2} {A} (hd : ∀ t, ‖c t - c' t‖ ≤ A) (t) :
    ‖push a z r c t - push a z r c' t‖ ≤ e 183 * A := by
  rw [push, push, ← ContinuousLinearMap.map_sub]
  trop [h.out_cost, hd (untick a z t)]

omit p in
lemma push_disc {c : 𝓡 → Wave 2} (hd : ∀ t, Disc (fun v => c v t)) (t) :
    Disc (fun v => push a z r (c v) t) :=
  (Disc.const (out a z r)).clm_apply (hd _)

open Workshop in
/-- Transfer a degree-two patch or kick pulse to a slot window. -/
lemma retime [FarApart] {P : Coef 2 →L[𝓡] Coef 2} (hp : ‖P‖ ≤ e 183)
    (hlt : a < z) (hd : (e 184)⁻¹ ≤ ‖z - a‖) {c : Wave 2} {N L}
    (hc : Active 0 1 c N) (hN : 0 < N) (hl : e 183 * N ≤ L) :
    Active a z (fun t => P (c (untick a z t))) L where
  reg := (hc.reg.after (regular_untick a z)).clm P
  jet t := by
    have time : CJetOffset (Metric.closedBall 0 L⁻¹) (untick a z) t N⁻¹ :=
      (((CJetOffset.id_closedBall t (by trop [hl, hN])).sub_const a).div_const (z - a)).mono
        (by trop [hl, hN, hd])
    exact (((hc.jet _).comp (ball_map time)).clm P).mono (by trop [hp, hN, hl])
  supp {t} ht := by
    obtain ⟨hl, hr⟩ := hc.supp (fun hz => ht (by rw [hz, map_zero]))
    exact ⟨by simpa only [tick_zero, tick_untick hlt] using strictMono_tick hlt hl,
      by simpa only [tick_one, tick_untick hlt] using strictMono_tick hlt hr⟩

lemma active [FarApart] [HarmColShift] (h : Scene a z r)
    {c : Patch.Pulse} {N L} (hc : Active 0 1 c N) (hN : 0 < N) (hl : e 183 * N ≤ L) :
    Active a z (push a z r c) L := retime h.out_cost h.lt h.len hc hN hl

/-! ## Leak and dynamics

Leak as seen in patch coordinates, due to a patch control
(by push, interpolation, and reading the side residual in patch coordinates).
There is no simultaneous main pulse. On this model we get actual velocities
exactly. Thus trajectories for patch dynamics transfer.
-/

section
omit p
open VJet (ceval)

variable [HarmCol]

def leakOf {d} (L : Coef 2 →L[𝓡] Coef d) : Patch.Leak where
  toFun w := VJet.ceval (L w)
  map_add' x y := funext fun _ => by
    rw [ContinuousLinearMap.map_add, VJet.ceval_add]; rfl
  map_smul' a x := funext fun _ => by
    rw [ContinuousLinearMap.map_smul, VJet.ceval_smul]; rfl

lemma good_leakOf {d} {L : Coef 2 →L[𝓡] Coef d} {s : ℝ} (hp : 0 < s) (hs : s < 1)
    (hL : ‖L‖ ≤ s ^ 2) : Patch.Good (leakOf L) s where
  pos := hp
  small := hs
  spec w := by
    refine ⟨?_, fun x hx => ?_, fun _ _ => VJet.cdiv_ceval (L w) _⟩
    · exact (VJet.regular_ceval d).comp
        (f := fun x => (L w, x)) (by fun_prop) (mapsTo_univ ..)
    · have hw := (L.le_opNorm w).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg w))
      exact ((VJet.cjet_ceval_unit (L w) (mem_closedBall_zero_iff.mp hx)).mono hw).mono_set
        (fun _ hy => mem_closedBall_zero_iff.mp hy)
  ni := ((VJet.regular_ceval d).comp
    (f := fun x : Coef 2 × AsymptoticVector3 => (L x.1, x.2)) (by fun_prop) (mapsTo_univ ..)).ni

end

section
variable [Capacity]
variable (a z r) (i : Interp)

/-- From patch pulse to jet of leakage velocity in patch coordinates. -/
def errL : Coef 2 →L[𝓡] Coef degree :=
  ((z - a) / r) • (i.leak r).comp
    ((ContinuousLinearMap.inr 𝓡 _ _).comp (out a z r))

variable [HarmCol]

abbrev err := leakOf (errL a z r i)

variable {a z r} [HarmColShift]

lemma good [FarApart] (h : Scene a z r) :
    Patch.Good (err a z r i) tau := by
  refine good_leakOf (by trop []) (by trop [])
    (ContinuousLinearMap.opNorm_le_bound _ (sq_nonneg _) ?_)
  intro w
  change ‖((z - a) / r) • i.leak r (0, out a z r w)‖ ≤ _
  trop [h.out_cost, i.leak_cost h.rhi, h.rlo, h.short]

lemma velocity (h : Scene a z r) (c : Wave 2) (b : Wind) (t x) :
    Patch.velocity (err a z r i) (toPatch a z r b) c t x =
      toPatch a z r (i.velocity 0 (push a z r c) b) t x := by
  change VJet.ceval (c t) x +
      VJet.ceval (((z - a) / r) • i.leak r (0, out a z r (c t))) x + _ =
    ((z - a) / r) • (sideVel (i.blend (0, push a z r c (tick a z t))) (r • x) + _)
  rw [VJet.ceval_smul, push, untick_tick h.lt, i.side, smul_add, smul_add]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ rfl) rfl
  change VJet.ceval (c t) x =
    ((z - a) / r) • VJet.ceval ((r / (z - a)) • VJet.cscale r⁻¹ (c t)) (r • x)
  rw [VJet.ceval_smul, VJet.ceval_cscale, inv_smul_smul₀ h.rn, ← inv_div,
    inv_smul_smul₀ (div_ne_zero h.rn (sub_ne_zero.mpr h.lt.ne'))]

lemma traj (h : Scene a z r) {c b y J}
    (hy : CTraj (Patch.velocity (err a z r i) (toPatch a z r b) c) y J) :
    CTraj (fun t x => (z - a) • i.velocity 0 (push a z r c) b (tick a z t) x)
      (fun t => r • y t) J where
  ni := (NearlyInternalOn.const _).smul hy.ni
  deriv t ht := by
    have hd := (hy.deriv t ht).const_smul r
    rw [velocity _ h, toPatch, smul_smul, mul_div_cancel₀ _ h.rn] at hd
    exact hd

end

end Scene
end HarmonicTransfer.TwoRegionControl
end

end OAI.MathematicalPhysics.NavierStokes
