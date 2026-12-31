module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamBounds

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sat.CalcAttain -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewAccess -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewFog -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FifthCarrierRules -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthFarCharges -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthFarSceneOK -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Purify.Result -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Purification.FifthPurifySource

-- internal

/-!
# Applying purification (Far.2)

A kernel displacement splits on the past (theorem `purify`).

* Push the past equation to an internal time by saturation, using
  some spare spatial collar.
* Set up the one-scale theorem (`Casing`, `Source`).
* Apply the result, enforcing bounds beyond the past too by cutoff,
  then finish by the real symmetry and separation of low mode.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false
noncomputable section

open scoped Tactic.Generic

open ER

-- begin internal

namespace Purification
open scoped Price Sat.Tactic
open scoped Accelerate FastAdditive
open Far Purify Topology

variable [Epoch] {T : ℋ ℝ} {u : ℋ TenF}

/-! ## Truncate the past, then cut off the result -/

def Late (T : ℋ ℝ) := ∀ t : ℋ ℝ, K.Past t → Ev (t ≤ T - 5)

lemma truncate {v : ℋ TenF} (h : collar.past.Null v) :
    ∃ T : ℋ ℝ, Late T ∧ ∀ x : ℋ (X 4), (reach T).has x → K.Negl (v x) := by
  let P (T : ℋ ℝ) := ∀ x : ℋ (X 4), Ev (x ∈ box T 1) → K.Negl (v x)
  have hp : Sat P := by unfold P box; sati
  have he (e : ℝ) (he : 0 < e) : P (-e * Real.log K.val) := by
    intro x hx b
    have hb : collar.past.bare.Bd b v := h.bd b
    exact hb.bare_val x ⟨(reach_sub x hx).1, -e, neg_neg_of_pos he,
      hx.mono fun h => by simpa only [sub_add_cancel] using h.2⟩
  obtain ⟨T, hp, hT⟩ := hp.compact_eps (Q := fun e T => Ev (-e * Real.log K.val ≤ T))
    (by intro; sati)
    (fun _ _ he _ h => h.mono fun h =>
      (mul_le_mul_of_nonneg_right (neg_le_neg he) (Real.log_nonneg K.one_lt.le)).trans h)
    (fun e h => ⟨_, he e h, Ev.all le_rfl⟩)
  refine ⟨T, fun t ht => ?_, hp⟩
  obtain ⟨c, hc, h⟩ := ht.of_le_add (b := 5) (Ev.all le_rfl)
  evt [h, hT _ (neg_pos.mpr hc)] with h hT
  exact le_sub_iff_add_le.mpr (h.trans (by simpa only [neg_neg] using hT))

def trim [Cur] (t : ℝ) (x : X 4) : ℂ :=
  fog {y | y 0 ≤ t - 5} 1 x

lemma inside {x : ℋ (X 4)} (hx : (workV 20).has x) (ht : Ev (x 0 ≤ T - 1)) :
    ((frame T u).view .fine).has x := by
  refine ⟨0, by norm_num [limit], ?_⟩
  change Ev (x ∈ work 20) at hx
  evt [hx, ht]
  simpa only [box, level, zero_mul, add_zero, Set.mem_ofPred] using And.intro hx ht

lemma trim_zero {x : ℋ (X 4)} (hx : (workV 20).has x)
    (hn : ¬ ((frame T u).view .fine).has x) : Ev (trim T =ᶠ[𝓝 x] 0) := by
  have ht : ¬ Ev (x 0 ≤ T - 1) := fun h => hn (inside hx h)
  evt [Ev.not_iff.mpr ht] with ht
  have he : fog {y | y 0 ≤ T - 5} 1 =ᶠ[𝓝 x] 0 := by
    refine fog_eventually_zero zero_lt_one (fun y hy => ?_)
    change y 0 ≤ _ at hy
    rw [dist_eq_norm]
    have hr : x 0 - y 0 ≤ ‖x-y‖ := (le_abs_self _).trans (norm_le_pi_norm (x-y) 0)
    price! only [hy, ht, hr]
  exact he.mono fun _ h => (congrArg Complex.ofReal h).trans Complex.ofReal_zero

def Splits (u : ℋ TenF) :=
  ∃ (w : ℋ Entry) (a : ℝ), (workV 20).Env carrier 0.05 a w ∧
    (workV 20).past.Null (toC u - carrier.realize w)

lemma trimmed (ht : Late T) (h : (frame T u).Clear) : Splits u := by
  obtain ⟨v, a, hv, he⟩ := h
  let d := (frame T u).view .fine
  change d.Env carrier _ _ _ at hv
  have hb : d.Band 0 0.05 0 (trim T) :=
    ((fog_band (Ev.all zero_lt_one)
      ((K.const_mag one_ne_zero).lo.mono (by norm_num)) _).complex).restrict
      fun x _ => ⟨trivial, .refl⟩
  let w : ℋ Entry := fun q x => trim T x • v q x
  have hw : d.Env carrier 0.05 (0+a) w :=
    hv.smul_field hb (View.SubMul.left (d := d))
  have hz (x : ℋ (X 4)) (hx : (workV 20).has x) (hn : ¬ d.has x) (q : ℋ Charge) :
      Ev (w q =ᶠ[𝓝 x] 0) :=
    (trim_zero hx hn).mono fun h => h.mono fun _ h => by simp only [w, h, Pi.zero_apply, zero_smul]
  refine ⟨w, 0+a, ⟨?_, ?_⟩, ?_⟩
  · intro q hq n x hx
    by_cases h : d.has x
    · exact hw.band q hq n x h
    · exact Gauge.Sym.zero.congr (hz x hx h q)
  · rintro q hq n b x ⟨hx, hf⟩
    by_cases h : d.has x
    · exact hw.support q hq n b x ⟨h, hf⟩
    · exact Gauge.Sym.zero.congr (hz x hx h q)
  · change d.Null (toC u - carrier.realize v) at he
    have sub : (workV 20).past.Sub d := fun x h =>
      ⟨inside h.1 ((ht _ h.2).mono fun h => h.trans (by price only)), .refl⟩
    refine (he.restrict sub).germ fun x hx => ?_
    evt [ht _ hx.2] with hx
    have he : fog {y | y 0 ≤ T - 5} 1 =ᶠ[𝓝 x] 1 :=
      fog_eventually_one zero_lt_one (y := x) hx (by simp)
    filter_upwards [he] with y hy
    have h1 : trim T y = 1 := (congrArg Complex.ofReal hy).trans Complex.ofReal_one
    simp only [Pi.sub_apply, Carrier.realize, w, h1, one_smul]

/-! ## Symmetrize and separate -/

omit [Epoch] in
lemma take_real (r : ℝ) (total low : ℂ) :
    2⁻¹ * ((r - total) + star (r - total)) =
    ((r - low.re : ℝ) : ℂ) - 2⁻¹ * ((total - low) + star (total - low)) := by
  simp only [star_sub, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_sub]
  rw [Complex.re_eq_add_conj]
  ring

/-- Enforce exact symmetry and separate off the low mode. -/
lemma finish (hc : (workV 20).CarrierOK carrier eps0) (h : Splits u) :
    ∃ (v : ℋ TenF) (w : ℋ Entry) (B : ℝ),
      (workV 20).Band 0 0.05 B v ∧
      (workV 20).Env carrier 0.05 B w ∧
      Ev (w .lf = 0 ∧ w.flip = w) ∧
      (workV 20).past.Null (toC (u - v) - carrier.realize w) := by
  obtain ⟨z, a, hz, he⟩ := h
  let v : ℋ TenF := unC (z .lf)
  let y : ℋ Entry := z - carrier.pure (z .lf)
  let w : ℋ Entry := (2:ℂ)⁻¹ • (y + carrier.rev y)
  have hb : (workV 20).Band 0 0.05 a (z .lf) := hz.band _ hc.low_mem
  have hy : (workV 20).Env carrier 0.05 a y := hz.sub (.pure hc hb)
  have hw : (workV 20).Env carrier 0.05 (0+a) w :=
    (hy.add (hy.rev hc)).smul (K.const_bd _)
  rw [zero_add] at hw
  refine ⟨v, w, a, .pi (fun i => (hb.eval i).re), hw, ?_, ?_⟩
  · evt []
    constructor
    · change (2:ℂ)⁻¹ • (y .lf + star (y .lf)) = 0
      have h0 : y .lf = 0 := sub_eq_zero.mpr (carrier.pure_lf _).symm
      rw [h0, star_zero, add_zero, smul_zero]
    · funext q
      change star ((2:ℂ)⁻¹ • (y q.flip + star (y q.flip.flip))) =
        (2:ℂ)⁻¹ • (y q + star (y q.flip))
      rw [Charge.flip_flip, star_smul, star_add, star_star, star_inv₀, star_ofNat, add_comm]
  · refine ((he.add he.star).const_smul ⟨_, K.const_bd (2:ℂ)⁻¹⟩).congr ?_
    evt [hc.realize_rev y, hc.realize_pure (z .lf)] with hr hp
    unfold w
    rw [Carrier.realize_smul, Carrier.realize_add, hr]
    unfold y
    rw [Carrier.realize_sub, hp]
    funext x i
    exact take_real (u x i) (carrier.realize z x i) (z .lf x i)

end Purification

open Purification

-- end internal

/-- A kernel displacement, even if given only at an extremely coarse cap,
splits into low part plus modulated carrier envelopes, on the past.
We may take the envelope bounds on the full axis. -/
public theorem purify : Usually (
    ∀ G : ℋ TenF,
    (workV 25).Band 0 1 (-0.9 * b) (G - gStar) →
    ∀ (z : ℋ Entry) (C : ℝ),
    (workV 25).Env carrier eps0 C z →
    (workV 25).Null (toC (G - g0) - carrier.realize z) →
    let d := workV (20 + K.val ^ (-0.0005 : ℝ))
    ∀ u : ℋ TenF,
    d.Cap (Epoch.big 500000) u → d.past.Null (law.linF G u) →
    ∃ (v : ℋ TenF) (w : ℋ Entry) (B : ℝ),
      (workV 20).Band 0 0.05 B v ∧
      (workV 20).Env carrier 0.05 B w ∧
      Ev (w .lf = 0 ∧ w.flip = w) ∧
      (workV 20).past.Null (toC (u - v) - carrier.realize w)) := /-impl-/ by
  generic ep =>
    intro G hG z C hz he _ u hu hv
    obtain ⟨T, ht, hT⟩ := truncate hv
    have h : Trial T G u := ⟨hG, ⟨z, C, hz, he⟩, hu, hT⟩
    exact finish ((demand% carrierOK) _)
      (trimmed ht ((frame T u).clear ((demand% sound) _ _ _ h)))

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
