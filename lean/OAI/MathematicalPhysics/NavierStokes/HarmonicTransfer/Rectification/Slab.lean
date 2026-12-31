module

public import OAI.Analysis.AsymptoticField.TwoSidedCutoffs
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.RectificationTone
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MacroBasic
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Rate
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FldBasic

/-!
# Rates of envelopes on the slab

Time-only fields, tones, and cuts at the axial scales in use
(e.g., `W` and `L`). We can promote envelopes at appropriate
rates and support to macro wave packets: `WithRates.tone`.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Rectification

open Analysis.AsymptoticField Packet HarmonicTransfer.Frame
open scoped FastPack

variable [Scale]

variable {w : Width} {f g : TrigonometricField slab} {r : ℝ}

/-! ## Rates for tone envelopes on slab -/

abbrev TR (w : Width) (f : TrigonometricField slab) :=
  f.Rate et (fun _ => w.tRate)

abbrev ZR (r : ℝ) (f : TrigonometricField slab) :=
  f.Rate ez (fun _ => r)

abbrev ZActual (f : TrigonometricField slab) :=
  f.Rate ez (fun x => eRate .narrow x.1 x.2)

/-- Envelope rates; we keep the *narrow* axial rate even
when painting in the wide class. -/
structure WithRates (w : Width) (f : TrigonometricField slab) : Prop where
  t : TR w f
  z : ZActual f

lemma rate_smul {v ρ} (h : TrigonometricField.Rate v ρ f)
    (c : 𝓡) : TrigonometricField.Rate v ρ (c • f) := by
  rw [← IsScalarTower.algebraMap_smul (R := 𝓡) (A := 𝓒)]
  exact h.smul _

lemma TR.widen (h : TR .narrow f) (w) : TR w f :=
  h.mono (fun _ _ => (Width.tRate_pos _).le) (fun _ _ => w.sig_le_tRate)

lemma ZR.relax (h : ZR r f) (hr : 0 ≤ r) {s} (hs : r ≤ s) : ZR s f :=
  h.mono (fun _ _ => hr) (fun _ _ => hs)

lemma TR.dt (h : TR w f) : ‖TrigonometricField.dt f‖ ≤ ‖f‖ * w.tRate :=
  TrigonometricField.norm_le fun _ hx => (h.rateAt (Panel.rate_tRate w) hx).pd.val

lemma ZR.dz (h : ZR r f) (hr : 0 < r) : ‖TrigonometricField.dz f‖ ≤ ‖f‖ * r :=
  TrigonometricField.norm_le fun _ hx => (h.rateAt (Panel.rate_z hr) hx).pd.val

lemma ZR.actualWidth (h : ZR r f) (hr : 0 ≤ r)
    (hs : ∀ x ∈ slab.dom, f x ≠ 0 → r ≤ eRate w x.1 x.2) :
    f.Rate ez (fun x => eRate w x.1 x.2) := by
  obtain ⟨a, h⟩ := h
  refine ⟨a, ?_⟩
  rintro ⟨s, z⟩ hx
  by_cases hle : r ≤ eRate w s z
  · exact (h _ hx).mono hr hle le_rfl
  -- zero on a line neighborhood
  apply (TrigonometricField.rateAt_right_iff_cjet (eRate_pos w s z) hx).mpr
  apply ((JetBound.const 0).mono (norm_zero.trans_le (h _ hx).nonneg)).congr
  filter_upwards [Metric.ball_mem_nhds z zero_lt_one] with y hy
  rw [Metric.mem_ball, dist_eq_norm] at hy
  by_contra hn
  have he := hs (s, y) ⟨hx.1, trivial⟩ hn
  change r ≤ eRate w s y at he
  rw [eRate, (ZNear.of_one (w := w) hy.le).rate] at he
  exact hle he

lemma ZR.actual (h : ZR r f) (hr : 0 ≤ r)
    (hs : ∀ x ∈ slab.dom, f x ≠ 0 → r ≤ eRate .narrow x.1 x.2) :
    ZActual f :=
  h.actualWidth hr hs

lemma WithRates.add (hf : WithRates w f) (hg : WithRates w g) : WithRates w (f + g) :=
  ⟨hf.t.add hg.t, hf.z.add hg.z⟩

lemma WithRates.mul (hf : WithRates w f) (hg : WithRates w g) : WithRates w (f * g) :=
  ⟨hf.t.mul hg.t, hf.z.mul hg.z⟩

lemma WithRates.smul (hf : WithRates w f) (c : 𝓡) : WithRates w (c • f) :=
  ⟨rate_smul hf.t c, rate_smul hf.z c⟩

/-! ### Time-only functions -/

variable {u : TrigonometricField timeTile}

lemma star_fst (u : TrigonometricField timeTile) :
    star (TrigonometricField.fst u : TrigonometricField slab) = TrigonometricField.fst (star u) := rfl

lemma dz_fst (u : TrigonometricField timeTile) : TrigonometricField.dz
    (TrigonometricField.fst u : TrigonometricField slab) = 0 :=
  TrigonometricField.pd_fst_eq_zero u rfl

lemma rate_t_fst (h : u.Rate 1 (fun _ => r)) :
    (TrigonometricField.fst u : TrigonometricField slab).Rate et (fun _ => r) :=
  h.fst

lemma ZR.fst (u : TrigonometricField timeTile) (hr : 0 ≤ r) : ZR r (TrigonometricField.fst u) :=
  TrigonometricField.Rate.of_pd_eq_zero (fun _ _ => hr) (dz_fst u)

lemma WithRates.fst (h : u.Rate 1 (fun _ => w.tRate)) : WithRates w (TrigonometricField.fst u) :=
  ⟨rate_t_fst h, TrigonometricField.Rate.of_pd_eq_zero (fun _ _ => (eRate_pos ..).le) (dz_fst u)⟩

/-! ### Tones -/

lemma zrate_tone {ρ : 𝓡 × 𝓡 → ℝ} (hf : f.Rate ez ρ) (hp : ∀ x ∈ slab.dom, 0 ≤ ρ x)
    (i j) : (TrigonometricField.zenv .narrow j (tone i f j)).Rate ez ρ := by
  refine Pack.single_coeff (fun j u => (TrigonometricField.zenv .narrow j u).Rate ez ρ)
    (fun _ => by rw [map_zero]; exact TrigonometricField.Rate.zero) ?_ j
  rw [demod, ContinuousLinearMap.comp_apply, TrigonometricField.zenv_neg']
  apply hf.modulate (.t _)
  intro x hx
  simpa using hp x hx

lemma WithRates.tone (hf : WithRates w f) (i)
    (h : ∀ x ∈ slab.dom, f x ≠ 0 → ‖x.2‖ * ‖Label.k i‖ ≤ ‖B‖) :
    Macro w (tone i f) := by
  have hc : Core .narrow (Rectification.tone i f) :=
    .single fun x hx hn => h x hx (mt (demod_eq_zero ..).mpr hn)
  refine ⟨.single ?_, ZSlow.widen ?_ hc, hc.widen⟩
  · rw [TrigonometricField.TSlow, demod_comm, TrigonometricField.tenv_neg']
    apply hf.t.modulate (.z _ _)
    intro x _
    simpa using w.tRate_pos.le
  intro j
  exact zrate_tone hf.z (fun _ _ => (eRate_pos ..).le) i j

lemma WithRates.dc (hf : WithRates w f) : Macro w (dc f) := by
  rw [← tone_dc]
  apply hf.tone
  intro x _ _
  rw [map_zero, norm_zero, mul_zero]
  exact norm_nonneg _

lemma macro_both {p : Skt} (hp : Macro w p) : Macro w (both p) := hp.add hp.star

/-! ## Axial cuts -/

/-- Two-sided cutoff of radius `a` in `z`. -/
def cut (a : 𝓡) : TrigonometricField slab :=
  TrigonometricField.snd (TrigonometricField.build zTile fun z => ccut a z)

lemma dt_cut (a : 𝓡) : TrigonometricField.dt (cut a) = 0 := TrigonometricField.pd_snd_eq_zero _ rfl

lemma tr_cut (a : 𝓡) (w) : TR w (cut a) :=
  TrigonometricField.Rate.of_pd_eq_zero (fun _ _ => w.tRate_pos.le) (dt_cut a)

/-- A sufficiently broad cutoff (enables rate bounds on the slab). -/
structure Cuttable (a : 𝓡) : Prop where
  pos : 0 < a
  wide : ‖C‖ ≤ ‖a‖

namespace Cuttable

variable {a : 𝓡} (ha : Cuttable a) {x : 𝓡 × 𝓡}
include ha

lemma norm_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha.pos.ne'

lemma one_le : 1 ≤ ‖a‖ := le_trans (by tfast) ha.wide

lemma slope : ‖a‖⁻¹ ≤ ‖rho‖ :=
  ((inv_anti₀ (by tfast) ha.wide).trans (by tfast))

lemma apply (hx : x ∈ slab.dom) : cut a x = ccut a x.2 := by
  rw [cut, TrigonometricField.snd_apply _ hx]
  refine TrigonometricField.build_apply ⟨(regular_ccut a).ofReal, 1, fun z _ => ?_⟩ hx.2
  have h : ‖K‖⁻¹ ≤ ‖a‖ := le_trans (by tfast) ha.one_le
  exact (cjet_ccut ha.pos z).ofReal.mono_set (fun _ hv => le_max_of_le_right (le_trans hv h))

lemma one (hx : x ∈ slab.dom) (hz : ‖x.2‖ < ‖a‖) : cut a x = 1 := by
  rw [ha.apply hx, ccut_eq_one_of_lt ha.pos hz, map_one]

lemma zero (hx : x ∈ slab.dom) (hz : ‖a‖ < ‖x.2‖) : cut a x = 0 := by
  rw [ha.apply hx, ccut_eq_zero_of_lt ha.pos hz, map_zero]

lemma real : star (cut a) = cut a := by
  ext y hy
  rw [TrigonometricField.star_apply, ha.apply hy]
  simp

lemma size : ‖cut a‖ ≤ 1 := by
  refine TrigonometricField.norm_le fun y hy => ?_
  rw [ha.apply hy]
  exact (cjet_ccut ha.pos _).ofReal.norm

lemma rate : ZR ‖a‖⁻¹ (cut a) := by
  refine ⟨1, ?_⟩
  rintro ⟨t, z⟩ hx
  apply (TrigonometricField.rateAt_right_iff_cjet (inv_pos.mpr ha.norm_pos) hx).mpr
  rw [inv_inv, show (fun y => cut a (t, y)) = _ from funext fun y => ha.apply ⟨hx.1, trivial⟩]
  exact (cjet_ccut ha.pos z).ofReal.mono_set fun v (hv : ‖v‖ ≤ ‖a‖) =>
    hv.trans (le_max_right ..)

lemma rho_rate : ZR ‖rho‖ (cut a) := ha.rate.relax (by positivity) ha.slope

lemma rates (w) (he : ‖a‖⁻¹ ≤ ‖eraR‖) : WithRates w (cut a) := by
  refine ⟨tr_cut a w, ha.rate.actual (by positivity) fun x hx hn => ?_⟩
  have hz : ‖x.2‖ ≤ ‖a‖ := le_of_not_gt fun h => hn (ha.zero hx h)
  refine le_min (le_min ha.slope ?_) (he.trans (eraRate_lower _ _))
  rw [← one_div]
  exact div_le_div₀ (norm_nonneg _) Zone.bp.le
    (lt_min Width.narrow.zFar_pos (lt_max_of_lt_left zero_lt_one))
    ((min_le_right ..).trans (max_le ha.one_le hz))

end Cuttable

end HarmonicTransfer.Rectification

end

end OAI.MathematicalPhysics.NavierStokes
