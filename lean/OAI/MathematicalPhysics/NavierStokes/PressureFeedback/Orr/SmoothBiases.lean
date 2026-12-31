module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Orr.Batch
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.EnergyPaymentForClockProbe
import OAI.Analysis.AsymptoticField.ISum
import OAI.Analysis.AsymptoticField.Integral
import OAI.Analysis.AsymptoticField.Representatives


open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.Orr

open Analysis.AsymptoticField MovingDomain Set
open scoped FastCol
variable [Scale]

open Matrix
open scoped Matrix.Norms.Elementwise

namespace Seat

/-- Sum of clock batches, still before passing. -/
def raw (s : Seat) (m : Mesh) (c : Beats) (f : 𝓡 → 𝓡 → 𝓡) (t : 𝓡) : Triad :=
  isum 0 c.last fun i => s.batch m (c.rate i) (f i) t

namespace Good

variable {s : Seat} {D : Set 𝓡} {t : 𝓡} (h : s.Good D)
include h

lemma commute {a b} {B : 𝓡 → 𝓡 → Triad}
    (hn : NearlyInternalOn (fun z => B z.1 z.2) (D ×ˢ irange a b)) (ht : t ∈ D) :
    s.complete s.launch t (fun u => isum a b (B u)) =
      isum a b (fun i => s.complete s.launch t (fun u => B u i)) :=
  ((h.functional h.launch ht).comm_isum (hn.swapPair.mono
    (prod_mono_right (h.ord.uIcc_subset h.launch ht)))).symm

lemma batch_complete (ht : t ∈ D) (m : Mesh) (L : 𝓡)
    {f : 𝓡 → 𝓡} (hf : NearlyInternal f) :
    s.complete s.launch t (s.batch m L f) =
      isum (-m.J) m.J fun j => (m.width j * f (m.slope j)) • s.probe L (m.slope j) t := by
  have hw := m.ni_width.liftRight (s := D)
  have hp := m.ni_slope.liftRight (s := D)
  have hb := (hw.mul (hf.after hp)).smul (h.kernel.ni.comp
    (NearlyInternalOn.id.fst.prod ((NearlyInternalOn.const L).prod hp)) (fun _ hz => ⟨hz.1, trivial⟩))
  unfold batch
  rw [h.commute _ ht]
  · exact isum_congr fun _ _ => h.kernel_scale ht L _ _
  · exact hb

section
variable {m : Mesh} {c : Beats} (hc : NearlyInternalOn c.rate c.keys)
    {f : 𝓡 → 𝓡 → 𝓡} (hf : NearlyInternalOn (fun z => f z.1 z.2) (c.keys ×ˢ univ))
include hc hf

lemma ni_batch :
    NearlyInternalOn (fun z => s.batch m (c.rate z.2) (f z.2) z.1) (D ×ˢ c.keys) := by
  apply NearlyInternalOn.isum
  let S := (D ×ˢ c.keys) ×ˢ m.keys
  have hw := m.ni_width.liftRight (s := D ×ˢ c.keys)
  have hp := m.ni_slope.liftRight (s := D ×ˢ c.keys)
  have hv := hf.comp (NearlyInternalOn.id.fst.snd.prod hp) (fun _ hz => ⟨hz.1.2, trivial⟩)
  have hk := h.kernel.ni.comp (NearlyInternalOn.id.fst.fst.prod
    ((hc.comp (S := S) NearlyInternalOn.id.fst.snd (fun _ hz => hz.1.2)).prod hp))
    (fun _ hz => ⟨hz.1.1, trivial⟩)
  exact (hw.mul hv).smul hk

lemma ni_raw : NearlyInternalOn (s.raw m c f) D := NearlyInternalOn.isum (h.ni_batch hc hf)

/-- Delivery of probes weighted by f. We may add the columns
and initial traces *first*, then complete by energy. -/
lemma deliver (ht : t ∈ D) :
    s.deliver m c f t = s.complete s.launch t (s.raw m c f) := by
  refine Eq.trans ?_ (h.commute (h.ni_batch (m := m) hc hf) ht).symm
  exact isum_congr fun i hi =>
    (h.batch_complete ht m (c.rate i) (hf.holdLeft hi)).symm

/-- If raw response is silent through `a`, we can start completion
at `a` with zero initial trace. Only the raw column matters thereafter. -/
lemma reset {a} (ha : a ∈ D) (ht : t ∈ D) (le : s.launch ≤ a)
    {col} (he : ∀ u ∈ D, (s.raw m c f u).1 = col u)
    (hz : ∀ u ∈ D, u ≤ a → s.raw m c f u = 0) :
    s.deliver m c f t = s.fill a col 0 t := by
  refine Eq.trans ?_ (s.fill_congr (fun _ hu => he _ (h.ord.uIcc_subset ha ht hu)) _)
  have hi := h.ni_duct .id (fun _ hu => hu) (h.ni_raw (m := m) hc hf).fst
  have q u (hu : u ∈ uIcc s.launch a) : s.raw m c f u = 0 :=
    hz u (h.ord.uIcc_subset h.launch ha hu)
      ((uIcc_of_le le ▸ hu : u ∈ Icc _ a).2)
  rw [h.deliver hc hf ht, complete, fill, fill, ← hi.intervalIntegral_adjacent h.ord h.launch ha ht,
    intervalIntegral_eq_zero_of_uIcc (fun u hu => by simp [q u hu, duct_zero]), hz _ h.launch le]
  simp

end

end Good
end Seat

namespace Vintage

variable (v : Vintage)

lemma recipe (c r) :
    v.cup c r = intervalIntegral (-1) 1 fun p => v.density p • nozzle (c - p) r := by
  simp only [cup, nozzle, smul_smul, inv_pow, div_eq_mul_inv]

lemma off (p) (hp : p ∉ Icc (-1) 1) : v.density p = 0 :=
  v.compact p (lt_of_not_ge fun h => hp (abs_le.mp h))

private lemma ni_recipe {X : Type} {X₀ : ℕ → Type} [Model X X₀]
    {c p r : X → 𝓡} {D : Set X}
    (hc : NearlyInternalOn c D) (hp : NearlyInternalOn p D)
      (hr : NearlyInternalOn r D) (hn : ∀ x ∈ D, r x ≠ 0) :
    NearlyInternalOn (fun x => v.density (p x) • nozzle (c x - p x) (r x)) D :=
  (v.reg.ni.after hp).smul (ni_nozzle (hc.sub hp) hr hn)

/-- Nearly internal dependence for use in arbitrary sheets. -/
theorem families {X : Type} {X₀ : ℕ → Type} [Model X X₀]
    {c r : X → 𝓡} {D : Set X}
    (hc : NearlyInternalOn c D) (hr : NearlyInternalOn r D) (hn : ∀ x ∈ D, r x ≠ 0) :
    NearlyInternalOn (fun x => v.cup (c x) (r x)) D := by
  simp only [v.recipe]
  apply NearlyInternalOn.intervalIntegral_const
  exact v.ni_recipe hc.liftLeft NearlyInternalOn.id.snd hr.liftLeft (fun _ hx => hn _ hx.1)

/-- Change variables, translating by d; allow a larger support. -/
lemma rotate (c : 𝓡) {r : 𝓡} (hn : r ≠ 0) {d : 𝓡} (hd : ‖d‖ < 1) :
    v.cup c r = intervalIntegral (-2) 2 fun p =>
      v.density (d + p) • nozzle (c - d - p) r := by
  let f := fun p => v.density p • nozzle (c - p) r
  have hf : NearlyInternal f := v.ni_recipe (.const _) .id (.const _) (fun _ _ => hn)
  have hc (p) (hp : p ∉ Icc (-1) 1) : f p = 0 := by simp [f, v.off p hp]
  have hda := abs_lt.mp (abs_lt_of_slit (slit_of_norm_lt hd))
  rw [recipe, ← intervalIntegral_on_support (by linarith : d + -2 ≤ -1)
    (by linarith : 1 ≤ d + 2) hf hc, ← intervalIntegral_comp_add_left (hf.mono (subset_univ _))]
  simp only [f, sub_add_eq_sub_sub]

lemma glide : Glide 1 v.density 1 := Glide.ofJet zero_lt_one v.reg v.smooth

/-- Exact delivery from one clock on a uniform mesh. -/
lemma «exact» {s : Seat} {m : Mesh} {D : Set 𝓡} {L c d : 𝓡}
    (h : s.Good D) (hr : Stamp s L c d m D) (t) (ht : t ∈ D) :
    v.press s L c d t =
      isum (-m.J) m.J fun j =>
        (m.width j * v.serve c d (m.slope j)) • s.probe L (m.slope j) t := by
  obtain ⟨w, hw, hw', hp⟩ := hr.clearance
  have hd := norm_pos_iff.mp (((norm_nonneg _).trans_lt hw).trans_le hw')
  have hf : NearlyInternal (v.serve c d) :=
    v.reg.ni.after ((NearlyInternalOn.id.sub (.const _)).div (.const _) (fun _ _ => hd))
  let I := {p : 𝓡 | |p - c| ≤ |d|}
  have hm : m.Ready w I := by
    refine ⟨hr.step_pos, hw, ?_⟩
    rw [hr.plain]
    intro p hp
    calc
      |p| ≤ |c| + |p - c| := by simpa using abs_add_le c (p - c)
      _ ≤ |c| + |d| := add_le_add_right hp _
      _ ≤ _ := hr.reach
  have hi p (he : (p - c) / d ∈ Icc (-1) 1) : p ∈ I := by
    have he' := abs_le.mpr he
    rwa [abs_div, div_le_one (abs_pos.mpr hd)] at he'
  rw [← h.batch_complete ht m L hf]
  refine s.complete_congr (B := v.cider s L c d) (fun u hu => ?_)
  have hu' := h.ord.uIcc_subset h.launch ht hu
  have hn := (h.r_pos hu').ne'
  rw [cider, recipe, ← intervalIntegral_smul
    (v.ni_recipe (.const _) .id (.const _) (fun _ _ => div_ne_zero hn hd))]
  exact (Mesh.batch hm (hp u hu') hn (by norm_num : (-1 : 𝓡) ≤ 1) hi hd
    (by simpa using hw') v.glide v.off).symm

/-- Cost after a chosen shift of integration variable. -/
lemma after_shift {c r d : 𝓡 → 𝓡} {gap δ : ℝ}
    (hc : NearlyInternalOn c slit) (hr : NearlyInternalOn r slit) (hn : ∀ t ∈ slit, r t ≠ 0)
    (hd : Fare d δ) (hs : δ < 1)
    (h : ∀ p : 𝓡, ‖p‖ ≤ 1 →
      Fare (fun t => nozzle (c t - d t - p) (r t)) (gap⁻¹ ^ 2)) :
    Fare (fun t => v.cup (c t) (r t)) (gap⁻¹ ^ 2) := by
  let I := solo.dom ×ˢ uIcc (-2 : 𝓡) 2
  have hni : NearlyInternalOn (fun z => v.density (d z.1 + z.2) •
      nozzle (c z.1 - d z.1 - z.2) (r z.1)) I := by
    simp only [← sub_add_eq_sub_sub]
    exact v.ni_recipe hc.liftLeft (hd.ni.liftLeft.add NearlyInternalOn.id.snd) hr.liftLeft
      (fun _ hz => hn _ hz.1)
  suffices hh : Fare (fun t => intervalIntegral (-2) 2 fun p =>
      v.density (d t + p) • nozzle (c t - d t - p) (r t)) (gap⁻¹ ^ 2) from
    hh.congr fun t ht => v.rotate _ (hn _ ht) ((hd.bound ht).trans_lt hs)
  refine (LineExtensionBound.ci (A := gap⁻¹ ^ 2) hni ?_).mono
    (mul_le_of_le_one_left (sq_nonneg _) (by trop))
  intro p hp
  have hp' : ‖p‖ ≤ 1 := by
    rw [uIcc_of_le (by norm_num : (-2 : 𝓡) ≤ 2)] at hp
    exact (norm_le_of_abs_le (abs_le.mpr hp)).trans (by trop)
  have hf := v.glide.pull ((Veer.ofFare hd).add (Veer.const p)) (by trop)
  exact (hf.smul (h p hp')).mono (by simp)

/-- Through a ray. Translate the integration variable with `c`
when both parameters are bounded.

Here c is center, r is (signed) pole height. The variation allowed in
c takes r into account. Crucially, we don't pay the full pole loss if the norm of
c is large: the gap may reflect either large center *or* height. -/
theorem fee {c r : 𝓡 → 𝓡} {δ : ℝ}
    (hs : δ < 1) (hn : r 0 ≠ 0)
    (hr : Fare (fun t => r t - r 0) (δ * ‖r 0‖))
    (hc : Fare (fun t => c t - c 0) (δ * max 1 (max ‖c 0‖ ‖r 0‖)))
    (gap : ℝ) (hg : 0 < gap)
    (h : gap ≤ ‖r 0‖ ∨ 1 < ‖c 0‖ ∧ gap ≤ ‖c 0‖) :
    Fare (fun t => v.cup (c t) (r t)) (gap⁻¹ ^ 2) := by
  change Veer r _ at hr
  change Veer c _ at hc
  have hp := norm_pos_iff.mpr hn
  have hδ : 0 ≤ δ := nonneg_of_mul_nonneg_left hr.nonneg hp
  have hn' (t) (ht : t ∈ slit) : r t ≠ 0 :=
    norm_pos_iff.mp (hp.trans_eq (hr.norm_eq (by trop) ht).symm)
  rcases lt_or_ge 1 (max ‖c 0‖ ‖r 0‖) with big | small
  · -- No translation needed.
    apply v.after_shift hc.full.ni hr.full.ni hn' (LineExtensionBound.zero _) zero_lt_one
    intro p hq
    simp only [sub_zero]
    have eq : max ‖c 0‖ ‖r 0‖ = max ‖c 0 - p‖ ‖r 0‖ := by trop [big, hq]
    refine fare_nozzle (hc.sub (Veer.const p)) hr (by trop [eq, big, hs, hδ]) hg ?_
    rcases h with h | h <;> trop [h, eq]
  · -- Translate by c t - c 0.
    apply v.after_shift hc.full.ni hr.full.ni hn' hc (by trop [hδ, small, hs])
    intro p _
    simp only [sub_sub_cancel]
    refine fare_nozzle (Veer.const (c 0 - p)) hr (by trop [hp, hδ, hs]) hg ?_
    rcases h with h | h <;> trop [h, small]

end Vintage
end PressureFeedback.Orr

end

end OAI.MathematicalPhysics.NavierStokes
