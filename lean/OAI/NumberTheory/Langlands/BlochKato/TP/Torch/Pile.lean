module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.SceneAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.LitLaw

/-!
# Unanchored statistics from the main interface
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

open Filter Edge Topology

variable {μ : Type} {u : Ultrafilter ℕ} (hu : (u : Filter ℕ) ≤ atTop)
include hu

lemma rate_left {X : ℝ → Word μ u} (h : Closed X) (hl : ∀ s, Legal (X s))
    (F : GField) (t : ℝ) :
    Tendsto (fun s => rate F (X s)) (𝓝[≤] t) (𝓝 (rate F (X t))) := by
  have ht : Tendsto (fun n => rate F (X (tick t n))) atTop (𝓝 (rate F (X t))) := by
    conv_rhs => rw [h.tick_eq t]
    exact rate_iInf F hu (h.anti.comp_monotone (tick_strict t).monotone) (fun _ => hl _)
  have hm : Antitone (fun s => rate F (X s)) := fun _ _ e =>
    rate_mono F (hl _).fits (h.anti e)
  refine tendsto_order.mpr ⟨fun b hb => ?_, fun b hb => ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with s hs using hb.trans_le (hm hs)
  · obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds hb)).exists
    filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (tick_lt t n))]
      with s hs using (hm hs.le).trans_lt hn

variable [Finite μ] [SceneAPI] {F E : GField} {p q : Pin} {d : Dial μ}
variable {a : μ → ℝ} {t : ℝ}

namespace Dial

lemma rate_lit_shift_pin (hp : p.Through F) (hq : q.Through F) (hw : Pin.width p = Pin.width q) :
    rate F (d.lit u F p a t) = rate F (d.lit u F q a t) := by
  obtain ⟨τ,hτ,-,h⟩ := lit_shift_pin (μ := μ) hu hp hq hw
  rw [← h]
  exact (rate_times hu F hτ.ne (legal_lit hu)).symm

theorem rate_lit_cross
    (hp : p.Through F) (hq : q.Through E) (hw : Pin.width p = Pin.width q)
    (hd : d.Over F) (he : d.Over E) :
    rate F (d.lit u F p a t) = rate E (d.lit u E q a t) := by
  obtain ⟨G,hFG,hEG⟩ := ((eventually_ge_atTop F).and (eventually_ge_atTop E)).exists
  rw [← rate_lit_up hu hFG hp hd, ← rate_lit_up hu hEG hq he]
  exact rate_lit_shift_pin hu (hp.mono hFG) (hq.mono hEG) hw

theorem rate_lit (hp : p.Through F) (hd : d.Over F) :
    rate F (d.lit u F p a t) = d.pile u (Pin.width p) a t :=
  rate_lit_cross hu hp (sky_through _ _)
    (sky_width _).symm hd d.eventually_over.exists.choose_spec

variable {w : ℝ}

theorem rate_sky (hd : d.Over F) :
    rate F (d.lit u F (sky w) a t) = d.pile u w a t := by
  rw [rate_lit hu (sky_through _ _) hd, sky_width]


lemma pile_nonneg : 0 ≤ d.pile u w a t :=
  rate_nonneg _ (legal_lit hu).fits

lemma pile_le : d.pile u w a t ≤ breadth 0 a * max w 0 := by
  obtain ⟨F,hF⟩ := d.eventually_over.exists
  rw [← rate_sky hu hF]
  refine (rate_mono F (legal_deck hu).fits lit_le).trans ?_
  rw [rate_deck hu (sky_through _ _), sky_width]

lemma pile_anti : Antitone (d.pile u w a) :=
  fun _ _ h => rate_mono _ (legal_lit hu).fits (lit_anti h)

lemma pile_low (h : t ≤ d.ebb) :
    d.pile u w a t = breadth 0 a * max w 0 := by
  obtain ⟨F,hF⟩ := d.eventually_over.exists
  rw [← rate_sky hu hF, lit_low h, rate_deck hu (sky_through _ _), sky_width]

lemma pile_high (h : d.flood w a < t) : d.pile u w a t = 0 := by
  obtain ⟨F,hF⟩ := d.eventually_over.exists
  rw [← rate_sky hu hF, lit_high hu, rate_bot]
  rwa [sky_width]

lemma pile_left : Tendsto (d.pile u w a) (𝓝[≤] t) (𝓝 (d.pile u w a t)) :=
  rate_left hu lit_closed (fun _ => legal_lit hu) _ _

lemma pile_const (c t w : ℝ) (a : μ → ℝ) :
    (const c).pile u w a t = if t ≤ c then breadth 0 a * max w 0 else 0 := by
  rcases le_or_gt t c with h|h
  · rw [ite_eq_left h]; exact pile_low hu h
  · rw [ite_eq_right h.not_ge]; exact pile_high hu h


lemma pile_pin (hq : 0 < q) :
    (pin q).pile u w a t = breadth 0 a * max (w - max t 0 * Pin.width q) 0 := by
  obtain ⟨F,hF⟩ := q.eventually_galois.exists
  have hd : (pin (μ := μ) q).Over F := hF
  rw [← rate_sky hu hd, lit_pin hq, rate_deck hu (tuck_through (sky_through _ _) hF _),
    tuck_width, sky_width]

lemma continuous_pile_pin (hq : 0 < q) : Continuous ((pin q).pile u w a) := by
  rw [show (pin q).pile u w a = fun _t => _ from funext (fun t => pile_pin hu (t := t) hq)]
  fun_prop

/-- The raw jet level before left regularization already has full pile. -/
lemma rate_sprig {i : μ} {x} (hp : p.Through F) (hd : (site i x).Over F) :
    rate F (deck u F p a ⊓ sprig u a i x t) = (site i x).pile u (Pin.width p) a t := by
  refine le_antisymm ?_ ?_
  · rw [← rate_lit hu hp hd]
    apply rate_mono F (legal_lit hu).fits
    rw [lit_site]
    exact inf_le_inf le_rfl (le_close_iff.mpr fun _ h => sprig_anti h.le)
  · have ct := continuous_pile_site hu (Pin.width p) a i x
    refine le_of_tendsto (ct.continuousWithinAt (x := t) (s := Set.Ioi t)) ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [← rate_lit hu hp hd, lit_site]
    exact rate_mono F ((legal_deck hu).fits.mono inf_le_left)
      (inf_le_inf le_rfl (close_le _ hs))

end Dial

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
