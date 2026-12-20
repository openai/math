module

public import OAI.NumberTheory.BSD.C11.F.Resolve.Basic
public import OAI.NumberTheory.BSD.Prob.Label.Map
import OAI.NumberTheory.BSD.C11.F.Resolve.Localize

/-!
Change of labels for resolutions, and restriction to events.

* If the score factors through a label map, the resolution pushes
  forward. Conversely a resolution on coarser labels lifts to any
  finer labels whose events also split the degree.
* For the latter, a preserved regular cut has degree bounded above
  by the integral of the score with respect to the cut's mass.
-/

set_option autoImplicit false

public section
open MeasureTheory Set Filter OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.Degree.Resolved

variable {L : Type*} [RankLat L] {α : Type*} [MeasurableSpace α]
  {x : Label L α} {D : Degree L}

lemma d_le_of_preserves {f : α → ℝ} (h : D.Resolved x f)
    {u : L} (hu : D.reg u) (hp : x.Preserves u) {μ : Measure α}
    (hμ : ∀ s, MeasurableSet s → μ s = ENNReal.ofReal (len (u ⊓ x.ev s))) :
    D.d u ≤ ∫ a, f a ∂μ := by
  have hm : μ ≤ x.mass := Measure.le_iff.mpr fun s hs => by
    rw [hμ s hs, ← x.ofReal_len_ev]
    exact ENNReal.ofReal_le_ofReal (len_mono inf_le_right)
  have : IsFiniteMeasure μ := isFiniteMeasure_of_le _ hm
  have hadd : EventAdditive (fun s => D.d (u ⊓ x.ev s)) := by
    intro s t hs ht hd
    have k := (h.splits s).d_eq (D.reg_inf hu (h.reg (s ∪ t)))
      ((hp s).inf (x.cell_preserves _ _))
    rw [x.no_cell hs, x.yes_cell, inf_assoc, inf_assoc,
      ← x.ev_inter hs, ← x.ev_inter hs.compl, union_inter_cancel_left,
      show (s ∪ t) ∩ sᶜ = t by grind] at k
    exact k
  have hi := h.integrable.mono_measure hm
  suffices D.d (u ⊓ x.ev univ) ≤ ∫ a in univ, f a ∂μ by simpa using this
  refine hadd.localize_le (.setIntegral hi) 2 h.integrable ?_ .univ
  intro s hs r
  have hc := D.le_callOn (D.reg_inf hu (h.reg s)) inf_le_right r
  rw [h.callOn] at hc
  have hav := (h.integrable.sub' (integrable_const r)).abs
  have h₁ : (∫ a in s, max (f a - r) 0 ∂x.mass) ≤ ∫ a in s, |f a - r| ∂x.mass :=
    integral_mono (integrableCall h.integrable r).integrableOn hav.integrableOn
      (fun _ => max_le (le_abs_self _) (abs_nonneg _))
  have h₂ : (∫ a in s, r - f a ∂μ) ≤ ∫ a in s, |f a - r| ∂x.mass := by
    refine le_trans ?_ (integral_mono_measure (Measure.restrict_mono_measure hm _)
      (.of_forall (fun _ => abs_nonneg _)) hav.integrableOn)
    refine integral_mono ((integrable_const r).sub hi.integrableOn)
      (hav.mono_measure hm).integrableOn ?_
    intro a
    simpa only [neg_sub, Pi.sub_apply] using neg_le_abs (f a - r)
  rw [integral_sub (integrable_const _) hi.integrableOn, setIntegral_const, smul_eq_mul,
    Measure.real, hμ s hs, ENNReal.toReal_ofReal (len_nonneg _)] at h₂
  linarith only [hc, h₁, h₂]

variable {β : Type*} [MeasurableSpace β] {f : α → β} {g : β → ℝ}

lemma map' (hf : AEMeasurable f x.mass) (hg : AEMeasurable g (x.map f).mass)
    (h : D.Resolved x (fun a => g (f a))) :
    D.Resolved (x.map f) g := by
  rw [x.mass_map' hf] at hg
  have hi : Integrable g (x.mass.map f) :=
    (integrable_map_measure hg.aestronglyMeasurable hf).mpr h.integrable
  have hd : D.EventDensity (x.map f) g := by
    refine .of_meas ?_ ?_ ?_
    · rwa [x.mass_map' hf]
    · intro s hs
      rw [x.ev_map' hf hs]
      exact h.reg _
    · intro s hs
      rw [x.ev_map' hf hs, h.d_ev, x.mass_map' hf, setIntegral_map hs hi.1 hf]
  refine hd.resolved (fun t => le_of_eq ?_)
  rw [x.mass_map' hf, integral_map hf (integrableCall hi t).1, h.call]

lemma map (hf : Measurable f) (hg : Measurable g)
    (h : D.Resolved x (fun a => g (f a))) :
    D.Resolved (x.map f) g :=
  h.map' hf.aemeasurable hg.aemeasurable

lemma of_map' (hf : AEMeasurable f x.mass) (hs : x.All D.Splits)
    (h : D.Resolved (x.map f) g) : D.Resolved x (g ∘ f) := by
  have hi := h.integrable
  rw [x.mass_map' hf] at hi
  have hi' : Integrable (fun a => g (f a)) x.mass :=
    (integrable_map_measure hi.1 hf).mp hi
  have hb (s : Set α) (hsm : MeasurableSet s) :
      D.d (x.ev s) ≤ ∫ a in s, g (f a) ∂x.mass := by
    have hfs := hf.restrict (s := s)
    have his := hi.mono_measure (Measure.map_mono_of_aemeasurable
      (Measure.restrict_le_self (s := s)) hf)
    rw [← integral_map hfs his.1]
    apply h.d_le_of_preserves (hs s).yes ((x.preserves_ev s).map' hf)
    intro t ht
    rw [Measure.map_apply_of_aemeasurable hfs ht, Measure.restrict_apply' hsm,
      x.ev_map' hf ht, inter_comm, x.yes_cell, ← x.ev_inter_left hsm, x.ofReal_len_ev]
  refine ⟨hi', fun s => (hs s).yes, ?_, ?_⟩
  · intro s hsm
    have k := (hs s).d_add
    rw [x.yes_cell, x.no_cell hsm, h.d_top, x.mass_map' hf, integral_map hf hi.1,
      ← integral_add_compl hsm hi'] at k
    simp only [Function.comp_apply]
    linarith only [hb s hsm, hb sᶜ hsm.compl, k]
  · intro t
    rw [h.call, x.mass_map' hf, integral_map hf (integrableCall hi t).1]
    rfl

lemma of_map (hf : Measurable f) (hs : x.All D.Splits)
    (h : D.Resolved (x.map f) g) : D.Resolved x (g ∘ f) :=
  h.of_map' hf.aemeasurable hs

variable {L' : Type*} [RankLat L'] {E : Degree L'} {y : Label L' α}

/-- Restrict to one event, via a rank- and degree-preserving map to the event cut. -/
lemma restrict {g : α → ℝ} (h : D.Resolved x g)
    (s : Set α) (i : L' → L)
    (hi : ∀ t, MeasurableSet t → i (y.ev t) = x.ev (s ∩ t))
    (hr : ∀ u, len (i u) = len u)
    (hreg : ∀ u, D.reg (i u) ↔ E.reg u)
    (hd : ∀ u, E.reg u → D.d (i u) = E.d u)
    (hle : ∀ u, i u ≤ x.ev s) : E.Resolved y g := by
  have hm : y.mass = x.mass.restrict s := by
    ext t ht
    rw [Measure.restrict_apply ht, inter_comm,
        ← y.ofReal_len_ev, ← hr, hi _ ht, x.ofReal_len_ev]
  have hv t (ht : MeasurableSet t) : E.reg (y.ev t) := by
    rw [← hreg, hi _ ht]; exact h.reg _
  have he : E.EventDensity y g := by
    refine .of_meas (hm.symm ▸ h.integrable.restrict) hv fun t ht => ?_
    rw [← hd _ (hv t ht), hi _ ht, h.d_ev, hm, Measure.restrict_restrict ht, inter_comm]
  refine he.resolved fun t => E.call_le fun u hu => ?_
  rw [hm, ← h.callOn, ← hr, ← hd _ hu]
  exact D.le_callOn ((hreg u).mpr hu) (hle u) t

end OAI.NumberTheory.BSD.Degree.Resolved
