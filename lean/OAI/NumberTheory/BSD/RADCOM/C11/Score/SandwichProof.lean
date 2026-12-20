module

public import OAI.NumberTheory.BSD.RADCOM.C11.Score.Sandwich
import OAI.NumberTheory.BSD.RADCOM.C11.Score.Gluing
import OAI.NumberTheory.BSD.RADCOM.C11.Score.Exact
import OAI.NumberTheory.BSD.RADCOM.C06.Label.Restrict
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Basic

/-!
# Sandwich API
-/

noncomputable section
open MeasureTheory OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.BSD.RADCOM.Sheet Set Filter Topology

namespace OAI.NumberTheory.BSD.RADCOM.Label.Sandwich

section
variable {C : Sheet} [C.Length] [C.Complete] {S T : Shell C}
variable {c : Chart S ℝ} {c' : Chart T ℝ} {A : S.F} {X Y : C.Ob}
variable {α : Type} [MeasurableSpace α]
variable {L : Label X.End α} {M : Label Y.End α} {s : α → ℝ}

open Scored

private lemma tighten (hc : c.Law) (k : L.Integral c A)
    (hs : Measurable s) (hs' : Integrable s L.law) (h : L.Sandwich (c.D A) s s) :
    L.Scored (c.D A) s where
  measurable := hs
  integrable := hs'
  reg E := (k E).im hc
  eq {E} he := by
    apply (h.event he).antisymm
    have hx : X = S.η A := (L.on_proj E).src.symm.trans (k E).on.src
    have a := (k E).deg_ker_im_ge hc
    rw [L.ker_proj he, Chart.d, ← hx] at a
    change (c.D A).deg X.full ≤ (c.D A).deg (L.cut Eᶜ) + (c.D A).deg (L.cut E) at a
    linarith [integral_add_compl he hs', h.event he.compl, h.lower]
  bound := h.bound

private lemma of_tight' [C.Ab] [Nonempty α] {B B' : S.F} {Y' : C.Ob} {M' : Label Y'.End α}
    {lo hi f g} (hc : c.Law) (k : L.Integral c A)
    (hf : c.Tight B A f) (e : f.Epi) (i : M.Intertwines L f) (h : M.Scored (c.D B) lo)
    (hg : c.Tight A B' g) (m : g.Mono) (j : L.Intertwines M' g) (h' : M'.Scored (c.D B') hi) :
    L.Sandwich (c.D A) lo hi where
  lower := by
    have hx : X = S.η A := i.on.tgt.symm.trans hf.on.tgt
    have hy : Y = S.η B := i.on.src.symm.trans hf.on.src
    have a := h.stable_deg (hc.law hf.ok_src) i.stable_ker (hf.ker hc)
    have b := hf.deg_ker_epi e
    rw [Chart.d, Chart.d, ← hx, ← hy] at b
    unfold Chart.deg at b
    have c₁ := h.deg_full'
    have sp := i.sublaw_ker_im
    rw [e.im, i.on.tgt, sublaw_full] at sp
    rw [← sp, integral_add_measure (h.integrable.mono_measure (law_sub_le i.stable_ker))
      (h.integrable.mono_measure (i.law_ge e))] at c₁
    linarith
  event {E} he := by
    have hu : c.Reg A (L.cut E) := (k E).im hc
    have v := L.stable_cut E
    have b := h'.stable_deg (hc.law hg.ok_tgt) (j.map_stable v) (hg.map hc hu)
    rw [j.sublaw_map m v, L.law_sub_cut he] at b
    exact (hg.deg_map_mono hc m hu).symm.trans_le b
  bound {U} hu t := by
    have b := h'.stable_bound (hc.law hg.ok_tgt) j.stable_im (hg.map hc hu)
      (g.map_le_im U) t
    have d := hg.deg_map_mono hc m hu
    unfold Chart.deg at d
    rw [j.sublaw_im m, Deg.score, d, m.len_map (by rw [hg.on.src]; exact hc.le hu)] at b
    exact b

private lemma tendsto_set {μ : Measure α} {g : ℕ → α → ℝ} {l : Filter ℕ}
    (hs : Integrable s μ) (ig : ∀ᶠ n in l, Integrable (g n) μ)
    (h : Tendsto (fun n => ∫ x, |g n x - s x| ∂μ) l (𝓝 0)) (E : Set α) :
    Tendsto (fun n => ∫ x in E, g n x ∂μ) l (𝓝 (∫ x in E, s x ∂μ)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun n => norm_nonneg _) ?_ h
  filter_upwards [ig] with n i
  rw [← integral_sub i.integrableOn hs.integrableOn]
  exact (norm_integral_le_integral_norm _).trans
    (setIntegral_le_integral (i.sub hs).norm (.of_forall fun _ => norm_nonneg _))

private lemma tendsto_payoff {μ : Measure α} [IsFiniteMeasure μ] {g : ℕ → α → ℝ} {l : Filter ℕ}
    (hs : Integrable s μ) (ig : ∀ᶠ n in l, Integrable (g n) μ)
    (h : Tendsto (fun n => ∫ x, |g n x - s x| ∂μ) l (𝓝 0)) (t : ℝ) :
    Tendsto (fun n => ∫ x, (g n x - t)⁺ ∂μ) l (𝓝 (∫ x, (s x - t)⁺ ∂μ)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun n => norm_nonneg _) ?_ h
  filter_upwards [ig] with n i
  rw [← integral_sub (int_payoff i t) (int_payoff hs t)]
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono ((int_payoff i t).sub (int_payoff hs t)).norm (i.sub hs).abs
  intro x
  exact (abs_max_sub_max_le_abs (g n x - t) (s x - t) 0).trans_eq
    (congrArg abs (sub_sub_sub_cancel_right ..))

end

public theorem sandwichService : API where
  of_scored h := ⟨h.deg_full'.symm.le, fun he => (h.eq he).le, h.bound⟩
  of_tight := of_tight'
  scored_limit := by
    intro C _ _ _ X α _ _ L S c A s l _ D w lo hi hc k hs hs' hw hd hInt hLo hHi h
    apply tighten hc k hs hs'
    have reg (E) : c.Reg A (L.cut E) := (k E).im hc
    have iLo : ∀ᶠ n in l, Integrable (fun x => w n * lo n x) L.law :=
      hInt.mono fun n p => p.1.const_mul (w n)
    have iHi : ∀ᶠ n in l, Integrable (fun x => w n * hi n x) L.law :=
      hInt.mono fun n p => p.2.const_mul (w n)
    constructor
    · have r := tendsto_set hs' iLo hLo univ
      simp only [Measure.restrict_univ] at r
      refine le_of_tendsto_of_tendsto r (hd X.full (L.cut_univ ▸ reg _)).2 ?_
      filter_upwards [hw,h] with n wn hn
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hn.lower wn.le
    · intro E he
      refine le_of_tendsto_of_tendsto (hd _ (reg E)).2 (tendsto_set hs' iHi hHi E) ?_
      filter_upwards [hw,h] with n wn hn
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hn.event he) wn.le
    · intro U hu t
      refine le_of_tendsto_of_tendsto ((hd U hu).2.sub_const (t * len U))
        (tendsto_payoff hs' iHi hHi t) ?_
      filter_upwards [hw,h,(hd U hu).1] with n wn hn run
      simp_rw [Scored.payoff_scale wn _ t, integral_const_mul]
      have b := mul_le_mul_of_nonneg_left (hn.bound run (t / w n)) wn.le
      rw [Deg.score, mul_sub, ← mul_assoc, mul_div_cancel₀ t wn.ne'] at b
      exact b

end OAI.NumberTheory.BSD.RADCOM.Label.Sandwich
