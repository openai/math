module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Arc.ArcSpot
public import OAI.NumberTheory.Langlands.FundamentalCurve.Arc.Transport.ArcTransport
import OAI.NumberTheory.Langlands.FundamentalCurve.Arc.ArcLattice
import OAI.NumberTheory.Langlands.RawPP.Length.LengthExchange
import OAI.NumberTheory.Langlands.PP.CutsBasic

/-!
# Shift of a window into a grade

Basic hypotheses:

* a radix arrow from width `w` to `w+s` has image the kernel at the constant
  date `s` and carries each window predicate into the predicate with
  the *same* date;
* an unrelated commuting radix identifies windows across widths.

Then the first radix identifies a window of duration `t` on sector `E`
with the grade from `s` to `s+t` there.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Arc

open MeasureTheory
open scoped Ac

variable {C : Ac.{0}} [Tensor C] {S : WireSys C} {T : NNReal → C} {Ω : Type}

variable (j : Arc S T Ω)

/-- A width change identifies a window with a grade. -/
structure Shift {w v} (ρ : Mor (T w) (T v)) (d a b : Ω → ℝ) : Prop where
  pre {X} (x : S.pred X) : S.pre (X ◁ₐ ρ) (j.wCut v b x) = j.wCut w d x
  map {X} (x : S.pred X) :
    S.map (X ◁ₐ ρ) (j.wCut w d x) ⊔ j.den v b X = j.gCut v a b x

variable [MeasurableSpace Ω]

/-- Hypotheses for shifts. -/
structure Shifts (μ : Measure Ω) (pm qm : ∀ w v : NNReal, Mor (T w) (T v)) : Prop where
  shows {w d} : EndDate μ w d → ∃ p, j.Shows μ w d p
  carry {w v d} (h : EndDate μ w d) (wv : w ≤ v) {X} (x : S.pred X) :
    S.map (X ◁ₐ pm w v) (j.wCut w d x) ≤ j.wCut v d x
  range {w v : NNReal} (wv : w ≤ v) (X) :
    S.map (X ◁ₐ pm w v) ⊤ = j.den v (fun _ => (v:ℝ) - w) X
  comp {w v u} (wv : w ≤ v) (vu : v ≤ u) :
    pm w v ≫ₐ pm v u = pm w u
  transport {w v d} (h : EndDate μ w d) (wv : w ≤ v) :
    j.Transport (qm w v) d
  comm {w v w' v' : NNReal} (wv : w ≤ v) (ww' : w ≤ w') (h : (v':ℝ) - w' = (v:ℝ) - w) :
    pm w v ≫ₐ qm v v' = qm w w' ≫ₐ pm w' v'

omit [MeasurableSpace Ω] in
theorem spot_inf_const (E : Set Ω) {s t : ℝ} (hs : 0 ≤ s) (ht : s ≤ t) :
    spot E t ⊓ (fun _ => s) = spot E s := by
  funext z
  by_cases he : z ∈ E
  · simp only [Pi.inf_apply, spot, Set.indicator_of_mem he, inf_eq_right.mpr ht]
  · simp only [Pi.inf_apply, spot, Set.indicator_of_notMem he, inf_eq_left.mpr hs]

namespace Shifts

variable {μ : Measure Ω} [IsProbabilityMeasure μ]
  {E : Set Ω} {s t : ℝ} {w v : NNReal} {X : C}
  {pm qm : ∀ w v : NNReal, Mor (T w) (T v)}
variable {j} (h : j.Shifts μ pm qm) (hE : MeasurableSet E)
  (hs : 0 ≤ s) (ht : 0 ≤ t) (hw : μ.real E * t ≤ w) (hv : (v:ℝ) - w = s)
include h hE hs ht hv

private theorem wide (hb : s+t ≤ w) (x : S.pred X) :
    S.map (X ◁ₐ pm w v) (j.wCut w (spot E t) x) ≤ j.wCut v (spot E (s+t)) x := by
  have wv : w ≤ v := NNReal.coe_le_coe.mp (sub_nonneg.mp (hv.symm ▸ hs))
  have hp : EndDate μ w (fun _ => s+t) :=
    ⟨fun _ => add_nonneg hs ht, measurable_const, integrable_const _, by simpa using hb⟩
  have ht' : Earlier (fun _ => t) (fun _ => s+t : Ω → ℝ) :=
    ⟨fun _ => ht, measurable_const, fun _ => le_add_of_nonneg_left hs⟩
  have hb' : Earlier (spot E (s+t)) (fun _ => s+t) :=
    ⟨spot_nonneg E (add_nonneg hs ht), spot_measurable hE _,
      by
        intro z
        by_cases hz : z ∈ E
        · simp [spot, hz]
        · simpa [spot, hz] using add_nonneg hs ht⟩
  obtain ⟨_, pw⟩ := h.shows hp
  obtain ⟨_, pv⟩ := h.shows (w := v) { hp with fits := hp.fits.trans wv }
  rw [← spot_inf_const E ht (le_add_of_nonneg_left hs), pw.wCut_inf_den hb' ht',
    S.map_sup]
  refine sup_le (h.carry (hp.earlier hb') wv x) ?_
  have h₁ : 0 ≤ w-t := sub_nonneg.mpr ((le_add_of_nonneg_left hs).trans hb)
  let i : NNReal := ⟨_, h₁⟩
  have h₂ : i ≤ w := NNReal.coe_le_coe.mp (sub_le_self _ ht)
  have hf := h.range h₂ X
  rw [show (w:ℝ) - i = t by exact sub_sub_cancel ..] at hf
  rw [← hf, ← S.map_seq, ← wl_seq, h.comp h₂ wv,
    h.range (h₂.trans wv), show (v:ℝ) - i = s+t by change (v:ℝ) - (w-t) = _; rw [← hv]; ring]
  exact (pv.den_le_wCut x).trans (pv.wCut_le hb' x)

private theorem carry_shift (hw : EndDate μ w (spot E t))
    (hb : EndDate μ v (spot E (s+t))) (x : S.pred X) :
    S.map (X ◁ₐ pm w v) (j.wCut w (spot E t) x) ≤ j.wCut v (spot E (s+t)) x := by
  let u := max w (⟨s+t, add_nonneg hs ht⟩ : NNReal)
  let s' : NNReal := ⟨s, hs⟩
  let y := u + s'
  have ww' : w ≤ u := le_max_left ..
  have wv : w ≤ v := NNReal.coe_le_coe.mp (sub_nonneg.mp (hv.symm ▸ hs))
  have e : (y:ℝ)-u = s := add_sub_cancel_left _ _
  have vv' : v ≤ y := NNReal.coe_le_coe.mp (by
    linarith only [hv, e, NNReal.coe_le_coe.mpr ww'])
  rw [← (h.transport hb vv').pre]
  apply S.map_le_iff.mp
  rw [← S.map_seq, ← wl_seq, h.comm wv ww' (e.trans hv.symm),
    wl_seq, S.map_seq]
  exact (S.map_mono _ ((h.transport hw ww').carry x)).trans
    (h.wide hE hs ht e (le_max_right ..) x)

include hw

theorem shift : j.Shift (pm w v) (spot E t) (spot E s) (spot E (s+t)) := by
  let D := fun z => s + spot E t z
  have wv : w ≤ v := NNReal.coe_le_coe.mp (sub_nonneg.mp (hv.symm ▸ hs))
  have ew := spot_endDate hE (measure_lt_top ..) ht hw
  have ev : EndDate μ v D :=
    { nonneg := fun z => add_nonneg hs (spot_nonneg E ht z)
      measurable := measurable_const.add ew.measurable
      integrable := (integrable_const _).add ew.integrable
      fits := by
        unfold D
        rw [integral_add (integrable_const _) ew.integrable,
          integral_const, probReal_univ, one_smul]
        linarith only [ew.fits, hv] }
  have hb : Earlier (spot E (s+t)) D :=
    ⟨spot_nonneg E (add_nonneg hs ht), spot_measurable hE _, by
      intro z
      by_cases hz : z ∈ E
      · simp [D, spot, hz]
      · simpa [D, spot, hz] using hs⟩
  have hc : Earlier (fun _ => s) D :=
    ⟨fun _ => hs, measurable_const, fun z => le_add_of_nonneg_right (spot_nonneg E ht z)⟩
  obtain ⟨_, pw⟩ := h.shows ew
  obtain ⟨_, pv⟩ := h.shows ev
  have pb := pv.packet hb
  have ei := spot_inf_const E hs (le_add_of_nonneg_right ht)
  have pa := pv.packet (ei ▸ hb.inf hc)
  have pre (X) (x : S.pred X) :
      S.pre (X ◁ₐ pm w v) (j.wCut v (spot E (s+t)) x) = j.wCut w (spot E t) x := by
    symm
    apply eq_of_le_of_rk_ge (S.map_le_iff.mp
      (h.carry_shift hE hs ht hv ew (ev.earlier hb) x))
    have e : rk (⊤ ⊓ S.pre (X ◁ₐ pm w v) (j.wCut v (spot E (s+t)) x)) +
        rk (S.map (X ◁ₐ pm w v) ⊤ ⊔ j.wCut v (spot E (s+t)) x) =
        rk (⊤ : S.pred (X ⊗ₒ T w)) + rk (j.wCut v (spot E (s+t)) x) :=
      S.len.exchange ..
    rw [top_inf_eq, h.range wv, hv, sup_comm,
      ← pv.wCut_inf_den hb hc, ei, S.rk_top, S.mass_tensor, pw.mass,
      pa.rk_wCut, pa.rk_den, pb.rk_wCut, pb.rk_den, integral_spot μ hE, integral_spot μ hE] at e
    rw [pw.rk_wCut, pw.rk_den, integral_spot μ hE]
    linarith only [e]
  refine ⟨pre _, ?_⟩
  intro X x
  rw [← pre, S.map_pre, h.range wv, hv, inf_comm,
    inf_sup_assoc_of_le _ (pb.den_le_wCut x), sup_comm, ← pv.den_inf hb hc, ei]
  rfl

end Shifts
end OAI.NumberTheory.Langlands.FundamentalCurve.Arc
