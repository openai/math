module

public import OAI.NumberTheory.BSD.RADCOM.C11.Joint.Service
public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Service.Eval
public import OAI.NumberTheory.BSD.RADCOM.C05.EI.TwoJoin

import OAI.NumberTheory.BSD.RADCOM.C11.World.RawTest
import OAI.NumberTheory.BSD.RADCOM.C11.World.TestLaw
import OAI.NumberTheory.BSD.RADCOM.C11.Joint.Column
import OAI.NumberTheory.BSD.RADCOM.C11.Joint.Mask
import OAI.NumberTheory.BSD.RADCOM.C11.Spectrum.ParaSym
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Side

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11
open Sheet Energy OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness
variable {C : Sheet} [C.Ab] [C.Length] [C.Complete] [C.Linear KB] {W : C.Ob}
  {I Λ : Type} [Fintype I] [DecidableEq I] [Fintype Λ]
  {g : Grid W I Λ} (A : Atlas I Λ)

local notation "sqZ" x:max => Beta.sq 1 (fun i => ((x : I → ℤ) i : ℝ))

variable [SectionEval]

/-- Version of the criterion with target a form. -/
public theorem SectionEval.bound
    (g : Grid W I Λ) (A : Atlas I Λ)
    (P : F W.Lat) (b : Beta.Form 1 I)
    (test : ∀ x h (c : W.Col) [Nonempty c.I] (X : c.total.Lat),
      g.EvalShape A x h c X →
      (∀ Q, (g.dLat A).Adm Q → (sqZ x).dot ((g.dLat A).fd Q) ≤ evalScore h c X Q) →
      (sqZ x).dot b ≤ evalScore h c X P) :
    (g.dLat A).Adm P ∧ b ≤ (g.dLat A).fd P := by
  obtain ⟨ha,hb⟩ := SectionEval.criterion g A P (fun x => (sqZ x).dot b) test
  refine ⟨ha,Form.le_iff.mpr (fun _ => SymMat.le_of_ev_int fun x => ?_)⟩
  specialize hb x
  rw [Beta.sq_dot, Beta.sq_dot] at hb
  exact hb

private theorem scalar_bound
    {d : Chart W.columnShell ℝ} (hg : g.Integral d) (hd : d.Law) (hc : d.Columns)
    (hz : d.d W.oneCol = 0) (he : ∀ c, (d.lat c).EFin)
    {ι : Type} [Fintype ι] {f : ι → F W.Lat} (hf : ∀ i, (g.centered A).Adm (f i))
    {a : ι → ℝ} (ha : 0 ≤ a) :
    (g.centered A).Adm (d.single.charges f a).opt ∧
    (∑ i, d.deg W.oneCol (g.lane.cut {i}) • g.centeredCost A i) +
      ∑ i, a i • (g.centered A).fd (f i) ≤
        (g.centered A).fd (d.single.charges f a).opt := by
  simp only [Grid.centered_adm] at hf ⊢
  let P := (d.single.charges f a).opt
  let k := fun i => d.deg W.oneCol (g.lane.cut {i})
  have kz : ∑ i, k i = 0 := (hg.sum_lane_deg hd).trans hz
  have hr : (d.single.charges f a).EFin := (he W.oneCol).charges f ha
  have mean : pair P (indic ⊤) = ∑ i, a i * pair (f i) (indic ⊤) := by
    rw [← hr.deg_top_eq_pair, Deg.deg_charges, show d.single.deg ⊤ = 0 from hz, zero_add]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  suffices (g.dLat A).Adm P ∧
      (∑ i, k i • A.cost i) + ∑ i, a i • (g.dLat A).fd (f i) ≤ (g.dLat A).fd P by
    obtain ⟨hp,b⟩ := this
    refine ⟨hp,?_⟩
    rw [g.centered_fd A hp, mean]
    simp only [Grid.centeredCost, g.centered_fd A (hf _), smul_sub,
      Finset.sum_sub_distrib, smul_smul, ← Finset.sum_smul]
    rw [kz, zero_smul, sub_zero, ← add_sub_assoc]
    exact sub_le_sub_right b _
  apply SectionEval.bound
  intro x h c _ X hX hu
  obtain ⟨reg,deg⟩ := hg.mask_deg hd hc hX
  have fee : (sqZ x).dot (∑ i, k i • A.cost i) = (d.lat c).deg X := by
    rw [deg]
    simp only [map_sum, map_smul, Beta.sq_dot, Atlas.cost_quad, mul_add,
      Finset.sum_add_distrib]
    rw [← Finset.sum_mul, kz, zero_mul, zero_add]
    rfl
  have hs := (he c).charges (pushF c.rep ∘ f) ha
  rw [map_add, fee, evalScore, mean, ← hc.opt_repeat_charges hd c f ha hr hs, le_sub_iff_add_le]
  refine le_trans ?_ (hs.deg_le_pair reg)
  rw [Deg.deg_charges, add_assoc, map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_)
  rw [map_smul, smul_eq_mul, mul_left_comm (h : ℝ), ← mul_add, smul_eq_mul, mul_comm _ (a i)]
  exact mul_le_mul_of_nonneg_left (le_sub_iff_add_le.mp (hu _ (hf i))) (ha i)

variable [C.Tensor] [C.Rectangle] {σ : Type} [Fintype σ] [DecidableEq σ]
  {w : Raw W σ} {β : Beta}

public theorem Raw.Valid.forward (hw : w.Valid β) (hg : ∀ x, g.Integral (w.words.letter x)) :
    Two.Forward (w.primary β) (g.centered A) (w.jointMix β g A) := by
  intro ι _ f hf X hx a ha
  have hm : (w.realLetter β).MatrixLaw := hw.realLetter_law
  have hp (p) : g.Integral ((w.realLetter β).probe p) := by
    rw [Quat.realLetter_probe]
    apply hg
  have ht : g.Integral ((w.realLetter β).test X) :=
    ⟨fun u => hm.integral hx (fun p => (hp p).B u), fun z => hm.integral hx (fun p => (hp p).σ z)⟩
  obtain ⟨ha',lb⟩ := scalar_bound A ht (hm.test hx) (hm.columns hx hw.realLetter_columns)
    (by rw [Chart.d_test, hw.realLetter_d, map_zero]) (fun c => (hw.ei_letter c).test hx) hf ha
  refine ⟨ha', fun Y hy => ?_⟩
  have := Form.monotone_dot hy lb
  simp only [map_add, map_sum, map_smul] at this
  rw [Raw.jointMix_apply]
  exact this

end OAI.NumberTheory.BSD.RADCOM.C11
