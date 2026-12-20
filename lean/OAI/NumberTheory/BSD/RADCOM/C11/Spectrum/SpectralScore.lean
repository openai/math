module

public import OAI.NumberTheory.BSD.RADCOM.C11.Spectrum.Reconstruct
public import OAI.NumberTheory.BSD.RADCOM.C11.Score.Defs
import OAI.NumberTheory.BSD.RADCOM.C06.Label.Restrict
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Measure.Support

/-!
# Score law for pure words

The recovered mass gives the score of every pure word at
the corresponding column probe. Our argument uses single-column
optimization at lenses and lets the lens coefficient tend to zero;
no convergence of optimizers needed.

Mass axioms hold almost surely, by integration over events.
-/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11.Spectrum

open Energy Sheet OAI.NumberTheory.HeckeWeil.AR C11EC

variable {C : Sheet} [C.Ab] [C.Length] [C.Complete] [C.Linear KB]
variable {S : Shell C} {β : Beta} {I : Type} [Fintype I] [DecidableEq I]
variable {D : Scene S β I}

open MeasureTheory

namespace Scene.Spectral

variable {α : Type} [MeasurableSpace α] [Nonempty α]
variable {J : Label D.W.End (Mass I × α)} (h : D.Spectral J)
variable (x : QCol I)

private def read : HMat I →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun H => H.quad x
      map_add' := fun _ _ => HMat.add_quad ..
      map_smul' := fun t A => HMat.smul_quad t A x }

omit [DecidableEq I] in
private theorem continuous (U : MonoWord I) :
    Continuous (fun v : Mass I => monoScore v x U) := by
  induction U using FreeAbelianGroup.induction_on with
  | zero => simp [continuous_const]
  | of a =>
    simp only [monoScore_of]
    have c : Continuous (fun v : Mass I => v a) := continuous_apply _
    exact (read x).continuous.comp c
  | neg U ih => simp only [map_neg]; exact ih.neg
  | add U V i j => simp only [map_add]; exact i.add j

include h

private theorem int (U) : Integrable (fun r => monoScore r.1 x U) J.law := by
  induction U using FreeAbelianGroup.induction_on with
  | zero => simp
  | of a =>
    simp only [monoScore_of]
    exact (read x).integrable_comp (h.integrable a)
  | neg U ih => simp only [map_neg]; exact ih.neg
  | add U V i j => simp only [map_add]; exact i.add j

private theorem value (U) {y} (hy : D.Flat y) :
    ∫ r, monoScore r.1 x U ∂(J.sub y).law = monoScore (D.mass y) x U := by
  have le := Label.law_sub_le (h.stable hy)
  induction U using FreeAbelianGroup.induction_on with
  | zero => simp
  | of a =>
    simp only [monoScore_of]
    exact ((read x).integral_comp_comm ((h.integrable a).mono_measure le)).trans
      (congrArg _ (h.moment a hy))
  | neg U ih => simp only [map_neg, integral_neg, ih]
  | add U V i j =>
    simp only [map_add]
    rw [integral_add ((h.int x U).mono_measure le) ((h.int x V).mono_measure le), i, j]

private theorem event (U) {E} (m : MeasurableSet E) :
    ∫ r in E, monoScore r.1 x U ∂J.law = monoScore (D.mass (J.cut E)) x U := by
  rw [← Label.law_sub_cut J m]
  exact h.value _ _ (h.flat _)

/-! ## Mass axioms almost everywhere -/

variable [MassTheorem]

private theorem inequality {v} (hv : v ∈ (J.law.map Prod.fst).support)
    (U V) (hyp : ∀ w : Mass I, IsMass w → monoScore w x U ≤ monoScore w x V) :
    monoScore v x U ≤ monoScore v x V := by
  have cl := isClosed_le (continuous x U) (continuous x V)
  refine Measure.support_subset_of_isClosed cl ?_ hv
  refine (ae_map_iff measurable_fst.aemeasurable cl.measurableSet).mpr ?_
  refine ae_le_of_forall_setIntegral_le (h.int x U) (h.int x V) (fun E m _ => ?_)
  rw [h.event _ _ m, h.event _ _ m]
  exact hyp _ (h.flat E).hasMass.isMass

private theorem equality {v} (hv : v ∈ (J.law.map Prod.fst).support)
    (U V) (hyp : ∀ w : Mass I, IsMass w → monoScore w x U = monoScore w x V) :
    monoScore v x U = monoScore v x V :=
  le_antisymm (h.inequality x hv U V fun w hw => (hyp w hw).le)
    (h.inequality x hv V U fun w hw => (hyp w hw).ge)

open FreeAbelianGroup (of) in
public theorem isMass : ∀ᵐ r ∂J.law, IsMass r.1 := by
  have ae : ∀ᵐ r ∂J.law, r.1 ∈ (J.law.map Prod.fst).support :=
    (ae_map_iff measurable_fst.aemeasurable Measure.isClosed_support.measurableSet).mp
      Measure.support_mem_ae
  filter_upwards [ae] with r hr
  constructor
  · intro x a b
    have e := h.equality x hr (of (a+b) + of (a-b)) (2 • (of a + of b))
    simp only [map_add, map_nsmul, monoScore_of] at e
    simp only [nsmul_eq_mul, Nat.cast_ofNat] at e
    exact e fun _ hw => hw.para x a b
  · intro x a
    have e := h.inequality x hr 0 (of a)
    simp only [map_zero, monoScore_of] at e
    exact e fun _ hw => hw.nonneg ..
  · intro x a
    have e := h.equality x hr (of (gi • a)) (of a)
    simp only [monoScore_of] at e
    exact e fun _ hw => hw.i_mul ..
  · intro x a ha
    have e := h.equality x hr (of a) 0
    simp only [monoScore_of, map_zero] at e
    exact e fun _ hw => hw.transverse _ _ ha

/-! ## Extending a score bound from flat competitors -/

variable (B : BiDir) (U V : MonoWord I)

omit h [MassTheorem] in
private theorem extend_bound [SingleTheorem] (hc : D.Centered) (t r : ℝ) :
    let d := (D.col x B.z).D (D.line (B.pureLine U V))
    (∀ y, D.Flat y → d.score t y ≤ r) →
    ∀ y, d.Reg y → d.score t y ≤ r := by
  intro d g y hy
  let q := probePhase x
  let X := ∑ i : I, β.sq (probeVec (QMat.unitCol i) B.z)
  let F := D.line (B.pureLine U V)
  let e := (D.test q X).deg F
  have pos : 0 ≤ X := Finset.sum_nonneg fun _ _ => β.sq_nonneg _
  obtain ⟨s,hs⟩ := (D.setup q).bdd pos (D.ok_line (B.pureLine U V))
  have closed : IsClosed {c | d.score t y + c * e y ≤ r + c * s} :=
    isClosed_le (by fun_prop) (by fun_prop)
  have zero : (0:ℝ) ∈ closure (Set.Ioi 0) := by simp [closure_Ioi]
  suffices d.score t y + 0 * e y ≤ r + 0 * s by simpa
  refine closure_minimal ?_ closed zero
  intro c (hc' : 0 < c)
  let l : Lens I := ⟨x,c,hc'⟩
  obtain ⟨w,hw,opt⟩ := SingleTheorem.optimum hc l B U V D.flat_bot le_rfl t
  let T := β.sq (probeVec x B.z)
  have mix (u) : prize ((D.lens l B.z).D F) ⊥ 0 t u = d.score t u + c * e u := by
    rw [prize, zero_mul, add_zero]
    change (D.test q (T + c • X)).deg F u - _ =
      (D.test q T).deg F u - _ + c * (D.test q X).deg F u
    rw [Chart.deg_test, Chart.deg_test, Chart.deg_test, Form.dot_comm, Form.dot_comm T,
      Form.dot_comm X, map_add, map_smul, smul_eq_mul, add_sub_right_comm]
  specialize opt y ((D.reg_line _).mp hy)
  rw [mix,mix] at opt
  exact opt.trans (add_le_add (g w hw)
    (mul_le_mul_of_nonneg_left (hs _ ((D.reg_line _).mpr hw.reg)) hc'.le))

public theorem scored [SingleTheorem] (hc : D.Centered) :
    J.Scored ((D.col x B.z).D (D.line (B.pureLine U V))) (fun r => monoScore r.1 x U) := by
  have d (y) (hy : D.Flat y) :
      ((D.col x B.z).D (D.line (B.pureLine U V))).deg y = monoScore (D.mass y) x U := by
    exact (hy.hasMass.col B x U V).trans (by rw [hy.test, add_zero])
  refine ⟨(continuous x U).measurable.comp measurable_fst, h.int x U,
    fun E => (D.reg_line _).mpr (h.flat E).reg, ?_, ?_⟩
  · intro E m
    rw [d _ (h.flat E), h.event x U m]
  · intro z hz t
    refine extend_bound x B U V hc t _ ?_ z hz
    intro y hy
    have le := Label.law_sub_le (h.stable hy)
    have i := h.int x U
    have p := (i.sub (integrable_const t)).pos_part
    rw [Deg.score, d y hy, ← h.value x U hy]
    have ct : (∫ _r, t ∂(J.sub y).law) = t * len y := by
      rw [integral_const, Label.law_sub_real (h.stable hy) .univ, Label.cut_univ,
        inf_eq_left.mpr hy.le, smul_eq_mul, mul_comm]
    rw [← ct, ← integral_sub (i.mono_measure le) (integrable_const _)]
    refine le_trans ?_ (integral_mono_measure le (Filter.Eventually.of_forall fun _ => le_max_right ..) p)
    exact integral_mono ((i.mono_measure le).sub (integrable_const _)) (p.mono_measure le)
      (fun _ => le_max_left ..)

end Scene.Spectral
end OAI.NumberTheory.BSD.RADCOM.C11.Spectrum
