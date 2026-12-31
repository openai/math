module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ProbeHarmonicGrading
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Lens
public import OAI.Analysis.AsymptoticField.Periodic
import OAI.Analysis.VectorCalculus.RayIntegrals
import OAI.Analysis.AsymptoticField.Derivative
import OAI.Analysis.AsymptoticField.FrequencyBand
import OAI.Analysis.AsymptoticField.MultiPCF
import OAI.Analysis.AsymptoticField.Point
import OAI.Analysis.AsymptoticField.Integral

/-! # Probe Fourier coefficients of symbols -/

open OAI.Analysis.AsymptoticField GaugeSpace
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.Asymptotic.Prism

open scoped FastCol
open Filter Topology PressureFeedback NonlinearStack SymbolAlgebra DifferentialLayer

variable [Scale] {I : Type} [Fintype I] [DecidableEq I]
variable {w : World I} (hw : w.OK) (k : I)
open Set

omit [Fintype I] in
lemma line_mem {p : Pt I} (hp : p ∈ w.S) (a : 𝓡) : p + a • ea k ∈ w.S := by
  simpa [ea] using hp

include hw

lemma line_reg (f : w.Sym) :
    RegularOn (fun pa : Pt I × 𝓡 => line k pa.1 f pa.2) (w.S ×ˢ univ) :=
  (hw.reg f).comp (RegularOn.id.fst.add (RegularOn.id.snd.smul (.const _)))
    (fun _ hp => line_mem k hp.1 _)

lemma line_ni (p : Pt I) (f : w.Sym) {S} :
    NearlyInternalOn (line k p f) S := by
  by_cases h : p ∈ w.S
  · exact (line_reg hw k f).ni.comp (f := fun x => (p, x))
      ((NearlyInternalOn.const _).prod NearlyInternalOn.id)
      (fun _ _ => ⟨h, trivial⟩)
  · -- Also outside the world (dummy values).
    have eq (a) : line k p f a = f w.box.base :=
      f.fallback _ (by simpa [hw.here_mem, ea] using h)
    rw [funext eq]
    exact NearlyInternalOn.const _

lemma line_periodic {p} (hp : p ∈ w.S) (f : w.Sym) :
    Function.Periodic (fun a => (line k p f a : 𝓒)) 1 := by
  intro a
  dsimp only [line]
  rw [add_smul, one_smul, ← add_assoc]
  exact congrArg _ (hw.loops f k _ (line_mem k hp _))

private lemma coeff_bound (p : Pt I) (m : 𝓡) {f : w.Sym} {C : ℝ}
    (h : ∀ a, ‖line k p f a‖ ≤ C) :
    ‖pcf 1 (fun a => (line k p f a : 𝓒)) m‖ ≤ C :=
  norm_pcf_le one_ne_zero (line_ni hw k p f).ofReal (fun _ _ => by
    rw [norm_algebraMap']; exact h _) _

/-- Probe coefficient on line through the given point. -/
def lineCF (p : Pt I) (m : 𝓡) : w.Sym →L[𝓡] 𝓒 :=
  LinearMap.mkContinuous
    { toFun := fun f => pcf 1 (fun a => (line k p f a : 𝓒)) m
      map_add' := by
        intro f g
        rw [← pcf_add (line_ni hw k p f).ofReal
          (line_ni hw k p g).ofReal]
        simp [line]
      map_smul' := by
        intro a f
        rw [Algebra.smul_def _ (pcf ..), ← pcf_cmul _ (line_ni hw k p f).ofReal]
        simp [line] }
    1 (fun f => by rw [one_mul]; exact coeff_bound hw k p m (fun _ => f.norm_apply_le _))

lemma norm_lineCF_le (p : Pt I) (m : 𝓡) {f : w.Sym} {C : ℝ}
    (h : ∀ a, ‖line k p f a‖ ≤ C) :
    ‖lineCF hw k p m f‖ ≤ C :=
  coeff_bound hw k p m h

lemma norm_lineCF (p : Pt I) (m : 𝓡) (f : w.Sym) : ‖lineCF hw k p m f‖ ≤ ‖f‖ :=
  coeff_bound hw k p m (fun _ => f.norm_apply_le _)

lemma lineCF_apply (p : Pt I) (m : 𝓡) (f : w.Sym) :
    lineCF hw k p m f = pcf 1 (fun a => (line k p f a : 𝓒)) m := rfl

lemma lineCF_reg (m) (f : w.Sym) : RegularOn (fun p => lineCF hw k p m f) w.S :=
  RegularOn.pcf_one ((line_reg hw k f).ofReal.mono (prod_mono_right (subset_univ _)))
    (.const m) hw.open_S

variable {p : Pt I} {f g : w.Sym}

omit hw in
lemma line_dirDerivWithin (hp : p ∈ w.S) (v)
    (e : ∀ p ∈ w.S, g (w.here p) = dirDerivWithin univ v (fun q => f (w.here q)) p) (a : 𝓡) :
    dirDerivWithin univ v (fun q => line k q f a) p = line k p g a := by
  unfold line
  rw [e _ (line_mem k hp a), ← dirDerivWithin_comp_add_right]

lemma lineCF_dirDerivWithin (hp : p ∈ w.S) (m) (v)
    (e : ∀ p ∈ w.S, g (w.here p) = dirDerivWithin univ v (fun q => f (w.here q)) p) :
    dirDerivWithin univ v (fun q => lineCF hw k q m f) p = lineCF hw k p m g := by
  simp only [lineCF_apply]
  rw [(line_reg hw k f).dirDerivWithin_pcf_real (F := fun p => line k p f) hw.open_S hp]
  simp only [line_dirDerivWithin k hp v e]

lemma lineCF_slide (hp : p ∈ w.S) {m : 𝓡} (hm : m ∈ cInt) (x : 𝓡) (f : w.Sym) :
    lineCF hw k (p + x • ea k) m f = cchar 1 m x * lineCF hw k p m f := by
  simp only [lineCF_apply, line, add_assoc, ← add_smul]
  exact pcf_translate (line_ni hw k p f).ofReal (line_periodic hw k hp f) hm x

private lemma lineCF_intervalIntegral {a b : 𝓡} (m) {q : 𝓡 → Pt I}
    (hq : NearlyInternalOn q (uIcc a b)) (hq' : MapsTo q (uIcc a b) w.S)
    (e : ∀ x, line k p g x = intervalIntegral a b (fun t => line k (q t) f x)) :
    lineCF hw k p m g = intervalIntegral a b (fun t => lineCF hw k (q t) m f) := by
  have ni : NearlyInternalOn (fun z => line k (q z.2) f z.1) (univ ×ˢ uIcc a b) :=
    (line_reg hw k f).ni.comp (S := univ ×ˢ uIcc a b) (f := fun z : 𝓡 × 𝓡 => (q z.2, z.1))
      ((hq.comp NearlyInternalOn.id.snd (fun _ h => h.2)).prod NearlyInternalOn.id.fst)
      (fun _ h => ⟨hq' h.2, trivial⟩)
  have rel (x) : (line k p g x : 𝓒) = intervalIntegral a b (fun t => (line k (q t) f x : 𝓒)) := by
    rw [e, ← intervalIntegral_ofReal
      (ni.comp ((NearlyInternalOn.const x).prod NearlyInternalOn.id) (fun _ h => ⟨trivial, h⟩))]
  simp only [lineCF_apply, rel]
  exact pcf_intervalIntegral (F := fun x t => (line k (q t) f x : 𝓒))
    (ni.ofReal.mono (prod_mono_left (subset_univ _))) _

lemma lineCF_avg (hp : p ∈ w.S) (m) (j : I) (f : w.Sym) :
    lineCF hw k p m (A.avg j f) = intervalIntegral 0 1 (fun t => lineCF hw k (p + t • ea j) m f) := by
  refine lineCF_intervalIntegral hw k m
    ((NearlyInternalOn.const p).add (NearlyInternalOn.id.smul (.const _)))
    (fun t _ => line_mem j hp t) ?_
  intro x
  unfold line
  rw [hw.avg _ _ (line_mem k hp _)]
  simp_rw [add_right_comm p (x • ea k)]

lemma lineCF_prim (hp : p ∈ w.S) (m) (f : w.Sym) :
    lineCF hw k p m (A.prim f) = intervalIntegral w.start p.1
      (fun t => lineCF hw k (t, p.2) m f) := by
  refine lineCF_intervalIntegral hw k m (NearlyInternalOn.id.prod (.const p.2))
    (fun _ ht => ⟨hw.ord.uIcc_subset hw.start hp.1 ht, hp.2⟩) ?_
  intro x
  unfold line
  rw [hw.prim _ (line_mem k hp _)]
  simp [ea]

lemma lineCF_deriv (hp : p ∈ w.S) (m) (j : I) (f : w.Sym) (a) :
    HasDerivAt (fun x : 𝓡 => lineCF hw k (p + x • ea j) m f)
      (lineCF hw k (p + a • ea j) m (w.daAngle j f)) a := by
  have ha := line_mem j hp a
  rw [← lineCF_dirDerivWithin hw k ha m _
    (fun _ => hw.daAngle j f), dirDerivWithin, fderivWithin_univ]
  exact ((lineCF_reg hw k m f).diff.differentiableAt
    (hw.open_S.mem_nhds ha)).hasFDerivAt.comp_hasDerivAt a
      (f := fun x => p + x • ea j) (hasDerivAt_add_smul ..)

lemma lineCF_probe (hp : p ∈ w.S) {m} (hm : m ∈ cInt) (f : w.Sym) :
    lineCF hw k p m (w.daAngle k f) = cfreq 1 m * lineCF hw k p m f := by
  have d := lineCF_deriv hw k hp m k f 0
  simp only [lineCF_slide hw k hp hm] at d
  simpa using d.unique ((hasDerivAt_cchar ..).mul_const _)

lemma lineCF_loop (hp : p ∈ w.S) (m) (j : I) (f : w.Sym) :
    lineCF hw k (p + ea j) m f = lineCF hw k p m f := by
  have l (a) : line k (p + ea j) f a = line k p f a := by
    unfold line; rw [add_right_comm]
    exact hw.loops f j _ (line_mem k hp a)
  simp only [lineCF_apply, l]

lemma lineCF_zero (hp : p ∈ w.S) (f : w.Sym) :
    lineCF hw k p 0 f = A.avg k f (w.here p) := by
  rw [lineCF_apply, pcf_zero, inv_one, one_smul,
    intervalIntegral_ofReal (line_ni hw k p f), hw.avg _ _ hp]
  rfl

lemma lineCF_mul (m) (h : ∀ a, line k p f a = f (w.here p)) (g : w.Sym) :
    lineCF hw k p m (f * g) = (f (w.here p) : 𝓒) * lineCF hw k p m g := by
  unfold line at h
  simp only [lineCF_apply, line, A.mul_apply, h, map_mul]
  exact pcf_cmul _ (line_ni hw k p g).ofReal m

end PressureFeedback.Asymptotic.Prism

end

end OAI.MathematicalPhysics.NavierStokes
