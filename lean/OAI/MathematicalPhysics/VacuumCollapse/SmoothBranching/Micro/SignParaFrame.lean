module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.SignWavePath
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.LinearWaveAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.PDOOp

/-!
# Wave frame for the principal-paraproduct evolution
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix

open Filter Set Ultra
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

variable {n : ℕ} {I : Type} {b : Budget}

lemma SkewGen.neg {G : Hy (FOp n I I)} (h : SkewGen b G) : SkewGen b (-G) where
  ord := h.ord.neg
  energy s := by
    obtain ⟨C,hC,h⟩ := h.energy s
    refine ⟨C,hC,h.mono fun h => ⟨h.1, fun u hu => ?_⟩⟩
    rw [LinearMap.neg_apply, wpair, map_neg, pair_neg_right, Complex.neg_re, abs_neg]
    exact h.2 u hu

lemma FrameSize.time_ord {s : ℝ} {F : Hy (SignFrame n I)} (h : FrameSize b s F) :
    OrdOp b 0 (F.Ddot ∘ₗ F.E) :=
  fun t => by
    rw [add_zero]
    obtain ⟨C,hb,hc⟩ := (h.dd t).paste (h.e t)
    exact ⟨C,hc,hb⟩

private lemma neg_signed (F : SignFrame n I) (G) :
    -F.signed (-G) - F.signed G =
      - (F.Ddot ∘ₗ F.E) + - (F.Ddot ∘ₗ F.E) := by
  simp only [SignFrame.signed, LinearMap.comp_neg, LinearMap.add_comp, LinearMap.neg_comp]
  abel

lemma Signed.back [QuantBaseAPI] [EgBaseAPI] [Fintype I] [DecidableEq I]
    {s : ℝ} {k : ℕ} {w : Hy (WC n I)} {l : Hy (Bool → MSym n I I)}
    {F : Hy (SignFrame n I)} {G : Hy (Op (WaveIdx n I) (WaveIdx n I))} {full : Bool}
    (hs : Signed b k w l (F.signed G) full)
    (hf : FrameSize b s F) (back : Bool) :
    SkewGen b (F.signed (genSign back G)) := by
  cases back
  · exact hs.skew
  · have herr : OrdOp b 0 (-F.signed (-G) - F.signed G) := by
      simp only [neg_signed]; exact hf.time_ord.neg.add hf.time_ord.neg
    simpa only [genSign, neg_neg, ↓reduceIte] using
      (skewGen_of_multi (hs.principal.perturb herr) hs.jp).neg

theorem paraFrameAPI [QuantAPI] [EgAPI] [SignStaticAPI] [SignChoice] [SignAPI] :
    ParaFrameAPI where
  frame {n} hn {I} _ c _ {a b} _ {M} {w w'} hw _ back := by
    classical
    let v : Hy (ℝ → ℕ → WC n I) := fun t j => if j = 0 then w t else w' t
    let F : Hy (ℝ → SignFrame n I) := fun t => jetWaveFrame 0 0 (v t)
    let G : Hy (ℝ → Op (WaveIdx n I) (WaveIdx n I)) :=
      fun t => genSign back (WC.paraGen c c (w t))
    have hv : WaveJetOn Budget.base 0 (Icc a b) v :=
      waveJetOn_pathC1 hn (.of_forall isPreconnected_Icc) hw (Budget.base.of_bound (.const _))
    have hf : FrameOn Budget.base 0 (Icc a b) F := hv.frameOn 0
    have hc := ParaCfg.SignLimited.standard c Budget.base
    have hs : SkewOn Budget.base (Icc a b) (fun t => (F t).signed (G t)) :=
      fun _ ht => (((hv.ok ht).model 0).paraGen hc hc).back (hf.size ht) back
    refine ⟨_, _, _, hf.isFrame, fun s => ?_⟩
    obtain ⟨K,hK,h⟩ := hf.level (G := G) hs s
    obtain ⟨C,_,hc⟩ := Budget.bound_base.mp hK
    refine ⟨C, ?_⟩
    rw [add_zero] at h
    filter_upwards [hc,h] with i hl hf
    have hle : K ≤ C := (le_abs_self _).trans (by simpa using hl)
    exact hf.2.mono hle hle

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Micro.paraFrameAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro
