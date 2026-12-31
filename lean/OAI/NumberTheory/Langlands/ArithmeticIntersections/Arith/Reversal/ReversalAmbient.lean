module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.ReversalSlope
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Ambient
public import OAI.NumberTheory.Langlands.Score.SbScore
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TiltTensor
import OAI.NumberTheory.Langlands.Score.Bounds
import OAI.NumberTheory.Langlands.RankedMoments
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.ReversalTorCut

/-!
# Reversal preserves tilted convolution
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal

open scoped Ac

variable {R : Arith} {S : Arith} (r : Reversal R S)

section

variable [Coherent R] [Coherent S] {P Q : R.G}

theorem score_tensor (F : Score (Sb P)) (G : Score (Sb Q)) :
    (r.flipMul P Q).score (F.tensor G) =
      ((r.flip P).score F).tensor ((r.flip Q).score G) :=
  RankFlip.score_tensor _ _ _ (Sb.pair P Q) _ r.flipMul_left r.flipMul_right F G

theorem tensorList {fs : List (Score (Sb P))} {gs : List (Score (Sb Q))} {hs}
    (h : TensorList fs gs hs) :
    TensorList (fs.map (r.flip P).score) (gs.map (r.flip Q).score)
      (hs.map (r.flipMul P Q).score) := by
  induction h with
  | nil => exact .nil
  | cons e _ ih =>
    refine .cons ?_ ih
    rw [e.eq,score_tensor]
    exact tensorScore (R := S) _ _

theorem reverses_tilt {A : R.Bundle} {B : S.Bundle} {f : RankFlip A.Cut B.Cut}
    (h : f.Reverses A.degree B.degree) {fs : List (Score A.Cut)} (hf : ∀ F ∈ fs, F.FiniteStep) :
    f.Reverses (A.tilt fs) (B.tilt (fs.map f.score)) := by
  induction fs with
  | nil => simpa
  | cons F _ ih =>
    rw [List.forall_mem_cons] at hf
    rw [List.map_cons, Bundle.tilt_cons, Bundle.tilt_cons]
    exact (ih hf.2).add (f.reverses_score hf.1.bounded.l2.l1)

include r in
theorem tiltConvolution (h : TiltConvolution R) : TiltConvolution S := by
  intro A B fs gs hs e hf hg
  apply conv_of_neg
  rw [← (reverses_tilt (r.symm.reversesMul A B) (e.finiteStep hf hg)).law,
    ← (reverses_tilt (r.symm.reverses A) hf).law, ← (reverses_tilt (r.symm.reverses B) hg).law]
  refine h _ _ (r.symm.tensorList e) ?_ ?_
  · intro _ hm
    obtain ⟨F,hF,rfl⟩ := List.mem_map.mp hm
    exact RankFlip.finiteStep_score _ (hf _ hF)
  · intro _ hm
    obtain ⟨F,hF,rfl⟩ := List.mem_map.mp hm
    exact RankFlip.finiteStep_score _ (hg _ hF)

end

include r in
theorem ambient [Ambient R] : Ambient S := by
  let := r.compatible
  let := r.complete
  exact { tiltConvolution := r.tiltConvolution Ambient.tiltConvolution }

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal
