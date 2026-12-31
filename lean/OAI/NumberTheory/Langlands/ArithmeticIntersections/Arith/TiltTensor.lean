module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Ambient
public import OAI.NumberTheory.Langlands.SatTensor
public import OAI.NumberTheory.Langlands.Score.SbScore
public import OAI.NumberTheory.Langlands.Sb.SbPairTensor
public import OAI.NumberTheory.Langlands.IndepPair.ReverseOfStable
import OAI.NumberTheory.Langlands.Score.Bounds
import OAI.NumberTheory.Langlands.Degree.HNMean

/-!
# HN tensor rule with finite-step tilts

The grid implication: a rectangular degree identity and upper bounds on
profits (e.g., tilted convolution) imply the full tensor identity for HN.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R : Arith}

section

variable [Coherent R] {P Q : R.G}

theorem tensorScore (F : Score (Sb P)) (G : Score (Sb Q)) :
    TensorScore F G (F.tensor G) := by
  intro t
  rw [Score.tensor, IndepPair.gt_tensor]
  simp only [Sb.rect_eq_tensor]

theorem TensorScore.eq {F : Score (Sb P)} {G : Score (Sb Q)} {H}
    (h : TensorScore F G H) : H = F.tensor G :=
  Score.ext_gt fun t => (h t).trans (tensorScore _ _ t).symm

namespace TensorList

theorem append {fs fs' : List (Score (Sb P))} {gs gs' : List (Score (Sb Q))} {hs hs'}
    (h : TensorList fs gs hs) (h' : TensorList fs' gs' hs') :
    TensorList (fs ++ fs') (gs ++ gs') (hs ++ hs') := by
  induction h with
  | nil => exact h'
  | cons he _ ih => exact cons he ih

theorem finiteStep {fs : List (Score (Sb P))} {gs : List (Score (Sb Q))} {hs}
    (h : TensorList fs gs hs)
    (hf : ∀ F ∈ fs, F.FiniteStep) (hg : ∀ G ∈ gs, G.FiniteStep) :
    ∀ H ∈ hs, H.FiniteStep := by
  induction h with
  | nil => simp
  | cons he _ ih =>
    rw [he.eq]
    simp only [List.forall_mem_cons] at hf hg ⊢
    exact ⟨Score.FiniteStep.tensor (Sb.pair P Q) hf.1 hg.1, ih hf.2 hg.2⟩

theorem zipWith {fs : List (Score (Sb P))} {gs : List (Score (Sb Q))}
    (e : fs.length = gs.length) : TensorList fs gs (fs.zipWith Score.tensor gs) := by
  induction fs generalizing gs <;> cases gs <;> simp at e
  · exact nil
  · exact cons (tensorScore _ _) (by rename_i ih _ _; exact ih e)

end TensorList

namespace Bundle

variable (A B : R.Bundle)

theorem tilt_cons (F : Score A.Cut) (fs) :
    A.tilt (F :: fs) = A.tilt fs + F.degree := by
  simp [tilt, add_assoc, add_left_comm, add_comm]

theorem tilt_append (fs fs' : List (Score A.Cut)) :
    A.tilt (fs ++ fs') = A.tilt fs + (fs'.map Score.degree).sum := by
  simp [tilt, add_assoc]

theorem rectRule :
    (Sb.pair _ _).RectRule A.degree B.degree (A.tensor B).degree := by
  intro a b ha hb
  rw [Sb.rect_eq_tensor]
  exact d_tensor (d_ne_bot.mp ha) (d_ne_bot.mp hb)

theorem rectRule_tilt {fs : List (Score A.Cut)} {gs : List (Score B.Cut)} {hs}
    (h : TensorList fs gs hs)
    (hf : ∀ F ∈ fs, F.L1) (hg : ∀ G ∈ gs, G.L1) :
    (Sb.pair _ _).RectRule (A.tilt fs) (B.tilt gs) ((A.tensor B).tilt hs) := by
  induction h with
  | nil =>
    rw [A.tilt_nil, B.tilt_nil, (A.tensor B).tilt_nil]
    exact A.rectRule B
  | cons he _ ih =>
    rw [he.eq, tilt_cons, tilt_cons, tilt_cons]
    simp only [List.forall_mem_cons] at hf hg
    exact (ih hf.2 hg.2).tilt hf.1 hg.1

/-- Degrees obtained by adding paired finite flags. -/
def Perturbation (D : Degree A.Cut) (E : Degree B.Cut) (H : Degree (A.tensor B).Cut) :
    Prop :=
  ∃ (fs : List (Score A.Cut)) (gs : List (Score B.Cut)) (hs : List (Score (A.tensor B).Cut)),
    TensorList fs gs hs ∧ (∀ F ∈ fs, F.FiniteStep) ∧ (∀ G ∈ gs, G.FiniteStep) ∧
    D = A.tilt fs ∧ E = B.tilt gs ∧ H = (A.tensor B).tilt hs

theorem stable_perturbation :
    (Sb.pair _ _).Stable (A.Perturbation B) := by
  rintro _ _ _ ⟨fs, gs, hs, h, hf, hg, rfl, rfl, rfl⟩ F G hF hG
  exact ⟨_, _, _, h.cons (tensorScore F G),
    List.forall_mem_cons.mpr ⟨hF, hf⟩, List.forall_mem_cons.mpr ⟨hG, hg⟩,
    (tilt_cons ..).symm, (tilt_cons ..).symm, (tilt_cons ..).symm⟩

end Bundle

end

namespace Bundle

open Probability

variable (A B : R.Bundle)

theorem callUpper [Compatible R] :
    A.degree.CallUpper B.degree (A.tensor B).degree := by
  intro t
  rw [Degree.profit_eq_callPayoff]
  exact le_of_eq (congrArg (Langlands.callPayoff · t) (Compatible.convolution A B))

theorem hn_tensor [Compatible R] :
    (A.tensor B).hn = A.hn.tensor B.hn :=
  (A.rectRule B).hn (A.callUpper B)

variable [Ambient R] {fs : List (Score A.Cut)} {gs : List (Score B.Cut)}
  {hs : List (Score (A.tensor B).Cut)}
  (h : TensorList fs gs hs)
  (hf : ∀ F ∈ fs, F.FiniteStep) (hg : ∀ G ∈ gs, G.FiniteStep)
include h hf hg

theorem callUpper_tilt :
    (A.tilt fs).CallUpper (B.tilt gs) ((A.tensor B).tilt hs) := by
  intro t
  rw [Degree.profit_eq_callPayoff, Ambient.tiltConvolution A B h hf hg]

/-- HN of product with tilts. -/
theorem hn_tilt_tensor :
    ((A.tensor B).tilt hs).hn = (A.tilt fs).hn.tensor (B.tilt gs).hn :=
  (A.rectRule_tilt B h (fun F hF => (hf F hF).bounded.l2.l1)
    (fun G hG => (hg G hG).bounded.l2.l1)).hn (A.callUpper_tilt B h hf hg)

theorem reverse_tilt :
    (Sb.pair _ _).Reverse (A.tilt fs) (B.tilt gs) ((A.tensor B).tilt hs) := by
  refine (A.stable_perturbation B).reverse ⟨_, _, _, h, hf, hg, rfl, rfl, rfl⟩
    (A.rectRule_tilt B h (fun F hF => (hf F hF).bounded.l2.l1)
      (fun G hG => (hg G hG).bounded.l2.l1)) ?_
  rintro _ _ _ ⟨_, _, _, h', hf', hg', rfl, rfl, rfl⟩
  exact A.callUpper_tilt B h' hf' hg'

omit h hf hg

theorem reverse_degree :
    (Sb.pair _ _).Reverse A.degree B.degree (A.tensor B).degree := by
  rw [← A.tilt_nil, ← B.tilt_nil, ← (A.tensor B).tilt_nil]
  exact A.reverse_tilt B .nil (by simp) (by simp)

end Bundle

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
