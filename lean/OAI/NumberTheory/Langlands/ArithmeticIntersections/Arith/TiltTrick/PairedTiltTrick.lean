module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TiltTrick.TiltRun
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TiltTensor
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.FlagProduct
import OAI.Probability.Langlands.CallConvolution
import OAI.NumberTheory.Langlands.ScoreTensorGrid
import OAI.NumberTheory.Langlands.Score.ScoreBounds
import OAI.Probability.Langlands.Call
import OAI.NumberTheory.Langlands.Degree.HNMean
import OAI.NumberTheory.Langlands.Score.Bounds

/-!
# The tilt trick for lists of bounded score pairs
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TiltTrick

open Probability.Langlands

open scoped Ac

variable {R : Arith}

open Filter _root_.MeasureTheory
open scoped _root_.Topology NNReal

variable [Full R] {P Q : R.G} (r : Road R)
  (x : Frame P × Frame Q)
  {F : Score (Sb P)} {G : Score (Sb Q)} {H : Score (Sb (P ⊗ₒ Q))}
  {ε : ℝ}

@[instance_reducible] def joint : Frame (P ⊗ₒ Q) :=
  frame (x.1.bundle.tensor x.2.bundle)

omit [Full R] in
theorem form_joint : (joint x).bundle.form = x.1.bundle.form.tensor x.2.bundle.form :=
  (Bundle.tensor_form ..).symm

private theorem joint_next (e : TensorScore F G H) (hf : F.Bounded) (hg : G.Bounded)
    (θ : ℝ) (i : ℕ) :
    (joint (r.next F θ x.1 i, r.next G θ x.2 i)).bundle.form =
      (r.light (joint x).bundle H θ i).form := by
  rw [form_joint, Road.form_next, Road.form_next, ← Place.Lat.form_tensor, e.eq]
  have k := (r.spec i).flagProduct x.1.bundle x.2.bundle (hf.scale (r.rate θ i))
    (hg.scale (r.rate θ i))
  rw [Score.tensor, IndepPair.tensor_scale] at k
  exact congrArg Place.Lat.form k

variable [Excess R]
include r

private theorem near_joint (e : TensorScore F G H) (hf : F.Bounded) (hg : G.Bounded)
    (he : 0 < ε)
    (D : Degree (Sb P)) (E : Degree (Sb Q)) (K : Degree (Sb (P ⊗ₒ Q))) :
    ∃ y : Frame P × Frame Q,
      Near (x.1.bundle.degree + D + F.degree) (y.1.bundle.degree + D) ε ∧
      Near (x.2.bundle.degree + E + G.degree) (y.2.bundle.degree + E) ε ∧
      Near ((joint x).bundle.degree + K + H.degree) ((joint y).bundle.degree + K) ε := by
  have hh : H.Bounded := e.eq.symm ▸ hf.tensor (Sb.pair P Q) hg
  obtain ⟨n,l,m,u⟩ := ((r.eventually_single (S := Frame P × Frame Q) hf one_pos he Prod.fst D).and
    ((r.eventually_single (S := Frame P × Frame Q) hg one_pos he Prod.snd E).and
      (r.eventually_single hh one_pos he joint K))).exists
  let θ : ℝ := (↑(1 : ℝ≥0) : ℝ) / n
  let f (z : Frame P × Frame Q) i := (r.next F θ z.1 i, r.next G θ z.2 i)
  specialize l f (fun z i => r.form_next _ _ _ _) x
  specialize m f (fun z i => r.form_next _ _ _ _) x
  specialize u f (fun z i => joint_next r z e hf hg _ _) x
  simp only [one_smul] at l m u
  exact (l.and (m.and u)).exists

variable {fs : List (Score (Sb P))} {gs : List (Score (Sb Q))} {hs : List (Score (Sb (P ⊗ₒ Q)))}
  (pair : TensorList fs gs hs)
  (hf : ∀ F ∈ fs, F.Bounded) (hg : ∀ G ∈ gs, G.Bounded)
include pair hf hg

theorem paired (he : 0 < ε) :
    ∃ y : Frame P × Frame Q,
      Near (x.1.bundle.tilt fs) y.1.bundle.degree ε ∧
      Near (x.2.bundle.tilt gs) y.2.bundle.degree ε ∧
      Near ((joint x).bundle.tilt hs) (joint y).bundle.degree ε := by
  induction pair generalizing x ε with
  | nil =>
    rw [Bundle.tilt_nil, Bundle.tilt_nil, Bundle.tilt_nil]
    exact ⟨x,.refl _ he.le,.refl _ he.le,.refl _ he.le⟩
  | @cons F G H fs gs hs e _ ih =>
    rw [List.forall_mem_cons] at hf hg
    obtain ⟨z,h1,h2,h3⟩ := near_joint r x e hf.1 hg.1 (half_pos he)
      (fs.map Score.degree).sum (gs.map Score.degree).sum (hs.map Score.degree).sum
    obtain ⟨y,k1,k2,k3⟩ := ih z hf.2 hg.2 (half_pos he)
    rw [Bundle.tilt_cons, Bundle.tilt_cons, Bundle.tilt_cons]
    exact ⟨y,h1.trans k1,h2.trans k2,h3.trans k3⟩

theorem convolution :
    ((joint x).bundle.tilt hs).hn.law = (x.1.bundle.tilt fs).hn.law ∗
      (x.2.bundle.tilt gs).hn.law := by
  refine measure_ext_of_callPayoff (Degree.hn_l1 _) (integrable_id_conv
    (Degree.hn_l1 _) (Degree.hn_l1 _)) (fun t => ?_)
  let a := rk (⊤ : Sb P)
  let b := rk (⊤ : Sb Q)
  apply sub_eq_zero.mp
  apply abs_nonpos_iff.mp
  apply le_of_forall_pos_le_add
  intro δ hd
  have pos : 0 < 1+a+b :=
    add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg one_pos (rk_nonneg _)) (rk_nonneg _)
  let ε := δ / (1+a+b)
  obtain ⟨y,k1,k2,k3⟩ := paired r x pair hf hg (show 0 < ε from div_pos hd pos)
  simp only [Near,Degree.profit_eq_callPayoff] at k1 k2 k3
  have k := abs_callPayoff_conv_sub_le (Degree.hn_l1 _) (Degree.hn_l1 _)
    (Degree.hn_l1 _) (Degree.hn_l1 _) k1 k2 t
  have e : (joint y).bundle.degree.hn.law =
      y.1.bundle.degree.hn.law ∗ y.2.bundle.degree.hn.law :=
    Compatible.convolution _ _
  rw [← e, Score.law_real_univ, Score.law_real_univ, abs_sub_comm] at k
  refine (abs_sub_le ..).trans ((add_le_add (k3 t) k).trans ?_)
  change ε + (b * ε + a * ε) ≤ 0 + δ
  rw [show ε + (b * ε + a * ε) = (1+a+b)*ε by ring]
  rw [zero_add, show (1+a+b)*ε = δ by exact mul_div_cancel₀ _ pos.ne']

omit pair hf hg

theorem Road.ambient : Ambient R where
  tiltConvolution A B _ _ _ pair hf hg :=
    convolution r (frame A, frame B) pair (fun F h => (hf F h).bounded)
      (fun G h => (hg G h).bounded)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TiltTrick
