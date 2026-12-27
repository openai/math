module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Compat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.SlopeDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.Strong
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Measure
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.TensorCut

/-!
# Ordinary tensor compatibility follows
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H

open BSD.H.Bundles BSD.SharedCat _root_.CategoryTheory CategoryTheory MonoidalCategory

variable {A : Arith} (X : A.C) [Bundle X]

theorem call_cutD (s : ℝ) : (cutD X).call s = H0 X (-s) := by
  unfold Degree.call H0 Hcut betweenH
  congr 1
  ext v
  simp only [_root_.Set.mem_ofPred_eq,bot_le,le_top,true_and,cutD_rat]
  apply exists_congr; intro x; apply and_congr_right; intro hx
  rw [cutD_val hx,cutChi,neg_mul,sub_eq_add_neg]

theorem put_cutD (s : ℝ) : (cutD X).put s = H1 X (-s) := by
  rw [Degree.put,call_cutD,cutD_top,size_cut_top,H1,chi,neg_mul, ← sub_eq_add_neg]

theorem law_cutD : (cutD X).law = sigma X :=
  (cutD X).law_eq (integrable_sigma X) fun s ↦ by
    rw [call_cutD,H0_eq_integral]
    simp only [sub_eq_add_neg]

theorem FrameCompat.tensorSlope (A : Arith) [FrameCompat A] : TensorSlope A where
  sigma_tensor X Y _ _ := by
    rw [← law_cutD, ← law_cutD, ← law_cutD]
    exact (FrameCompat.frame X Y).law_eq


theorem cutFrameOps (X Y : A.C) :
    FrameOps (fun x : Cut X ↦ cylL x Y) (cylR X) where
  l_inf _ _ := inf_tensorCut _ _ _
  l_sup _ _ := sup_tensorCut _ _ _
  l_top := tensorCut_top_top _ _
  r_inf _ _ := tensorCut_inf _ _ _
  r_sup _ _ := tensorCut_sup _ _ _
  r_top := tensorCut_top_top _ _
  rect x y := by rw [cylL,cylR, ← tensorCut_eq_inf,size_tensorCut]

theorem cutFrame (Y : A.C) [Bundle Y]
    (upper : ∀ (p : Tilt (Cut X)) (q : Tilt (Cut Y)) (s : ℝ),
      ((cutD _).tilt (p.via (cylL · Y) ++ q.via (cylR X))).call s ≤
        ((cutD X).tilt p).conv ((cutD Y).tilt q) s) :
    Frame (cutD X) (cutD Y) (cutD (X ⊗ Y)) (cylL · Y) (cylR X) where
  toFrameOps := cutFrameOps X Y
  lower_l x hx := by
    replace hx := (cutD_rat _).mp hx
    rw [cylL,(hx.tensor (rational_top Y)).cutD,hx.cutDeg_tensor_top,size_cut_top,
      cutD_top,cutD_val hx,add_comm]
  lower_r y hy := by
    replace hy := (cutD_rat _).mp hy
    rw [cylR,((rational_top X).tensor hy).cutD,hy.cutDeg_top_tensor,size_cut_top,
      cutD_top,cutD_val hy,add_comm]
  upper := upper

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H
