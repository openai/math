module

public import OAI.NumberTheory.Langlands.AG.CubeBar
public import OAI.NumberTheory.Langlands.AG.LinePic
import OAI.NumberTheory.Langlands.AG.QC.Line.Frame.FrameMul
import OAI.NumberTheory.Langlands.AG.QC.Sec.Scale
import OAI.NumberTheory.Langlands.AG.QC.Sec.TensorSec
import OAI.NumberTheory.Langlands.AG.Space.Gamma

/-! # Homogenization by Horner's rule -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG.Lyn

open _root_.CategoryTheory Space QC
open scoped Polynomial

variable {k : Type} [CommRing k]

/-- Universal polynomial point of the line. -/
def polyPoint (K : CommAlgCat.{0} k) : Lyn (Spec K) (Bar.Poly K) :=
  (chart _ 0).app (Bar.C K, fun _ => Polynomial.X)

lemma ofPoint_polyPoint (K : CommAlgCat.{0} k) :
    ofPoint (polyPoint K) = Bar.ofSpec K ≫ chart _ 0 :=
  (ofPoint_comp ..).symm

/-- Infinity. -/
def topPoint (K : CommAlgCat.{0} k) : Lyn (Spec K) K :=
  (top _).app (𝟙 K)

variable {K : CommAlgCat.{0} k}

local notation "O" => O1 (Spec K)

lemma section_monic [Nontrivial K] (p : Polynomial K) (hp : p.Monic) :
    ∃ (L : Line (Lyn (Spec K))) (s v : L.sheaf.Sec)
      (e : L.Frame (polyPoint K)) (u : L.Frame (topPoint K)),
      L.cls = p.natDegree • (O).cls ∧
      e.coeff (s.eval _) = p ∧ u.coeff (s.eval _) = 1 ∧ e.coeff (v.eval _) = 1 := by
  induction hd : p.natDegree generalizing p with
  | zero =>
    obtain rfl := hp.natDegree_eq_zero.mp hd
    let s : (Line.one (Lyn (Spec K))).sheaf.Sec := Sec.ofHom (𝟙 _)
    exact ⟨_,s,s,.one _,.one _, by rw [Line.cls_one,zero_smul], rfl,rfl,rfl⟩
  | succ d ih =>
    have hq : p.divX.natDegree = d := by
      rw [Polynomial.natDegree_divX_eq_natDegree_tsub_one,hd]; rfl
    have hm : p.divX.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff, hq, Polynomial.coeff_divX, ← hd]
      exact hp
    obtain ⟨L,s,v,e,u,hc,he,hu,hv⟩ := ih _ hm hq
    let M := Line.mul O L
    let a := readFunctions (π (Spec K)) (p.coeff 0)
    let d₀ : (O).Frame (polyPoint K) := frame 0 _
    let d₁ : (O).Frame (topPoint K) := frame 1 _
    have e₀ : d₀.coeff ((Xc _ 0).eval _) = 1 := frame_self ..
    have e₁ : d₀.coeff ((Xc _ 1).eval _) = Polynomial.X := frame_ne _ (by decide)
    have u₁ : d₁.coeff ((Xc _ 1).eval _) = 1 := frame_self ..
    have u₀ : d₁.coeff ((Xc _ 0).eval _) = 0 := frame_ne _ (by decide)
    refine ⟨M,(Xc _ 1).tensor s + ((Xc _ 0).tensor v).map (a.scaleEnd M.sheaf),
      (Xc _ 0).tensor v,d₀.mul e,d₁.mul u, ?_, ?_, ?_, ?_⟩
    · rw [show M = Line.mul O L from rfl, Line.cls_mul, hc,succ_nsmul',add_comm]
    · rw [Sec.eval_add, Line.Frame.coeff_add, Sec.eval_map, Sec.scaleEnd_app, Line.Frame.coeff_smul,
        Sec.eval_tensor, Sec.eval_tensor, Line.Frame.coeff_mul,Line.Frame.coeff_mul,e₀,e₁,
        he,hv,one_mul,mul_one]
      exact Polynomial.X_mul_divX_add p
    · rw [Sec.eval_add, Line.Frame.coeff_add, Sec.eval_map, Sec.scaleEnd_app, Line.Frame.coeff_smul,
        Sec.eval_tensor, Sec.eval_tensor, Line.Frame.coeff_mul,Line.Frame.coeff_mul,u₀,u₁,hu,
        one_mul, zero_mul,mul_zero,add_zero]
    · rw [Sec.eval_tensor, Line.Frame.coeff_mul,e₀,hv,one_mul]

end OAI.NumberTheory.Langlands.AG.Lyn
