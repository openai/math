module
public import OAI.NumberTheory.BSD.AG.Rel.Semi
public import OAI.NumberTheory.BSD.AG.Rel.FormCalc
import OAI.NumberTheory.BSD.AG.VB.TensorExact

/-!
# Closure properties for Semi

Pass to a common multiplication cover by further multiplication,
then calculate directly with a splitting iso for each bundle.
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.C11.AuxGeom.SemiCalc

open AG
open scoped AuxFast Matrix

local notation "Mat" R:max => Matrix (Fin 2) (Fin 2) R
local notation "μ" n:max => (n • Map.id : Map surf surf)
local notation "pow!" E:max n:max => VB.pi (fun _ : Fin n => E)

variable {E F : VB surf.sp} {A A' : Mat ℝ} {L : Line surf.sp} {B : Mat ℤ}

private def oneIso (E : VB surf.sp) : E ≃ᵥ pow! E 1 where
  hom := VB.Hom.pi fun _ => E.id
  inv := VB.proj _ 0
  inv_hom := rfl
  hom_inv := VB.pi_ext (fun i => by fin_cases i; rfl)

private def flatten (E : VB surf.sp) (r s : ℕ) : pow! (pow! E s) r ≃ᵥ pow! E (r*s) where
  hom := VB.Hom.pi fun i =>
    let p : Fin r × Fin s := finProdFinEquiv.symm i
    (VB.proj (fun _ => E) p.2).comp (VB.proj (fun _ => pow! E s) p.1)
  inv := VB.Hom.pi fun i => VB.Hom.pi fun j => VB.proj _ (finProdFinEquiv (i,j))
  inv_hom := VB.pi_ext (fun i => VB.pi_ext (fun j => by
    let p (ij : Fin r × Fin s) :=
      (VB.proj (fun _ => E) ij.2).comp (VB.proj (fun _ => pow! E s) ij.1)
    change p (finProdFinEquiv.symm (finProdFinEquiv (i,j))) = p (i,j)
    rw [Equiv.symm_apply_apply]))
  hom_inv := VB.pi_ext (fun i => by
    change VB.proj _ (finProdFinEquiv (finProdFinEquiv.symm i)) = VB.proj (fun _ => E) i
    rw [Equiv.apply_symm_apply])

private def tensorIso (L L' : Line surf.sp) (r s : ℕ) :
    (pow! L.vb r).tensor (pow! L'.vb s) ≃ᵥ pow! (L + L').vb (r*s) :=
  (VB.piTensor ..).trans <|
    (VB.Iso.pi fun _ =>
      (VB.tensorPi ..).trans <|
        VB.Iso.pi fun _ => VB.lineTensorLine ..).trans (flatten _ r s)

private def Split (E : VB surf.sp) (A : Mat ℝ) (n : ℕ) : Prop :=
  ∃ (L : Line surf.sp) (B : Mat ℤ), Form L B ∧
    B.map (↑) = (n : ℝ)^2 • A ∧
    ∃ r : ℕ, Nonempty (E.pull (μ n).hom ≃ᵥ pow! L.vb r)

theorem line (h : Form L B) : Semi L.vb (B.map (↑)) := by
  refine ⟨h.symm.map _, 1, one_pos, L, B, h, by simp, 1, ?_⟩
  rw [one_smul]
  exact ⟨oneIso _⟩

variable [Curve.CubeAPI]

theorem dual (h : Semi E A) : Semi E.dual (-A) := by
  obtain ⟨n,hn,L,B,hL,e,r,⟨d⟩⟩ := h.split
  refine ⟨h.symm.neg,n,hn,-L,-B,hL.neg,?_,r,?_⟩
  · rw [smul_neg,← e]
    ext
    simp
  · exact ⟨d.symm.dual.trans (VB.piDual _)⟩

private theorem Split.more {n} (h : Split E A n) (m : ℕ) : Split E A (n * m) := by
  obtain ⟨L,B,hL,e,r,⟨d⟩⟩ := h
  refine ⟨_,_,hL.mul_n m,?_,r,?_⟩
  · rw [Nat.cast_mul,mul_comm,mul_pow,mul_smul,← e]
    ext
    rw [Matrix.map_apply,Matrix.smul_apply]
    simp
  · rw [mul_smul,← Map.id_comp (μ m),← Map.nsmul_comp]
    exact ⟨d.pull (μ m).hom⟩

theorem tensor (h : Semi E A) (h' : Semi F A') :
    Semi (E.tensor F) (A + A') := by
  obtain ⟨n,hn,hs⟩ := h.split
  obtain ⟨m,hm,hs'⟩ := h'.split
  have hs' : Split F A' (n * m) := by rw [mul_comm]; exact Split.more hs' n
  obtain ⟨L,B,hL,e,r,⟨d⟩⟩ := Split.more hs m
  obtain ⟨L',B',hL',e',s,⟨d'⟩⟩ := hs'
  refine ⟨h.symm.add h'.symm,n*m,Nat.mul_pos hn hm,
    L+L',B+B',hL.add hL',?_,r*s,?_⟩
  · rw [smul_add,← e,← e']
    ext
    simp
  · exact ⟨(d.tensor d').trans (tensorIso ..)⟩

theorem twist (h : Semi E A) (h' : Form L B) :
    Semi (E.twist L) (A + B.map (↑)) :=
  (tensor h (line h')).iso (VB.tensorLine E L)

theorem pull_lin (h : Semi E A) (D : Mat ℤ) :
    Semi (E.pull (Map.lin D).hom) ((D.map (↑))ᵀ * A * D.map (↑)) := by
  obtain ⟨n,hn,L,B,hL,e,r,⟨d⟩⟩ := h.split
  refine ⟨?_,n,hn,_,_,hL.lin D,?_,r,?_⟩
  · rw [Matrix.IsSymm,Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,
      h.symm.eq,mul_assoc]
  · rw [← Matrix.smul_mul,← Matrix.mul_smul,← e]
    ext
    simp [Matrix.mul_apply]
  · have hc : (Map.lin D).comp (μ n) = (μ n).comp (Map.lin D) := by
      rw [(Map.Additive.lin D).comp_nsmul,Map.comp_id,Map.nsmul_comp,Map.id_comp]
    rw [← VB.pull_comp,← Map.comp_hom,hc]
    exact ⟨d.pull (Map.lin D).hom⟩

end OAI.NumberTheory.BSD.C11.AuxGeom.SemiCalc
