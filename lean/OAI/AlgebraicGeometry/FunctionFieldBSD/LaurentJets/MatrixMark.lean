module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.LaurentJets.AtMark
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.Local

/-!
# Matrix expansions at marks
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Panel

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Surf BFlag

variable {k : Type} [Field k] [IsAlgClosed k] {d : ℕ} (P : Panel k d) {n : ℕ}


open Jet Scheme Matrix

variable (hn : 0 < n)
variable {I J : Type} [Fintype I] [DecidableEq I]

/-- Preset raw invertible matrices at the chosen geometric marks. -/
lemma patch_unit_matrix (M : ∀ s, Matrix I I (P.ptD hn s).O)
    (h : ∀ s, IsUnit (M s)) :
    ∃ A : Matrix I I (P.D n).R0, IsUnit A ∧ ∀ s, A.map (P.ptD hn s).r0 = M s := by
  obtain ⟨y,hy⟩ := lift_pi (A := fun p : (P.D n).GeomPt ↦ (Matrix I I p.O)ˣ)
    (P.ptD_injective hn) (fun s ↦ (h s).unit)
  refine ⟨R0.mat fun p ↦ (y p).val, ?_, fun s ↦ ?_⟩
  · rw [← isEquiv_square, R0.isEquiv_iff]; intro p
    rw [R0.eval_mat, isEquiv_square]
    exact (y p).isUnit
  · rw [R0.eval_mat,hy]
    rfl

variable [ExpansionLaw]

omit [Fintype I] [DecidableEq I] in
lemma map_expn_congr {A B : Matrix I J (P.D n).R0}
    (h : ∀ s, A.map (P.ptD hn s).r0 = B.map (P.ptD hn s).r0) :
    A.map (P.expn n) = B.map (P.expn n) :=
  Matrix.ext fun i j ↦ P.expn_congr hn fun s ↦ congrArg (fun M ↦ M i j) (h s)

lemma unit_of_vert_inverse_matrix {A : Matrix I I (P.D n).R0}
    {Z : Matrix I I (Jet k (Mark d) n)}
    (hv : ∀ i j, (Z i j).Vert 0)
    (h : Z * A.map (P.expn n) = 1) (s : Mark d) : IsUnit (A.map (P.ptD hn s).r0) := by
  have vd : Z.det.Vert 0 := by
    let Z' : Matrix I I (V k (Mark d) n) := of fun i j ↦ ⟨Z i j, hv i j⟩
    have e : Z'.map (V k (Mark d) n).val.toRingHom = Z := rfl
    rw [← e, rmap_det]
    exact Z'.det.prop
  rw [isUnit_iff_isUnit_det, rmap_det]
  refine P.unit_of_vert_inverse hn vd ?_ s
  rw [← rmap_det, ← det_mul, h, det_one]

def paintExpn (n w : ℕ) : (P.D n).R0 →+* Band k (Mark d) n w where
  toFun r := paint w (P.expn n r)
  map_zero' := by simp
  map_one' := by simp
  map_add' := by simp
  map_mul' a b := by rw [map_mul, paint_mul _ (P.vert_expn a).toHor (P.vert_expn b).toHor]

lemma paintExpn_vert (w) (r : (P.D n).R0) : (P.paintExpn n w r).Vert 0 :=
  (P.vert_expn r).paint _

lemma paintExpn_unit (w) {M : Matrix I I (P.D n).R0}
    (h : ∀ s, IsUnit (M.map (P.ptD hn s).r0)) : IsUnit (M.map (P.paintExpn n w)) := by
  obtain ⟨A,hA,eq⟩ := P.patch_unit_matrix hn _ h
  have : M.map (P.paintExpn n w) = A.map (P.paintExpn n w) :=
    congrArg (fun Z => Z.map (paint w)) (P.map_expn_congr hn eq).symm
  rw [this]
  exact hA.map (P.paintExpn n w).mapMatrix

end OAI.AlgebraicGeometry.FunctionFieldBSD.Panel
