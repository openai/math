module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Splits
import OAI.NumberTheory.BirchSwinnertonDyer.Constructions

/-!
# Jacobians
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Place

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open H.Row Mat
open scoped Classical

variable {A B C D : Slot} {f : Op A B} {g : Op C D} {p : Place}

theorem Cost.kron {s t} (hf : p.Cost f s) (hg : p.Cost g t) :
    p.Cost (f ⍟ g) (s + t) :=
  (Pays.mul hf hg (fun _ => Matrix.opNorm_nonneg _)).smaller
    (Filter.Eventually.of_forall fun i => Matrix.opNorm_kronecker_le (f i) (g i))

theorem Tame.kron (hf : p.Tame f) (hg : p.Tame g) : p.Tame (f ⍟ g) :=
  (hf.choose_spec.kron hg.choose_spec).tame

variable (p)

theorem jac_mm (u : BasisChange B A) {f : Op A C} (hf : f.Surj) :
    p.jac (u.mat ◆ f) = p.jac u.mat + p.jac f := by
  funext i
  simp [jac, Matrix.rdet_mul_of_card _ _ (congrFun u.card i),
    Real.log_mul (u.surj.rdet_pos i).ne' (hf.rdet_pos i).ne', mul_add]

@[simp] theorem jac_one : p.jac (1 : Op A A) = 0 := by funext; simp [jac]

theorem jac_inv (u : BasisChange B A) : p.jac u.inv = -p.jac u.mat :=
  eq_neg_of_add_eq_zero_left (by
    rw [add_comm, ← jac_mm _ _ (show u.inv.Surj from u.symm.surj), u.mi, jac_one])

private theorem rdet_dec {α β : Type} [Fintype α] [Fintype β]
    {d d' : DecidableEq α} {x : ℝ} {m : Matrix α β ℂ}
    (h : @Matrix.rdet _ _ _ _ d m = x) : @Matrix.rdet _ _ _ _ d' m = x := by
  rw [Subsingleton.elim d' d, h]

private theorem det_dec {α : Type} [Fintype α] {d d' : DecidableEq α} {m : Matrix α α ℂ}
    (h : @Matrix.det _ d _ _ _ m = 1) : @Matrix.det _ d' _ _ _ m = 1 := by
  rw [Subsingleton.elim d' d, h]

theorem jac_bidi (hf : f.Surj) (hg : g.Surj) :
    p.jac (f.bidi g) = p.jac f + p.jac g := by
  funext i
  have he : ((f.bidi g) i).rdet = (f i).rdet * (g i).rdet := by
    rw [bidi_apply]
    exact rdet_dec (Matrix.rdet_fromBlocks_zero₁₂₂₁ (f i) (g i))
  simp [jac, he, Real.log_mul (hf.rdet_pos i).ne' (hg.rdet_pos i).ne', mul_add]

theorem jac_kron (hf : f.Surj) (hg : g.Surj) :
    p.jac (f ⍟ g) = C.dim * p.jac f + A.dim * p.jac g := by
  funext i
  have he : ((f ⍟ g) i).rdet = (f i).rdet ^ C.card i * (g i).rdet ^ A.card i := by
    exact rdet_dec (Matrix.rdet_kronecker (f i) (g i))
  simp only [Pi.add_apply, Pi.mul_apply, jac, he,
    Real.log_mul (pow_ne_zero _ (hf.rdet_pos i).ne') (pow_ne_zero _ (hg.rdet_pos i).ne'),
    Real.log_pow, Shape.dim]
  ring

theorem jac_unitary {u : BasisChange B A} (h : u.Unitary) : p.jac u.mat = 0 := by
  have he (i) : (u.mat i).rdet = 1 :=
    Matrix.rdet_of_coiso (congrFun (show u.mat ◆ u.mat.adj = 1 by rw [h.adj_mat, u.mi]) i)
  funext; simp [jac, he]

@[simp] theorem jac_perm (s : Reindex A B) : p.jac (s.mat ℂ) = 0 := by
  simpa only [BasisChange.perm_mat] using p.jac_unitary (BasisChange.Unitary.perm s)

@[simp] theorem jac_shear : p.jac (BasisChange.shear f).mat = 0 := by
  funext i
  have he : (((BasisChange.shear f).mat) i).det = 1 := by
    rw [BasisChange.shear_mat, block_apply]
    exact det_dec ((Matrix.det_fromBlocks_zero₂₁ 1 (f i) 1).trans (show _ = 1 by simp))
  rw [jac, Matrix.rdet_square, he]; simp

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Place
