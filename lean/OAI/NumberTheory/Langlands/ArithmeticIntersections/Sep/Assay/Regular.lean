module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Assay.Evaluation
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Blk.Block
public import Mathlib.Order.Filter.Ultrafilter.Defs

/-!
# Regular arrows
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

namespace Assay

open scoped Ac Classical

variable {F : Type} [Field F] {B : Type} (s : Assay F B)
  {X Y Z W : s.C} {A D E A' D' : Row s.C}

open Filter Matrix Blk

/-- Arrow invertible at almost every scale (not necessarily invertible
in the category). -/
structure Regular (U : Ultrafilter ℕ+) {A D : Row s.C}
    (f : Mor A.obj D.obj) : Prop where
  same : A.Same D
  dim_eq : A.dim = D.dim
  eventually : ∀ᶠ K in U, ∃ M : Matrix (s.I A.obj K) (s.I D.obj K) F,
    M * s.ev f K = 1 ∧ s.ev f K * M = 1

/-- Formula for evaluation of biproduct map. -/
lemma ev_map_mat (f : Mor X Z) (g : Mor Y W) K :
    s.ev (bip.map f g) K =
    reindex (s.bipI ..) (s.bipI ..)
      (fromBlocks (s.ev f K) 0 0 (s.ev g K)) := by
  ext i j
  obtain ⟨i,rfl⟩ := (s.bipI ..).surjective i
  obtain ⟨j,rfl⟩ := (s.bipI ..).surjective j
  rw [ev_map,re_apply]

/-- Row regrouping for target of tensor map. -/
def mulDst (a : A.Same A') (d : D.Same D') (K : ℕ+) :
    s.Mix A.grade D.grade × s.I A'.obj K × s.I D'.obj K ≃
      s.I (A'.obj ⊗ₒ D'.obj) K :=
  ((Equiv.cast (congrArg₂ s.Mix a.grade_eq d.grade_eq)).prodCongr (.refl _)).trans
    (s.mulI _ _ K)

lemma ev_tensor_mat (a : A.Same A') (d : D.Same D')
    (f : Mor A.obj A'.obj) (g : Mor D.obj D'.obj) K :
    s.ev (f ⊗ₐ g) K =
    stamp (s.mulDst a d K) (s.mulI A D K) (kronecker (s.ev f K) (s.ev g K)) := by
  ext i j
  obtain ⟨⟨m',i',j'⟩,rfl⟩ := (s.mulDst a d K).surjective i
  obtain ⟨⟨m,i,j⟩,rfl⟩ := (s.mulI A D K).surjective j
  rw [stamp_apply]
  simp only [mulDst, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply]
  simp only [s.ev_tMap a d, Equiv.apply_eq_iff_eq]
  rfl

namespace Regular
variable {s} {U : Ultrafilter ℕ+}

lemma ofIso (e : A.Iso D) : s.Regular U e.hom where
  same := e.same
  dim_eq := e.dim_eq
  eventually := .of_forall fun K =>
    ⟨_, s.ev_inv_mul e.toIsoA K, s.ev_mul_inv e.toIsoA K⟩

lemma aid : s.Regular (A := A) (D := A) U (aid A.obj) := ofIso (.refl A)

lemma seq {f : Mor A.obj D.obj} {g : Mor D.obj E.obj}
    (hf : s.Regular U f) (hg : s.Regular U g) : s.Regular U (f ≫ₐ g) where
  same := hf.same.trans hg.same
  dim_eq := hf.dim_eq.trans hg.dim_eq
  eventually := by
    filter_upwards [hf.eventually,hg.eventually] with K i j
    obtain ⟨M,ml,mr⟩ := i
    obtain ⟨N,nl,nr⟩ := j
    rw [s.ev_seq]
    refine ⟨M * N, ?_, ?_⟩
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc N, nl, Matrix.one_mul, ml]
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (s.ev f K), mr, Matrix.one_mul, nr]

lemma eventually_eye {f : Mor A.obj D.obj} (hf : s.Regular U f) :
    ∀ᶠ K in U, ∃ M : Matrix (s.I A.obj K) (s.I D.obj K) F,
      M * s.ev f K = eye ∧ s.ev f K * M = eye := hf.eventually

lemma map {f : Mor A.obj A'.obj} {g : Mor D.obj D'.obj}
    (hf : s.Regular U f) (hg : s.Regular U g) (h : A.Same D) (k : A'.Same D') :
    s.Regular (A := h.sum) (D := k.sum) U (bip.map f g) where
  same := h.left.symm.trans (hf.same.trans k.left)
  dim_eq := by simp [hf.dim_eq, hg.dim_eq]
  eventually := by
    filter_upwards [hf.eventually_eye,hg.eventually_eye] with K i j
    obtain ⟨M,ml,mr⟩ := i
    obtain ⟨N,nl,nr⟩ := j
    rw [s.ev_map_mat]
    refine ⟨reindex (s.bipI ..) (s.bipI ..) (fromBlocks M 0 0 N), ?_, ?_⟩
    · rw [re_mul, blocks_mul, ml, nl, blocks_eye, re_eye, eye_eq]
    · rw [re_mul, blocks_mul, mr, nr, blocks_eye, re_eye, eye_eq]

lemma tensor {f : Mor A.obj A'.obj} {g : Mor D.obj D'.obj}
    (hf : s.Regular U f) (hg : s.Regular U g) :
    s.Regular (A := A * D) (D := A' * D') U (f ⊗ₐ g) where
  same := hf.same.mul hg.same
  dim_eq := by simp [hf.dim_eq, hg.dim_eq]
  eventually := by
    filter_upwards [hf.eventually_eye,hg.eventually_eye] with K i j
    obtain ⟨M,ml,mr⟩ := i
    obtain ⟨N,nl,nr⟩ := j
    rw [s.ev_tensor_mat hf.same hg.same]
    refine ⟨stamp (s.mulI A D K) (s.mulDst hf.same hg.same K) (kronecker M N), ?_, ?_⟩
    · rw [stamp_mul,kron_mul,ml,nl,kron_eye,stamp_eye,eye_eq]
    · rw [stamp_mul,kron_mul,mr,nr,kron_eye,stamp_eye,eye_eq]

end Regular
end Assay
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
