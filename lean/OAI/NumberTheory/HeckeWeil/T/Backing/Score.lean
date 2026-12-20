module
public import OAI.NumberTheory.HeckeWeil.T.Backing.Defs

/-!
# Choi inheritance for sparse scores
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis (View)
open scoped Classical

variable {E K : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Field K]

variable {C : Tariff K}
variable {X Y : Type} [Finite X] [Finite Y]

open scoped Kronecker

namespace Backing

variable {P : Price E C} (B : Backing P)
variable {V : View E X} {W : View E Y}

/-- Sparse Choi bound by zero-padding. -/
lemma sparse (hv : V.Separates) (hw : W.Separates) (A : Matrix Y X B.F) (T) :
    P.book.vval W (mv (A.map B.e) T) ≤
      P.book.vval V T + B.Q.choi V W A + C.feeOp (A.map B.e) := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  let := Fintype.ofFinite V.Space
  let := Fintype.ofFinite W.Space
  let f := Prod.map W.encode V.encode
  let A' := Matrix.of fun y x => View.push f (Function.uncurry A) (y, x)
  have eq (U) : mv (A'.map B.e) U = W.expand (mv (A.map B.e) (U ∘ V.encode)) := by
    ext y
    simp only [A', mv_apply, View.expand, View.push_apply, Matrix.map_apply, Matrix.of_apply,
      Fintype.sum_prod_type, map_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.sum_comm]
    by_cases h : W.encode z = y <;> simp [f, Prod.ext_iff, h, apply_ite B.e]
  have fee : C.feeOp (A'.map B.e) ≤ C.feeOp (A.map B.e) := by
    refine (C.feeOp_le ..).mpr fun U => ?_
    rw [eq]
    refine le_trans ?_ ((C.mass_mv (A.map B.e) (U ∘ V.encode)).trans (add_le_add ?_ le_rfl))
    · rw [C.mass_eq, C.mass_eq]
      refine soft_inj C.c_nonneg (fun i j => W.encode j = i) ?_
        (fun _ _ _ h k => h.symm.trans k)
      intro i hi
      obtain ⟨j, rfl, _⟩ := W.expand_apply_ne_zero (mt C.scalar_eq_bot.mpr hi)
      exact ⟨j, rfl, by rw [hw.expand_encode]⟩
    · rw [C.mass_eq, C.mass_eq]
      exact soft_inj C.c_nonneg (fun i j => V.encode i = j)
        (fun i _ => ⟨_, rfl, le_rfl⟩) (fun _ _ _ h k => hv.injective (h.trans k.symm))
  have h := B.bound V.layout W.layout A' (V.expand T)
  rw [eq, show V.expand T ∘ V.encode = T from funext (hv.expand_encode T)] at h
  refine h.trans (add_le_add (add_le_add le_rfl ?_) fee)
  exact (B.Q.rules.vval_push (f := f) (V := W.prod V) (W := W.layout.view.prod V.layout.view)
    (T := Function.uncurry A) (by simp [f])).ge

variable {s : X → ℝ} {t : Y → ℝ}

lemma pass (hv : V.Separates) (hw : W.Separates) (A : Matrix Y X B.F) :
    P.pass V W (A.map B.e) (B.Q.choi V W A) := by
  intro S D hS hD T
  have e : maskMat S D (A.map B.e) = (maskMat S D A).map B.e := by
    ext; simp [maskMat, apply_ite B.e]
  rw [e]
  exact (B.sparse hv hw _ T).trans (add_le_add
    (add_le_add le_rfl (B.Q.choi_mask hS hD A)) le_rfl)

lemma scored (hv : V.Separates) (hw : W.Separates) (hs : V.Score s) (ht : W.Score t)
    (A : Matrix Y X B.F) (T) :
    P.score W t (mv (A.map B.e) T) ≤
      P.score V s T + B.Q.choi V W A + C.toll s t (A.map B.e) := by
  refine P.sc_pass hs ht (fun n _ => ?_) T
  rw [← B.Q.choi_pow,
    show tpiMat (fun _ : Fin n => A.map B.e) = (tpiMat (fun _ => A)).map B.e by
      ext; simp [tpiMat]]
  exact B.pass (V := V.pow n) (W := W.pow n) (fun _ _ h => funext fun _ => hv fun a => h a _)
    (fun _ _ h => funext fun _ => hw fun a => h a _) _

lemma slot (hv : V.Separates) (hw : W.Separates) (hs : V.Score s) (ht : W.Score t)
    (A : Matrix Y X B.F)
    {Z : Type} [Finite Z] {R : View E Z} (hr : R.Separates) {p} (hp : R.Score p)
    {T : Z × X → K} {U : Z × Y → K}
    (eqn : ∀ z y, U (z, y) = mv (A.map B.e) (fun x => T (z, x)) y) :
    P.score (R.prod W) (pairScore p t) U ≤
      P.score (R.prod V) (pairScore p s) T +
        B.Q.choi V W A + C.toll s t (A.map B.e) := by
  obtain ⟨u, hu, rfl⟩ := hp.extend_layout
  let I : Matrix R.Space R.Space K := 1
  let D : Matrix R.Space R.Space B.F := 1
  let F (i : R.Space × X) := R.expand (fun z => T (z, i.2)) i.1
  have in_ok (z x) : F (R.encode z, x) = T (z, x) := hr.expand_encode ..
  have in_off (z) (hz : z ∉ Set.range R.encode) (x) : F (z, x) = 0 := R.expand_of_notMem _ hz
  rw [P.sc_pad hr _ _ _ T in_ok in_off,
    P.sc_pad hr _ _ _ U (U := mv (I ⊗ₖ A.map B.e) F)]
  · have h := B.scored (s := pairScore u s) (t := pairScore u t)
      (R.layout.separates_view.prod hv) (R.layout.separates_view.prod hw)
      (hu.prod hs) (hu.prod ht) (D ⊗ₖ A) F
    rw [B.Q.choi_kron, show (D ⊗ₖ A).map B.e = I ⊗ₖ A.map B.e by
      ext; simp [D, I, Matrix.one_apply, apply_ite B.e], C.toll_kron] at h
    exact h.trans (add_le_add (add_le_add le_rfl
      (add_le_of_nonpos_left (B.Q.choi_one not_false R.layout)))
      (add_le_of_nonpos_left (C.toll_one _)))
  · intro z y; rw [eqn, mv_kron]; simp [I, in_ok]
  · intro z hz y; rw [mv_kron]; simp [I, in_off z hz, ← Pi.zero_def, mv_zero]

end Backing

end OAI.NumberTheory.HeckeWeil.T
