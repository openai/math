module
public import OAI.NumberTheory.HeckeWeil.T.Score.Transfer

/-!
# Acting on one slot of a scored price
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis (View soft)
open scoped Classical

variable {E K : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Field K]

variable {C : Tariff K}

open scoped Kronecker

variable {X Y Z : Type} [Finite X] [Finite Y] [Finite Z]

namespace Price

variable (P : Price E C)

-- Spectator can have finite support not dense; expand
lemma sc_pad {V : View E Z} (hv : V.Separates) (u : V.Space → ℝ)
    (W : View E X) (s : X → ℝ)
    (T : Z × X → K) {U : V.Space × X → K}
    (eqn : ∀ z x, U (V.encode z, x) = T (z, x))
    (off : ∀ z ∉ Set.range V.encode, ∀ x, U (z, x) = 0) :
    P.score (V.prod W) (pairScore (u ∘ V.encode) s) T =
    P.score (V.layout.view.prod W) (pairScore u s) U := by
  refine P.sc_embed (fun i => (V.encode i.1, i.2)) ?_
    (by simp) (fun _ _ => rfl) (fun _ => (eqn ..).symm) ?_
  · exact fun _ _ e => Prod.ext (hv.injective (Prod.mk.inj e).1) (Prod.mk.inj e).2
  · rintro ⟨z, x⟩ h
    obtain ⟨z, rfl⟩ : z ∈ Set.range V.encode := by_contra fun n => h (off _ n _)
    exact ⟨(z, x), rfl⟩

lemma sc_slot {V : View E Z} (hv : V.Separates) {u} (hu : V.Score u)
    {L : Layout E X} {M : Layout E Y} {s : X → ℝ} {t : Y → ℝ}
    (hs : L.view.Score s) (ht : M.view.Score t)
    {A : Matrix Y X K} (h : IsLocal L M A) {T : Z × X → K} {U : Z × Y → K}
    (eqn : ∀ z y, U (z, y) = mv A (fun x => T (z, x)) y) :
    P.score (V.prod M.view) (pairScore u t) U ≤
      P.score (V.prod L.view) (pairScore u s) T + C.toll s t A := by
  obtain ⟨w, hw, rfl⟩ := hu.extend_layout
  let I : Matrix V.Space V.Space K := 1
  let F (i : V.Space × X) := V.expand (fun z => T (z, i.2)) i.1
  have in_ok (z x) : F (V.encode z, x) = T (z, x) := hv.expand_encode ..
  have in_off (z) (hz : z ∉ Set.range V.encode) (x) : F (z, x) = 0 := V.expand_of_notMem _ hz
  rw [P.sc_pad hv _ _ _ T in_ok in_off,
    P.sc_pad hv _ _ _ U (U := mv (I ⊗ₖ A) F)]
  · refine (P.sc_mv (L := V.layout.prod L) (M := V.layout.prod M)
      (s := pairScore w s) (t := pairScore w t) (hw.prod hs) (hw.prod ht)
      ((IsLocal.one V.layout).kron h) F).trans (add_le_add le_rfl ?_)
    rw [C.toll_kron]; exact add_le_of_nonpos_left (C.toll_one _)
  · intro z y; rw [eqn, mv_kron]; simp [I, in_ok]
  · intro z hz y; rw [mv_kron]; simp [I, in_off z hz, ← Pi.zero_def, mv_zero]

end Price

lemma soft_option {I : Type} [Fintype I] (w : ℝ) (f : Option I → WithBot ℝ) :
    soft w f = soft w (fun b : Bool => if b then f none else soft w (f ∘ some)) := by
  by_cases h : w = 0
  · subst w
    apply eq_of_forall_ge_iff
    simp [OAI.NumberTheory.ExtendedRiemannHypothesis.soft_zero, Finset.sup_le_iff, Option.forall]
  apply OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_injective (inv_ne_zero h)
  apply OAI.NumberTheory.ExtendedRiemannHypothesis.expBot_injective
  rw [OAI.NumberTheory.ExtendedRiemannHypothesis.expBot_soft h, OAI.NumberTheory.ExtendedRiemannHypothesis.expBot_soft h, Fintype.sum_option, Fintype.sum_bool]
  simp [OAI.NumberTheory.ExtendedRiemannHypothesis.expBot_soft h]

/-- Active matrix plus identity bypass. -/
def opMat (A : Matrix Y X K) : Matrix (Option Y) (Option X) K :=
  Matrix.of fun
    | none, none => 1
    | some y, some x => A y x
    | _, _ => 0

omit [Finite Y] in
lemma op_none (A : Matrix Y X K) (T) : mv (opMat A) T none = T none := by
  let := Fintype.ofFinite X
  simp [mv_apply, Fintype.sum_option, opMat]

omit [Finite Y] in
lemma op_some (A : Matrix Y X K) (T) y :
    mv (opMat A) T (some y) = mv A (T ∘ some) y := by
  let := Fintype.ofFinite X
  simp [mv_apply, Fintype.sum_option, opMat]

/-- Score offset on active. -/
def opWgt (s : X → ℝ) (a : ℝ) (i : Option X) := i.elim 0 (fun x => s x + a)

namespace Tariff

variable (C : Tariff K)

lemma marks_op (s : X → ℝ) (a : ℝ) T :
    C.marks (opWgt s a) T = soft C.c (fun b : Bool =>
      if b then C.scalar (T none) else C.marks s (T ∘ some) + ↑a) := by
  let := Fintype.ofFinite X
  rw [marks_eq, soft_option]
  refine soft_congr fun b => ?_
  cases b
  · simp [marks_eq, ← OAI.NumberTheory.ExtendedRiemannHypothesis.soft_add_const, Function.comp_def, opWgt, add_assoc]
  · simp [opWgt]

lemma toll_op {s : X → ℝ} {t : Y → ℝ} {A : Matrix Y X K} {c : ℝ}
    (h : C.toll s t A ≤ ↑c) (a : ℝ) :
    C.toll (opWgt s a) (opWgt t (a - c)) (opMat A) ≤ 0 := by
  refine (C.toll_le_iff ..).mpr fun T => ?_
  rw [add_zero, marks_op, marks_op]
  refine OAI.NumberTheory.ExtendedRiemannHypothesis.soft_mono C.c_nonneg fun b => ?_
  rw [op_none, show mv (opMat A) T ∘ some = mv A (T ∘ some) from funext (op_some A T)]
  split
  · exact le_rfl
  · refine (add_le_add ((C.marks_mv s t A _).trans (add_le_add le_rfl h)) le_rfl).trans ?_
    rw [add_assoc, ← WithBot.coe_add, add_comm c, sub_add_cancel]

end Tariff

end OAI.NumberTheory.HeckeWeil.T
