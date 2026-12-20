module
public import OAI.NumberTheory.HeckeWeil.T.Score.Slot

/-!
# Backing by a cold price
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

/-- Unscored Choi price, in a sparse view. -/
def Price.choi (P : Price E C) (V : View E X) (W : View E Y) (A : Matrix Y X K) :=
  P.book.vval (W.prod V) (Function.uncurry A)

/-- Choi inheritance: unscored kernel bound, with norm cost paid once. -/
structure Backing (P : Price E C) where
  F : Type
  [field : Field F]
  Q : Price E (Tariff.cold F)
  e : F →+* K
  bound {X Y : Type} [Finite X] [Finite Y] (L : Layout E X) (M : Layout E Y)
    (A : Matrix Y X F) (T) :
    P.val M (mv (A.map e) T) ≤
      P.val L T + Q.choi L.view M.view A + C.feeOp (A.map e)

attribute [instance] Backing.field

namespace Price

variable (P : Price E C) {X' Y' : Type} [Finite X'] [Finite Y']

lemma choi_kron (V : View E X) (W : View E Y) (V' : View E X') (W' : View E Y')
    (A : Matrix Y X K) (B : Matrix Y' X' K) :
    P.choi (V.prod V') (W.prod W') (A ⊗ₖ B) =
      P.choi V W A + P.choi V' W' B := by
  unfold choi
  rw [← P.rules.vval_tmul]
  refine P.rules.vval_iso (Equiv.prodProdProdComm ..) (fun _ _ _ => and_and_and_comm) (fun _ => rfl)

lemma choi_pow (V : View E X) (W : View E Y) (A : Matrix Y X K) (n : ℕ) :
    P.choi (V.pow n) (W.pow n) (tpiMat (fun _ => A)) = n • P.choi V W A := by
  unfold choi
  rw [← P.rules.vval_pow]
  symm
  exact P.rules.vval_iso (Equiv.arrowProdEquivProdArrow ..)
    (fun _ _ _ => forall_and) (fun _ => rfl)

lemma choi_mask {V : View E X} {W : View E Y} {B D} (hB : Box V B) (hD : Box W D)
    (A : Matrix Y X K) :
    P.choi V W (maskMat B D A) ≤ P.choi V W A := by
  have h : Box (W.prod V) {p | p.2 ∈ B ∧ p.1 ∈ D} :=
    (hB.pull (W := W.prod V) (f := Prod.snd) fun _ _ _ r => r.2).inter
      (hD.pull (f := Prod.fst) fun _ _ _ r => r.1)
  unfold choi
  convert! P.rules.vproject h (Function.uncurry A) using 2
  ext; simp [maskMat, Set.indicator, Function.uncurry]

lemma choi_layout (L : Layout E X) (M : Layout E Y) (A : Matrix Y X K) :
    P.choi L.view M.view A = P.book.val (M.prod L) (Function.uncurry A) :=
  P.rules.vval_view (M.prod L) (Function.uncurry A)

lemma choi_one (hc : ¬ C.arch) [DecidableEq X] (L : Layout E X) : P.choi L.view L.view 1 ≤ 0 := by
  let := Fintype.ofFinite X
  rw [choi_layout]
  refine (P.rules.pure_upper (IsLocal.one L)).trans ?_
  rw [C.mass_eq, C.c_nonarch hc, OAI.NumberTheory.ExtendedRiemannHypothesis.soft_zero]
  refine Finset.sup_le fun x _ => ?_
  simp only [Matrix.one_apply]
  split <;> simp

lemma apply_le_choi (hc : ¬ C.arch) {V : View E X} (hv : V.Separates)
    (W : View E Y) (A : Matrix Y X K) (T) :
    P.book.vval W (mv A T) ≤ P.choi V W A + P.book.vval V T := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  let U := (W.prod V).prod V
  let S := tmul (Function.uncurry A) T
  have hb : Box U {i | i.1.2 = i.2} := by
    intro i hi
    apply hv
    intro a
    obtain ⟨j, e, h⟩ := hi a
    exact V.trans h.1.2 (e.symm ▸ (V.symm h.2))
  let f (i : (Y × X) × X) := i.1.1
  have eq : mv A T = View.push f (({i | i.1.2 = i.2} : Set _).indicator S) := by
    ext y
    simp [mv_apply, View.push_apply, S, f, Fintype.sum_prod_type, Set.indicator]
  rw [eq, ← P.rules.vval_comap, choi, ← P.rules.vval_tmul]
  exact (P.rules.vmono hc (W := U) (fun _ _ _ h => h.1.1) _).trans (P.rules.vproject hb S)

lemma dense_choi (hc : ¬ C.arch) (L : Layout E X) (M : Layout E Y)
    (A : Matrix Y X K) (T) :
    P.val M (mv A T) ≤ P.val L T + P.choi L.view M.view A := by
  simpa only [P.rules.vval_view, book_val, add_comm] using
    P.apply_le_choi hc L.separates_view M.view A T

lemma cost_choi (hc : ¬ C.arch) (L : Layout E X) (M : Layout E Y)
    (A : Matrix Y X K) : P.Cost L M A (P.choi L.view M.view A) := by
  intro Z _ N T
  let I : Matrix Z Z K := 1
  have eq : (fun i => mv A (fun x => T (x, i.2)) i.1) = mv (A ⊗ₖ I) T := by
    ext; rw [mv_kron]; simp [I]
  rw [eq]
  refine (P.dense_choi hc (L.prod N) (M.prod N) _ _).trans (add_le_add le_rfl ?_)
  exact (P.choi_kron L.view M.view N.view N.view A I).le.trans
    (add_le_of_nonpos_right (P.choi_one hc N))

end Price

end OAI.NumberTheory.HeckeWeil.T
