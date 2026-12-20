module

public import OAI.NumberTheory.BSD.C02.Fixed.Mesh
public import OAI.NumberTheory.BSD.C02.Fixed.Concord
import OAI.NumberTheory.BSD.C02.PriceSpace.More
import OAI.NumberTheory.BSD.C02.Win.Matrix

/-!
# The swap estimate

Let x be a profile on D×A. Saw off the outer blocks in the D-repeat
of x, using grading. This gives the block x again, while doing the same
to the *swap* of the repeat gives D-repeats on each block. Grading is
contractive in averaged squared distance. Thus at each sample the
swap displacement is at least the distance to some repeat, even to
a common repeat if x is common.

We prove the block argument a little more generally: compare the B-repeat
of x, for general B, to the D-repeat of another point z on B×A,
the repeated axes B and D being exchanged.

This finishes the root rules needed in `Mesh`.
-/

@[expose] public noncomputable section

set_option autoImplicit false
namespace OAI.NumberTheory.BSD.C02.Shoe

open BSD.Sep
open scoped RankCircuits

variable {b : Bench} {run : Run b} {cat : Catalog Arena2} (s : Shoe run cat)
variable {R : Rack cat} {A B C D : Slot}

/-! ## Repetition operations -/

lemma dist_perm (e : A ≃ B) (x y : s.Profile R A) (i : s.mesh.Ω) :
    dist (s.perm B e x i) (s.perm B e y i) = dist (x i) (y i) :=
  (s.coda i).W.dist_perm ..

lemma perm_perm (e : A ≃ B) (f : B ≃ C) (x : s.Profile R A) :
    s.perm C f (s.perm B e x) = s.perm C (e.trans f) x :=
  funext fun i => ((s.coda i).W.perm_trans ..).symm

lemma perm_via {T : Rack cat} (e : A ≃ B) (f : R.Iso T) (x : s.Profile R A) :
    s.perm B e (s.via f x) = s.via f (s.perm B e x) :=
  funext fun i => ((s.coda i).W.via_perm ..).symm

lemma perm_sum (e : A ≃ C) (f : B ≃ D) (x : s.Profile R A) (y : s.Profile R B) :
    s.perm (C+D) (Equiv.sumCongr e f) (s.sum x y) =
      s.sum (s.perm C e x) (s.perm D f y) :=
  funext fun i => (s.coda i).W.perm_sum (fun _ => e) (fun _ => f) (.const A B) (.const C D) ..

def dup (D : Slot) (x : s.Profile R A) : s.Profile R (D*A) :=
  s.via (.leftUnit R) (s.ten (0 : s.Profile 1 D) x)

lemma dup_unit (x : s.Profile R A) :
    s.perm A (Equiv.punitProd _) (s.dup 1 x) = x := by
  rw [dup, perm_via]
  exact funext fun i => WAlgebra.unit_ten (x i)

lemma dup_perm (D : Slot) (e : A ≃ B) (x : s.Profile R A) :
    s.dup D (s.perm B e x) =
      s.perm (D*B) (Equiv.prodCongr (.refl _) e) (s.dup D x) := by
  rw [dup, dup, perm_via]
  exact congrArg _ (funext fun i => (s.coda i).W.ten_perm_snd (fun _ => e) 0 (x i))

lemma perm_dup (e : B ≃ C) (x : s.Profile R A) :
    s.perm (C*A) (Equiv.prodCongr e (.refl _)) (s.dup B x) = s.dup C x := by
  rw [dup, dup, perm_via]
  apply congrArg
  funext i
  have h := (s.coda i).W.ten_perm_fst (A := B.row) (C := C.row) (R := 1)
    (fun _ => e) 0 (x i)
  rw [WOps.perm_zero] at h
  exact h.symm

lemma split_dup (B C : Slot) (x : s.Profile R A) :
    s.perm (B*A+C*A) (Equiv.sumProdDistrib ..) (s.dup (B+C) x) =
      s.sum (s.dup B x) (s.dup C x) := by
  unfold dup
  rw [perm_via]
  funext i
  have h := (s.coda i).W.sum_ten (R := 1) (.const B C) 0 0 (x i)
  rw [WOps.sum_zero] at h
  exact (congrArg ((s.coda i).W.via (.leftUnit R)) h).trans (WAlgebra.via_sum ..)

lemma dup_pr (D : Slot) (x : s.Profile R (B+C)) :
    s.dup D (s.pr B C x) =
      s.pr (D*B) (D*C) (s.perm (D*B + D*C) (Equiv.prodSumDistrib ..) (s.dup D x)) := by
  rw [dup, dup, ten_pr, via_pr, perm_via]

lemma dup_res (D : Slot) (x : s.Profile R (B+C)) :
    s.dup D (s.res B C x) =
      s.res (D*B) (D*C) (s.perm (D*B + D*C) (Equiv.prodSumDistrib ..) (s.dup D x)) := by
  rw [dup, dup, ten_res, via_res, perm_via]

abbrev exch (B D A : Slot) : B × D × A ≃ D × B × A :=
  (Equiv.prodAssoc ..).symm.trans
    ((Equiv.prodCongr (Equiv.prodComm ..) (.refl _)).trans (Equiv.prodAssoc ..))

/-- Duplicate in the inner coordinate. -/
def side (B : Slot) (x : s.Profile R (D*A)) : s.Profile R (D*(B*A)) :=
  s.perm (D*(B*A)) (exch B D A) (s.dup B x)

lemma side_unit (x : s.Profile R (D*A)) :
    s.perm (D*A) (Equiv.prodCongr (.refl _) (Equiv.punitProd _)) (s.side 1 x) = x := by
  rw [side, perm_perm]
  exact s.dup_unit x

lemma perm_side (e : B ≃ C) (x : s.Profile R (D*A)) :
    s.perm (D*(C*A)) (Equiv.prodCongr (.refl _) (Equiv.prodCongr e (.refl _))) (s.side B x) =
      s.side C x := by
  rw [side, side, ← s.perm_dup e x, perm_perm, perm_perm]
  rfl

lemma split_side (B C : Slot) (x : s.Profile R (D*A)) :
    s.perm (D*(B*A)+D*(C*A)) (Equiv.prodSumDistrib ..)
      (s.perm (D*(B*A+C*A)) (Equiv.prodCongr (.refl _) (Equiv.sumProdDistrib ..))
        (s.side (B+C) x)) = s.sum (s.side B x) (s.side C x) := by
  unfold side
  rw [← perm_sum, ← split_dup, perm_perm, perm_perm, perm_perm]
  apply congrArg (fun e => s.perm _ e _)
  apply Equiv.ext
  rintro ⟨_|_,_⟩ <;> rfl

/-! ## Selecting a block -/

lemma grade_dist_or (x y : s.Profile R (A+B)) (i : s.mesh.Ω) :
    dist (s.pr A B x i) (s.pr A B y i) ≤ dist (x i) (y i) ∨
    dist (s.res A B x i) (s.res A B y i) ≤ dist (x i) (y i) := by
  let U := (s.trial i).cv.U
  have h : Row.Match U A.row B.row := .const A B
  by_contra! e
  have k := add_lt_add
    (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ e.1 dist_nonneg (by decide : 2 ≠ 0))
      (Row.prop_pos U A.row B.row))
    (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ e.2 dist_nonneg (by decide : 2 ≠ 0))
      (Row.prop_pos U B.row A.row))
  rw [← add_mul, h.prop_add, one_mul] at k
  exact k.not_ge (WCore.dist_sq_grade h (x i) (y i))

private lemma select_tree (x : s.Profile R (D*A)) (i : s.mesh.Ω)
    (t : B.Tree) {z : s.Profile R (B*A)} (hz : s.common z) :
    ∃ y : s.Profile R A, s.common y ∧
      dist (x i) (s.dup D y i) ≤ dist (s.side B x i) (s.dup D z i) := by
  induction t with
  | one =>
    refine ⟨_,hz.perm A (Equiv.punitProd _),?_⟩
    rw [dup_perm, ← s.dist_perm (B:=D*A) (Equiv.prodCongr (.refl _) (Equiv.punitProd _))
      (s.side 1 x), side_unit]

  | @via B C e _ ih =>
    obtain ⟨y,hy,k⟩ := ih (hz.perm (B*A) (Equiv.prodCongr e.symm (.refl _)))
    rw [dup_perm, ← s.perm_side e.symm, dist_perm] at k
    exact ⟨y,hy,k⟩
  | @add B C _ _ ih jh =>
    let w := s.perm (B*A+C*A) (Equiv.sumProdDistrib ..) z
    have hw : s.common w := hz.perm _ _
    have g := s.grade_dist_or
      (s.sum (s.side B x) (s.side C x))
      (s.perm (D*(B*A)+D*(C*A)) (Equiv.prodSumDistrib ..) (s.dup D w)) i
    rw [pr_sum, res_sum, ← dup_pr, ← dup_res] at g
    unfold w at g
    rw [← split_side, dup_perm, dist_perm, dist_perm] at g
    cases g with
    | inl h =>
      obtain ⟨y,hy,k⟩ := ih hw.pr
      exact ⟨y,hy,k.trans h⟩
    | inr h =>
      obtain ⟨y,hy,k⟩ := jh hw.res
      exact ⟨y,hy,k.trans h⟩

/-! ## Rational mixes -/

open scoped Classical Kronecker

section Entry

variable {I : Type 1} {K : Type} [Field K] [CharZero K] (a : Atmos I K) [a.Air]

lemma mix_entry (B A : Slot) (g : B.GLQ) (i j k) :
    (Change.mix a B A.row g).hom i j k =
      (((Win.mat B.slots g ⊗ₖ (1 : Matrix A A ℚ)) j k : ℚ) : K) := by
  change ((Win.mat B.slots g j.1 k.1 : ℚ) : K) *
    (1 : Matrix A A K) j.2 k.2 =
      ((Win.mat B.slots g j.1 k.1 * (1 : Matrix A A ℚ) j.2 k.2 : ℚ) : K)
  simp only [Matrix.one_apply]
  split_ifs <;> simp

lemma swap_change (D : Slot) (U : Row I) :
    Change.mix a (D*D) U (Gate.swap D).glq =
      .perm a (.prod (Row.prodComm D.row D.row) (.refl U)) := by
  have h : Change.ofGLQ a (D*D) (Gate.swap D).glq =
      .perm a (Row.prodComm D.row D.row) := by
    apply Change.ext
    ext i j k
    rw [Change.perm_hom, Mat.perm_apply]
    change (Win.mat _ (Gate.swap D).glq j k : K) =
      if j = k.swap then 1 else 0
    rw [Gate.mat_glq, Gate.swap_mat]
    by_cases e : j = k.swap
    · subst j; simp
    · have f : k ≠ j.swap := by rintro h; rw [h, Prod.swap_swap] at e; exact e rfl
      rw [ite_eq_right f, ite_eq_right e, Rat.cast_zero]
  rw [Change.mix, h, Change.perm_prod, Change.perm_refl]

end Entry

private def Switch.mix (B A : Slot) (g : B.GLQ) : s.Switch (B*A) (B*A) where
  M := Win.mat B.slots g ⊗ₖ (1 : Matrix A A ℚ)
  wide := Card.Wide.kron (Card.Wide.iff.mpr ⟨_, Win.mat_mul_symm B.slots g⟩) .one
  g _ := .mix _ B A.row g
  entry _ := mix_entry _ B A g

lemma mix_swap (z : s.Profile R (D*D*A)) (i : s.mesh.Ω) :
    (s.web i).mix (D*D) (Gate.swap D).glq (z i) =
      s.perm (D*D*A) (Equiv.prodCongr (Equiv.prodComm ..) (.refl _)) z i := by
  change (s.coda i).W.act (.mix _ (D*D) A.row (Gate.swap D).glq) (z i) = _
  rw [swap_change]
  rfl

variable [Assign.CoreAPI]

lemma diag_eq (D : Slot) (x : s.Profile R A) (i : s.mesh.Ω) :
    (s.web i).diag D (x i) = s.dup D x i :=
  (RowWeb.Trays.stack_const ..).trans ((s.coda i).W.pull_ltensor ..)

lemma reps_eq (B : Slot) (x : s.Profile R (D*A)) (i : s.mesh.Ω) :
    Fixed.reps (s.web i) B (x i) =
      s.perm (B*D*A) (Equiv.prodAssoc ..).symm (s.dup B x) i := by
  rw [Fixed.reps, diag_eq]
  exact (s.coda i).W.pull_reindex ..

lemma swap_disp (x : s.Profile R (D*A)) (i : s.mesh.Ω) :
    Fixed.disp (s.web i) (Gate.swap D) (x i) =
      dist (s.side D x i) (s.dup D x i) := by
  change dist (Fixed.reps (s.web i) D (x i))
    ((s.web i).mix (D*D) (Gate.swap D).glq (Fixed.reps (s.web i) D (x i))) = _
  rw [reps_eq, s.mix_swap (s.perm (D*D*A) _ (s.dup D x)) i, side, dist_comm,
    ← s.dist_perm (B:=D*D*A) (Equiv.prodAssoc ..).symm _ (s.dup D x), perm_perm, perm_perm]
  rfl

lemma swap_select {x : s.Profile R (D*A)} (hx : s.common x) (i : s.mesh.Ω) :
    ∃ y : s.Profile R A, s.common y ∧
      dist (x i) ((s.web i).diag D (y i)) ≤ Fixed.disp (s.web i) (Gate.swap D) (x i) := by
  obtain ⟨y,hy,k⟩ := s.select_tree x i D.tree hx
  exact ⟨y,hy,by rw [diag_eq, swap_disp]; exact k⟩

theorem root_rules [PairAPI] (h : s.LenBase) : Fixed.RootRules s.web s.common where
  toCommonLaws := common_laws h
  shifted a _ hx := hx.up a
  mixed L g _ hx := hx.act (.mix s L _ g)
  meet hx hy := hx.inf hy
  join hx hy := hx.sup hy
  closed := common_closed
  swap := s.swap_select

end OAI.NumberTheory.BSD.C02.Shoe
