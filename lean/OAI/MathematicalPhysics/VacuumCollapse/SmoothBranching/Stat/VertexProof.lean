module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.VertexAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierTensor
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierTorus
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroFourierUltra
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroFourierUltraSum
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.BudgetPow

/-!
# Proofs of vertex cost rules

* Slicing (first or second input).
* Off-plane decay bound.
* Peak and dual tests.
* Composition with operators.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.VertexProof

set_option autoImplicit false

noncomputable section

open scoped FilterAll Ultra.Grow

open Ultra Micro

variable {b : Budget} {p q r A B C : Hy ℝ}
variable {X Y Z W : Hy Type} {I J K : Type}

/-! ## Slicing -/

theorem read_part (T : Vertex I J K) (i : I) (u : Arr (I × J)) :
    fire T (unit i) (reindexOp (Prod.mk i) (partOp Prod.fst i u)) =
      T (partOp Prod.fst i u) := by
  classical
  rw [fire_def]
  apply congrArg T
  funext ⟨k, l⟩
  rw [unit_apply, reindexOp_apply]
  split
  · rename_i e
    subst i
    rw [one_mul]
  · rename_i e
    rw [zero_mul]
    exact (projOp_notMem u (show (k,l) ∉ {p | p.1 = i} from e)).symm

theorem card_test {a : I → ℝ} (h : Ball 1 (fun i => (a i : ℂ)) 1) (s : Finset I) :
    (∑ i ∈ s, |a i|) ^ 2 ≤ (s.card : ℝ) := by
  have c := s.sum_mul_sq_le_sq_mul_sq (fun _ => 1) (fun i => |a i|)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at c
  have d := h.bound s
  simp only [Wt.one_apply, Complex.norm_real, Real.norm_eq_abs, one_mul, one_pow] at d
  exact c.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) d)

theorem fst [Testable X] {T : Family (Vertex X Y Z)} {s : Family (Finset X)}
    (h : Ev (InSupp ((s : Set X) ×ˢ Set.univ) T))
    (hs : (fun [UIdx] => (s.card : ℝ)) ≲[b] B ^ 2)
    (test : ∀ i : Family X, Ev (i ∈ s) → OBd b 1 1 (fire T (unit i)) A) :
    OBd b 1 1 T (A * B) := by
  apply RBd.of_unit_ball
  intro u hu
  let v : Family (X → Arr (X × Y)) := fun i => partOp Prod.fst i u
  let a : Family (X → ℝ) := fun i => wnorm 1 (v i)
  have eqn : Ev ((∑ i ∈ s, T (v i)) = T u) := h.mono fun g => by
    simp only [v, ← map_sum, sum_part]
    exact g.read fun _ hw => projOp_mem u hw.1
  refine RBall.congr ((RBall.hsum (w := fun i => A * a i) ?_).trans ?_) eqn
  · intro i hi
    have e : Ev (Ball 1 (reindexOp (Prod.mk i) (v i)) (a i)) :=
      hu.mono fun g => (g.fits.part Prod.fst i).self.reindex (Prod.mk_right_injective _)
    exact ((test i hi).ap (.of_ball e)).congr (.of_forall (read_part ..))
  · simp only [abs_mul, ← Finset.mul_sum]
    refine .mul (.abs .rfl) ?_
    have e : Ev ((∑ i ∈ s, |a i|) ^ 2 ≤ (s.card : ℝ)) :=
      hu.mono fun g => card_test (g.parts Prod.fst) s
    ugrow [hs, e]

theorem of_swap {T : Family (Vertex X Y Z)} (h : OBd b 1 1 (swapV T) A) :
    OBd b 1 1 T A := by simpa only [swapV_swapV] using obd_swapV h

theorem snd [Testable Y] {T : Family (Vertex X Y Z)} {s : Family (Finset Y)}
    (h : Ev (InSupp (Set.univ ×ˢ (s : Set Y)) T))
    (hs : (fun [UIdx] => (s.card : ℝ)) ≲[b] B ^ 2)
    (test : ∀ i : Family Y, Ev (i ∈ s) → OBd b 1 1 ((fire T).flip (unit i)) A) :
    OBd b 1 1 T (A * B) := by
  refine of_swap (fst ?_ hs ?_)
  · simp only [swapV_def]
    exact h.mono fun g => .of_read fun _ _ e => g.read fun _ hw => e ⟨hw.2, hw.1⟩
  · exact fun i hi =>
      (test i hi).congr (.of_forall (LinearMap.ext fun _ => (fire_swapV ..).symm))

/-! ## Bilinear and dual tests -/

theorem testing {u : Family (Arr X)}
    (h : ∀ v : Family (Arr X), Ev (FinSupp v) → OBall b 1 v 1 → ‖testArr v u‖ ≲[b] A) :
    OBall b 1 u A := by
  refine RBall.of_dual fun v hv g => ?_
  simp only [inv_one] at g
  have gv : OBall b 1 (star v) 1 := .of_ball (g.mono fun i => i.star)
  simpa only [testArr_eq, star_star] using h (star v) (hv.mono fun i => i.star) gv

theorem cost {T : Family (Vertex X Y Z)} {u : Family (Arr X)} {v : Family (Arr Y)}
    (h : MaskPrice b p q r T A)
    (hu : OBall b 1 u B) (hv : OBall b 1 v C) :
    OBall b 1 (fire T u v) (A * bern (min (min p q) r) * B * C) := by
  have m : Ev (min (min p q) r = min p q ∨ min (min p q) r = min q r) :=
    .of_forall ((le_total (min p q) r).imp min_eq_left fun e =>
      (min_eq_right e).trans (min_eq_right (le_trans e (min_le_right ..))).symm)
  rcases ev_or.mp m with e | e
  · simp only [fire_outer, mul_assoc]
    exact (h.fwd.ap (hu.outer_one hv)).trans
      (.of_ev_eq (e.mono fun i => by rw [i, mul_assoc]))
  · refine testing fun w _ hw => ?_
    have eqn : Ev (‖testArr w (fire T u v)‖ =
        ‖pair (star u) (rotL T (outer v w))‖) :=
      h.boxed.mono fun i => by rw [← testArr_rotL i, testArr_eq, fire_outer]
    exact (Budget.Bound.of_ev_eq eqn).trans
      ((hu.star.pair_one (h.left.ap (hv.outer_one hw))).trans
        (.of_ev_eq (e.mono fun i => by rw [i, mul_one, ← mul_assoc, mul_comm B])))

/-! ### Testing the peak price -/

theorem rebuild {s : Set I} {T : Op I J} (h : InSupp s T) (hs : s.Finite) :
    liftK (mat T) = T :=
  InSupp.ext (inSupp_by_lift (fun _ _ g => h.mat_eq_zero _ g)) h hs
    (fun _ _ _ => mat_liftK ..)

theorem byrows {s : Set I} {T : Op I J} (h : InSupp s T) (hs : s.Finite) :
    ByRows 1 T := by
  rw [← rebuild h hs]
  exact byRows_liftK _

theorem byrows_fire {T : Vertex I J K} (h : Boxed T) (u : Arr I) :
    ByRows 1 (fire T u) := by
  obtain ⟨_, _, _, -, ht, -, g⟩ := vertex_box h
  refine byrows (.of_read fun v v' e => ?_) ht
  rw [fire_def, fire_def]
  exact g.inp.read fun _ hw => congrArg _ (e hw.2)

theorem peak_ball {n : ℕ} [Finite I] {u : Hy (FSeq n I)} (h : Peak b u A) :
    OBall b 1 u A := by
  obtain ⟨R, g, -, e⟩ := h.out
  refine RBall.of_pr (w := 1) fun i => (RBall.of_ball ?_).trans g
  filter_upwards [h.fin, e] with _ hf he
  have s := (hf.pr i).summable
  rw [← analyze_synth s]
  exact ball_analyze (continuous_synth s) fun x => he x i

theorem normalize {n : ℕ} [Finite I] {u : Hy (FSeq n I)} (h : Peak b u A) :
    ∃ v : Hy (FSeq n I), Peak b v 1 ∧ Ev (A • v = u) := by
  by_cases e : Ev (A = 0)
  · have g : Ev (∀ i, u i = 0) := by
      apply ev_forall.mpr
      intro i
      have a : ‖u i‖ ≲[b] A := by
        simpa only [Wt.one_apply, one_mul] using (peak_ball h).coord i
      have d : Ev (‖u i‖ = 0) := by ugrow [a, e]
      exact d.mono fun hi => norm_eq_zero.mp hi
    exact ⟨0, .zero, g.mono fun gi => (smul_zero _).trans (funext gi).symm⟩
  · exact ⟨A⁻¹ • u, (h.rsmul .rfl).trans (by ugrow []), (ev_not.mpr e).mono fun hi =>
      smul_inv_smul₀ hi _⟩

theorem test_left [Finite I] {T : Hy (FVertex I J K)}
    (box : Ev (Boxed T))
    (test : ∀ (u : Hy (FSeq 3 I)) (v : Hy (FSeq 3 J)) (w : Hy (FSeq 3 K)),
      Peak b u 1 → Ev (FinSupp v) → Ev (FinSupp w) →
      OBall b 1 v 1 → OBall b 1 w 1 → ‖testArr w (fire T u v)‖ ≲[b] A)
    {u : Hy (FSeq 3 I)} {v : Hy (FSeq 3 J)} (hu : Peak b u B) (hv : OBall b 1 v C) :
    OBall b 1 (fire T u v) (A * B * C) := by
  obtain ⟨x, hx, e⟩ := normalize hu
  have h : OBd b 1 1 (fire T x) A := by
    refine RBd.of_test (box.mono fun i => byrows_fire i x) fun y fy hy => ?_
    exact testing fun w fw hw => test x y w hx fy fw (.of_ball hy) hw
  have g : OBd b 1 1 (fire T u) (B * A) :=
    (h.rsmul .rfl).congr (e.mono fun i => (LinearMap.map_smul_of_tower _ _ _).symm.trans (congrArg _ i))
  simpa only [mul_comm] using g.ap hv

theorem tests [Finite I] [Finite J] {T : Hy (FVertex I J K)}
    (box : Ev (Boxed T))
    (test : ∀ (u : Hy (FSeq 3 I)) (v : Hy (FSeq 3 J)) (w : Hy (FSeq 3 K)),
      Ev (FinSupp u) → Ev (FinSupp v) → Ev (FinSupp w) →
      ((Peak b u 1 ∧ OBall b 1 v 1) ∨ (OBall b 1 u 1 ∧ Peak b v 1)) →
      OBall b 1 w 1 →
      ‖testArr w (fire T u v)‖ ≲[b] A) :
    PeakPrice b T A := by
  constructor
  · intro u v B C hu hv
    exact test_left box (fun x y w hx fy fw hy hw =>
      test x y w hx.fin fy fw (.inl ⟨hx, hy⟩) hw) hu hv
  · intro u v B C hu hv
    suffices OBall b 1 (fire (swapV T) v u) (A * C * B) by
      simpa only [fire_swapV, mul_right_comm] using this
    refine test_left (box.mono fun i => boxed_swapV i) ?_ hv hu
    intro y x w hy fx fw hx hw
    simp only [fire_swapV]
    exact test x y w fx hy.fin fw (.inr ⟨hx, hy⟩) hw

/-! ## Off-plane decay -/

theorem rowSum [Finite I] (f : Hy (Λ 3 → Λ 3)) (inj : Ev (Function.Injective f))
    (s : Hy (Finset (Port I))) :
    (∑ i ∈ s, |sob (-4) (f i.1)|) ≲[b] 1 := by
  classical
  let := Fintype.ofFinite I
  apply Budget.Bound.trans _ (.const (Fintype.card I * radialC 3 (-4)))
  refine .of_le (.of_forall (Finset.sum_nonneg fun _ _ => abs_nonneg _)) ?_
  filter_upwards [inj] with _ hi
  let t := s.image Prod.fst
  have sub : s ⊆ t ×ˢ (Finset.univ : Finset I) :=
    fun _ h => Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ h, Finset.mem_univ _⟩
  simp only [abs_of_pos ((sob (-4)).pos _)]
  refine (Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => ((sob _).pos _).le)).trans ?_
  simp only [Finset.sum_product, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  simpa only [Finset.sum_image hi.injOn] using sum_sob_le (s := -4) (by norm_num) (t.image f)

structure Decay (b : Budget) (p q r : Hy ℝ) (T : Hy (FVertex I J K)) (A : Hy ℝ)
    (δ : Λ 3 → Λ 3 → Λ 3 → Λ 3) : Prop where
  inj₁ (j k) : Function.Injective (fun i => δ i j k)
  inj₂ (i k) : Function.Injective (fun j => δ i j k)
  inj₃ (i j) : Function.Injective (δ i j)
  box : Ev (Boxed T)
  hp : Ev (0 ≤ p)
  hq : Ev (0 ≤ q)
  hr : Ev (0 ≤ r)
  bound (i : Hy (Port I)) (j : Hy (Port J)) (k : Hy (Port K)) :
    Ev (mat T k (i, j) ≠ 0) →
    brk (freq i.1) ≲[b] p ∧ brk (freq j.1) ≲[b] q ∧ brk (freq k.1) ≲[b] r ∧
    ‖mat T k (i, j)‖ ≲[b] A / brk (freq (δ i.1 j.1 k.1)) ^ 4

namespace Decay

variable {T : Hy (FVertex I J K)} {δ : Λ 3 → Λ 3 → Λ 3 → Λ 3}
  (h : Decay b p q r T A δ)

include h

theorem swap : Decay b q p r (swapV T) A (fun j i k => δ i j k) := by
  refine ⟨h.inj₂, h.inj₁, fun j i => h.inj₃ i j, h.box.mono fun g => boxed_swapV g,
    h.hq, h.hp, h.hr, fun j i k => ?_⟩
  simp only [mat_swapV, Prod.swap_prod_mk]
  intro e
  obtain ⟨hi, hj, hk, g⟩ := h.bound i j k e
  exact ⟨hj, hi, hk, g⟩

theorem roll : Decay b q r p (rotL T) A (fun j k i => δ i j k) := by
  refine ⟨fun k i => h.inj₂ i k, fun j i => h.inj₃ i j, h.inj₁,
    h.box.mono fun g => boxed_rotL g, h.hq, h.hr, h.hp, fun j k i => ?_⟩
  simp only [mat_rotL]
  intro e
  obtain ⟨hi, hj, hk, g⟩ := h.bound i j k e
  exact ⟨hj, hk, hi, g⟩

theorem slice [Finite J] [Finite K] (i : Hy (Port I)) :
    OBd b 1 1 (fire T (unit i)) A := by
  have sch : OSchur b (fun (k : Port K) (j : Port J) => sob (-4) (δ i.1 j.1 k.1)) 1 :=
    .of_row_col (fun k => rowSum (fun j => δ i.1 j k.1) (.of_forall fun e => h.inj₂ _ _ e))
      (fun j => rowSum (δ i.1 j.1) (.of_forall fun e => h.inj₃ _ _ e))
  suffices g : RTestBd b.Bound 1 1 (fire T (unit i)) (A * 1) by
    simp only [mul_one] at g
    exact g.bd (h.box.mono fun a => byrows_fire a _)
  refine .of_schur_mul sch fun k j => ?_
  have em : Ev (mat (fire T (unit i)) k j = mat T k (i,j)) :=
    .of_forall (congrFun (fire_unit ..) _)
  simp only [Wt.one_apply, one_mul, div_one, sob_apply, Real.rpow_neg (brk_nonneg _),
    Real.rpow_ofNat, ← div_eq_mul_inv]
  have ee : ‖mat (fire T (unit i)) k j‖ ≲[b] ‖mat T k (i,j)‖ :=
    .of_ev_eq (em.mono fun e => congrArg _ e)
  apply ee.trans
  by_cases m : Ev (mat T k (i,j) = 0)
  · apply Budget.Bound.trans _ .zero
    exact .of_ev_eq (m.mono fun g => norm_eq_zero.mpr g)
  · exact (h.bound i j k (ev_not.mpr m)).2.2.2

end Decay

theorem inSupp_of_mat {s : Set I} {T : Op I J} (box : Boxed T)
    (h : ∀ j i, mat T j i ≠ 0 → i ∈ s) : InSupp s T := by
  obtain ⟨_, _, hs, -, g⟩ := box
  rw [← rebuild g.inp hs]
  exact inSupp_by_lift fun j i hi => not_not.mp fun w => hi (h j i w)

section
variable [Fintype I]

def ports (R : ℝ) : Finset (Port I) :=
  if 1 ≤ R then freqBall 3 R ×ˢ Finset.univ else ∅

theorem in_ports {i : Port I} {R : ℝ} (h : brk (freq i.1) ≤ R) : i ∈ ports R := by
  rw [ports, ite_eq_left ((one_le_brk _).trans h)]
  exact Finset.mem_product.mpr ⟨mem_freqBall.mpr ((norm_le_brk _).trans h), Finset.mem_univ _⟩

theorem ports_card {R : ℝ} (h : 0 ≤ R) :
    ((ports (I := I) R).card : ℝ) ≤ (2 * R) ^ 3 * Fintype.card I := by
  unfold ports
  split
  · rename_i h'
    rw [Finset.card_product, Finset.card_univ, Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (card_freqBall_le' h') (Nat.cast_nonneg _)
  · rw [Finset.card_empty, Nat.cast_zero]
    positivity

end

namespace Decay

variable [Finite I] [Finite J] [Finite K] {T : Hy (FVertex I J K)}
  {δ : Λ 3 → Λ 3 → Λ 3 → Λ 3}
  (h : Decay b p q r T A δ)

include h

theorem fwd₁ : OBd b 1 1 T (A * bern p) := by
  let := Fintype.ofFinite I
  obtain ⟨R, rp, hr, g⟩ := Testable.uniformOn_const
    (R := b.Bound) (ι := Port K × Port I × Port J)
    (fun w => mat T w.1 w.2 ≠ 0) (fun w => brk (freq w.2.1.1)) p
    (fun w hw => (h.bound w.2.1 w.2.2 w.1 hw).1)
  refine fst (s := ports R) ?_ ?_ fun i _ => h.slice i
  · filter_upwards [g, h.box] with _ gi box
    exact inSupp_of_mat box fun k w hw =>
      ⟨in_ports ((le_abs_self _).trans (gi (k,w) hw)), trivial⟩
  · apply (Budget.Bound.of_le (.of_forall (Nat.cast_nonneg _))
      (hr.mono fun e => ports_card e)).trans
    unfold bern
    ugrow [h.hp, rp]

theorem fwd : OBd b 1 1 T (A * bern (min p q)) := by
  have m : Ev (min p q = p ∨ min p q = q) := .of_forall (min_choice ..)
  rcases ev_or.mp m with e | e
  · exact h.fwd₁.trans (.of_ev_eq (e.mono fun g => by rw [g]))
  · exact (of_swap h.swap.fwd₁).trans (.of_ev_eq (e.mono fun g => by rw [g]))

theorem price : MaskPrice b p q r T A :=
  ⟨h.box, h.fwd, h.roll.fwd, by simpa only [rotL_rotL] using h.roll.roll.fwd⟩

end Decay

theorem price_of_mat [Finite I] [Finite J] [Finite K]
    {T : Hy (FVertex I J K)}
    (hp : Ev (0 ≤ p)) (hq : Ev (0 ≤ q)) (hr : Ev (0 ≤ r))
    (box : Ev (Boxed T))
    (h : ∀ (i : Hy (Port I)) (j : Hy (Port J)) (k : Hy (Port K)),
      Ev (mat T k (i, j) ≠ 0) →
      brk (freq i.1) ≲[b] p ∧ brk (freq j.1) ≲[b] q ∧ brk (freq k.1) ≲[b] r ∧
      ‖mat T k (i, j)‖ ≲[b] A / brk (freq (k.1 - i.1 - j.1)) ^ 4) :
    MaskPrice b p q r T A := by
  refine Decay.price (δ := fun i j k => k - i - j) ⟨?_, ?_, ?_, box, hp, hq, hr, h⟩
  · exact fun _ _ _ _ e => sub_right_inj.mp (sub_left_inj.mp e)
  · exact fun _ _ _ _ e => sub_right_inj.mp e
  · exact fun _ _ _ _ e => sub_left_inj.mp (sub_left_inj.mp e)

/-! ## Composition with operators -/

section

variable {L : Type} {T : Vertex I J K} {P : Op L I}

theorem transp_test (v : Arr I) (l : L) :
    transp P v l = testArr (P (unit l)) v := by
  rw [transp_eq, liftK, liftWith_apply, testArr_hsum]
  rfl

theorem roll_pre (h : Boxed T) (g : Boxed P) :
    rotL (T ∘ₗ onFst J P) = transp P ∘ₗ rotL T := by
  have hg := boxed_pre_fst h g
  refine vertex_ext (boxed_rotL hg) (g.transp.comp (boxed_rotL h)) fun u v => ?_
  funext l
  rw [fire_post, transp_test, testArr_rotL h,
    ← testArr_unit_left l (fire _ u v), testArr_rotL hg, fire_pre_fst]

theorem roll_pre' (h : Boxed T) (g : Boxed P) :
    rotR (T ∘ₗ onFst J P) = rotR T ∘ₗ onSnd K P := by
  have hg := boxed_pre_fst h g
  refine vertex_ext_test (boxed_rotR hg) (boxed_pre_snd (boxed_rotR h) g) fun u v r => ?_
  rw [testArr_rotR hg, fire_pre_snd, testArr_rotR h, fire_pre_fst]

theorem roll_post {T : Vertex J K I} {P : Op I L} (h : Boxed T) (g : Boxed P) :
    rotL (rotR T ∘ₗ onFst J (transp P)) = P ∘ₗ T := by
  rw [roll_pre (boxed_rotR h) g.transp, rotL_rotR h, g.transp_transp]

end

variable {T : Family (Vertex X Y Z)}

theorem pre_fst {P : Family (Op W X)}
    (h : MaskPrice b p q r T A) (box : Ev (Boxed P)) (g : OBd b 1 1 P B) :
    MaskPrice b p q r (T ∘ₗ onFst Y P) (A * B) := by
  constructor
  · exact filter_all _i => boxed_pre_fst ¡(h.boxed) ¡box
  · simpa only [mul_right_comm] using h.fwd.comp (g.onFst_one Y)
  · have e := (g.transp_one.comp h.left).congr
      (filter_all _i => (roll_pre ¡(h.boxed) ¡box).symm)
    exact e.trans (.of_ev_eq (.of_forall (by intro; rw [← mul_assoc, mul_comm B])))
  · have e := (h.right.comp (g.onSnd_one Z)).congr
      (filter_all _i => (roll_pre' ¡(h.boxed) ¡box).symm)
    simpa only [mul_right_comm] using e

theorem pre_snd {P : Family (Op W Y)}
    (h : MaskPrice b p q r T A) (box : Ev (Boxed P)) (g : OBd b 1 1 P B) :
    MaskPrice b p q r (T ∘ₗ onSnd X P) (A * B) := by
  simpa only [swapV_pre_fst, swapV_swapV] using (pre_fst h.swap box g).swap

theorem post {P : Family (Op Z W)}
    (h : MaskPrice b p q r T A) (box : Ev (Boxed P)) (g : OBd b 1 1 P B) :
    MaskPrice b p q r (P ∘ₗ T) (B * A) := by
  have c := pre_fst h.roll' (box.mono fun i => i.transp) g.transp_one
  exact (c.roll.congr (filter_all _i => roll_post ¡(h.boxed) ¡box)).trans
    (.of_ev_eq (.of_forall (mul_comm ..)))

/-! ## Conclusion -/

public theorem provider : VertexAPI where
  pre_fst := pre_fst
  pre_snd := pre_snd
  post := post
  ball := peak_ball
  cost₂ := cost
  fwd_of_fst := fst
  fwd_of_snd := snd
  mask_of_mat := price_of_mat
  of_test := tests

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stat.VertexProof.provider

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.VertexProof
