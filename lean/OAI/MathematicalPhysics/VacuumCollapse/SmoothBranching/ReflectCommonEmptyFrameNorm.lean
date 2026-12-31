module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyFrameESU
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormBounds

/-!
# Pointwise frame jet norms

`frNorm M fr k f x` is the maximum norm over frame derivatives
through order `k`. Here: algebra, composition, comparison to `jnorm`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
@[expose] public section
noncomputable section
open scoped Extensions.Matrix

open Set Filter Matrix
open scoped ContDiff Matrix.Norms.Elementwise Topology

sb_fix_matrix

namespace ADS

def frWords (p : ℕ) : ℕ → Finset (List (Fin p))
  | 0 => {[]}
  | k+1 => insert [] (Finset.univ.biUnion fun i => (frWords p k).image (i :: ·))

variable {m n p q : ℕ} {M : Mfd m} {N : Mfd n}
  {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {fr : M → Mat m p} {co : M → Mat p m}
  {fr' : N → Mat n q} {co' : N → Mat q n}
  {k l : ℕ} {C : ℝ} {i : Fin p} {is : List (Fin p)}
  {f f' : M → E} {g : M → F} {P : M → N} {x : M} {s : Set M}

lemma mem_frWords : is ∈ frWords p k ↔ is.length ≤ k := by
  induction k generalizing is with
  | zero => simp [frWords]
  | succ k ih => cases is <;> simp [frWords, ih]

lemma frWords_nonempty (p k : ℕ) : (frWords p k).Nonempty :=
  ⟨[], mem_frWords.mpr k.zero_le⟩

/-- Pointwise norm of the frame jet through order `k`. -/
def frNorm (M : Mfd m) (fr : M → Mat m p) (k : ℕ) (f : M → E) (x : M) : ℝ :=
  (frWords p k).sup' (frWords_nonempty p k) (fun is => ‖frDs M fr is f x‖)

/-- Supremum frame jet norm. Use when bounded on `s`. -/
def frSup (M : Mfd m) (fr : M → Mat m p) (k : ℕ) (f : M → E) (s : Set M) : ℝ :=
  ⨆ x : s, frNorm M fr k f x

abbrev qNorm (k : ℕ) (f : S3 → E) (x : S3) := frNorm S3 S3.frame k f x
abbrev qSup (k : ℕ) (f : S3 → E) (s : Set S3) := frSup S3 S3.frame k f s

abbrev rNorm (k : ℕ) (f : S2 → E) (x : S2) := frNorm S2 S2.frame k f x
abbrev rSup (k : ℕ) (f : S2 → E) (s : Set S2) := frSup S2 S2.frame k f s

abbrev eNorm (k : ℕ) (f : ESU → E) (x : ESU) := frNorm ESU ESU.frame k f x
abbrev eSup (k : ℕ) (f : ESU → E) (s : Set ESU) := frSup ESU ESU.frame k f s

abbrev bNorm (k : ℕ) (f : BCyl → E) (x : BCyl) := frNorm BCyl BCyl.frame k f x
abbrev bSup (k : ℕ) (f : BCyl → E) (s : Set BCyl) := frSup BCyl BCyl.frame k f s

lemma frNorm_le_iff : frNorm M fr k f x ≤ C ↔
    ∀ is : List (Fin p), is.length ≤ k → ‖frDs M fr is f x‖ ≤ C := by
  simp only [frNorm, Finset.sup'_le_iff, mem_frWords]

lemma norm_frDs_le_frNorm (h : is.length ≤ k) :
    ‖frDs M fr is f x‖ ≤ frNorm M fr k f x :=
  frNorm_le_iff.mp le_rfl _ h

lemma frNorm_mono (h : l ≤ k) : frNorm M fr l f x ≤ frNorm M fr k f x :=
  frNorm_le_iff.mpr fun _ h' => norm_frDs_le_frNorm (h'.trans h)

lemma norm_le_frNorm (fr : M → Mat m p) (k : ℕ) (f : M → E) (x : M) :
    ‖f x‖ ≤ frNorm M fr k f x :=
  norm_frDs_le_frNorm (is := []) k.zero_le

lemma frNorm_nonneg : 0 ≤ frNorm M fr k f x :=
  (norm_nonneg (f x)).trans (norm_le_frNorm fr k f x)

lemma frNorm_zero : frNorm M fr 0 f x = ‖f x‖ := by
  simp [frNorm, frWords, frDs_nil]

lemma frNorm_const (c : E) : frNorm M fr k (fun _ => c) x = ‖c‖ := by
  refine le_antisymm (frNorm_le_iff.mpr fun js _ => ?_) (norm_le_frNorm fr k (fun _ => c) x)
  by_cases h : js = []
  · rw [h, frDs_nil]
  · rw [frDs_const _ h, Pi.zero_apply, norm_zero]
    exact norm_nonneg _

lemma frNorm_zero_fun : frNorm M fr k (0 : M → E) x = 0 :=
  (frNorm_const (0 : E)).trans (norm_zero)

lemma frNorm_congr (he : f =ᶠ[𝓝 x] f') : frNorm M fr k f x = frNorm M fr k f' x := by
  simp only [frNorm, frDs_congr fr _ he]

lemma frNorm_frDs (h : l + is.length ≤ k) :
    frNorm M fr l (frDs M fr is f) x ≤ frNorm M fr k f x := by
  refine frNorm_le_iff.mpr fun js hj => ?_
  rw [← frDs_append]
  apply norm_frDs_le_frNorm
  rw [List.length_append]
  exact (Nat.add_le_add_right hj _).trans h

lemma frNorm_frD :
    frNorm M fr k (frD M fr i f) x ≤ frNorm M fr (k+1) f x :=
  frNorm_frDs (is := [i]) le_rfl

lemma frNorm_succ_le_iff :
    frNorm M fr (k+1) f x ≤ C ↔ ‖f x‖ ≤ C ∧ ∀ i, frNorm M fr k (frD M fr i f) x ≤ C := by
  refine ⟨fun h => ⟨(norm_le_frNorm ..).trans h, fun _ => frNorm_frD.trans h⟩,
    fun h => frNorm_le_iff.mpr fun is hi => ?_⟩
  induction is using List.reverseRecOn with
  | nil => exact h.1
  | append_singleton is i _ =>
    rw [frDs_snoc]
    exact frNorm_le_iff.mp (h.2 i) is (by simpa using hi)

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CmAt.continuousAt_frNorm (hf : CmAt M k f x) (H : IsDFrame M fr co) :
    ContinuousAt (frNorm M fr k f) x := by
  refine ContinuousAt.finset_sup'_apply
    (f := fun is y => ‖frDs M fr is f y‖) (frWords_nonempty p k) fun is hi => ?_
  exact (hf.frDs H is (r := 0) (by
    rw [zero_add]
    exact Nat.cast_le.mpr (mem_frWords.mp hi))).continuousAt.norm

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cm.continuous_frNorm (hf : Cm M k f) (H : IsDFrame M fr co) :
    Continuous (frNorm M fr k f) :=
  continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt_frNorm H

lemma frSup_nonneg : 0 ≤ frSup M fr k f s :=
  Real.iSup_nonneg (fun _ => frNorm_nonneg)

lemma frSup_le (hC : 0 ≤ C) (h : ∀ x ∈ s, frNorm M fr k f x ≤ C) :
    frSup M fr k f s ≤ C :=
  Real.iSup_le (fun x => h x x.property) hC

lemma frNorm_le_frSup (h : BddAbove (frNorm M fr k f '' s)) (hx : x ∈ s) :
    frNorm M fr k f x ≤ frSup M fr k f s :=
  le_ciSup (f := fun y : s => frNorm M fr k f y)
    (h.mono (by rintro _ ⟨⟨y, hy⟩, rfl⟩; exact ⟨y, hy, rfl⟩)) ⟨x, hx⟩

namespace IsDFrame

variable (H : IsDFrame M fr co)
include H

lemma bddAbove_frNorm (hs : IsCompact s) (hf : ∀ x ∈ s, CmAt M k f x) :
    BddAbove (frNorm M fr k f '' s) :=
  (hs.image_of_continuousOn (fun x hx =>
    ((hf x hx).continuousAt_frNorm H).continuousWithinAt)).bddAbove

lemma frNorm_le_frSup (hs : IsCompact s) (hf : ∀ x ∈ s, CmAt M k f x) (hx : x ∈ s) :
    frNorm M fr k f x ≤ frSup M fr k f s :=
  ADS.frNorm_le_frSup (H.bddAbove_frNorm hs hf) hx

/-! ### Algebra -/

lemma frNorm_neg (hf : CmAt M k f x) :
    frNorm M fr k (fun x => -f x) x = frNorm M fr k f x := by
  unfold frNorm
  apply Finset.sup'_congr _ rfl
  intro is hi
  rw [H.frDs_neg is (hf.of_le (Nat.cast_le.mpr (mem_frWords.mp hi))), norm_neg]

lemma frNorm_add (hf : CmAt M k f x) (hf' : CmAt M k f' x) :
    frNorm M fr k (fun x => f x + f' x) x ≤ frNorm M fr k f x + frNorm M fr k f' x := by
  refine frNorm_le_iff.mpr fun is hi => ?_
  rw [H.frDs_add is (hf.of_le (Nat.cast_le.mpr hi)) (hf'.of_le (Nat.cast_le.mpr hi))]
  exact (norm_add_le ..).trans (add_le_add (norm_frDs_le_frNorm hi) (norm_frDs_le_frNorm hi))

lemma frNorm_sub (hf : CmAt M k f x) (hf' : CmAt M k f' x) :
    frNorm M fr k (fun x => f x - f' x) x ≤ frNorm M fr k f x + frNorm M fr k f' x := by
  refine frNorm_le_iff.mpr fun is hi => ?_
  rw [H.frDs_sub is (hf.of_le (Nat.cast_le.mpr hi)) (hf'.of_le (Nat.cast_le.mpr hi))]
  exact (norm_sub_le ..).trans (add_le_add (norm_frDs_le_frNorm hi) (norm_frDs_le_frNorm hi))

lemma frNorm_sum {ι : Type*} {I : Finset ι} {f : ι → M → E}
    (hf : ∀ j ∈ I, CmAt M k (f j) x) :
    frNorm M fr k (fun x => ∑ j ∈ I, f j x) x ≤ ∑ j ∈ I, frNorm M fr k (f j) x := by
  refine frNorm_le_iff.mpr fun is hi => ?_
  rw [H.frDs_sum is (fun j hj => (hf j hj).of_le (Nat.cast_le.mpr hi))]
  exact norm_sum_le_of_le _ fun _ _ => norm_frDs_le_frNorm hi

lemma frNorm_clm (hf : CmAt M k f x) (A : E →L[ℝ] F) :
    frNorm M fr k (fun x => A (f x)) x ≤ ‖A‖ * frNorm M fr k f x := by
  refine frNorm_le_iff.mpr fun is hi => ?_
  rw [H.frDs_clm is (hf.of_le (Nat.cast_le.mpr hi))]
  exact (A.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (norm_frDs_le_frNorm hi) (norm_nonneg _))

lemma frNorm_const_smul (hf : CmAt M k f x) (c : ℝ) :
    frNorm M fr k (fun x => c • f x) x = ‖c‖ * frNorm M fr k f x := by
  unfold frNorm
  rw [Finset.mul₀_sup' (norm_nonneg c)]
  apply Finset.sup'_congr _ rfl
  intro is hi
  rw [H.frDs_const_smul is (hf.of_le (Nat.cast_le.mpr (mem_frWords.mp hi))), norm_smul]

lemma frNorm_prodMk (hf : CmAt M k f x) (hg : CmAt M k g x) :
    frNorm M fr k (fun x => (f x, g x)) x =
      max (frNorm M fr k f x) (frNorm M fr k g x) := by
  apply eq_of_forall_ge_iff
  intro C
  rw [max_le_iff, frNorm_le_iff, frNorm_le_iff, frNorm_le_iff, ← forall_and]
  refine forall_congr' fun is => ?_
  rw [← forall_and]
  refine forall_congr' fun hi => ?_
  rw [H.frDs_prodMk is (hf.of_le (Nat.cast_le.mpr hi)) (hg.of_le (Nat.cast_le.mpr hi)),
    Prod.norm_def, max_le_iff]

section
variable {ι : Type*} [Fintype ι] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] {f : M → ∀ i, E i}

lemma frNorm_apply (hf : CmAt M k f x) (i : ι) :
    frNorm M fr k (fun x => f x i) x ≤ frNorm M fr k f x := by
  refine frNorm_le_iff.mpr fun is hi => ?_
  rw [H.frDs_apply is (hf.of_le (Nat.cast_le.mpr hi))]
  exact (norm_le_pi_norm _ _).trans (norm_frDs_le_frNorm hi)

lemma frNorm_pi_le (hf : CmAt M k f x) (hC : 0 ≤ C)
    (h : ∀ i, frNorm M fr k (fun x => f x i) x ≤ C) :
    frNorm M fr k f x ≤ C := by
  refine frNorm_le_iff.mpr fun is hi => (pi_norm_le_iff_of_nonneg hC).mpr fun i => ?_
  rw [← H.frDs_apply is (hf.of_le (Nat.cast_le.mpr hi))]
  exact frNorm_le_iff.mp (h i) _ hi

end

lemma frNorm_matrix_elem {ι κ : Type*} [Fintype ι] [Fintype κ]
    {A : M → Matrix ι κ ℝ} (hA : CmAt M k A x) (i : ι) (j : κ) :
    frNorm M fr k (fun x => A x i j) x ≤ frNorm M fr k A x := by
  have hh : CmAt M k (fun x i j => A x i j) x := hA
  exact (H.frNorm_apply (hh.apply i) j).trans (H.frNorm_apply hh i)

lemma frNorm_bilin (hf : CmAt M k f x) (hg : CmAt M k g x) (B : E →L[ℝ] F →L[ℝ] G) :
    frNorm M fr k (fun x => B (f x) (g x)) x ≤
      2 ^ k * (‖B‖ * frNorm M fr k f x * frNorm M fr k g x) := by
  have hf0 : 0 ≤ ‖B‖ * frNorm M fr k f x := mul_nonneg (norm_nonneg B) frNorm_nonneg
  refine frNorm_le_iff.mpr fun is hi => ?_
  rw [H.frDs_bilin is (hf.of_le (Nat.cast_le.mpr hi)) (hg.of_le (Nat.cast_le.mpr hi))]
  calc
    _ ≤ ∑ _s : FrSplit is, (‖B‖ * frNorm M fr k f x * frNorm M fr k g x) :=
      norm_sum_le_of_le _ fun s _ => (B.le_opNorm₂ ..).trans
        (mul_le_mul
          (mul_le_mul_of_nonneg_left (norm_frDs_le_frNorm (s.left_sub.length_le.trans hi))
            (norm_nonneg B))
          (norm_frDs_le_frNorm (s.right_sub.length_le.trans hi)) (norm_nonneg _) hf0)
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, FrSplit.card, nsmul_eq_mul,
        Nat.cast_pow, Nat.cast_ofNat]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hi)
        (mul_nonneg hf0 frNorm_nonneg)

lemma frNorm_bilin_of_le_one (hf : CmAt M k f x) (hg : CmAt M k g x)
    (B : E →L[ℝ] F →L[ℝ] G) (hB : ‖B‖ ≤ 1) :
    frNorm M fr k (fun x => B (f x) (g x)) x ≤
      2 ^ k * frNorm M fr k f x * frNorm M fr k g x := by
  refine (H.frNorm_bilin hf hg B).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left frNorm_nonneg hB) (by positivity)) frNorm_nonneg

lemma frNorm_clm_apply {A : M → E →L[ℝ] F} (hA : CmAt M k A x) (hf : CmAt M k f x) :
    frNorm M fr k (fun x => A x (f x)) x ≤
      2 ^ k * frNorm M fr k A x * frNorm M fr k f x :=
  H.frNorm_bilin_of_le_one hA hf (.id ℝ _) (ContinuousLinearMap.norm_id_le ..)

section
variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] {a b : M → R}

lemma frNorm_mul (ha : CmAt M k a x) (hb : CmAt M k b x) :
    frNorm M fr k (fun x => a x * b x) x ≤
      2 ^ k * frNorm M fr k a x * frNorm M fr k b x :=
  H.frNorm_bilin_of_le_one ha hb (.mul ℝ R) (ContinuousLinearMap.opNorm_mul_le ..)

lemma frNorm_smul [Module R E] [IsBoundedSMul R E] [IsScalarTower ℝ R E]
    (ha : CmAt M k a x) (hf : CmAt M k f x) :
    frNorm M fr k (fun x => a x • f x) x ≤
      2 ^ k * frNorm M fr k a x * frNorm M fr k f x :=
  H.frNorm_bilin_of_le_one ha hf (.lsmul ℝ R) ContinuousLinearMap.opNorm_lsmul_le

end

end IsDFrame

/-! ### Composition -/

/-- Cost factor when the coefficient matrix has jet norm at most the argument. -/
def frFactor (q : ℕ) : ℕ → ℝ → ℝ
  | 0, _ => 1
  | k+1, b => max 1 (q * (2 ^ k * b * frFactor q k b))

lemma one_le_frFactor {b : ℝ} : 1 ≤ frFactor q k b := by
  cases k with
  | zero => rw [frFactor]
  | succ k => rw [frFactor]; exact le_max_left ..

lemma frFactor_nonneg {b : ℝ} : 0 ≤ frFactor q k b :=
  zero_le_one.trans one_le_frFactor

lemma continuous_frFactor : Continuous (frFactor q k) := by
  induction k with
  | zero => simp [frFactor, continuous_const]
  | succ k ih =>
    have he : frFactor q (k+1) = fun b => max 1 (q * (2 ^ k * b * frFactor q k b)) :=
      funext (by simp [frFactor])
    rw [he]
    exact continuous_const.max (continuous_const.mul ((continuous_const.mul continuous_id).mul ih))

/-- Pointwise jet cost factor for pullback by `P`. -/
def frCost (M : Mfd m) (N : Mfd n) (fr : M → Mat m p) (co' : N → Mat q n)
    (k : ℕ) (P : M → N) (x : M) : ℝ :=
  frFactor q k (frNorm M fr (k-1) (frJac M N fr co' P) x)

lemma frCost_nonneg : 0 ≤ frCost M N fr co' k P x := frFactor_nonneg

namespace IsDFrame

variable (H : IsDFrame M fr co) (H' : IsDFrame N fr' co')
include H H'

lemma continuousAt_frCost (hP : CdAt M N k P x) :
    ContinuousAt (frCost M N fr co' k P) x := by
  cases k with
  | zero =>
    have he : frCost M N fr co' 0 P = fun _ => 1 := funext (by simp [frCost, frFactor])
    rw [he]
    exact continuousAt_const
  | succ k =>
    exact continuous_frFactor.continuousAt.comp
      ((hP.frJac H H' (show (k : ℕ∞ω) + 1 ≤ _ by simp)).continuousAt_frNorm H)

/-- Jet bound for composition using a coefficient matrix for frame differentiation. -/
lemma frNorm_comp_of_mat {f : N → E} (hP : CdAt M N k P x)
    (hf : CmAt N k f (P x)) {b : ℝ} {A : M → Mat q p}
    (hmat : ∀ᶠ y in 𝓝 x, jac M N P y * fr y = fr' (P y) * A y)
    (ha : ∀ l : ℕ, l < k → CmAt M l A x ∧ frNorm M fr l A x ≤ b) :
    frNorm M fr k (fun x => f (P x)) x ≤ frFactor q k b * frNorm N fr' k f (P x) := by
  induction k generalizing f with
  | zero => rw [frNorm_zero, frNorm_zero, frFactor, one_mul]
  | succ k ih =>
    rw [frNorm_succ_le_iff]
    refine ⟨(norm_le_frNorm fr' _ f _).trans
      (le_mul_of_one_le_left frNorm_nonneg one_le_frFactor), ?_⟩
    intro i
    have hP' := hP.of_le (Nat.cast_le.mpr k.le_succ)
    obtain ⟨hA, hb⟩ := ha k k.lt_succ_self
    have hf' (j) := hf.frD H' j (show (k : ℕ∞ω) + 1 ≤ _ by simp)
    have hcf (j) := (hf' j).comp x hP'
    have he : frD M fr i (fun y => f (P y)) =ᶠ[𝓝 x]
        fun y => ∑ j, A y j i • frD N fr' j f (P y) := by
      have h1 : (1 : ℕ∞ω) ≤ (k+1 : ℕ) := by
        rw [Nat.cast_succ]
        exact self_le_add_left ..
      filter_upwards [hmat, (hP.of_le h1).eventually H.reg H'.reg (by simp),
        hP.continuousAt.eventually ((hf.of_le h1).eventually H'.reg (by simp))]
        with y hm hd hc
      exact frD_comp_of_mat hc hd hm i
    let R := frNorm N fr' (k+1) f (P x)
    have hb0 : 0 ≤ b := frNorm_nonneg.trans hb
    have h2 : (0 : ℝ) ≤ 2 ^ k := by positivity
    have hj (j) : frNorm M fr k (fun y => A y j i • frD N fr' j f (P y)) x ≤
        2 ^ k * b * (frFactor q k b * R) :=
      (H.frNorm_smul (hA.matrix_elem j i) (hcf j)).trans (mul_le_mul
        (mul_le_mul_of_nonneg_left ((H.frNorm_matrix_elem hA _ _).trans hb) h2)
        ((ih hP' (hf' j) (fun l hl => ha l (Nat.lt_succ_of_lt hl))).trans
          (mul_le_mul_of_nonneg_left frNorm_frD frFactor_nonneg))
        frNorm_nonneg (mul_nonneg h2 hb0))
    rw [frNorm_congr he]
    refine (H.frNorm_sum (fun j _ => (hA.matrix_elem j i).smul (hcf j))).trans ?_
    calc
      _ ≤ ∑ _j : Fin q, 2 ^ k * b * (frFactor q k b * R) :=
        Finset.sum_le_sum fun j _ => hj j
      _ = (q * (2 ^ k * b * frFactor q k b)) * R := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        simp only [mul_assoc]
      _ ≤ frFactor q (k+1) b * R := by
        conv_rhs => rw [frFactor]
        exact mul_le_mul_of_nonneg_right (le_max_right ..) frNorm_nonneg

lemma frNorm_comp {f : N → E} (hP : CdAt M N k P x) (hf : CmAt N k f (P x)) :
    frNorm M fr k (fun y => f (P y)) x ≤ frCost M N fr co' k P x * frNorm N fr' k f (P x) :=
  H.frNorm_comp_of_mat H' hP hf (A := frJac M N fr co' P)
    (Eventually.of_forall fun _ => H'.frJ.symm)
    (fun l hl => ⟨hP.frJac H H' (by exact_mod_cast (Nat.succ_le_of_lt hl)),
      frNorm_mono (by omega)⟩)

/-- Uniform bound for a fixed composition on a compact set. -/
lemma exists_frNorm_comp (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hs : IsCompact s) (hP : ∀ x ∈ s, CdAt M N k P x) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x) (_ : x ∈ s) (f : N → E), CmAt N k f (P x) →
      frNorm M fr k (fun y => f (P y)) x ≤ C * frNorm N fr' k f (P x) := by
  have hc : ContinuousOn (frCost M N fr co' k P) s :=
    fun x hx => (H.continuousAt_frCost H' (hP x hx)).continuousWithinAt
  obtain ⟨C, hC⟩ := (hs.image_of_continuousOn hc).bddAbove
  exact ⟨max 1 C, lt_of_lt_of_le zero_lt_one (le_max_left ..), fun x hx _ hf =>
    (H.frNorm_comp H' (hP x hx) hf).trans
      (mul_le_mul_of_nonneg_right ((hC ⟨_, hx, rfl⟩).trans (le_max_right ..)) frNorm_nonneg)⟩

end IsDFrame

/-! ### Comparison to chart jets -/

abbrev flatFr (m : ℕ) : V m → Mat m m := fun _ => 1

section
variable {f : V m → E} {x : V m}

lemma frD_flat (i : Fin m) :
    frD (flat m) (flatFr m) i f = pd i f := by
  funext y
  have he : (flatFr m y).col i = Pi.single i 1 := by
    ext j
    simp [flatFr, Matrix.col, Matrix.one_apply, Pi.single_apply]
  rw [frD, mderiv_flat, he]
  rfl

lemma frDs_flat (is : List (Fin m)) :
    frDs (flat m) (flatFr m) is f = pds is f := by
  induction is with
  | nil => rfl
  | cons i is ih => rw [frDs_cons, ih, frD_flat, pds_cons]

lemma frNorm_flat_le_jnorm (hf : ContDiffAt ℝ k f x) :
    frNorm (flat m) (flatFr m) k f x ≤ jnorm k f x := by
  refine frNorm_le_iff.mpr fun is hi => ?_
  rw [frDs_flat]
  exact norm_pds_le_jnorm hf hi

lemma jnorm_le_frNorm_flat (hf : ContDiffAt ℝ k f x) :
    jnorm k f x ≤ max 1 (m : ℝ) ^ k * frNorm (flat m) (flatFr m) k f x := by
  rw [show (m : ℝ) = Fintype.card (Fin m) by simp]
  refine jnorm_le_of_pds hf fun is hi => ?_
  rw [← frDs_flat]
  exact norm_frDs_le_frNorm hi

end

variable {e : OpenPartialHomeomorph M (V m)}

/-- Joint cost factor for pointwise comparison between frame norm and
chart `jnorm`. Continuous on the chart source. -/
def frChartCost (M : Mfd m) (fr : M → Mat m p) (co : M → Mat p m)
    (k : ℕ) (e : OpenPartialHomeomorph M (V m)) (x : M) : ℝ :=
  max (frCost M (flat m) fr (flatFr m) k e x)
    (max 1 (m : ℝ) ^ k * frCost (flat m) M (flatFr m) co k e.symm (e x))

lemma frChartCost_nonneg : 0 ≤ frChartCost M fr co k e x :=
  frCost_nonneg.trans (le_max_left ..)

namespace IsDFrame

variable (H : IsDFrame M fr co)
include H

lemma continuousAt_frChartCost (he : IsChart M k e) (hx : x ∈ e.source) :
    ContinuousAt (frChartCost M fr co k e) x :=
  (H.continuousAt_frCost (isDFrame_flat m) (he.cdAt hx)).max
    (continuousAt_const.mul (((isDFrame_flat m).continuousAt_frCost H
      (he.symm_cdAt (e.map_source hx))).comp (e.continuousAt hx)))

lemma frNorm_le_jnorm (hf : CmAt M k f x) (he : IsChart M k e) (hx : x ∈ e.source) :
    frNorm M fr k f x ≤ frChartCost M fr co k e x * jnorm k (f ∘ e.symm) (e x) := by
  have hc := (cmAt_iff he hx).mp hf
  have heq : f =ᶠ[𝓝 x] fun y => (f ∘ e.symm) (e y) := by
    filter_upwards [e.open_source.mem_nhds hx] with y hy
    rw [Function.comp_apply, e.left_inv hy]
  rw [frNorm_congr heq]
  exact (H.frNorm_comp (isDFrame_flat m) (he.cdAt hx) (cmAt_flat_iff.mpr hc)).trans
    (mul_le_mul (le_max_left ..) (frNorm_flat_le_jnorm hc) frNorm_nonneg frChartCost_nonneg)

lemma jnorm_le_frNorm (hf : CmAt M k f x) (he : IsChart M k e) (hx : x ∈ e.source) :
    jnorm k (f ∘ e.symm) (e x) ≤ frChartCost M fr co k e x * frNorm M fr k f x := by
  have hc := (cmAt_iff he hx).mp hf
  have ha := (isDFrame_flat m).frNorm_comp H (he.symm_cdAt (e.map_source hx))
    (f := f) (by rwa [e.left_inv hx])
  rw [e.left_inv hx] at ha
  refine (jnorm_le_frNorm_flat hc).trans
    ((mul_le_mul_of_nonneg_left ha (by positivity)).trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right ..) frNorm_nonneg

/-- Uniform comparison on a compact subset of the chart source. -/
lemma exists_frNorm_compare (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (he : IsChart M k e) (hs : IsCompact s) (hsub : s ⊆ e.source) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x) (_ : x ∈ s) (f : M → E), CmAt M k f x →
      frNorm M fr k f x ≤ C * jnorm k (f ∘ e.symm) (e x) ∧
      jnorm k (f ∘ e.symm) (e x) ≤ C * frNorm M fr k f x := by
  have hc : ContinuousOn (frChartCost M fr co k e) s :=
    fun _ hx => (H.continuousAt_frChartCost he (hsub hx)).continuousWithinAt
  obtain ⟨C, hC⟩ := (hs.image_of_continuousOn hc).bddAbove
  refine ⟨max 1 C, lt_of_lt_of_le zero_lt_one (le_max_left ..), fun x hx f hf => ?_⟩
  have h : frChartCost M fr co k e x ≤ max 1 C := (hC ⟨x, hx, rfl⟩).trans (le_max_right ..)
  exact ⟨(H.frNorm_le_jnorm hf he (hsub hx)).trans
    (mul_le_mul_of_nonneg_right h (jnorm_nonneg ..)),
    (H.jnorm_le_frNorm hf he (hsub hx)).trans (mul_le_mul_of_nonneg_right h frNorm_nonneg)⟩

end IsDFrame

/-! ### Cylinders: slices and uniformity under translation -/

namespace IsCylFrame

variable {A : M → Mat m 3} {A' : M → Mat 3 m} {R : ℝ × M → Mat (1+m) 4}
  {B : N → Mat n 3} {B' : N → Mat 3 n} {T : ℝ × N → Mat (1+n) 4}
  {f : ℝ × M → E} {t : ℝ} (h : IsCylFrame M A A' R)

include h

lemma frNorm_space (hf : CmAt (line ×ᵐ M) k f (t, x)) :
    frNorm M A k (fun x => f (t, x)) x ≤ frNorm (line ×ᵐ M) R k f (t, x) := by
  refine frNorm_le_iff.mpr fun is hi => ?_
  rw [← h.frDs_space is (hf.of_le (Nat.cast_le.mpr hi))]
  exact norm_frDs_le_frNorm (by simpa)

lemma frNorm_slice (hf : CmAt (line ×ᵐ M) k f (t, x)) (hl : l ≤ k) :
    frNorm M A (k-l) (fun x => frDs (line ×ᵐ M) R (List.replicate l 0) f (t, x)) x ≤
      frNorm (line ×ᵐ M) R k f (t, x) := by
  have hlen : k-l + (List.replicate l (0 : Fin 4)).length ≤ k := by
    rw [List.length_replicate, Nat.sub_add_cancel hl]
  exact (h.frNorm_space (hf.frDs h.frame _ (by
    rw [← Nat.cast_add]
    exact Nat.cast_le.mpr hlen))).trans (frNorm_frDs hlen)

lemma frNorm_le_iff_slice (hf : CmAt (line ×ᵐ M) k f (t, x)) :
    frNorm (line ×ᵐ M) R k f (t, x) ≤ C ↔
    ∀ l ≤ k, frNorm M A (k-l) (fun x => frDs (line ×ᵐ M) R (List.replicate l 0) f (t, x)) x ≤ C := by
  refine ⟨fun hb _ hl => (h.frNorm_slice hf hl).trans hb,
    fun hb => frNorm_le_iff.mpr fun is hi => ?_⟩
  rw [h.frDs_slice is (hf.of_le (Nat.cast_le.mpr hi))]
  have hl := spaceWord_length is
  exact frNorm_le_iff.mp (hb (is.count 0) (by omega)) _ (by omega)

lemma frNorm_shift (a : ℝ) (k : ℕ) (f : ℝ × M → E) (z : ℝ × M) :
    frNorm (line ×ᵐ M) R k (fun z => f (prodTimeShift a z)) z = frNorm (line ×ᵐ M) R k f (prodTimeShift a z) := by
  simp only [frNorm, h.frDs_shift]

lemma frNorm_bound_stationary (hs : IsCompact s)
    (hf : ∀ x ∈ s, CmAt (line ×ᵐ M) k f (0, x))
    (hshift : ∀ a z, f (prodTimeShift a z) = f z) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℝ × M, z.2 ∈ s → frNorm (line ×ᵐ M) R k f z ≤ C := by
  refine ⟨frSup (line ×ᵐ M) R k f ((Prod.mk 0) '' s), frSup_nonneg, ?_⟩
  rintro ⟨t, x⟩ hx
  rw [show (t, x) = prodTimeShift t (0, x) by simp [prodTimeShift], ← h.frNorm_shift]
  simp only [hshift]
  exact h.frame.frNorm_le_frSup (hs.image (continuous_const.prodMk continuous_id))
    (by rintro _ ⟨y, hy, rfl⟩; exact hf y hy) ⟨x, hx, rfl⟩

/-- Uniform composition estimate for shift-equivariant maps. -/
lemma exists_frNorm_comp (h' : IsCylFrame N B B' T)
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : ℝ × M → ℝ × N} (hs : IsCompact s)
    (hP : ∀ x ∈ s, CdAt (line ×ᵐ M) (line ×ᵐ N) k P (0, x))
    (hshift : ∀ a z, P (prodTimeShift a z) = prodTimeShift a (P z)) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℝ × M, z.2 ∈ s →
      ∀ f : ℝ × N → E, CmAt (line ×ᵐ N) k f (P z) →
        frNorm (line ×ᵐ M) R k (fun z => f (P z)) z ≤ C * frNorm (line ×ᵐ N) T k f (P z) := by
  obtain ⟨C, hc, hb⟩ := h.frame.exists_frNorm_comp h'.frame E (P := P) (k := k)
    (s := Prod.mk 0 '' s) (hs.image (continuous_const.prodMk continuous_id))
    (by rintro _ ⟨y, hy, rfl⟩; exact hP y hy)
  refine ⟨C, hc, ?_⟩
  rintro ⟨t, x⟩ hx
  rw [show (t, x) = prodTimeShift t (0, x) by simp [prodTimeShift], hshift]
  intro f hf
  rw [← h.frNorm_shift, ← h'.frNorm_shift]
  simp only [hshift]
  exact hb (0, x) ⟨x, hx, rfl⟩ (fun y => f (prodTimeShift t y))
    (hf.comp (P (0, x)) (cd_prodTimeShift h'.spatial.reg t _))

lemma exists_frNorm_compare (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {e : OpenPartialHomeomorph (ℝ × M) (V (1+m))} (he : IsChart (line ×ᵐ M) k e)
    (d : ℝ → V (1+m))
    (he₁ : ∀ t z, e (prodTimeShift t z) = e z + d t)
    (he₂ : ∀ t y, e.symm (y + d t) = prodTimeShift t (e.symm y))
    (hs : IsCompact s) (hsub : ∀ x ∈ s, (0, x) ∈ e.source) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℝ × M, z.2 ∈ s →
      ∀ f : ℝ × M → E, CmAt (line ×ᵐ M) k f z →
        frNorm (line ×ᵐ M) R k f z ≤ C * jnorm k (f ∘ e.symm) (e z) ∧
        jnorm k (f ∘ e.symm) (e z) ≤ C * frNorm (line ×ᵐ M) R k f z := by
  obtain ⟨C, hc, hb⟩ := h.frame.exists_frNorm_compare E he
    (s := Prod.mk 0 '' s) (hs.image (continuous_const.prodMk continuous_id))
    (by rintro _ ⟨y, hy, rfl⟩; exact hsub y hy)
  refine ⟨C, hc, ?_⟩
  rintro ⟨t, x⟩ hx
  rw [show (t, x) = prodTimeShift t (0, x) by simp [prodTimeShift]]
  intro f hf
  rw [← h.frNorm_shift, he₁, ← jnorm_comp_add_right]
  simp only [Function.comp_apply, he₂]
  exact hb (0, x) ⟨x, hx, rfl⟩ _ (hf.comp (0, x) (cd_prodTimeShift h.spatial.reg t _))

end IsCylFrame

lemma eNorm_shift (a : ℝ) (k : ℕ) (f : ESU → E) (z : ESU) :
    eNorm k (fun z => f (ESU.shift a z)) z = eNorm k f (ESU.shift a z) :=
  ESU.isCylFrame.frNorm_shift a k f z

lemma bNorm_shift (a : ℝ) (k : ℕ) (f : BCyl → E) (z : BCyl) :
    bNorm k (fun z => f (BCyl.shift a z)) z = bNorm k f (BCyl.shift a z) :=
  BCyl.isCylFrame.frNorm_shift a k f z

namespace ESU

private lemma addTime (s a : ℝ) (v : V 3) :
    vecT (s + a) v = vecT s v + vecT a 0 := by
  ext i
  cases i using Fin.cases <;> simp [vecT_zero, vecT_succ]

private lemma addTimeSp (v : V 4) (a : ℝ) :
    space (v + vecT a 0) = space v := by
  ext
  simp [space, vecT_succ]

/-- Uniform jet estimates in the centered exponential chart. -/
lemma exists_compare_log (k : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : ℝ} (hc : c < Real.pi) :
    ∃ C : ℝ, 0 < C ∧ ∀ p : ESU, chi p ≤ c →
      ∀ f : ESU → E, CmAt ESU k f p →
        eNorm k f p ≤ C * jnorm k (f ∘ exp) (log p) ∧
        jnorm k (f ∘ exp) (log p) ≤ C * eNorm k f p := by
  refine isCylFrame.exists_frNorm_compare E (s := {x | S3.chi x ≤ c})
    (e := logChart) (k := k) isChart_log (fun a => vecT a 0) ?_ ?_ ?_ ?_
  · exact fun a p => addTime p.1 a (S3.log p.2)
  · intro a v
    change exp (v + vecT a 0) = prodTimeShift a (exp v)
    rw [exp, Pi.add_apply, vecT_zero, addTimeSp]
    rfl
  · exact (isClosed_le S3.continuous_chi continuous_const).isCompact
  · exact fun _ hx => lt_of_le_of_lt hx hc

/-- Uniform jet estimates in the stereo chart. -/
lemma exists_compare_stereo (k : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : ℝ} (hc : -1 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ p : ESU, c ≤ z p →
      ∀ f : ESU → E, CmAt ESU k f p →
        eNorm k f p ≤ C * jnorm k (f ∘ stereo.symm) (stereo p) ∧
        jnorm k (f ∘ stereo.symm) (stereo p) ≤ C * eNorm k f p := by
  refine isCylFrame.exists_frNorm_compare E (s := {x | c ≤ S3.z x})
    (e := stereo) (k := k) isChart_stereo (fun a => vecT a 0) ?_ ?_ ?_ ?_
  · intro a p
    rw [stereo_apply, stereo_apply]
    exact addTime p.1 a _
  · intro a v
    rw [stereo_symm, stereo_symm, Pi.add_apply, vecT_zero, addTimeSp]
    rfl
  · exact (isClosed_le continuous_const (S3.cm_z (k := 1)).continuous).isCompact
  · intro x hx
    apply mem_stereo.mpr
    have h : -1 < z (0, x) := lt_of_lt_of_le hc hx
    rw [add_comm]
    exact (neg_lt_iff_pos_add.mp h).ne'

end ESU
end ADS

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
