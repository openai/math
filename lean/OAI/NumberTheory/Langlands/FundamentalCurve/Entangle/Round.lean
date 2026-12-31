module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Project

@[expose] public section

open Set Filter Matrix Topology
open scoped Matrix.Norms.Elementwise BigOperators
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Entangle


variable {ι j k : Type}

/-- Coordinate unit vector. -/
def spike [DecidableEq ι] (i : ι) : ι → ℝ := Pi.single i 1

variable [Fintype ι] [Fintype j]

section
variable [DecidableEq ι]

omit [Fintype ι] in
@[simp] lemma spike_apply (i k : ι) : spike i k = if k = i then 1 else 0 :=
  Pi.single_apply _ _ _

@[simp] lemma spike_dot (i : ι) (x) : spike i ⬝ᵥ x = x i := by simp [spike]

@[simp] lemma dot_spike (x) (i : ι) : x ⬝ᵥ spike i = x i := by simp [spike]

end

lemma frame_send (x y : ι → ℝ) (h : x ⬝ᵥ x = y ⬝ᵥ y) :
    ∃ C : Matrix ι ι ℝ, Frame C ∧ C *ᵥ x = y ∧
      ∀ z, x ⬝ᵥ z = y ⬝ᵥ z → C *ᵥ z = z := by
  classical
  by_cases he : x = y
  · exact ⟨1,frame_one,by simp [he],by simp⟩
  let w := x-y
  let t := 2 / (w ⬝ᵥ w)
  let C := 1 - t • vecMulVec w w
  have hw : w ⬝ᵥ w ≠ 0 := by rw [Ne, dotProduct_self_eq_zero]; exact sub_ne_zero.mpr he
  have ht : t * (w ⬝ᵥ w) = 2 := div_mul_cancel₀ _ hw
  have hc z : C *ᵥ z = z - (t * (w ⬝ᵥ z)) • w := by
    simp [C,sub_mulVec,vecMulVec_mulVec,smul_mulVec,mul_smul]
  refine ⟨C, ?_, ?_, ?_⟩
  · intro a b
    rw [hc,hc,sub_dotProduct,dotProduct_sub,dotProduct_smul,smul_dotProduct,
        dotProduct_sub w b,dotProduct_smul,dotProduct_comm a w]
    simp only [smul_eq_mul]
    linear_combination (t * (w ⬝ᵥ a) * (w ⬝ᵥ b))*ht
  · have : w ⬝ᵥ w = 2 * (w ⬝ᵥ x) := by
      unfold w; rw [dotProduct_sub, sub_dotProduct, sub_dotProduct, dotProduct_comm y x,h]
      ring
    rw [this] at ht
    rw [hc,show t * (w ⬝ᵥ x) = 1 by linarith]
    simp [w]
  · intro z hz; rw [hc]; simp [w,sub_dotProduct,hz]

lemma frame_gram (p q : j → ι → ℝ) (h : ∀ i k, p i ⬝ᵥ p k = q i ⬝ᵥ q k) :
    ∃ C : Matrix ι ι ℝ, Frame C ∧ ∀ i, C *ᵥ p i = q i := by
  classical
  suffices ∀ s : Finset j, ∃ C : Matrix ι ι ℝ, Frame C ∧ ∀ i ∈ s, C *ᵥ p i = q i by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨1,frame_one,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨C,hC,hp⟩ := ih
    obtain ⟨D,hD,he,hd⟩ := frame_send (C *ᵥ p i) (q i) (by rw [hC,h])
    refine ⟨D*C,hD.mul hC,fun k hk => ?_⟩
    rw [←mulVec_mulVec]
    rcases Finset.mem_insert.mp hk with rfl|hk
    · exact he
    · rw [hd _ (by rw [hC, h, hp _ hk]), hp _ hk]

lemma Frame.rotate {C D : Matrix ι j ℝ} (hC : Frame C) (hD : Frame D) :
    ∃ Q : Matrix ι ι ℝ, Frame Q ∧ Q*C = D := by
  classical
  obtain ⟨Q,hQ,he⟩ := frame_gram (fun i => C *ᵥ spike i) (fun i => D *ᵥ spike i)
    (by intros; rw [hC,hD])
  refine ⟨_,hQ, Matrix.ext_of_mulVec_single ?_⟩
  intro i
  rw [←mulVec_mulVec]
  exact he i

section
variable [DecidableEq ι] (f : j ↪ ι)

def posts : Matrix ι j ℝ := of fun i k => spike (f k) i

omit [Fintype ι] in
@[simp] lemma posts_spike [DecidableEq j] (k : j) :
    posts f *ᵥ spike k = spike (f k) := by simp [posts,spike]; rfl

lemma frame_posts : Frame (posts f) := by
  classical
  rw [frame_iff]
  ext i k
  change spike (f i) ⬝ᵥ spike (f k) = _
  simp [Matrix.one_apply,eq_comm]

end

lemma closed_frame : IsClosed {C : Matrix ι j ℝ | Frame C} := by
  classical
  simp only [frame_iff]
  exact isClosed_eq (continuous_id.matrix_transpose.matrix_mul continuous_id) continuous_const

lemma compact_frame : IsCompact {C : Matrix ι j ℝ | Frame C} := by
  classical
  refine (isCompact_closedBall (0 : Matrix ι j ℝ) 1).of_isClosed_subset closed_frame ?_
  intro C hC
  rw [Metric.mem_closedBall,dist_zero_right, Matrix.norm_le_iff (by norm_num)]
  intro i k
  have eq := congrFun (congrFun ((frame_iff C).mp hC) k) k
  simp only [Matrix.mul_apply, transpose_apply, one_apply_eq, ← sq] at eq
  have : C i k ^ 2 ≤ 1 := eq ▸ Finset.single_le_sum (f := fun i => C i k ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  rwa [Real.norm_eq_abs, ← sq_le_one_iff_abs_le_one]


/-- Invariance under common orthogonal changes. -/
def Round (s : SS ι) : Prop :=
  ∀ Q : Matrix ι ι ℝ, Frame Q → project Q s = s

variable {s : SS ι}

lemma Round.proj_eq (h : Round s) {C D : Matrix ι j ℝ} (hC : Frame C) (hD : Frame D) :
    project C s = project D s := by
  obtain ⟨Q,hQ,rfl⟩ := hC.rotate hD
  rw [← project_project, h Q hQ]

lemma Round.proj (h : Round s) {C : Matrix ι j ℝ} (hC : Frame C) :
    Round (project C s) := by
  intro Q hQ
  rw [project_project]
  exact h.proj_eq (hC.mul hQ) hC

variable {Q : Matrix ι ι ℝ}

lemma Frame.turn_one [DecidableEq ι] (h : Frame Q) : turn Q 1 = 1 := by
  funext b
  simp only [turn_apply,Pi.one_apply,mul_one]
  exact mul_eq_one_comm.mp ((frame_iff _).mp h.signed)

namespace Round

lemma w_turn (h : Round s) (hQ : Frame Q) {X} (hx : X ∈ tests (Signed ι)) :
    s.w (turn Q X) = s.w X := by
  conv_rhs => rw [← h Q hQ, project_def, State.w_pull _ _ hx]

lemma r_turn (h : Round s) (hQ : Frame Q) {X} (hx : X ∈ tests (Signed ι)) :
    s.r (turn Q X) = s.r X := by
  conv_rhs => rw [← h Q hQ, project_def, State.r_pull _ _ hx]

lemma b_turn (h : Round s) (hQ : Frame Q) (X Y) :
    s.b (turn Q X) (turn Q Y) = s.b X Y := by
  conv_rhs => rw [← h Q hQ]
  rfl

lemma e_turn (h : Round s) (hQ : Frame Q) (X Y) :
    s.e (turn Q X) (turn Q Y) = s.e X Y := by
  conv_rhs => rw [← h Q hQ]
  rfl

lemma g_turn (h : Round s) (hQ : Frame Q) (X Y) :
    s.g (turn Q X) (turn Q Y) = s.g X Y := by
  conv_rhs => rw [← h Q hQ]
  rfl

lemma h_turn (h : Round s) (hQ : Frame Q) (X Y) :
    s.h (turn Q X) (turn Q Y) = s.h X Y := by
  conv_rhs => rw [← h Q hQ]
  rfl

end Round

end OAI.NumberTheory.Langlands.FundamentalCurve.Entangle
