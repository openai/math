module

public import OAI.NumberTheory.Langlands.FBLMS
import OAI.NumberTheory.Langlands.LMS.Basic

/-!
# Images along bounded arrows on the formal bundle system

`BF.bring f x y` is the image of lattice x along f with floor y, extended to
the metric completion in probability units.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BF

open CategoryTheory.Langlands
open Set MeasureTheory Topology
open scoped Ac
universe u
variable {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
  [SemTensor C] [TailTensor C] [LMS.CompletionTheory.{u}] {A B : Row (FB C)}

/-- Type of bounded arrows between rows. -/
abbrev Wire (A B : Row (FB C)) := Mor (bd C A.obj) (bd C B.obj)

section

omit [LMS.CompletionTheory.{u}] [LocalCore C] [SemTensor C] [TailTensor C]
variable {X Y : FB C}

private theorem push_d₂ (f : Mor (bd C X) (bd C Y)) (x x' : BL X) (y y' : BL Y) :
    d₂ (push f x y) (push f x' y') ^ 2 ≤ d₂ x x' ^ 2 + d₂ y y' ^ 2 := by
  have g (x x' : BL X) (y y' : BL Y) :
      sqGap (push f x y) (push f x' y') ≤ sqGap x x' + sqGap y y' := by
    unfold sqGap
    have h := integrableOn_gap_shift x x' 0
    have k := integrableOn_gap_shift y y' 0
    rw [← mul_add, ← integral_add h k]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    refine integral_mono (integrableOn_gap_shift ..) (h.add k) (fun t => ?_)
    simp only [BL.gap_eq_bGap, BL.shift_eq_move, ← push_move]
    exact Length.bGap_push ..
  rw [d₂_sq, d₂_sq, d₂_sq, add_add_add_comm]
  exact add_le_add (g ..) (g ..)

end

variable (f : Wire A B)

/-- Dense push bound. -/
private theorem dense_dist (x x' : BL A.obj) (y y' : BL B.obj) :
    dist (B.point (push f x y)) (B.point (push f x' y')) ^ 2 ≤
    A.dim / B.dim * dist (A.point x) (A.point x') ^ 2 +
    dist (B.point y) (B.point y') ^ 2 := by
  simp only [Row.dist_point, mul_pow, Real.sq_sqrt (inv_nonneg.mpr (Row.dim_pos _).le)]
  refine (mul_le_mul_of_nonneg_left (push_d₂ ..) (inv_nonneg.mpr B.dim_pos.le)).trans_eq ?_
  field_simp [A.dim_ne_zero, B.dim_ne_zero]

omit [LMS.CompletionTheory.{u}] in
private theorem extend_cont {X Y Z : Type*} [MetricSpace Y] [MetricSpace Z] [CompleteSpace Z]
    {e : X → Y} (he : DenseRange e) (f : X → Z) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ x y, dist (f x) (f y) ≤ K * dist (e x) (e y)) :
    ∃ F : Y → Z, Continuous F ∧ ∀ x, F (e x) = f x := by
  let := PseudoMetricSpace.induced e inferInstance
  have i : Isometry e := fun _ _ => rfl
  have l : LipschitzWith ⟨K, hK⟩ f := LipschitzWith.of_dist_le_mul h
  exact ⟨_, (uniformContinuous_uniformly_extend i.isUniformInducing he
    l.uniformContinuous).continuous,
      uniformly_extend_of_ind i.isUniformInducing he l.uniformContinuous⟩

theorem exists_bring : ∃ F : FB.system C A × FB.system C B → FB.system C B,
    Continuous F ∧ ∀ p, F (Prod.map A.point B.point p) = B.point (push f p.1 p.2) := by
  have h := div_nonneg A.dim_pos.le B.dim_pos.le
  refine extend_cont (A.dense_point.prodMap B.dense_point) _
    (Real.sqrt_nonneg (A.dim / B.dim + 1)) ?_
  intro x y
  rw [Prod.dist_eq, ← sq_le_sq₀ dist_nonneg (mul_nonneg (Real.sqrt_nonneg _)
    (dist_nonneg.trans (le_max_left ..))), mul_pow, Real.sq_sqrt (add_nonneg h zero_le_one),
    add_mul, one_mul]
  exact (dense_dist f ..).trans (add_le_add
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg (le_max_left ..) 2) h)
    (pow_le_pow_left₀ dist_nonneg (le_max_right ..) 2))

/-- Image with floor in the local metric system. -/
def bring (x : FB.system C A) (y : FB.system C B) : FB.system C B :=
  (exists_bring f).choose (x, y)

@[fun_prop]
theorem continuous_bring {X : Type*} [TopologicalSpace X]
    {x : X → FB.system C A} {y : X → FB.system C B}
    (hx : Continuous x) (hy : Continuous y) :
    Continuous (fun z => bring f (x z) (y z)) :=
  (exists_bring f).choose_spec.1.comp (hx.prodMk hy)

theorem bring_point (x : BL A.obj) (y : BL B.obj) :
    bring f (A.point x) (B.point y) = B.point (push f x y) :=
  (exists_bring f).choose_spec.2 (x, y)

/-- Dense induction varying two rows at once. -/
theorem point_pair {P : FB.system C A → FB.system C B → Prop}
    (x : FB.system C A) (y : FB.system C B)
    (closed : IsClosed {z : _ × _ | P z.1 z.2})
    (h : ∀ x y, P (A.point x) (B.point y)) :
    P x y :=
  (A.dense_point.prodMap B.dense_point).induction_on (p := fun z => P z.1 z.2) (x, y)
    closed (fun _ => h _ _)

private theorem quad {P : FB.system C A → FB.system C A → FB.system C B →
      FB.system C B → Prop} (x x' : FB.system C A) (y y' : FB.system C B)
    (closed : IsClosed {z : (_ × _) × (_ × _) | P z.1.1 z.2.1 z.1.2 z.2.2})
    (h : ∀ x x' y y', P (A.point x) (A.point x') (B.point y) (B.point y')) :
    P x x' y y' :=
  (A.dense_point.prodMap B.dense_point).induction_on₂
    (p := fun z w => P z.1 w.1 z.2 w.2) closed (fun _ _ => h _ _ _ _) (x, y) (x', y')

variable (x x' : FB.system C A) (y y' : FB.system C B)

theorem dist_sq_bring :
    dist (bring f x y) (bring f x' y') ^ 2 ≤
    A.dim / B.dim * dist x x' ^ 2 + dist y y' ^ 2 := by
  induction x, x', y, y' using quad
  · exact isClosed_le (by fun_prop) (by fun_prop)
  · rw [bring_point, bring_point]; exact dense_dist ..

theorem gap_bring :
    gap (bring f x y) (bring f x' y') ≤ A.dim / B.dim * gap x x' + gap y y' := by
  induction x, x', y, y' using quad
  · exact isClosed_le
      (BTMetric.continuous_gap.comp ((continuous_bring f
        continuous_fst.fst continuous_fst.snd).prodMk
        (continuous_bring f continuous_snd.fst continuous_snd.snd)))
      ((continuous_const.mul (BTMetric.continuous_gap.comp
        (continuous_fst.fst.prodMk continuous_snd.fst))).add
        (BTMetric.continuous_gap.comp (continuous_fst.snd.prodMk continuous_snd.snd)))
  · simp only [bring_point, Row.gap_point, BL.gap_eq_bGap]
    refine (mul_le_mul_of_nonneg_left (Length.bGap_push ..)
      (inv_nonneg.mpr B.dim_pos.le)).trans_eq ?_
    field_simp [A.dim_ne_zero, B.dim_ne_zero]

theorem le_bring : y ≤ bring f x y := by
  have := BTMetric.orderClosedTopology (FB.system C B)
  induction x, y using point_pair
  · exact isClosed_le continuous_snd (by fun_prop)
  · rw [bring_point, Row.point_le_point]; exact le_push ..

theorem bring_shift (t : ℝ) : bring f (shift x t) (shift y t) = shift (bring f x y) t := by
  induction x, y using point_pair
  · refine isClosed_eq
      (continuous_bring f (BTMetric.continuous_shift.comp (continuous_fst.prodMk continuous_const))
        (BTMetric.continuous_shift.comp (continuous_snd.prodMk continuous_const)))
      (BTMetric.continuous_shift.comp ((continuous_bring f continuous_fst
        continuous_snd).prodMk continuous_const))
  · rw [← Row.point_shift, ← Row.point_shift, bring_point, bring_point, ← Row.point_shift]
    exact congrArg _ (push_move ..)

theorem bring_sup :
    bring f (x ⊔ x') (y ⊔ y') = bring f x y ⊔ bring f x' y' := by
  have := BTMetric.topologicalLattice (FB.system C A)
  have := BTMetric.topologicalLattice (FB.system C B)
  induction x, x', y, y' using quad
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · rw [← Row.point_sup, ← Row.point_sup, bring_point, push_sup, Row.point_sup,
      bring_point, bring_point]

theorem bring_mono {x x' : FB.system C A} {y y' : FB.system C B}
    (h : x ≤ x') (k : y ≤ y') : bring f x y ≤ bring f x' y' := by
  rw [← sup_eq_right, ← bring_sup, sup_eq_right.mpr h, sup_eq_right.mpr k]

variable {D : Row (FB C)}

theorem point_triple {P : FB.system C A → FB.system C B → FB.system C D → Prop}
    (x : FB.system C A) (y : FB.system C B) (z : FB.system C D)
    (closed : IsClosed {w : _ × _ × _ | P w.1 w.2.1 w.2.2})
    (h : ∀ x y z, P (A.point x) (B.point y) (D.point z)) : P x y z :=
  (A.dense_point.prodMap (B.dense_point.prodMap D.dense_point)).induction_on
    (p := fun w => P w.1 w.2.1 w.2.2) (x, y, z) closed (fun _ => h _ _ _)

theorem bring_sup_right :
    bring f x (y ⊔ y') = bring f x y ⊔ y' := by
  have := BTMetric.topologicalLattice (FB.system C B)
  induction x, y, y' using point_triple
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · rw [← Row.point_sup, bring_point, bring_point, ← Row.point_sup]
    apply congrArg
    exact eq_of_forall_ge_iff (fun _ => by simp only [push_le, sup_le_iff, and_assoc])

theorem bring_self : bring f x (bring f x y) = bring f x y := by
  simpa only [sup_eq_right.mpr (le_bring ..), sup_idem] using bring_sup_right f x y (bring f x y)

theorem bring_seq (g : Wire B D) (z : FB.system C D) :
    bring g (bring f x y) z = bring (f ≫ₐ g) x (bring g y z) := by
  induction x, y, z using point_triple
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · simp only [bring_point]
    apply congrArg
    exact eq_of_forall_ge_iff (fun _ => by simp only [push_le, sends_from_push, and_assoc])

theorem bound_iff_bring (t : ℝ) :
    Bound f t ↔ bring f 0 (shift 0 t) ≤ shift 0 t := by
  rw [bound_iff, ← A.point_base, ← B.point_base, ← B.point_shift, bring_point,
    Row.point_le_point, push_le, and_iff_left le_rfl]
  rfl

theorem bring_aid :
    bring (aid _) x x' = x ⊔ x' := by
  have := BTMetric.topologicalLattice (FB.system C A)
  induction x, x' using point_pair
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · rw [bring_point, push_aid, Row.point_sup]

theorem act_bring {A' B' : Row (FB C)} (i : A.Iso A') (j : B.Iso B') (g : Wire A' B')
    (h : f ≫ₐ (bd C).map j.hom = (bd C).map i.hom ≫ₐ g) :
    (FB.system C).act j (bring f x y) =
      bring g ((FB.system C).act i x) ((FB.system C).act j y) := by
  induction x, y using point_pair
  · exact isClosed_eq (((FB.system C).continuous_act _).comp
      (continuous_bring f continuous_fst continuous_snd)) (continuous_bring g
      (((FB.system C).continuous_act _).comp continuous_fst)
      (((FB.system C).continuous_act _).comp continuous_snd))
  · rw [bring_point, ← Row.point_act, ← Row.point_act, ← Row.point_act, bring_point]
    apply congrArg
    apply eq_of_forall_ge_iff
    intro z
    rw [act_le, sends_from_push, push_le, sends_act_dom, act_le]
    simp only [AF.iso, h]

theorem mul_bring (z : FB.system C D) :
    (FB.system C).mul z (bring f x y) =
    bring (btensor (aid (bd C D.obj)) f) ((FB.system C).mul z x) ((FB.system C).mul z y) := by
  induction x, y, z using point_triple
  · exact isClosed_eq (((FB.system C).continuous_mul _ _).comp
      (continuous_snd.snd.prodMk (continuous_bring f continuous_fst continuous_snd.fst)))
      (continuous_bring _
        (((FB.system C).continuous_mul _ _).comp
          (continuous_snd.snd.prodMk continuous_fst))
        (((FB.system C).continuous_mul _ _).comp
          (continuous_snd.snd.prodMk continuous_snd.fst)))
  · rw [bring_point, ← Row.point_tensor, ← Row.point_tensor, ← Row.point_tensor,
      bring_point, BL.tensor_push]

/-- Tensor with identity on the right. -/
abbrev pad (D : Row (FB C)) : Wire (A * D) (B * D) :=
  btensor f (aid (bd C D.obj))

theorem bring_mul (z : FB.system C D) :
    (FB.system C).mul (bring f x y) z =
      bring (pad f D) ((FB.system C).mul x z) ((FB.system C).mul y z) := by
  rw [← (FB.system C).act_mulComm z (bring f x y), mul_bring,
    act_bring _ _ _ (.mulComm D A) _ (pad f D), LMS.act_mulComm, LMS.act_mulComm]
  exact tBraid_nat (aid (bd C D.obj)) f

end OAI.NumberTheory.Langlands.BF
