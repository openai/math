module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Topology.MetricSpace.Contracting

/-!
# One block of mixed graph transform

For the horizon graph in the expanding chamber (cf. Ac.2 of the manuscript).
With final time and base point `t, x` prescribed and possible initial fibre
value `y`, mixed endpoint maps `A, B` return respectively the initial base point
and final fibre value along the characteristic. To transform a graph `u`, solve
`y = u (A (t, x, y))`.

Provided the fibre sensitivity of A is small enough, this is a contraction;
the implicit function theorem then gives regularity of the transformed graph,
even locally (used near the source). Higher jet bounds in `LiftJet`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.HJ.Lift

set_option autoImplicit false

open Filter Function Set Metric
open scoped Topology ContDiff

public section
noncomputable section

variable {X Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

section
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

@[expose] def dx (f : ℝ × X × Y → Z) (q : ℝ × X × Y) : X →L[ℝ] Z :=
  fderiv ℝ f q ∘L (.inr ℝ _ _ ∘L .inl ℝ _ _)

@[expose] def dy (f : ℝ × X × Y → Z) (q : ℝ × X × Y) : Y →L[ℝ] Z :=
  fderiv ℝ f q ∘L (.inr ℝ _ _ ∘L .inr ℝ _ _)
end

section
variable (A : ℝ × X × Y → X) (B : ℝ × X × Y → Y) (u : X → Y) (K T : ℝ)

structure Good : Prop where
  k : 1 ≤ K
  cd : ∀ {x : X}, ‖x‖ < 10 → ContDiffAt ℝ 1 u x
  norm : ∀ {x : X}, ‖x‖ < 10 → ‖u x‖ ≤ 1
  deriv : ∀ {x : X}, ‖x‖ < 10 → ‖fderiv ℝ u x‖ ≤ K
  cdX : ∀ {t}, t ∈ Ioo (-T) (3 * T) → ∀ {x : X}, ‖x‖ < 10 → ∀ {y : Y}, ‖y‖ ≤ 1 →
    ContDiffAt ℝ 1 A (t, x, y)
  cdY : ∀ {t}, t ∈ Ioo (-T) (3 * T) → ∀ {x : X}, ‖x‖ < 10 → ∀ {y : Y}, ‖y‖ ≤ 1 →
    ContDiffAt ℝ 1 B (t, x, y)
  normX : ∀ {t}, t ∈ Ioo (-T) (3 * T) → ∀ {x : X}, ‖x‖ < 10 → ∀ {y : Y}, ‖y‖ ≤ 1 →
    ‖A (t, x, y)‖ < 10
  small : ∀ {t}, t ∈ Ioo (-T) (3 * T) → ∀ {x : X}, ‖x‖ < 10 → ∀ {y : Y}, ‖y‖ ≤ 1 →
    K * ‖dy A (t, x, y)‖ ≤ 1 / 2

private def aux (q : ℝ × X) : Y :=
  Classical.epsilon fun y => ‖y‖ ≤ 1 ∧ u (A (q.1, q.2, y)) = y

/-- Initial base point. -/
def foot (q : ℝ × X) : X :=
  A (q.1, q.2, aux A u q)

/-- Trace of the lifted graph in mixed coordinates. -/
@[expose] def path (q : ℝ × X) : ℝ × X × Y :=
  (q.1, q.2, u (foot A u q))

/-- Transformed graph. -/
@[expose] def lift (q : ℝ × X) : Y :=
  B (path A u q)

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedSpace ℝ Y] in
lemma lift_eq (q : ℝ × X) : lift A B u q = B (path A u q) := rfl

namespace Good

variable {A B u K T} {t : ℝ} {x : X}

private lemma partial_deriv (r : Good A B u K T) (ht : t ∈ Ioo (-T) (3 * T)) (hx : ‖x‖ < 10)
    {y : Y} (hy : ‖y‖ ≤ 1) :
    DifferentiableAt ℝ (fun v => u (A (t, x, v))) y ∧
    ‖fderiv ℝ (fun v => u (A (t, x, v))) y‖ ≤ 1 / 2 := by
  have ha := r.normX ht hx hy
  have d0 := (hasFDerivAt_const (𝕜 := ℝ) t y).prodMk
    ((hasFDerivAt_const x y).prodMk (hasFDerivAt_id y))
  have dA : HasFDerivAt (fun v => A (t, x, v)) (dy A (t, x, y)) y :=
    ((r.cdX ht hx hy).differentiableAt one_ne_zero).hasFDerivAt.comp y d0
  have d := ((r.cd ha).differentiableAt one_ne_zero).hasFDerivAt.comp y dA
  refine ⟨d.differentiableAt, ?_⟩
  refine le_of_eq_of_le (congrArg (‖·‖) d.fderiv) ?_
  exact (ContinuousLinearMap.opNorm_comp_le ..).trans
    ((mul_le_mul_of_nonneg_right (r.deriv ha) (norm_nonneg _)).trans (r.small ht hx hy))

variable [CompleteSpace Y]

private lemma exists_unique
    (r : Good A B u K T) (ht : t ∈ Ioo (-T) (3 * T)) (hx : ‖x‖ < 10) :
    ∃! y : Y, ‖y‖ ≤ 1 ∧ u (A (t, x, y)) = y := by
  let f := fun y => u (A (t, x, y))
  let s : Set Y := closedBall 0 1
  let c : NNReal := ⟨1 / 2, by norm_num⟩
  have hm : MapsTo f s s := fun y hy =>
    mem_closedBall_zero_iff.mpr (r.norm (r.normX ht hx (mem_closedBall_zero_iff.mp hy)))
  have hd := fun y (hy : y ∈ s) => r.partial_deriv ht hx (mem_closedBall_zero_iff.mp hy)
  have hl : LipschitzOnWith c f s :=
    (convex_closedBall ..).lipschitzOnWith_of_nnnorm_fderiv_le
      (fun y hy => (hd y hy).1) fun y hy => (hd y hy).2
  have hc : ContractingWith c (hm.restrict _ _ _) :=
    ⟨show (1 : ℝ) / 2 < 1 by norm_num, fun y z => hl y.prop z.prop⟩
  have : CompleteSpace s := isClosed_closedBall.completeSpace_coe
  have : Nonempty s := ⟨0, mem_closedBall_self zero_le_one⟩
  let y := hc.fixedPoint _
  refine ⟨y, ⟨mem_closedBall_zero_iff.mp y.prop,
    congrArg Subtype.val hc.fixedPoint_isFixedPt⟩, ?_⟩
  rintro z ⟨hz, hz'⟩
  let v : s := ⟨z, mem_closedBall_zero_iff.mpr hz⟩
  exact congrArg Subtype.val (hc.fixedPoint_unique (x := v) (Subtype.ext hz'))

private lemma aux_spec
    (r : Good A B u K T) (ht : t ∈ Ioo (-T) (3 * T)) (hx : ‖x‖ < 10) :
    ‖aux A u (t, x)‖ ≤ 1 ∧ u (foot A u (t, x)) = aux A u (t, x) :=
  Classical.epsilon_spec (r.exists_unique ht hx).exists

lemma foot_eq (r : Good A B u K T) (ht : t ∈ Ioo (-T) (3 * T)) (hx : ‖x‖ < 10) :
    foot A u (t, x) = A (t, x, u (foot A u (t, x))) := by
  rw [(r.aux_spec ht hx).2]
  change A _ = _
  rfl

lemma norm_foot (r : Good A B u K T) (ht : t ∈ Ioo (-T) (3 * T)) (hx : ‖x‖ < 10) :
    ‖foot A u (t, x)‖ < 10 :=
  r.normX ht hx (r.aux_spec ht hx).1

lemma unit (r : Good A B u K T) (ht : t ∈ Ioo (-T) (3 * T)) (hx : ‖x‖ < 10) :
    ‖u (foot A u (t, x))‖ ≤ 1 :=
  r.norm (r.norm_foot ht hx)

lemma init (r : Good A B u K T) (ht : t ∈ Ioo (-T) (3 * T)) (hx : ‖x‖ < 10)
    (hd : ∀ y : Y, ‖y‖ ≤ 1 → A (t, x, y) = x ∧ B (t, x, y) = y) :
    lift A B u (t, x) = u x :=
  let he := hd _ (r.unit ht hx)
  he.2.trans (congrArg u ((r.foot_eq ht hx).trans he.1))

variable [CompleteSpace X] {n : ℕ∞ω}

private lemma smooth_fixed (hn : n ≠ 0) {F : X × Y → Y} {g : X → Y}
    (hF : ContDiffAt ℝ n F (x, g x))
    (hd : ‖fderiv ℝ (fun y => F (x, y)) (g x)‖ < 1)
    (he : F (x, g x) = g x)
    (hu : ∀ᶠ z in 𝓝 (x, g x), F z = z.2 → g z.1 = z.2) :
    ContDiffAt ℝ n g x := by
  let f := Prod.snd - F
  have hf : ContDiffAt ℝ n f (x, g x) := contDiffAt_snd.sub hF
  have hi : (fderiv ℝ f (x, g x) ∘L .inr ℝ X Y).IsInvertible := by
    have h := (hF.differentiableAt hn).hasFDerivAt
    have de : HasFDerivAt (fun y => F (x, y))
        (fderiv ℝ F (x, g x) ∘L .inr ℝ X Y) (g x) :=
      h.comp _ ((hasFDerivAt_const ..).prodMk (hasFDerivAt_id _))
    rw [de.fderiv] at hd
    rw [(hasFDerivAt_snd.sub h).fderiv]
    obtain ⟨u, hu⟩ := isUnit_one_sub_of_norm_lt_one hd
    exact ⟨.ofUnit u, hu⟩
  let i := hf.implicitFunction hn hi
  have hc : ContDiffAt ℝ n i x := hf.contDiffAt_implicitFunction hn hi
  have ht : Tendsto i (𝓝 x) (𝓝 (g x)) :=
    (show i x = g x from hf.implicitFunction_apply_self hn hi) ▸ hc.continuousAt
  apply hc.congr_of_eventuallyEq
  filter_upwards [(tendsto_id.prodMk_nhds ht).eventually hu,
    hf.eventually_apply_implicitFunction hn hi] with v h hv
  exact h (sub_eq_zero.mp (hv.trans (sub_eq_zero.mpr he.symm))).symm

private lemma cd_foot_aux (hn : n ≠ 0)
    (r : Good A B u K T) (ht : t ∈ Ioo (-T) (3 * T)) (hx : ‖x‖ < 10)
    (hA : ContDiffAt ℝ n A (path A u (t, x)))
    (hu : ContDiffAt ℝ n u (foot A u (t, x))) :
    ContDiffAt ℝ n (foot A u) (t, x) := by
  obtain ⟨hy, he⟩ := r.aux_spec ht hx
  unfold path at hA
  rw [he] at hA
  suffices h : ContDiffAt ℝ n (aux A u) (t, x) from
    hA.comp (t, x) (contDiffAt_fst.prodMk (contDiffAt_snd.prodMk h))
  let P := fun z : (ℝ × X) × Y => A (z.1.1, z.1.2, z.2)
  have hP : ContDiffAt ℝ n P ((t, x), aux A u (t, x)) :=
    hA.comp ((t, x), aux A u (t, x))
      (contDiffAt_fst.fst.prodMk (contDiffAt_fst.snd.prodMk contDiffAt_snd))
  refine smooth_fixed hn (hu.comp (f := P) _ hP) ?_ he ?_
  · exact lt_of_le_of_lt (r.partial_deriv ht hx hy).2 (by norm_num)
  · filter_upwards [hP.continuousAt.norm.eventually_lt continuousAt_const (r.norm_foot ht hx),
      continuousAt_fst.fst.eventually (isOpen_Ioo.mem_nhds ht),
      continuousAt_fst.snd.norm.eventually_lt continuousAt_const hx] with z hz ht hx he
    apply (r.exists_unique ht hx).unique (r.aux_spec ht hx)
    exact ⟨he ▸ r.norm hz, he⟩

lemma cd_one_foot
    (r : Good A B u K T) (ht : t ∈ Ioo (-T) (3 * T)) (hx : ‖x‖ < 10) :
    ContDiffAt ℝ 1 (foot A u) (t, x) :=
  cd_foot_aux one_ne_zero r ht hx (r.cdX ht hx (r.unit ht hx))
    (r.cd (r.norm_foot ht hx))

lemma cd_foot
    (r : Good A B u K T) (ht : t ∈ Ioo (-T) (3 * T)) (hx : ‖x‖ < 10)
    (hA : ContDiffAt ℝ n A (path A u (t, x)))
    (hu : ContDiffAt ℝ n u (foot A u (t, x))) :
    ContDiffAt ℝ n (foot A u) (t, x) := by
  by_cases hn : n = 0
  · exact (r.cd_one_foot ht hx).of_le (hn ▸ zero_le_one)
  exact cd_foot_aux hn r ht hx hA hu

lemma cd_path
    (r : Good A B u K T) (ht : t ∈ Ioo (-T) (3 * T)) (hx : ‖x‖ < 10)
    (hA : ContDiffAt ℝ n A (path A u (t, x)))
    (hu : ContDiffAt ℝ n u (foot A u (t, x))) :
    ContDiffAt ℝ n (path A u) (t, x) :=
  contDiffAt_fst.prodMk (contDiffAt_snd.prodMk (hu.comp _ (r.cd_foot ht hx hA hu)))

lemma cd_lift
    (r : Good A B u K T) (ht : t ∈ Ioo (-T) (3 * T)) (hx : ‖x‖ < 10)
    (hA : ContDiffAt ℝ n A (path A u (t, x)))
    (hB : ContDiffAt ℝ n B (path A u (t, x)))
    (hu : ContDiffAt ℝ n u (foot A u (t, x))) :
    ContDiffAt ℝ n (lift A B u) (t, x) :=
  hB.comp _ (r.cd_path ht hx hA hu)

lemma cd_one_lift
    (r : Good A B u K T) (ht : t ∈ Ioo (-T) (3 * T)) (hx : ‖x‖ < 10) :
    ContDiffAt ℝ 1 (lift A B u) (t, x) :=
  r.cd_lift ht hx (r.cdX ht hx (r.unit ht hx)) (r.cdY ht hx (r.unit ht hx))
    (r.cd (r.norm_foot ht hx))

end Good
end

/-! ## Estimates

`Frame` captures the identities needed to estimate derivatives of the lift,
uniformly for seams (fixed time) and slabs (joint space-time). Here `L, J` are
the base and fibre inclusions, `g` the path in the mixed state space `S`. -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

structure Frame (A : S → X) (u : X → Y) (L : E →L[ℝ] S) (J : Y →L[ℝ] S)
    (g : E → S) (p : E) (K : ℝ) (n : ℕ∞ω) : Prop where
  eqn : ∃ c, g =ᶠ[𝓝 p] fun v => L v + c + J (u (A (g v)))
  l : ‖L‖ ≤ 1
  j : ‖J‖ ≤ 1
  k : 1 ≤ K
  ca : ContDiffAt ℝ n A (g p)
  cu : ContDiffAt ℝ n u (A (g p))
  cg : ContDiffAt ℝ n g p
  du : ‖fderiv ℝ u (A (g p))‖ ≤ K
  small : K * ‖fderiv ℝ A (g p) ∘L J‖ ≤ 1 / 2

namespace Frame
variable {A : S → X} {u : X → Y} {L : E →L[ℝ] S} {J : Y →L[ℝ] S}
  {g : E → S} {p : E} {K : ℝ}
variable {n : ℕ∞ω} {f : S → Z}

lemma down (h : Frame A u L J g p K n) {m : ℕ∞ω} (hm : m ≤ n) :
    Frame A u L J g p K m :=
  { h with ca := h.ca.of_le hm, cu := h.cu.of_le hm, cg := h.cg.of_le hm }

lemma k₀ (h : Frame A u L J g p K n) : 0 ≤ K := zero_le_one.trans h.k

private lemma first_aux (h : Frame A u L J g p K n) (hn : n ≠ 0)
    (hf : DifferentiableAt ℝ f (g p)) :
    ‖fderiv ℝ (f ∘ g) p‖ ≤ ‖fderiv ℝ f (g p) ∘L L‖ +
      ‖fderiv ℝ f (g p) ∘L J‖ * (K * ‖fderiv ℝ (A ∘ g) p‖) := by
  have da := ((h.ca.comp p h.cg).differentiableAt hn).hasFDerivAt
  have dw := (h.cu.differentiableAt hn).hasFDerivAt.comp p da
  obtain ⟨c, hc⟩ := h.eqn
  have dg := ((L.hasFDerivAt.add_const c).add
    (J.hasFDerivAt.comp p dw)).congr_of_eventuallyEq hc
  rw [(hf.hasFDerivAt.comp p dg).fderiv, ContinuousLinearMap.comp_add,
      ← ContinuousLinearMap.comp_assoc]
  apply (norm_add_le ..).trans
  refine add_le_add le_rfl ((ContinuousLinearMap.opNorm_comp_le ..).trans ?_)
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  exact (ContinuousLinearMap.opNorm_comp_le ..).trans
    (mul_le_mul_of_nonneg_right h.du (norm_nonneg _))

lemma first_A (h : Frame A u L J g p K n) (hn : n ≠ 0) :
    ‖fderiv ℝ (A ∘ g) p‖ ≤ 2 * ‖fderiv ℝ A (g p) ∘L L‖ := by
  have h₁ := h.first_aux hn (h.ca.differentiableAt hn)
  have h₂ := mul_le_mul_of_nonneg_right h.small (norm_nonneg (fderiv ℝ (A ∘ g) p))
  linarith only [h₁, h₂]

lemma first (h : Frame A u L J g p K n) (hn : n ≠ 0)
    (hf : DifferentiableAt ℝ f (g p)) :
    ‖fderiv ℝ (f ∘ g) p‖ ≤ ‖fderiv ℝ f (g p) ∘L L‖ +
      ‖fderiv ℝ f (g p) ∘L J‖ * (K * (2 * ‖fderiv ℝ A (g p) ∘L L‖)) :=
  (h.first_aux hn hf).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (h.first_A hn) h.k₀) (norm_nonneg _)))

lemma comp_le (v : S →L[ℝ] Z) (hw : ‖L‖ ≤ 1) : ‖v ∘L L‖ ≤ ‖v‖ :=
  (ContinuousLinearMap.opNorm_comp_le ..).trans
    (mul_le_of_le_one_right (norm_nonneg _) hw)

lemma first_rough (h : Frame A u L J g p K n) (hn : n ≠ 0)
    (hf : DifferentiableAt ℝ f (g p)) :
    ‖fderiv ℝ (f ∘ g) p‖ ≤ ‖fderiv ℝ f (g p)‖ *
      (1 + 2 * K * ‖fderiv ℝ A (g p)‖) := by
  apply (h.first hn hf).trans
  rw [mul_add, mul_one, mul_comm 2 K, mul_assoc K]
  have := h.k₀
  refine add_le_add (comp_le _ h.l) (mul_le_mul (comp_le _ h.j) ?_
    (by positivity) (norm_nonneg _))
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (comp_le _ h.l) zero_le_two) h.k₀

lemma pre {C : Z →L[ℝ] E} {q : Z} {a : Z → E} (c : E)
    (h : Frame A u L J g (a q) K n)
    (hC : ‖C‖ ≤ 1) (ha : ∀ z, a z = C z + c) :
    Frame A u (L ∘L C) J (g ∘ a) q K n := by
  have hc : ContDiffAt ℝ n a q :=
    (C.contDiff.contDiffAt.add contDiffAt_const).congr_of_eventuallyEq
      (Eventually.of_forall ha)
  refine ⟨?_, (comp_le _ hC).trans h.l, h.j, h.k, h.ca, h.cu,
    h.cg.comp _ hc, h.du, h.small⟩
  obtain ⟨d, hd⟩ := h.eqn
  refine ⟨L c + d, ?_⟩
  filter_upwards [hc.continuousAt.eventually hd] with z hz
  simp only [comp_apply, ContinuousLinearMap.comp_apply]
  refine hz.trans ?_
  rw [ha, map_add, add_assoc (L (C z))]

end Frame

@[expose] def base : ℝ × X →L[ℝ] ℝ × X × Y :=
  (ContinuousLinearMap.fst ℝ ℝ X).prod (.inl ℝ X Y ∘L .snd ℝ _ _)

namespace Good
variable {A : ℝ × X × Y → X} {B : ℝ × X × Y → Y} {u : X → Y}
  {K T t : ℝ} {x : X} [CompleteSpace X] [CompleteSpace Y]
variable {n : ℕ∞ω}

lemma frame_slab
    (r : Good A B u K T) (ht : t ∈ Ioo (-T) (3 * T)) (hx : ‖x‖ < 10)
    (hA : ContDiffAt ℝ n A (path A u (t, x)))
    (hu : ContDiffAt ℝ n u (foot A u (t, x))) :
    Frame A u base (.inr ℝ _ _ ∘L .inr ℝ _ _) (path A u) (t, x) K n := by
  have he : A (path A u (t, x)) = foot A u (t, x) := (r.foot_eq ht hx).symm
  refine ⟨⟨0, ?_⟩, ?_, ?_, r.k, hA, he.symm ▸ hu, r.cd_path ht hx hA hu, ?_,
    r.small ht hx (r.unit ht hx)⟩
  · filter_upwards [continuousAt_fst.eventually (isOpen_Ioo.mem_nhds ht),
      continuousAt_snd.norm.eventually_lt continuousAt_const hx] with z ht hx
    have hz : A (path A u z) = foot A u z := (r.foot_eq ht hx).symm
    rw [hz, add_zero]
    simp [base, path]
  · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    simp [base, Prod.norm_def]
  · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    simp [Prod.norm_def]
  · rw [he]
    exact r.deriv (r.norm_foot ht hx)

lemma frame_seam
    (r : Good A B u K T) (ht : t ∈ Ioo (-T) (3 * T)) (hx : ‖x‖ < 10)
    (hA : ContDiffAt ℝ n A (path A u (t, x)))
    (hu : ContDiffAt ℝ n u (foot A u (t, x))) :
    Frame A u (.inr ℝ _ _ ∘L .inl ℝ _ _) (.inr ℝ _ _ ∘L .inr ℝ _ _)
      (fun x' => path A u (t, x')) x K n := by
  exact (r.frame_slab ht hx hA hu).pre (a := Prod.mk t)
    (C := .inr ℝ ℝ X) (t, 0) (by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      simp [Prod.norm_def]) (by simp)

/-- First derivative estimate on the entire slab. -/
lemma deriv_slab
    (r : Good A B u K T) (ht : t ∈ Ioo (-T) (3 * T)) (hx : ‖x‖ < 10) :
    ‖fderiv ℝ (lift A B u) (t, x)‖ ≤
      ‖fderiv ℝ B (path A u (t, x))‖ * (1 + 2 * K * ‖fderiv ℝ A (path A u (t, x))‖) :=
  (r.frame_slab ht hx (r.cdX ht hx (r.unit ht hx)) (r.cd (r.norm_foot ht hx))).first_rough
    one_ne_zero ((r.cdY ht hx (r.unit ht hx)).differentiableAt one_ne_zero)

private lemma seam_arith {a b c k : ℝ} (hk : 0 ≤ k)
    (hc : c ≤ k / 2) (h : b * a ≤ 1 / 4) : c + b * (k * a) ≤ k := by
  linarith [mul_le_mul_of_nonneg_left h hk]

/-- On a bunched seam, the spatial derivative bound is preserved. -/
lemma deriv_seam
    (r : Good A B u K T) (ht : t ∈ Ioo (-T) (3 * T)) (hx : ‖x‖ < 10)
    (h : ‖dx B (path A u (t, x))‖ ≤ K / 2)
    (hb : ‖dy B (path A u (t, x))‖ * (2 * ‖dx A (path A u (t, x))‖) ≤ 1 / 4) :
    ‖fderiv ℝ (fun x' => lift A B u (t, x')) x‖ ≤ K := by
  have H := r.frame_seam ht hx (r.cdX ht hx (r.unit ht hx)) (r.cd (r.norm_foot ht hx))
  exact (H.first one_ne_zero
    ((r.cdY ht hx (r.unit ht hx)).differentiableAt one_ne_zero)).trans
    (seam_arith H.k₀ h hb)

end Good

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.HJ.Lift
