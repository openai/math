module

public import OAI.MathematicalPhysics.NewtonianGravity.Gateaux
public import OAI.MathematicalPhysics.NewtonianGravity.Two.VF.BVPData
import Mathlib.Analysis.Complex.Schwarz

/-!
# Analytic inclusion with lanes
-/

/-!
## Analysis tools for the fold verification

An elementary version of the Earle-Hamilton theorem: in the Banach setting, a holomorphic
map taking a ball strictly inside itself (positive margin) has a fixed point, obtained as
a limit of Picard iterations. Here we work directly with box bounds, for a map on a function
space, testing on holomorphic disks. We get diameter decay and convergence; for the fixed
point assertion one must check the limit has the appropriate "shape" (this plays the role
of completeness).

Also lemmas on regular jet families and integration.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.VF

open Filter Set Metric
open scoped Topology

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Weighted ball condition in a complex space of functions. -/
structure InBox (w : ι → ℝ) (S : Submodule ℂ (ι → E)) (r : ℝ) (x : ι → E) : Prop where
  shape : x ∈ S
  bound : ∀ i, ‖x i‖ ≤ r * w i

local notation "𝔻" => ball (0 : ℂ) 1

/-- A strict inclusion test for a holomorphic operator on a function space. -/
structure Inclusion (w : ι → ℝ) (S : Submodule ℂ (ι → E)) (q : ℝ)
    (F : (ι → E) → ι → E) : Prop where
  nonneg : ∀ i, 0 ≤ w i
  pos : 0 < q
  strict : q < 1
  maps : ∀ {x}, InBox w S 1 x → InBox w S q (F x)
  disk : ∀ {p : ℂ → ι → E}, (∀ z ∈ 𝔻, InBox w S 1 (p z)) →
    (∀ i, DifferentiableOn ℂ (fun z ↦ p z i) 𝔻) →
    ∀ i, DifferentiableOn ℂ (fun z ↦ F (p z) i) 𝔻

namespace Inclusion

private theorem schwarz {f g : ℂ → E} (df : DifferentiableOn ℂ f 𝔻)
    (dg : DifferentiableOn ℂ g 𝔻) (h : f 0 = g 0) {B t : ℝ}
    (hb : ∀ z ∈ 𝔻, dist (f z) (g z) ≤ B) (ht : 0 ≤ t) (hlt : t < 1) :
    dist (f t) (g t) ≤ t * B := by
  have h0 : (f - g) 0 = 0 := sub_eq_zero.mpr h
  have ht' : dist (t : ℂ) 0 = t := by
    rw [dist_zero_right, Complex.norm_real, Real.norm_of_nonneg ht]
  have h1 : MapsTo (f - g) 𝔻 (closedBall ((f - g) 0) B) := by
    intro z hz
    rw [mem_closedBall, h0, dist_zero_right, Pi.sub_apply, ← dist_eq_norm_sub]
    exact hb z hz
  have hh := Complex.dist_le_div_mul_dist_of_mapsTo_ball (df.sub dg) h1
    (mem_ball.mpr (ht'.trans_lt hlt))
  rwa [h0, dist_zero_right, Pi.sub_apply, ← dist_eq_norm_sub, div_one, ht', mul_comm B] at hh

variable {w : ι → ℝ} {S : Submodule ℂ (ι → E)} {q : ℝ}
    {F : (ι → E) → ι → E} (test : Inclusion w S q F)

include test

theorem up {x} (hx : InBox w S q x) : InBox w S 1 x :=
  ⟨hx.shape, fun i ↦ (hx.bound i).trans
    (mul_le_mul_of_nonneg_right test.strict.le (test.nonneg i))⟩

theorem iterate_mem (n : ℕ) : InBox w S q (F^[n] 0) := by
  induction n with
  | zero =>
    refine ⟨S.zero_mem, fun i ↦ ?_⟩
    change ‖(0 : E)‖ ≤ _
    rw [norm_zero]
    exact mul_nonneg test.pos.le (test.nonneg i)
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact test.maps (test.up ih)

private theorem iterate_disk (n : ℕ) {p : ℂ → ι → E}
    (hp : ∀ z ∈ 𝔻, InBox w S 1 (p z))
    (hd : ∀ i, DifferentiableOn ℂ (fun z ↦ p z i) 𝔻) (i : ι) :
    DifferentiableOn ℂ (fun z ↦ F^[n] (p z) i) 𝔻 := by
  induction n generalizing p with
  | zero => exact hd i
  | succ n ih => exact ih (fun z hz ↦ test.up (test.maps (hp z hz))) (test.disk hp hd)

omit test in
private theorem box_dist {x y} (hx : InBox w S 1 x) (hy : InBox w S 1 y) (i : ι) :
    dist (x i) (y i) ≤ 2 * w i := by
  rw [two_mul, ← one_mul (w i)]
  exact (dist_le_norm_add_norm ..).trans (add_le_add (hx.bound i) (hy.bound i))

/-- Diameter contraction. Feed scalar multiples of `F x` and `F y` into the previous iterate.
The two results agree at zero; so Schwarz's lemma multiplies the diameter bound by `q`. -/
theorem diameter (n : ℕ) {x y} (hx : InBox w S 1 x) (hy : InBox w S 1 y) (i : ι) :
    dist (F^[n] x i) (F^[n] y i) ≤ q ^ n * (2 * w i) := by
  induction n generalizing x y with
  | zero => rw [pow_zero, one_mul]; exact box_dist hx hy i
  | succ n ih =>
    let p (a : ι → E) (z : ℂ) := (z / q) • F a
    have hp {a} (ha : InBox w S 1 a) (z) (hz : z ∈ 𝔻) : InBox w S 1 (p a z) := by
      have ha' := test.maps ha
      refine ⟨S.smul_mem _ ha'.shape, fun j ↦ ?_⟩
      change ‖(z / q) • F a j‖ ≤ _
      rw [norm_smul]
      refine (mul_le_mul_of_nonneg_left (ha'.bound j) (norm_nonneg _)).trans ?_
      rw [← mul_assoc, norm_div, Complex.norm_real, Real.norm_of_nonneg test.pos.le,
        div_mul_cancel₀ _ test.pos.ne']
      exact mul_le_mul_of_nonneg_right (mem_ball_zero_iff.mp hz).le (test.nonneg _)
    have hd (a) (j) : DifferentiableOn ℂ (fun z ↦ p a z j) 𝔻 :=
      (differentiableOn_id.div_const (q : ℂ)).smul_const (F a j)
    have hq (a) : p a q = F a := by
      unfold p
      rw [div_self (Complex.ofReal_ne_zero.mpr test.pos.ne'), one_smul]
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← hq, ← hq y, pow_succ',
      mul_assoc]
    exact schwarz (test.iterate_disk n (hp hx) (hd x) i) (test.iterate_disk n (hp hy) (hd y) i)
      (by simp only [p, zero_div, zero_smul])
      (fun z hz ↦ ih (hp hx z hz) (hp hy z hz)) test.pos.le test.strict

/-- Continuity estimate near the image of the test ball. -/
private theorem lipschitz {x y} (hx : InBox w S q x) (hy : y ∈ S) {t : ℝ}
    (ht : t ∈ Ioo 0 1) (hb : ∀ i, dist (y i) (x i) ≤ (t * (1 - q)) * w i) (i : ι) :
    dist (F y i) (F x i) ≤ t * (2 * w i) := by
  let p (z : ℂ) := x + (z / t) • (y - x)
  have hp (z) (hz : z ∈ 𝔻) : InBox w S 1 (p z) := by
    refine ⟨S.add_mem hx.shape (S.smul_mem _ (S.sub_mem hy hx.shape)), fun j ↦ ?_⟩
    refine (norm_add_le (x j) ((z / t) • (y j - x j))).trans ?_
    rw [norm_smul, ← dist_eq_norm_sub]
    refine (add_le_add (hx.bound j)
      (mul_le_mul_of_nonneg_left (hb j) (norm_nonneg _))).trans ?_
    rw [← mul_assoc, ← mul_assoc, ← add_mul, norm_div, Complex.norm_real,
      Real.norm_of_nonneg ht.1.le, div_mul_cancel₀ _ ht.1.ne']
    apply mul_le_mul_of_nonneg_right _ (test.nonneg j)
    rw [← le_sub_iff_add_le']
    exact mul_le_of_le_one_left (sub_nonneg.mpr test.strict.le) (mem_ball_zero_iff.mp hz).le
  have hd (j) : DifferentiableOn ℂ (fun z ↦ p z j) 𝔻 :=
    differentiableOn_const _ |>.add ((differentiableOn_id.div_const (t : ℂ)).smul_const _)
  have ht' : p t = y := by
    unfold p
    rw [div_self (Complex.ofReal_ne_zero.mpr ht.1.ne'), one_smul, add_sub_cancel]
  have hs {x} (hx : InBox w S 1 x) := test.up (test.maps hx)
  rw [← ht']
  exact schwarz (test.disk hp hd i) (differentiableOn_const (F x i))
    (by simp only [p, zero_div, zero_smul, add_zero])
    (fun z hz ↦ box_dist (hs (hp z hz)) (hs (test.up hx)) i) ht.1.le ht.2

private theorem tail (n m : ℕ) (hn : n ≤ m) (i : ι) :
    dist (F^[n] 0 i) (F^[m] 0 i) ≤ q ^ n * (2 * w i) := by
  rw [← Nat.add_sub_of_le hn, Function.iterate_add_apply]
  exact test.diameter n (test.up (test.iterate_mem 0)) (test.up (test.iterate_mem _)) i

omit test [NormedSpace ℂ E] in
/-- Limit of the Picard iterations, defined pointwise. -/
def solution (F : (ι → E) → ι → E) (i : ι) : E :=
  limUnder atTop (fun n ↦ F^[n] 0 i)

theorem decay : Tendsto (q ^ ·) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one test.pos.le test.strict

variable [CompleteSpace E]

theorem tendsto (i : ι) : Tendsto (fun n ↦ F^[n] 0 i) atTop (𝓝 (solution F i)) :=
  (cauchySeq_of_le_tendsto_0' (fun n ↦ q ^ n * (2 * w i)) (fun n m hn ↦ test.tail n m hn i)
    (by simpa only [zero_mul] using test.decay.mul_const (2 * w i))).tendsto_limUnder

theorem bound (i : ι) : ‖solution F i‖ ≤ q * w i :=
  le_of_tendsto (test.tendsto i).norm (.of_forall fun n ↦ (test.iterate_mem n).bound i)

/-- Weighted uniform convergence. -/
theorem error (n : ℕ) (i : ι) :
    dist (solution F i) (F^[n] 0 i) ≤ q ^ n * (2 * w i) :=
  dist_comm .. |>.trans_le (le_of_tendsto (tendsto_const_nhds.dist (test.tendsto i))
    ((eventually_ge_atTop n).mono fun m hm ↦ test.tail n m hm i))

/-- If the limit satisfies the shape condition (e.g. continuity), it is a fixed point. -/
theorem fixed (h : solution F ∈ S) : F (solution F) = solution F := by
  let t n := q ^ n * 2 / (1 - q)
  have ht : Tendsto t atTop (𝓝 0) := by
    simpa only [zero_mul, zero_div] using (test.decay.mul_const 2).div_const (1 - q)
  funext i
  have hu := (test.tendsto i).comp (tendsto_add_atTop_nat 1)
  apply dist_le_zero.mp
  rw [← zero_mul (2 * w i)]
  apply le_of_tendsto_of_tendsto (tendsto_const_nhds.dist hu) (ht.mul_const _)
  refine (ht.eventually (gt_mem_nhds zero_lt_one)).mono ?_
  intro n hn
  have hp := sub_pos.mpr test.strict
  have ht' : t n ∈ Ioo 0 1 := ⟨div_pos (mul_pos (pow_pos test.pos _) zero_lt_two) hp, hn⟩
  change dist _ (F^[n + 1] 0 i) ≤ _
  rw [Function.iterate_succ_apply']
  refine test.lipschitz (test.iterate_mem n) h ht' (fun j ↦ ?_) i
  unfold t
  rw [div_mul_cancel₀ _ hp.ne', mul_assoc]
  exact test.error n j

end Inclusion
end OAI.MathematicalPhysics.NewtonianGravity.Two.VF

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.VF.Jet.Base.Reg

open Filter Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {B : Base E}

theorem limit {ι : Type*} {l : Filter ι} [l.NeBot] {f : ι → E → Jet} {g : E → Jet}
    (hf : ∀ i, B.Reg (f i)) (ht : TendstoUniformlyOn f g l B.s) : B.Reg g := by
  intro x hx
  have hd :=
    (TendstoLocallyUniformlyOn.analyticOnNhd ht.tendstoLocallyUniformlyOn
      (.of_forall fun i y hy ↦ (hf i y hy).diff.differentiableWithinAt)
      B.isOpen x hx).differentiableAt
  refine ⟨hd, fun hr ↦ IsReal.isClosed.mem_of_tendsto (ht.tendsto_at hx)
    (.of_forall fun i ↦ (hf i x hx).real hr), fun d h ↦ ?_⟩
  let line := fun z : ℂ ↦ x + z • d
  have dl : Differentiable ℂ line :=
    (differentiable_const x).add (differentiable_id.smul_const d)
  have tu := (fstCLM.uniformContinuous.comp_tendstoUniformlyOn
    (ht.comp line)).tendstoLocallyUniformlyOn
  have df : ∀ᶠ i in l, DifferentiableOn ℂ (fstCLM ∘ (f i ∘ line)) (line ⁻¹' B.s) :=
    .of_forall fun i z hz ↦
      (fstCLM.differentiableAt.comp z ((hf i _ hz).diff.comp z (dl z))).differentiableWithinAt
  have op := B.isOpen.preimage dl.continuous
  have hz : 0 ∈ line ⁻¹' B.s := by simpa only [mem_preimage, line, zero_smul, add_zero]
  have h1 := (tu.deriv df op).tendsto_at hz
  have h2 := (sndCLM.continuous.tendsto _).comp (ht.tendsto_at hx)
  exact ((tu.differentiableOn df op).differentiableAt (op.mem_nhds hz)).hasDerivAt.congr_deriv
    (tendsto_nhds_unique_of_eventuallyEq h1 h2
      (.of_forall fun i ↦ ((hf i x hx).jet d h).deriv))

/-! Integration preserving regularity. Currying a bounded holomorphic family gives
a holomorphic map into `C(X,Jet)`, by the weak criterion in Gateaux. -/

private theorem transform {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {f : E → C(X, Jet)} {M : ℝ} (hb : ∀ x ∈ B.s, ‖f x‖ ≤ M)
    (hf : ∀ t, B.Reg (fun x ↦ f x t))
    (L : C(X, Jet) →L[ℂ] Jet)
    (hr : ∀ g : C(X, Jet), (∀ t, (g t).IsReal) → (L g).IsReal)
    (hj : ∀ g k : C(X, Jet), (∀ t, (g t).fst = (k t).snd) → (L g).fst = (L k).snd) :
    B.Reg (L ∘ f) := by
  have ha := AnalyticOnNhd.of_eval B.isOpen
    (fun x hx ↦ ⟨M, (B.isOpen.eventually_mem hx).mono hb⟩)
    (fun t x hx ↦ (hf t x hx).diff.differentiableWithinAt)
  intro x hx
  refine ⟨L.differentiableAt.comp x (ha x hx).differentiableAt,
    fun h ↦ hr _ (fun t ↦ (hf t x hx).real h), fun d h ↦ ?_⟩
  have hm : x + (0 : ℂ) • d ∈ B.s := by rwa [zero_smul, add_zero]
  have hp := ((ha _ hm).differentiableAt.comp (f := fun z : ℂ ↦ x + z • d) 0
    ((differentiableAt_const x).add (differentiableAt_id.smul_const d))).hasDerivAt
  refine ((fstCLM.comp L).hasFDerivAt.comp_hasDerivAt 0 hp).congr_deriv (hj _ _ fun t ↦ ?_)
  exact ((fstCLM.comp (ContinuousMap.evalCLM ℂ t)).hasFDerivAt.comp_hasDerivAt 0 hp).unique
    ((hf t x hx).jet d h)

theorem intervalIntegral {f : E → ℝ → Jet} {a b M : ℝ}
    (hc : ∀ x ∈ B.s, ContinuousOn (f x) (uIcc a b))
    (hf : ∀ t ∈ uIcc a b, B.Reg (fun x ↦ f x t))
    (hb : ∀ x ∈ B.s, ∀ t ∈ uIcc a b, ‖f x t‖ ≤ M) :
    B.Reg (fun x ↦ ∫ t in a..b, f x t) := by
  have : CompactSpace (uIcc a b) := by unfold uIcc; infer_instance
  obtain ⟨L, hL⟩ := Gateaux.exists_intervalIntegral (F := Jet) ℂ a b
  let g x := ContinuousMap.mkD (fun t : uIcc a b ↦ f x t) 0
  have eq x (hx : x ∈ B.s) t : g x t = f x t :=
    ContinuousMap.mkD_apply_of_continuous (continuousOn_iff_continuous_domRestrict.mp (hc x hx))
  have bg x (hx : x ∈ B.s) : ‖g x‖ ≤ M := by
    refine ((g x).norm_le ((norm_nonneg _).trans (hb x hx a left_mem_uIcc))).mpr ?_
    intro t
    rw [eq x hx]
    exact hb x hx t t.prop
  let p : ℝ → uIcc a b := projIcc _ _ inf_le_sup
  have hL' (k) : L k = ∫ t in a..b, (k ∘ p) t :=
    hL k _ (fun t ↦ (congrArg k (projIcc_of_mem _ t.prop)).symm)
  have hi (k : C(uIcc a b, Jet)) := (k.continuous.comp
    (show Continuous p from continuous_projIcc)).intervalIntegrable
      (μ := MeasureTheory.volume) a b
  refine (transform bg (fun t ↦ (hf t t.prop).congr fun x hx ↦ eq x hx t) L ?_ ?_).congr
    (fun x hx ↦ (hL _ _ (eq x hx)).symm)
  · intro k hk
    have aux (A : Jet →L[ℝ] ℝ) (h : ∀ t, A (k t) = 0) : A (L k) = 0 := by
      rw [hL', ← A.intervalIntegral_comp_comm (hi k)]
      exact (intervalIntegral.integral_congr fun t _ ↦ h _).trans intervalIntegral.integral_zero
    exact ⟨aux (Complex.imCLM.comp (fstCLM.restrictScalars ℝ)) (fun t ↦ (hk t).1),
      aux (Complex.imCLM.comp (sndCLM.restrictScalars ℝ)) (fun t ↦ (hk t).2)⟩
  · intro k l h
    change fstCLM (L k) = sndCLM (L l)
    rw [hL', hL', ← fstCLM.intervalIntegral_comp_comm (hi k),
      ← sndCLM.intervalIntegral_comp_comm (hi l)]
    exact intervalIntegral.integral_congr fun t _ ↦ h _

end OAI.MathematicalPhysics.NewtonianGravity.Two.VF.Jet.Base.Reg

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.VF

/-! Matrix operations on jets. Throughout, invertibility is expressed directly
via units in the matrix ring. -/

open Matrix

variable {n : Type*} [Fintype n]

section
variable [DecidableEq n]

private theorem matInv {T : Type*} {R : Type*} [CommRing R]
    (S : Subring (T → R)) {s : Set T}
    (hi : ∀ f ∈ S, (∀ t ∈ s, IsUnit (f t)) → (fun t ↦ Ring.inverse (f t)) ∈ S)
    {M : T → Matrix n n R}
    (hM : ∀ i j, (fun t ↦ M t i j) ∈ S) (hu : ∀ t ∈ s, IsUnit (M t))
    (i j) : (fun t ↦ (M t)⁻¹ i j) ∈ S := by
  let A : Matrix n n S := of fun i j ↦ ⟨_, hM i j⟩
  let ev (t : T) : S →+* R := (Pi.evalRingHom _ t).comp S.subtype
  have ed t : (A.det.val t) = (M t).det := (ev t).map_det A
  have ea t : (A.adjugate i j).val t = (M t).adjugate i j :=
    congrFun (congrFun ((ev t).map_adjugate A) i) j
  have hd := hi _ A.det.prop (fun t ht ↦
    (ed t).symm ▸ ((M t).isUnit_iff_isUnit_det.mp (hu t ht)))
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, ← ed, ← ea]
  exact S.mul_mem hd (A.adjugate i j).prop

theorem diff_matrix_inverse {s : Set ℝ} {P : ℝ → Matrix n n Jet}
    (hP : ∀ i j, DifferentiableOn ℝ (fun t ↦ P t i j) s)
    (hu : ∀ t ∈ s, IsUnit (P t)) (i j) :
    DifferentiableOn ℝ (fun t ↦ (P t)⁻¹ i j) s := by
  let S : Subring (ℝ → Jet) :=
    { carrier := {f | DifferentiableOn ℝ f s}
      zero_mem' := differentiableOn_const _
      one_mem' := differentiableOn_const _
      add_mem' := DifferentiableOn.add
      mul_mem' := DifferentiableOn.mul
      neg_mem' := DifferentiableOn.neg }
  exact matInv S (fun _ h u t ht ↦ (h t ht).inverse (u t ht)) hP hu i j

namespace Jet.Base.Reg

theorem matrix_inverse {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {B : Base E} {P : E → Matrix n n Jet} (hP : ∀ i j, B.Reg (fun t ↦ P t i j))
    (hu : ∀ t ∈ B.s, IsUnit (P t)) (i j) : B.Reg (fun t ↦ (P t)⁻¹ i j) := by
  let S : Subring (E → Jet) :=
    { carrier := {f | B.Reg f}
      zero_mem' := zero
      one_mem' := one
      add_mem' := add
      mul_mem' := mul
      neg_mem' := neg }
  refine matInv S ?_ hP hu i j
  intro f hf h
  have hn t ht := isUnit_iff.mp (h t ht)
  refine (inv hf hn).congr fun t ht ↦ ?_
  exact left_inv_eq_right_inv (Ring.inverse_mul_cancel _ (h t ht)) (Jet.mul_inv_cancel (hn t ht))

end Jet.Base.Reg
end

theorem Jet.Base.Reg.mulVec {m E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {B : Jet.Base E} {P : E → Matrix m n Jet} {y : E → n → Jet}
    (hP : ∀ i j, B.Reg (fun t ↦ P t i j)) (hy : ∀ i, B.Reg (fun t ↦ y t i))
    (i) : B.Reg (fun t ↦ (P t *ᵥ y t) i) :=
  Jet.Base.Reg.sum fun j _ ↦ (hP i j).mul (hy j)

variable [DecidableEq n]

theorem mulVec_solve {P : Matrix n n Jet} (hu : IsUnit P) (y) :
    P *ᵥ P⁻¹ *ᵥ y = y := by
  rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det P).mp hu), one_mulVec]

theorem deriv_solve {P : ℝ → Matrix n n Jet} {y : ℝ → n → Jet}
    {s : Set ℝ} {t : ℝ} (ht : t ∈ s) (hs : UniqueDiffWithinAt ℝ s t)
    (hP : ∀ i j, DifferentiableOn ℝ (fun t ↦ P t i j) s)
    (hu : ∀ t ∈ s, IsUnit (P t))
    {P' : Matrix n n Jet} {v : n → Jet}
    (dP : ∀ i j, HasDerivWithinAt (fun x ↦ P x i j) (P' i j) s t)
    (dy : ∀ i, HasDerivWithinAt (fun x ↦ y x i)
      ((P' *ᵥ ((P t)⁻¹ *ᵥ y t)) i + (P t *ᵥ v) i) s t) (i) :
    HasDerivWithinAt (fun x ↦ ((P x)⁻¹ *ᵥ y x) i) (v i) s t := by
  let e x := (P x)⁻¹ *ᵥ y x
  let w j := derivWithin (fun x ↦ e x j) s t
  have de j : HasDerivWithinAt (fun x ↦ e x j) (w j) s t := by
    have h : DifferentiableWithinAt ℝ (fun x ↦ e x j) s t :=
      .fun_sum fun k _ ↦ (diff_matrix_inverse hP hu j k t ht).mul (dy k).differentiableWithinAt
    exact h.hasDerivWithinAt
  have eq x hx := mulVec_solve (hu x hx) (y x)
  suffices w = v from this ▸ de i
  apply mulVec_injective_of_isUnit (hu t ht)
  funext j
  have dp : HasDerivWithinAt (fun x ↦ (P x *ᵥ e x) j)
      ((P' *ᵥ e t) j + (P t *ᵥ w) j) s t := by
    unfold mulVec dotProduct
    rw [← Finset.sum_add_distrib]
    exact .fun_sum fun k _ ↦ (dP j k).mul (de k)
  exact add_left_cancel (hs.eq_deriv _ dp
    ((dy j).congr (fun x hx ↦ congrFun (eq x hx) j) (congrFun (eq t ht) j)))

end OAI.MathematicalPhysics.NewtonianGravity.Two.VF

end
end

/-!
## Solver for an abstract system of lanes

One application of the solution operator plugs the current guesses into the forcing terms
and incoming boundary values, then propagates by a diagonal system of scalar equations on
the panels. If strict inclusion holds we obtain convergence via a holomorphic fixed point
lemma. The operator hypotheses and conclusions include regularity in sweep parameters.
-/

@[expose] public section
noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.Two.VF

open Filter Set
open scoped Topology

/-! ### Scalar propagator, in forward time `0` to `2` -/

namespace Lane

open intervalIntegral

private theorem J_flip (a t) : Real.exp (a * t) * J (-a) t = J a t := by
  unfold J
  rw [← integral_const_mul]
  have h := integral_comp_sub_left (a := 0) (b := t) (fun r ↦ Real.exp (a * r)) t
  rw [sub_self, sub_zero] at h
  rw [← h]
  exact integral_congr fun r _ ↦ by rw [← Real.exp_add, neg_mul, ← sub_eq_add_neg, mul_sub]

private def envelope (a G F t : ℝ) := Real.exp (a * t) * G + J a t * F

private theorem envelope_max (a G F : ℝ) {t} (ht : t ∈ Icc (0 : ℝ) 2) :
    envelope a G F t ≤ max G (envelope a G F 2) := by
  have eq r : envelope a G F r = G + J a r * (a * G + F) := by
    unfold envelope
    rw [← sub_add_cancel (Real.exp _) 1, ← J_slope]
    ring
  rw [eq t, eq 2]
  rcases le_total (a * G + F) 0 with h | h
  · have : 0 ≤ J a t := integral_nonneg ht.1 (fun _ _ ↦ (Real.exp_pos _).le)
    exact le_max_of_le_left (add_le_of_nonpos_right
      (mul_nonpos_of_nonneg_of_nonpos this h))
  · have : J a t ≤ J a 2 :=
      integral_mono_interval le_rfl ht.1 ht.2 (.of_forall fun _ ↦ (Real.exp_pos _).le)
        ((exp_cont a).intervalIntegrable _ _)
    exact le_max_of_le_right (by gcongr)

def forward (a : ℝ) (g : Jet) (f : ℝ → Jet) (t : ℝ) :=
  Real.exp (a * t) • (g + ∫ r in 0..t, Real.exp (-a * r) • f r)

section
variable (a : ℝ) (g : Jet) (f : ℝ → Jet)

private theorem forward_zero : forward a g f 0 = g := by
  rw [forward, mul_zero, Real.exp_zero, one_smul, integral_same, add_zero]

private theorem forward_deriv (hc : ContinuousOn f (Icc 0 2)) {t} (ht : t ∈ Icc (0 : ℝ) 2) :
    HasDerivWithinAt (forward a g f) (a • forward a g f t + f t) (Icc 0 2) t := by
  have h : ContinuousOn (fun r ↦ Real.exp (-a * r) • f r) _ :=
    (exp_cont (-a)).continuousOn.smul hc
  have := Fact.mk ht
  have hd := integral_hasDerivWithinAt_right (s := Icc (0 : ℝ) 2)
    ((h.mono (Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc ht.1)
    (h.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (h t ht)
  refine ((exp_deriv a t).hasDerivWithinAt.smul (hd.const_add g)).congr_deriv ?_
  rw [smul_smul, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, one_smul,
    add_comm, forward, smul_smul]

private theorem exp_norm (x : ℝ) (v : Jet) : ‖Real.exp x • v‖ = Real.exp x * ‖v‖ := by
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]

private theorem forward_norm {G F t : ℝ} (hg : ‖g‖ ≤ G)
    (hf : ∀ r ∈ Icc (0 : ℝ) 2, ‖f r‖ ≤ F) (ht : t ∈ Icc (0 : ℝ) 2) :
    ‖forward a g f t‖ ≤ envelope a G F t := by
  rw [forward, exp_norm, envelope, ← J_flip, mul_assoc, ← mul_add]
  refine mul_le_mul_of_nonneg_left
    ((norm_add_le ..).trans (add_le_add hg ?_)) (Real.exp_pos _).le
  rw [J, ← integral_mul_const]
  refine norm_integral_le_of_norm_le ht.1 (.of_forall fun r hr ↦ ?_)
    (((exp_cont (-a)).mul continuous_const).intervalIntegrable _ _)
  rw [exp_norm]
  exact mul_le_mul_of_nonneg_left (hf r ⟨hr.1.le, hr.2.trans ht.2⟩) (Real.exp_pos _).le

end

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {B : Jet.Base E}

private theorem forward_reg (a : ℝ) {g : E → Jet} {f : E → ℝ → Jet} {F t : ℝ}
    (hc : ∀ x ∈ B.s, ContinuousOn (f x) (Icc 0 2))
    (hb : ∀ x ∈ B.s, ∀ r ∈ Icc (0 : ℝ) 2, ‖f x r‖ ≤ F)
    (hf : ∀ r ∈ Icc (0 : ℝ) 2, B.Reg (fun x ↦ f x r))
    (hg : B.Reg g) (ht : t ∈ Icc (0 : ℝ) 2) :
    B.Reg (fun x ↦ forward a (g x) (f x) t) := by
  have sub : uIcc 0 t ⊆ Icc 0 2 := by
    rw [uIcc_of_le ht.1]
    exact Icc_subset_Icc le_rfl ht.2
  obtain ⟨C, hC⟩ := ((show IsCompact (uIcc 0 t) from isCompact_Icc).image (exp_cont (-a))).bddAbove
  unfold forward
  refine (hg.add (.intervalIntegral
    (fun x hx ↦ (exp_cont _).continuousOn.smul ((hc x hx).mono sub))
    (fun r hr ↦ (hf r (sub hr)).smul _) (M := C * F) ?_)).smul _
  intro x hx r hr
  change ‖Real.exp (-a * r) • f x r‖ ≤ _
  rw [exp_norm]
  exact mul_le_mul (hC ⟨r, hr, rfl⟩) (hb x hx r (sub hr))
    (norm_nonneg _) ((Real.exp_pos _).le.trans (hC ⟨r, hr, rfl⟩))

/-! ### Orienting and bounding a lane -/

variable (l : Lane)

def d : ℝ := if l.stable then 1 else -1
def start := -l.d
def shift (t : ℝ) := 1 + l.d * t
def time (r : ℝ) := l.d * (r - 1)
def orient (f : ℝ → Jet) (r : ℝ) := l.d • f (l.time r)

def solve (g : Jet) (f : ℝ → Jet) (t : ℝ) :=
  forward l.a g (l.orient f) (l.shift t)

private theorem d_sq : l.d * l.d = 1 := by
  unfold d; split <;> simp

private theorem norm_d : ‖l.d‖ = 1 := by
  unfold d; split <;> simp

private theorem symm_interval {x} (hx : x ∈ interval) : l.d * x ∈ interval := by
  rw [interval, mem_Icc, ← abs_le, abs_mul, ← Real.norm_eq_abs, norm_d, one_mul]
  exact abs_le.mpr hx

private theorem time_mem : MapsTo l.time (Icc 0 2) interval :=
  fun _ hr ↦ l.symm_interval
    ⟨neg_le_sub_iff_le_add.mpr (le_add_of_nonneg_left hr.1),
      sub_le_iff_le_add.mpr (hr.2.trans_eq one_add_one_eq_two.symm)⟩

private theorem shift_mem : MapsTo l.shift interval (Icc 0 2) :=
  fun _ ht ↦ ⟨neg_le_iff_add_nonneg'.mp (l.symm_interval ht).1,
    (add_le_add le_rfl (l.symm_interval ht).2).trans_eq one_add_one_eq_two⟩

private theorem orient_cont {f} (hc : ContinuousOn f interval) :
    ContinuousOn (l.orient f) (Icc 0 2) :=
  continuousOn_const.smul (hc.comp
    (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)) l.time_mem)

private theorem orient_bound {f} {F : ℝ} (hb : ∀ t ∈ interval, ‖f t‖ ≤ F)
    (r) (hr : r ∈ Icc (0 : ℝ) 2) : ‖l.orient f r‖ ≤ F := by
  rw [orient, norm_smul, norm_d, one_mul]
  exact hb _ (l.time_mem hr)

private theorem solve_start (g) (f) : l.solve g f l.start = g := by
  rw [solve, shift, start, mul_neg, d_sq, add_neg_cancel, forward_zero]

private theorem solve_deriv (g) {f} (hc : ContinuousOn f interval)
    {t} (ht : t ∈ interval) :
    HasDerivWithinAt (l.solve g f) (l.rate • l.solve g f t + f t) interval t := by
  have hs : HasDerivAt l.shift l.d t :=
    (((hasDerivAt_id' t).const_mul l.d).const_add 1).congr_deriv (mul_one _)
  refine ((forward_deriv l.a g _ (l.orient_cont hc) (l.shift_mem ht)).scomp t
    hs.hasDerivWithinAt l.shift_mem).congr_deriv ?_
  have : l.d * l.a = l.rate := by unfold d a; split <;> simp
  rw [smul_add, smul_smul, this, orient, smul_smul, d_sq, one_smul, solve, time, shift,
    add_sub_cancel_left, ← mul_assoc, d_sq, one_mul]

private theorem solve_reg {g : E → Jet} {f : E → ℝ → Jet} {F : ℝ}
    (hc : ∀ x ∈ B.s, ContinuousOn (f x) interval)
    (hb : ∀ x ∈ B.s, ∀ r ∈ interval, ‖f x r‖ ≤ F)
    (hf : ∀ r ∈ interval, B.Reg (fun x ↦ f x r)) (hg : B.Reg g)
    {t} (ht : t ∈ interval) : B.Reg (fun x ↦ l.solve (g x) (f x) t) :=
  forward_reg l.a (fun x hx ↦ l.orient_cont (hc x hx))
    (fun x hx ↦ l.orient_bound (hb x hx))
    (fun _ hr ↦ (hf _ (l.time_mem hr)).smul l.d) hg (l.shift_mem ht)

private theorem solve_zero {g f} (hg : g = 0) (hf : ∀ t ∈ interval, f t = 0)
    {t} (ht : t ∈ interval) : l.solve g f t = 0 := by
  have hh : ‖l.solve g f t‖ ≤ envelope l.a 0 0 (l.shift t) :=
    forward_norm _ _ _ (norm_le_zero_iff.mpr hg)
      (l.orient_bound (fun s hs ↦ norm_le_zero_iff.mpr (hf s hs))) (l.shift_mem ht)
  rwa [envelope, mul_zero, mul_zero, add_zero, norm_le_zero_iff] at hh

def weight (t : ℝ) := if l.shift t = 0 then l.inRadius else
  if l.shift t = 2 then l.outRadius else l.radius

private theorem weight_left : l.weight (-1) = l.left := by
  unfold weight shift d inRadius outRadius
  split <;> norm_num

private theorem weight_right : l.weight 1 = l.right := by
  unfold weight shift d inRadius outRadius
  split <;> norm_num

namespace Valid

variable {l} (hl : l.Valid)
include hl

private theorem rad_mem :
    l.inRadius ∈ Ioc 0 l.radius ∧ l.outRadius ∈ Ioc 0 l.radius := by
  have x : l.left ∈ Ioc 0 l.radius := ⟨hl.left_pos, hl.left_le⟩
  have y : l.right ∈ Ioc 0 l.radius := ⟨hl.right_pos, hl.right_le⟩
  unfold inRadius outRadius
  split
  · exact ⟨x, y⟩
  · exact ⟨y, x⟩

private theorem weight_mem (t) : l.weight t ∈ Ioc 0 l.radius := by
  unfold weight
  split
  · exact hl.rad_mem.1
  split
  · exact hl.rad_mem.2
  exact ⟨hl.left_pos.trans_le hl.left_le, le_rfl⟩

private theorem solve_bound {q : ℝ} (hq : 0 ≤ q) {g f}
    (hg : ‖g‖ ≤ q * l.inRadius) (hf : ∀ t ∈ interval, ‖f t‖ ≤ q * l.force)
    {t} (ht : t ∈ interval) :
    ‖l.solve g f t‖ ≤ q * l.weight t := by
  refine (forward_norm l.a g _ hg (l.orient_bound hf) (l.shift_mem ht)).trans ?_
  have he : Lane.envelope l.a (q * l.inRadius) (q * l.force) 2 ≤ q * l.outRadius := by
    rw [Lane.envelope, J_two, mul_comm l.a, mul_left_comm _ q, mul_left_comm (phi _) q,
      ← mul_add]
    exact mul_le_mul_of_nonneg_left hl.envelope hq
  unfold weight
  split
  · rename_i h
    rw [h, Lane.envelope, J, integral_same, zero_mul, add_zero, mul_zero, Real.exp_zero, one_mul]
  split
  · rename_i h
    exact h.symm ▸ he
  exact (envelope_max _ _ _ (l.shift_mem ht)).trans (max_le
    (mul_le_mul_of_nonneg_left hl.rad_mem.1.2 hq)
    (he.trans (mul_le_mul_of_nonneg_left hl.rad_mem.2.2 hq)))

end Valid
end Lane

/-! ### Solver for many lanes -/

abbrev Paths (ι : Type*) := ι × ℝ → Jet

/-- Bounds and continuity of a system of paths, for given lanes. -/
structure Admissible {ι : Type*} (lane : ι → Lane) (y : Paths ι) : Prop where
  cont : ∀ i, ContinuousOn (fun t ↦ y (i, t)) interval
  bound : ∀ i, ∀ t ∈ interval, ‖y (i, t)‖ ≤ (lane i).radius
  left : ∀ i, ‖y (i, -1)‖ ≤ (lane i).left
  right : ∀ i, ‖y (i, 1)‖ ≤ (lane i).right

/-- Coupled system, possibly infinitely many lanes. -/
structure LaneSystem (ι : Type*) (E : Type) [TopologicalSpace E] where
  base : Jet.Base E
  lane : ι → Lane
  force : E → Paths ι → ι → ℝ → Jet
  start : E → Paths ι → ι → Jet

variable {ι : Type*} {E T : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup T] [NormedSpace ℂ T]

/-- Map from an auxiliary base for testing regularity (e.g. singleton parameter over
an auxiliary disk, or identity on the full parameter base). -/
structure Jet.Base.Map (D : Jet.Base T) (B : Jet.Base E) (p : T → E) : Prop where
  maps : MapsTo p D.s B.s
  reg : ∀ {f}, B.Reg f → D.Reg (fun x ↦ f (p x))

namespace LaneSystem

variable (L : LaneSystem ι E)

/-- Inclusion and regularity conditions. -/
structure Check (q : ℝ) : Prop where
  range : q ∈ Ioo 0 1
  valid : ∀ i, (L.lane i).Valid
  cont : ∀ {x}, x ∈ L.base.s → ∀ {y}, Admissible L.lane y → ∀ i,
    ContinuousOn (L.force x y i) interval
  force : ∀ {x}, x ∈ L.base.s → ∀ {y}, Admissible L.lane y → ∀ i,
    ∀ t ∈ interval, ‖L.force x y i t‖ ≤ q * (L.lane i).force
  start : ∀ {x}, x ∈ L.base.s → ∀ {y}, Admissible L.lane y → ∀ i,
    ‖L.start x y i‖ ≤ q * (L.lane i).inRadius
  reg : ∀ {T : Type} [NormedAddCommGroup T] [NormedSpace ℂ T]
    {D : Jet.Base T} {p : T → E}, D.Map L.base p → ∀ {y : T → Paths ι},
    (∀ x ∈ D.s, Admissible L.lane (y x)) →
    (∀ i, ∀ t ∈ interval, D.Reg (fun x ↦ y x (i, t))) →
    ∀ i, D.Reg (fun x ↦ L.start (p x) (y x) i) ∧
      ∀ t ∈ interval, D.Reg (fun x ↦ L.force (p x) (y x) i t)

open scoped Classical in
def apply (x : E) (y : Paths ι) : Paths ι := fun (i, t) ↦
  if t ∈ interval then (L.lane i).solve (L.start x y i) (L.force x y i) t else 0

/-- Canonical solution if the check succeeds. -/
def solution (x : E) : Paths ι :=
  Inclusion.solution (L.apply x)

def iterate (x : E) (n : ℕ) : Paths ι :=
  (L.apply x)^[n] 0

omit [NormedSpace ℂ E] in
private theorem apply_eq (x y i) {t} (ht : t ∈ interval) :
    L.apply x y (i, t) = (L.lane i).solve (L.start x y i) (L.force x y i) t :=
  ite_eq_left ht

omit [NormedSpace ℂ E] in
theorem apply_zero (x y i) (hs : L.start x y i = 0)
    (hf : ∀ t ∈ interval, L.force x y i t = 0)
    {t} (ht : t ∈ interval) : L.apply x y (i, t) = 0 := by
  rw [apply_eq _ _ _ _ ht]
  exact (L.lane i).solve_zero hs hf ht

private def shape (ι : Type*) : Submodule ℂ (Paths ι) where
  carrier := {y | ∀ i, ContinuousOn (fun t ↦ y (i, t)) interval}
  zero_mem' _ := continuousOn_const
  add_mem' hx hy i := (hx i).add (hy i)
  smul_mem' _ _ hx i := continuousOn_const.smul (hx i)

private def w (i : ι × ℝ) := (L.lane i.1).weight i.2

private def disk : Jet.Base ℂ where
  s := Metric.ball 0 1
  isOpen := Metric.isOpen_ball
  real := fun _ ↦ False
  dir := none

private theorem disk_reg {f : ℂ → Jet} (h : DifferentiableOn ℂ f disk.s) :
    disk.Reg f :=
  fun _ hx ↦
    ⟨h.differentiableAt (disk.isOpen.mem_nhds hx), False.elim, by rintro _ ⟨⟩⟩

namespace Check

variable {L} {q : ℝ} (h : L.Check q)
include h

private theorem apply_deriv {x} (hx : x ∈ L.base.s) {y}
    (hy : Admissible L.lane y) (i) {t} (ht : t ∈ interval) :
    HasDerivWithinAt (fun t ↦ L.apply x y (i, t))
      ((L.lane i).rate • L.apply x y (i, t) + L.force x y i t) interval t := by
  rw [L.apply_eq x y i ht]
  exact ((L.lane i).solve_deriv _ (h.cont hx hy i) ht).congr
    (fun s hs ↦ L.apply_eq x y i hs) (L.apply_eq x y i ht)

private theorem apply_reg {D : Jet.Base T} {p : T → E}
    (hp : D.Map L.base p) {y : T → Paths ι}
    (hy : ∀ x ∈ D.s, Admissible L.lane (y x))
    (hyr : ∀ i, ∀ t ∈ interval, D.Reg (fun x ↦ y x (i, t)))
    (i : ι) (t : ℝ) :
    D.Reg (fun x ↦ L.apply (p x) (y x) (i, t)) := by
  by_cases ht : t ∈ interval
  · have hr := h.reg hp hy hyr i
    exact ((L.lane i).solve_reg
      (fun x hx ↦ h.cont (hp.maps hx) (hy x hx) i)
      (fun x hx ↦ h.force (hp.maps hx) (hy x hx) i)
      hr.2 hr.1 ht).congr (fun _ _ ↦ L.apply_eq _ _ i ht)
  · exact Jet.Base.Reg.zero.congr (fun _ _ ↦ ite_eq_right ht)

private theorem w_nonneg (i : ι × ℝ) : 0 ≤ L.w i :=
  ((h.valid i.1).weight_mem i.2).1.le

private theorem adm {y} (hy : InBox L.w (shape ι) 1 y) : Admissible L.lane y := by
  have hb i t : ‖y (i, t)‖ ≤ (L.lane i).weight t :=
    (hy.bound (i, t)).trans_eq (one_mul _)
  exact
    { cont := hy.shape
      bound := fun i t _ ↦ (hb i t).trans ((h.valid i).weight_mem t).2
      left := fun i ↦ (hb i _).trans_eq (L.lane i).weight_left
      right := fun i ↦ (hb i _).trans_eq (L.lane i).weight_right }

private theorem inclusion {x} (hx : x ∈ L.base.s) :
    Inclusion L.w (shape ι) q (L.apply x) where
  nonneg := h.w_nonneg
  pos := h.range.1
  strict := h.range.2
  maps {y} hy := by
    have ha := h.adm hy
    refine ⟨fun i _ ht ↦ (h.apply_deriv hx ha i ht).continuousWithinAt, ?_⟩
    rintro ⟨i, t⟩
    by_cases ht : t ∈ interval
    · rw [L.apply_eq x y i ht]
      change _ ≤ q * (L.lane i).weight t
      exact (h.valid i).solve_bound h.range.1.le (h.start hx ha i) (h.force hx ha i) ht
    · rw [show L.apply x y (i, t) = 0 from ite_eq_right ht, norm_zero]
      exact mul_nonneg h.range.1.le (h.w_nonneg _)
  disk hy hd j z hz := by
    have hp : disk.Map L.base (fun _ ↦ x) :=
      ⟨fun _ _ ↦ hx, fun _ ↦ disk_reg (differentiableOn_const _)⟩
    exact (h.apply_reg hp (fun t ht ↦ h.adm (hy t ht))
      (fun i r _ ↦ disk_reg (hd (i, r))) j.1 j.2 z hz).diff.differentiableWithinAt

theorem iterate_admissible {x} (hx : x ∈ L.base.s) (n) :
    Admissible L.lane (L.iterate x n) :=
  let hh := h.inclusion hx
  h.adm (hh.up (hh.iterate_mem n))

theorem error {x} (hx : x ∈ L.base.s) (n i t) :
    dist (L.solution x (i, t)) (L.iterate x n (i, t)) ≤
      q ^ n * (2 * (L.lane i).radius) :=
  ((h.inclusion hx).error n (i, t)).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left ((h.valid i).weight_mem t).2 zero_le_two)
    (pow_nonneg h.range.1.le _))

private theorem uniform (i) {ε} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x ∈ L.base.s, ∀ t, dist (L.solution x (i, t)) (L.iterate x n (i, t)) < ε := by
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one h.range.1.le h.range.2).mul_const
    (2 * (L.lane i).radius)
  rw [zero_mul] at ht
  exact (ht.eventually (gt_mem_nhds hε)).mono fun n hn _ hx t ↦ (h.error hx n i t).trans_lt hn

private theorem solution_shape {x} (hx : x ∈ L.base.s) : L.solution x ∈ shape ι := by
  intro i
  have ht : TendstoUniformlyOn (fun n t ↦ L.iterate x n (i, t))
      (fun t ↦ L.solution x (i, t)) atTop interval :=
    Metric.tendstoUniformlyOn_iff.mpr fun _ hε ↦ (h.uniform i hε).mono fun _ hn t _ ↦ hn x hx t
  exact ht.continuousOn (.of_forall fun n ↦ (h.iterate_admissible hx n).cont i)

private theorem fixed {x} (hx : x ∈ L.base.s) : L.apply x (L.solution x) = L.solution x :=
  (h.inclusion hx).fixed (h.solution_shape hx)

theorem admissible {x} (hx : x ∈ L.base.s) : Admissible L.lane (L.solution x) :=
  h.adm ((h.inclusion hx).up ⟨h.solution_shape hx, (h.inclusion hx).bound⟩)

theorem solution_deriv {x} (hx : x ∈ L.base.s) (i) {t} (ht : t ∈ interval) :
    HasDerivWithinAt (fun t ↦ L.solution x (i, t))
      ((L.lane i).rate • L.solution x (i, t) + L.force x (L.solution x) i t) interval t := by
  have hd := h.apply_deriv hx (h.admissible hx) i ht
  rwa [h.fixed hx] at hd

theorem solution_start {x} (hx : x ∈ L.base.s) (i) :
    L.solution x (i, (L.lane i).start) = L.start x (L.solution x) i := by
  have hm : (L.lane i).start ∈ interval := by
    rw [Lane.start, interval, mem_Icc, ← abs_le, abs_neg, ← Real.norm_eq_abs,
      (L.lane i).norm_d]
  exact (congrFun (h.fixed hx).symm _).trans ((L.apply_eq _ _ i hm).trans
    ((L.lane i).solve_start _ _))

theorem solution_reg (i) (t) : L.base.Reg (fun x ↦ L.solution x (i, t)) := by
  have hi n j s : L.base.Reg (fun x ↦ L.iterate x n (j, s)) := by
    induction n generalizing j s with
    | zero => exact .zero
    | succ n ih =>
      have m : L.base.Map L.base id := ⟨fun _ ↦ id, id⟩
      simp only [iterate, Function.iterate_succ_apply']
      exact h.apply_reg m (fun _ hx ↦ h.iterate_admissible hx n)
        (fun j s _ ↦ ih j s) j s
  exact .limit (l := atTop) (fun n ↦ hi n i t)
    (Metric.tendstoUniformlyOn_iff.mpr fun _ hε ↦
      (h.uniform i hε).mono fun _ hn x hx ↦ hn x hx t)

end Check
end LaneSystem
end OAI.MathematicalPhysics.NewtonianGravity.Two.VF
