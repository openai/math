module

public import OAI.Analysis.AsymptoticField.AnalyticDisc.RigBall
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.LabelVorticityAndFrameBounds
import OAI.Analysis.AsymptoticField.Glue
import OAI.Analysis.AsymptoticField.Ultrametric
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.SingleStepChartsAndVorticity

/-!
# Soft displacements

Basic calculus of chart changes estimated in the bounded Lipschitz norm.
For quadratic remainders (`Bend.remainder`, etc.) we use Cauchy estimates
along discs. A near-identity map has small displacement in this norm;
this makes inversion easy. The calculus is useful with the frame
displacements in Tip; at the end we characterize the desired frame
bounds (`Tame`) via rigidity.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.Tip

open Analysis.AsymptoticField Set Metric

section
variable {X Y Z : Type*}
  [NormedAddCommGroup X]
  [NormedAddCommGroup Y]
  [NormedAddCommGroup Z]

/-- Sharp-norm Lipschitz bound. -/
def Lip (A : ℝ) (f : X → Y) : Prop :=
  ∀ x y, ‖f x - f y‖ ≤ A * ‖x - y‖

/-- Bounded Lipschitz norm. -/
structure Soft (A : ℝ) (f : X → Y) : Prop where
  bound : ∀ x, ‖f x‖ ≤ A
  lip : Lip A f

variable {A B r : ℝ} {f g : X → Y}

theorem Lip.one (h : Lip 1 f) (x y) : ‖f x - f y‖ ≤ ‖x - y‖ :=
  (h x y).trans (one_mul _).le

theorem Lip.id : Lip 1 (@id X) := fun _ _ => (one_mul _).symm.le

theorem Lip.mono (h : Lip A f) (hle : A ≤ B) : Lip B f :=
  fun x y => (h x y).trans (mul_le_mul_of_nonneg_right hle (norm_nonneg _))

theorem Lip.comp {p : Y → Z} (h : Lip A p) (ha : 0 ≤ A) (k : Lip 1 f) :
    Lip A (p ∘ f) :=
  fun x y => (h _ _).trans (mul_le_mul_of_nonneg_left (k.one x y) ha)

theorem Soft.nonneg (h : Soft A f) : 0 ≤ A :=
  (norm_nonneg _).trans (h.bound 0)

theorem Soft.mono (h : Soft A f) (hle : A ≤ B) : Soft B f :=
  ⟨fun x => (h.bound x).trans hle, h.lip.mono hle⟩

theorem Soft.comp {p : Y → Z} (h : Soft A p) (k : Lip 1 f) : Soft A (p ∘ f) :=
  ⟨fun _ => h.bound _, h.lip.comp h.nonneg k⟩

theorem Soft.zero (ha : 0 ≤ A) : Soft A (0 : X → Y) :=
  ⟨fun _ => by simpa, fun _ _ => by simp only [Pi.zero_apply, sub_self, norm_zero]; positivity⟩

section
variable [IsUltrametricDist Y]

theorem Lip.add (h : Lip A f) (k : Lip A g) : Lip A (f + g) := by
  intro x y
  rw [Pi.add_apply, Pi.add_apply, add_sub_add_comm]
  exact um_add (h x y) (k x y)

theorem Soft.add (h : Soft A f) (k : Soft A g) : Soft A (f + g) :=
  ⟨fun x => um_add (h.bound x) (k.bound x), h.lip.add k.lip⟩

end

theorem Lip.neg (h : Lip A f) : Lip A (-f) := by
  intro x y
  rw [Pi.neg_apply, Pi.neg_apply, neg_sub_neg, norm_sub_rev]
  exact h x y

theorem Soft.neg (h : Soft A f) : Soft A (-f) :=
  ⟨fun x => by simpa using h.bound x, h.lip.neg⟩

theorem Lip.sub [IsUltrametricDist Y] (h : Lip A f) (k : Lip A g) : Lip A (f - g) :=
  sub_eq_add_neg f g ▸ h.add k.neg

variable [Scale] [NormedSpace 𝓡 Y]

theorem Soft.smul (h : Soft A f) (a : 𝓡) : Soft (‖a‖ * A) (a • f) where
  bound x := by
    rw [Pi.smul_apply, norm_smul]
    exact mul_le_mul_of_nonneg_left (h.bound x) (norm_nonneg _)
  lip x y := by
    rw [Pi.smul_apply, Pi.smul_apply, ← smul_sub, norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.lip x y) (norm_nonneg _)

/-- A pointwise analytic disc bounded in Lipschitz norm. -/
structure SoftDisc (A : ℝ) (p : 𝓡 → X → Y) : Prop where
  soft : ∀ z, ‖z‖ < 1 → Soft A (p z)
  plot : ∀ x, Disc fun z => p z x

namespace SoftDisc

variable {p : 𝓡 → X → Y}

theorem eval (h : SoftDisc A p) (x : X) : BDisc (fun z => p z x) A :=
  (h.plot x).bdisc fun z hz => (h.soft z hz).bound x

theorem diff (h : SoftDisc A p) (x y : X) :
    BDisc (fun z => p z x - p z y) (A * ‖x - y‖) :=
  ((h.plot x).sub (h.plot y)).bdisc fun z hz => (h.soft z hz).lip x y

variable [IsUltrametricDist Y] [CompleteSpace Y]

theorem schwarz (h : SoftDisc A p) {z : 𝓡} (hz : ‖z‖ < 1) :
    Soft (‖z‖ * A) (p z - p 0) where
  bound x := by simpa using (h.eval x).norm_sub_le hz (y := 0) (by simp)
  lip x y := by
    rw [Pi.sub_apply, Pi.sub_apply, sub_sub_sub_comm, mul_assoc]
    simpa using (h.diff x y).norm_sub_le hz (y := 0) (by simp)

theorem deriv (h : SoftDisc A p) (hf : ∀ x, HasDerivAt (fun z => p z x) (f x) 0) :
    Soft A f where
  bound x := by rw [← (hf x).deriv]; exact (h.eval x).norm_deriv_le (by simp)
  lip x y := by rw [← ((hf x).sub (hf y)).deriv]; exact (h.diff x y).norm_deriv_le (by simp)

theorem remainder (h : SoftDisc A p) (hf : ∀ x, HasDerivAt (fun z => p z x) (f x) 0)
    {z : 𝓡} (hz : ‖z‖ < 1) :
    Soft (‖z‖ ^ 2 * A) (p z - p 0 - z • f) where
  bound x := by
    rw [Pi.sub_apply, Pi.smul_apply, ← (hf x).deriv]
    simpa using (h.eval x).norm_sub_sub_deriv_le hz (y := 0) (by simp)
  lip x y := by
    simp only [Pi.sub_apply, Pi.smul_apply]
    rw [sub_sub_sub_comm, ← smul_sub, ← ((hf x).sub (hf y)).deriv,
      sub_sub_sub_comm (p z x), mul_assoc]
    simpa using! (h.diff x y).norm_sub_sub_deriv_le hz (y := 0) (by simp)

end SoftDisc

variable [IsUltrametricDist Y]

/-- Second-order gain using even symmetry. -/
theorem _root_.OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Asymptotic.BDisc.quadratic
    [CompleteSpace Y]
    {p : 𝓡 → Y} (h : BDisc p A) {z} (hz : ‖z‖ < 1) (he : p (-z) = p z) :
    ‖p z - p 0‖ ≤ ‖z‖ ^ 2 * A := by
  have s := h.norm_sub_sub_deriv_le hz (y := 0) (by simp)
  have t := h.norm_sub_sub_deriv_le (x := -z) (y := 0) (by simpa) (by simp)
  rw [sub_zero] at s
  rw [he, sub_zero, neg_smul, norm_neg] at t
  have q := um_add s t
  rwa [sub_add_sub_comm, add_neg_cancel, sub_zero, ← two_smul 𝓡, norm_smul, norm_ofNat_col,
    one_mul] at q

variable [NormedSpace 𝓡 X] [IsUltrametricDist X]

section

/-- Analyticity plus a Lipschitz bound implies small Lipschitz
*displacement* response (without a second derivative calculation). -/
structure Bend (r A : ℝ) (f : X → Y) : Prop where
  pos : 0 < r
  le : r ≤ 1
  nonneg : 0 ≤ A
  lip : Lip A f
  rig : ∀ x, RigOn f (ball x r)

namespace Bend

variable {d : X → X} {z : 𝓡}

theorem test (h : Bend r A f) (hd : Soft r d) :
    SoftDisc A (fun w => f ∘ (id + w • d) - f) where
  soft w hw := by
    have hr := h.le
    have hw' : Soft 1 (w • d) := (hd.smul w).mono (by trop [hr, hw, h.pos])
    exact {
      bound := fun x => (h.lip _ _).trans (mul_le_of_le_one_right h.nonneg (by
        rw [Pi.add_apply, id_eq, add_sub_cancel_left]
        exact hw'.bound x))
      lip := (h.lip.comp h.nonneg (Lip.id.add hw'.lip)).sub h.lip
    }
  plot x := by
    refine Disc.sub ?_ (.const _)
    show Disc (fun w : 𝓡 => f (x + w • d x))
    exact h.rig x ((Disc.const x).add (Disc.id.smul (.const _))) fun _ hw =>
      (discRegion_ball h.pos le_rfl).add_smul (mem_ball_self h.pos) (hd.bound x) hw

omit [IsUltrametricDist Y] [IsUltrametricDist X] in
private theorem scale (h : Bend r A f) (hb : 0 < B) (hd : Soft B d) :
    ∃ (z : 𝓡) (d' : X → X), d = z • d' ∧ ‖z‖ = B / r ∧ Soft r d' := by
  obtain ⟨z, hz⟩ := NormSurj.exists_eq (K := 𝓡) (div_pos hb h.pos)
  have hn : z ≠ 0 := norm_pos_iff.mp (hz.symm ▸ div_pos hb h.pos)
  exact ⟨z, z⁻¹ • d, (smul_inv_smul₀ hn d).symm, hz,
    (hd.smul z⁻¹).mono (by trop [hz, hb, h.pos])⟩

theorem shift [CompleteSpace Y] (h : Bend r A f) (hb : 0 < B) (hr : B < r) (hd : Soft B d) :
    Soft (B / r * A) (f ∘ (id + d) - f) := by
  obtain ⟨z, u, rfl, hz, hu⟩ := h.scale hb hd
  simpa [hz] using (h.test hu).schwarz (z := z) (by trop [hz, hr, hb])

/-- Linearization on displacements. -/
def linear (f : X → Y) : (X → X) →ₗ[𝓡] (X → Y) where
  toFun d x := fderiv 𝓡 f x (d x)
  map_add' d e := by funext x; exact map_add ..
  map_smul' a d := by funext x; exact map_smul ..

omit [IsUltrametricDist X] [IsUltrametricDist Y] in
private theorem deriv_test (hf : Differentiable 𝓡 f) (d : X → X) (x : X) :
    HasDerivAt (fun z : 𝓡 => (f ∘ ((id : X → X) + z • d) - f : X → Y) x) (linear f d x) 0 := by
  exact HasDerivAt.sub_const (f x) ((hf x).hasFDerivAt.hasLineDerivAt (d x))

variable [CompleteSpace Y]

theorem tangent (h : Bend r A f) (hf : Differentiable 𝓡 f)
    (hb : 0 < B) (hd : Soft B d) : Soft (B / r * A) (linear f d) := by
  obtain ⟨z, u, rfl, hz, hu⟩ := h.scale hb hd
  rw [map_smul, ← hz]
  exact ((h.test hu).deriv (deriv_test hf u)).smul z

theorem remainder (h : Bend r A f) (hf : Differentiable 𝓡 f)
    (hb : 0 < B) (hr : B < r) (hd : Soft B d) :
    Soft ((B/r)^2 * A) (f ∘ (id + d) - f - linear f d) := by
  obtain ⟨z, u, rfl, hz, hu⟩ := h.scale hb hd
  rw [map_smul, ← hz]
  simpa using (h.test hu).remainder (deriv_test hf u) (z := z) (by trop [hz, hr, hb])

end Bend
end

theorem lip_of_rig [CompleteSpace Y] (hr : 0 < r) (hb : ∀ x, ‖f x‖ ≤ A)
    (hd : ∀ x, RigOn f (ball x r)) :
    Lip (A / r) f := by
  rw [div_eq_mul_inv]
  exact PrescribedStep.Span.lip (by rwa [inv_inv]) (inv_pos.mpr hr) hb

end

/-! ## Inverses and discs -/

section
open Function Filter
open scoped Topology

variable {X : Type*} [NormedAddCommGroup X]

/-- Near-identity map with soft displacement. -/
structure Near (A : ℝ) (f : X → X) : Prop where
  lt : A < 1
  disp : Soft A (f - id)

variable {A : ℝ} {f g : X → X}

theorem Soft.near (h : Soft A f) (ha : A < 1) : Near A (id + f) :=
  ⟨ha, (add_sub_cancel_left id f).symm ▸ h⟩

namespace Near

private def adjust (f : X → X) (y x : X) : X := y - (f x - x)

private theorem contract (h : Near A f) (y : X) : Lip A (adjust f y) := by
  intro x z
  unfold adjust
  rw [sub_sub_sub_cancel_left, norm_sub_rev]
  exact h.disp.lip x z

private theorem solve [CompleteSpace X] (h : Near A f) (y x : X) :
    ∃ z, f z = y ∧ Tendsto (fun n => (adjust f y)^[n] x) atTop (𝓝 z) := by
  obtain ⟨z, _, hz, hlim⟩ := exists_fix_norm isClosed_univ.isComplete (mem_univ x)
    (mapsTo_univ (adjust f y) _) h.lt (fun u _ v _ => h.contract y u v)
  rw [adjust, ← sub_add, add_eq_right, sub_eq_zero] at hz
  exact ⟨z, hz.symm, hlim⟩

theorem surjective [CompleteSpace X] (h : Near A f) : Surjective f :=
  fun y => let ⟨z, hz, _⟩ := h.solve y y; ⟨z, hz⟩

variable [IsUltrametricDist X]

theorem distance (h : Near A f) (x y : X) :
    ‖f x - f y‖ = ‖x - y‖ := by
  apply um_eq_rel h.lt
  rw [sub_sub_sub_comm]
  exact h.disp.lip x y

theorem isometry (h : Near A f) : Isometry f :=
  .of_dist_eq fun _ _ => by rw [dist_eq_norm, h.distance, dist_eq_norm]

theorem lip (h : Near A f) : Lip 1 f :=
  fun _ _ => by rw [one_mul, h.distance]

theorem comp (h : Near A f) (k : Near A g) : Near A (f ∘ g) := by
  refine ⟨h.lt, ?_⟩
  have e : ((f - id) ∘ g) + (g - id) = f ∘ g - id := by funext x; exact sub_add_sub_cancel ..
  rw [← e]
  exact (h.disp.comp k.lip).add k.disp

theorem left (h : Near A f) : LeftInverse (invFun f) f :=
  leftInverse_invFun h.isometry.injective

variable [CompleteSpace X]

theorem bijective (h : Near A f) : Bijective f :=
  ⟨h.isometry.injective, h.surjective⟩

theorem right (h : Near A f) : RightInverse (invFun f) f :=
  h.left.rightInverse_of_surjective h.surjective

private theorem adjust_inv (h : Near A f) (y : X) : adjust f y (invFun f y) = invFun f y := by
  rw [adjust, h.right, sub_sub_cancel]

theorem inv (h : Near A f) : Near A (invFun f) := by
  refine ⟨h.lt, ?_⟩
  have hl : Lip 1 (invFun f) := by
    intro x y
    rw [← h.distance, h.right, h.right, one_mul]
  have e : invFun f - id = -((f - id) ∘ invFun f) := by
    funext x
    change _ - x = -(f _ - _)
    rw [h.right, neg_sub, id_eq]
  rw [e]
  exact (h.disp.comp hl).neg

private theorem adjust_tendsto (h : Near A f) (y x : X) :
    Tendsto (fun n => (adjust f y)^[n] x) atTop (𝓝 (invFun f y)) := by
  obtain ⟨z, hz, hlim⟩ := h.solve y x
  rw [← h.bijective.injective (hz.trans (h.right y).symm)]
  exact hlim

theorem inv_mem_closure (h : Near A f) {s : Set X} {y} (hy : y ∈ s)
    (hs : MapsTo (fun x => y - (f x - x)) s s) : invFun f y ∈ closure s :=
  mem_closure_of_tendsto (h.adjust_tendsto y y) (Eventually.of_forall fun n => hs.iterate n hy)

private theorem adjust_map (h : Near A f) {r : ℝ} {y x : X} (hy : invFun f y ∈ ball x r) :
    MapsTo (adjust f y) (ball x r) (ball x r) := by
  rw [IsUltrametricDist.ball_eq_of_mem hy]
  intro z hz
  rw [mem_ball_iff_norm] at hz ⊢
  rw [← h.adjust_inv y]
  exact (((h.contract y).mono h.lt.le).one ..).trans_lt hz

variable [Scale] [NormedSpace 𝓡 X]

/-- Implicit disc, using a contraction on an open ball. -/
theorem disc_inv {p : 𝓡 → X → X} {q : 𝓡 → X} {x : X} {r : ℝ} (hr : 0 < r)
    (hp : ∀ z, ‖z‖ < 1 → Near A (p z))
    (rig : ∀ z, ‖z‖ < 1 → RigOn (p z) (ball x r))
    (dp : ∀ y ∈ ball x r, Disc (fun z => p z y)) (dq : Disc q)
    (hx : ∀ z, ‖z‖ < 1 → invFun (p z) (q z) ∈ ball x r) :
    Disc (fun z => invFun (p z) (q z)) := by
  let F (n : ℕ) (z : 𝓡) := (adjust (p z) (q z))^[n] x
  have inside n z (hz : ‖z‖ < 1) : F n z ∈ ball x r :=
    (((hp z hz).adjust_map (hx z hz)).iterate n) (mem_ball_self hr)
  have plot n : Disc (F n) := by
    induction n with
    | zero => exact Disc.const _
    | succ n ih =>
      have h := disc_diag_of_rigOn (f := fun z => p z - id)
        (fun z hz => (rig z hz).sub .id) (fun y hy => (dp y hy).sub (.const _))
        (fun z hz y _ => (hp z hz).disp.bound y) ih (inside n)
      exact (dq.sub h).congr (fun z _ => (iterate_succ_apply' (adjust (p z) (q z)) n x).symm)
  exact Disc.of_tendsto (l := atTop) plot (fun z hz => (hp z hz).adjust_tendsto _ _)

theorem rig_inv (h : Near A f) {y : X} {r : ℝ} (hr : 0 < r)
    (rig : RigOn f (ball (invFun f y) r)) :
    RigOn (invFun f) (ball y r) := by
  intro q dq hq
  refine disc_inv hr (fun _ _ => h) (fun _ _ => rig) (fun _ _ => .const _) dq ?_
  intro z hz
  rw [mem_ball, h.inv.isometry.dist_eq]
  exact hq z hz

end Near
end

section
open Function Filter
open scoped Topology
variable [Scale] {Z X : Type} {Z₀ X₀ : ℕ → Type}
  [Model Z Z₀] [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelVectorSpace X X₀]

attribute [local instance] ModelVectorSpace.complete ModelVectorSpace.ultraDist

namespace Near

variable {A : ℝ}

theorem ni_inv {p : Z → X → X} {U : Set Z}
    (hp : ∀ z ∈ U, Near A (p z)) (np : NearlyInternalOn (uncurry p) (U ×ˢ univ)) :
    NearlyInternalOn (fun t => invFun (p t.1) t.2) (U ×ˢ (univ : Set X)) :=
  np.invFun_bounded (fun _ hz => (hp _ hz).bijective) (fun _ hz => (hp _ hz).disp.bound)

end Near
end

/-! ## Frame displacements -/

variable [Scale]

open scoped Matrix Matrix.Norms.Elementwise

theorem Lip.offset {A : ℝ} {u : AsymptoticVector3 → AsymptoticVector3}
    (h : Lip A u) (ha : 0 ≤ A) (hu : NearlyInternal u)
    {x r} (hr : 0 < r) (hd : RigOn u (ball x r)) :
    JetBound {v | ‖v‖ ≤ r} (fun y => u y - u x) x (A * r) := by
  apply cjet_of_rigOn_ball hr (hd.sub (.const _))
  · exact (hu.mono (subset_univ _)).sub (.const _)
  · intro y hy
    rw [mem_ball, dist_eq_norm] at hy
    exact (h y x).trans (mul_le_mul_of_nonneg_left hy.le ha)

namespace Shape

variable {s : Shape} {R A : ℝ} {u : AsymptoticVector3 → AsymptoticVector3}

theorem Tame.soft (h : s.Tame R A u) : Soft A u :=
  ⟨h.bound, h.lip⟩

theorem clip_local {x y} (hy : dist y x < s.clip x) : s.clip y = s.clip x := by
  rw [dist_eq_norm] at hy
  rcases le_or_gt (s.height x) 1 with h | h
  · have he : s.height y = s.height x :=
      height_stable h (hy.trans_le (min_le_left ..))
    simp [clip, he]
  · have hd : ‖y 2 - x 2‖ < 1 :=
      (norm_le_pi_norm (y - x) 2).trans_lt (hy.trans_le (min_le_right ..))
    have hy' : 1 ≤ s.height y := by
      by_contra! he
      have k : ‖y 2‖ ≤ 1 := (norm_K_unit _).mp ((le_max_left ..).trans he.le)
      have j := (norm_K_unit x).mpr (um_pass (um_symm hd.le) k)
      exact h.not_ge (max_le j ((le_max_right ..).trans he.le))
    simp [clip, min_eq_right h.le, min_eq_right hy']

theorem jac_jet_of_rig (hu : Regular u) (h : Soft A u)
    {x r} (hr : 0 < r) (hd : RigOn u (ball x r)) :
    JetBound {v | ‖v‖ ≤ r} (jacobianWithin univ u) x A := by
  let f (y) := u y - u x
  have hc : JetBound {v | ‖v‖ ≤ r} f x (A * r) := h.lip.offset h.nonneg hu.ni hr hd
  have he : jacobianWithin univ f = jacobianWithin univ u := by
    ext y i j
    simp [f, jacobianWithin_apply, dirDerivWithin, fderiv_sub_const]
  simpa [hr.ne', he] using hc.cjac hr (fun y hy => by simpa using hy)

variable [Params]

theorem clip_pos (hs : s.Good) (x) : 0 < s.clip x :=
  lt_min (hs.height_pos x) zero_lt_one

theorem Tame.rig (h : s.Tame R A u) (hs : s.Good) (hr : 1 ≤ R) (x) :
    RigOn u (ball x (s.clip x / R)) := by
  have k : s.clip x / R ≤ s.clip x := div_le_self (clip_pos hs x).le hr
  refine rigOn_ball_of_cjet (A := A) (div_pos (clip_pos hs x) (zero_lt_one.trans_le hr))
    (h.reg.mono (subset_univ _)) ?_
  intro y hy
  rw [← clip_local ((mem_ball.mp hy).trans_le k)]
  exact h.cjet hr y

theorem Tame.of_rig (hs : s.Good) (hr : 0 < R) (hu : NearlyInternal u) (h : Soft A u)
    (hd : ∀ x, RigOn u (ball x (s.clip x / R))) :
    s.Tame R A u := by
  have reg : Regular u := by
    apply regular_of_rigOn_ball (div_pos (norm_pos_iff.mpr hs.m_pos.ne') hr) hu
    intro x
    exact (hd x).mono (ball_subset_ball (div_le_div_of_nonneg_right
      (le_min (le_max_right ..) hs.m_le) hr.le))
  exact ⟨reg, h.bound, fun x => jac_jet_of_rig reg h (div_pos (clip_pos hs x) hr) (hd x)⟩

end Shape

end HarmonicTransfer.Tip

end

end OAI.MathematicalPhysics.NavierStokes
