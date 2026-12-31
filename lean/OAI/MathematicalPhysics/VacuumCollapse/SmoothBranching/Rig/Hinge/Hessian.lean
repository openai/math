module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.RigNHingeDefs
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManHessian
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# The leg Hessian

Calculus for the Hessian at a period leg with matched ends, unit multiplier
(Nh, Nj). The Hessian determines:

* the transverse differential (in position-angle coordinates);
* the scalar quadratic coefficient on the center.

`Jacobi` summarizes this relation. We derive common algebra used for
both the strong and the weak hinge. In particular, the Hessian on the
corrected center motion is the pure longitudinal second derivative
minus a transverse cost; this is important since the seam coordinates
are not adapted to the center.

The input-output coordinates used here:

* Cut position `(u, x)`, angle `η`, phase `((u, x), η)`.
  The leg function `L` on end data `((u, x), y)` gives the
  final `u` coordinate.
* `Side`: transverse vectors in Euclidean norm.
  We often display these without the identification `plane : Side ≃L[ℝ] V 2`.
* The `src` and `dst` variations `((η·x, x), 0)` and `(0, y)`
  combine to give transverse data. The restriction of a Hessian
  `H` in the resulting coordinates has blocks
  `[[A, B], [Bᵗ, C]]`. `D=A+C`.

Main results:

* `jacobi`: differentiated leg relations.
* `Jacobi.correction`, `Jacobi.center`: center bend formula,
  existence with negative bend in the saddle case.
* `Jacobi.glue_pair`, `Jacobi.angles`: transverse matching.
* `Split.basis`: making a bridge basis.
* `Jacobi.basis`, `Factor.persist`: making a basis reliably
  after a lens. This uses strictly contractive Riccati factorization
  in both directions as a sufficient condition; no need to resolve
  eigenvalues of an individual block for pinching.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Hinge

set_option autoImplicit false

@[expose] public section
noncomputable section

open Hb Filter Function
open scoped ContDiff Topology RealInnerProductSpace Matrix
open scoped FastInstances

-- Concrete instance aliases for this and other hinge calculations.
-- As for FastInstances, open the scope only for canonical structures.

namespace Fast

local macro "quick " E:term : command => `(
  @[reducible] scoped instance (priority := 1500) : NormedAddCommGroup $E := inferInstance
  @[reducible] scoped instance (priority := 1500) : NormedSpace ℝ $E := inferInstance
  @[reducible] scoped instance (priority := 1500) : AddCommGroup $E := inferInstance
  @[reducible] scoped instance (priority := 1500) : AddCommMonoid $E := inferInstance
  @[reducible] scoped instance (priority := 1500) : Add $E := inferInstance
  @[reducible] scoped instance (priority := 1500) : Zero $E := inferInstance
  @[reducible] scoped instance (priority := 1500) : Module ℝ $E := inferInstance
  @[reducible] scoped instance (priority := 1500) : TopologicalSpace $E := inferInstance
  @[reducible] scoped instance (priority := 1500) : Norm $E := inferInstance
  scoped instance (priority := 1500) : IsTopologicalAddGroup $E := inferInstance
  scoped instance (priority := 1500) : ContinuousAdd $E := inferInstance
  scoped instance (priority := 1500) : ContinuousNeg $E := inferInstance
  scoped instance (priority := 1500) : ContinuousSub $E := inferInstance
  scoped instance (priority := 1500) : ContinuousSMul ℝ $E := inferInstance
  scoped instance (priority := 1500) : FiniteDimensional ℝ $E := inferInstance
)

quick (V 2)
quick (Side)
quick (Phase)
quick (BP)
quick (Block)

@[reducible] scoped instance (priority := 1500) : InnerProductSpace ℝ Side := inferInstance
@[reducible] scoped instance (priority := 1500) : NormedRing Block := inferInstance
@[reducible] scoped instance (priority := 1500) : Ring Block := inferInstance
scoped instance (priority := 1500) : ContinuousMul Block := inferInstance

end Fast
open scoped Fast

/-! ## Blocks -/

lemma clm_inj {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) :
    Injective L ↔ ∀ x, L x = 0 → x = 0 := injective_iff_map_eq_zero _

open ContinuousLinearMap renaming map_add → cmap_add, map_zero → cmap_zero,
  map_smul → cmap_smul, map_neg → cmap_neg

def adj : Block → Block := fun Z => Z.adjoint

lemma norm_adj (b : Block) : ‖adj b‖ = ‖b‖ :=
  ContinuousLinearMap.adjoint.norm_map b

lemma src_apply (η : V 2) (x : Side) :
    src η x = ((η ⬝ᵥ plane x, plane x), 0) := rfl

lemma dst_apply (x : Side) : dst x = (0, plane x) := rfl

lemma plane_dot (x y : Side) : plane x ⬝ᵥ plane y = ⟪x, y⟫ := by
  rw [PiLp.inner_apply, dotProduct]
  exact Finset.sum_congr rfl fun _ _ => (Real.inner_apply ..).symm

lemma block_inner (H : Form) (a b : Side →L[ℝ] Ends) (x y : Side) :
    ⟪x, block H a b y⟫ = H (b y) (a x) := by
  rw [real_inner_comm, block, InnerProductSpace.continuousLinearMapOfBilin_apply]
  rfl

section
variable {I : Type*} [TopologicalSpace I]

lemma continuous_src : Continuous src := by
  refine continuous_clm_apply.2 fun x => ?_
  simp only [src_apply]
  exact ((continuous_id.dotProduct continuous_const).prodMk continuous_const).prodMk
    continuous_const

lemma continuous_block {H : I → Form} {a b : I → Side →L[ℝ] Ends}
    (h : Continuous H) (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun i => block (H i) (a i) (b i)) := by
  refine continuous_clm_apply.2 fun y => ?_
  have hv := h.clm_apply (hb.clm_apply (continuous_const (y := y)))
  exact (InnerProductSpace.toDual ℝ Side).symm.continuous.comp (hv.clm_comp ha)

lemma continuous_B : Continuous (fun p : V 2 × Form => B p.1 p.2) :=
  continuous_block continuous_snd (continuous_src.comp continuous_fst) continuous_const

lemma continuous_D : Continuous (fun p : V 2 × Form => D p.1 p.2) :=
  (continuous_block continuous_snd (continuous_src.comp continuous_fst)
    (continuous_src.comp continuous_fst)).add
    (continuous_block continuous_snd continuous_const continuous_const)
end

/-- Symmetry of leg Hessian. -/
def Sym (H : Form) : Prop := ∀ x y, H x y = H y x

/-- Vary both ends with matching position. -/
def both (η : V 2) : Side →L[ℝ] Ends := src η + dst

lemma both_apply (η : V 2) (x : Side) : both η x = src η x + dst x := rfl

lemma continuous_both : Continuous both := continuous_src.add continuous_const

section
variable (η : V 2) (H : Form)

lemma A_inner (x y : Side) : ⟪x, A η H y⟫ = H (src η y) (src η x) := block_inner ..
lemma B_inner (x y : Side) : ⟪x, B η H y⟫ = H (dst y) (src η x) := block_inner ..
lemma C_inner (x y : Side) : ⟪x, C H y⟫ = H (dst y) (dst x) := block_inner ..

lemma D_inner (x y : Side) :
    ⟪x, D η H y⟫ = H (src η y) (src η x) + H (dst y) (dst x) := by
  rw [D, add_apply, inner_add_right, A_inner, C_inner]

variable {H}

lemma Sym.B_adj (h : Sym H) (x y : Side) :
    ⟪y, adj (B η H) x⟫ = H (src η x) (dst y) := by
  rw [adj, ContinuousLinearMap.adjoint_inner_right, real_inner_comm, B_inner, h]

lemma form_add (H : Form) (v w t : Ends) :
    H (v + w) t = H v t + H w t :=
  DFunLike.congr_fun (H.map_add v w) t

lemma Sym.both_cost (h : Sym H) (x : Side) :
    H (both η x) (both η x) = ⟪x, D η H x⟫ + 2 * ⟪x, B η H x⟫ := by
  rw [D_inner, B_inner, both_apply, form_add,
    cmap_add, cmap_add, h (src η x) (dst x)]
  ring

end

/-! ## The Jacobi relation -/

/-- CLM version of `pair`. -/
def alpha (d : Phase) : Phase →L[ℝ] ℝ :=
  open ContinuousLinearMap in
    ((fst ..).comp (fst ..)) - (dotProductB d.2).comp ((snd ..).comp (fst ..))

lemma alpha_apply (d v : Phase) : alpha d v = pair d v := rfl

lemma alpha_src (d : Phase) (x : Side) : alpha d (src d.2 x) = 0 := sub_self _

lemma alpha_dst (d : Phase) (y : Side) : alpha d (dst y) = 0 := by
  simp [alpha_apply, pair, dst_apply]

def step (f : Phase → Phase) (d : Phase) : Phase →L[ℝ] Phase := fderiv ℝ f d

/-- Scalar bend in phase direction `v` (at a fixed point). -/
def bend (f : Phase → Phase) (d v : Phase) :=
  alpha d (fderiv ℝ (fderiv ℝ f) d v v)

lemma bend_smul (f : Phase → Phase) (d : Phase) (b : ℝ) (v : Phase) :
    bend f d (b • v) = b ^ 2 * bend f d v := by
  simp only [bend, cmap_smul, smul_apply, smul_eq_mul, sq, mul_assoc]

/-- The leg Hessian `H` and launch differential `j` encode the
linearization of the return and its bend.

An end variation `v` launches with phase variation `j v` and lands
with variation `step f d (j v)`. We record the transverse positions,
angles, `alpha`, and `bend`. -/
structure Jacobi (f : Phase → Phase) (d : Phase) (H : Form)
    (j : Ends →L[ℝ] Phase) : Prop where
  sym : Sym H
  unit : UnitFixed f d
  bijective : Bijective j
  launch : ∀ v, (j v).1 = v.1
  land : ∀ v, (step f d (j v)).1.2 = v.2
  left : ∀ v x, (j v).2 ⬝ᵥ plane x = -H v (src d.2 x)
  right : ∀ v y, (step f d (j v)).2 ⬝ᵥ plane y = H v (dst y)
  bend_j : ∀ v, bend f d (j v) = H v v

/-! ### Derivation -/

section
open scoped FastInstances.Normed
variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

def d2 (f : E → F) (x v : E) := fderiv ℝ (fderiv ℝ f) x v v

lemma d2_comp {f : E → F} {g : F → G} {x : E}
    (hg : ContDiffAt ℝ 2 g (f x)) (hf : ContDiffAt ℝ 2 f x) (v : E) :
    d2 (g ∘ f) x v =
    fderiv ℝ g (f x) (d2 f x v) + d2 g (f x) (fderiv ℝ f x v) :=
  fderiv_fderiv_comp hg hf v v

lemma d2_congr {f g : E → F} {x : E} (h : f =ᶠ[𝓝 x] g) (v : E) :
    d2 f x v = d2 g x v := by rw [d2, d2, h.fderiv.fderiv_eq]

lemma d2_clm (L : E →L[ℝ] F) (x v : E) : d2 L x v = 0 := by
  rw [d2, show fderiv ℝ (⇑L) = fun _ => L from funext fun _ => L.hasFDerivAt.fderiv,
    fderiv_const_apply]
  rfl

lemma clm_d2 (L : F →L[ℝ] G) {f : E → F} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (v : E) :
    L (d2 f x v) = d2 (L ∘ f) x v := by
  rw [d2_comp L.contDiff.contDiffAt hf, L.hasFDerivAt.fderiv, d2_clm, add_zero]
end

section
variable {f : Phase → Phase} {d : Phase} {L : Ends → ℝ} {q : Ends}

lemma unitFixed_launch (h : LegAt f L q) (he : land L q = launch L q)
    (hu : lu L q = 1) :
    UnitFixed f (launch L q) := by
  refine ⟨h.eq.trans he, fun w => ?_⟩
  simpa only [h.eq, he, hu, one_mul] using h.pair w

lemma lu_unit (h : LegAt f L q) (hu : UnitFixed f (launch L q)) :
    lu L q = 1 := by
  have e := h.pair along
  rw [hu.1, hu.2] at e
  simpa only [pair, along, dotProduct_zero, sub_zero, mul_one] using e.symm

open ContinuousLinearMap in
/-- Differentiate `f ∘ launch = land` twice and apply `alpha`.
The second derivatives of the angles drop out. -/
private lemma bend_leg (h : LegAt f L q) (he : launch L q = d)
    (hu : UnitFixed f d) (hc : ContDiffAt ℝ 2 f d) (v : Ends) :
    bend f d (fderiv ℝ (launch L) q v) = d2 L q v := by
  rw [← he] at hc
  have hb := h.cd_launch_of (by decide) hc
  have ha := h.cd_land_of (by decide) hc
  have h₁ : alpha d (d2 (launch L) q v) = 0 :=
    (clm_d2 (alpha d) hb v).trans (d2_clm (alpha d) q v)
  let u : Phase →L[ℝ] ℝ := (fst ..).comp (fst ..)
  let x : Phase →L[ℝ] V 2 := (snd ..).comp (fst ..)
  have h₂ : alpha d (d2 (land L) q v) = d2 L q v := by
    have hx : x (d2 (land L) q v) = 0 :=
      (clm_d2 x ha v).trans (d2_clm (snd ℝ (ℝ × V 2) (V 2)) q v)
    change u (d2 (land L) q v) - d.2 ⬝ᵥ x (d2 (land L) q v) = _
    rw [hx, dotProduct_zero, sub_zero]
    exact clm_d2 u ha v
  have e : f ∘ launch L =ᶠ[𝓝 q] land L := h.germ
  have hp (w) : alpha d (fderiv ℝ f d w) = alpha d w := hu.2 w
  rw [← d2_congr e, d2_comp hc hb, he, cmap_add, hp, h₁, zero_add] at h₂
  exact h₂

/-- Differentiate the generating function identity, tested against
an end variation horizontal at the initial point. -/
private lemma horizontal (h : LegAt f L q) (hc : ContDiffAt ℝ 2 L q)
    (hu : lu L q = 1) (v w : Ends) (hw : pair (launch L q) w = 0) :
    form L q v w - (fderiv ℝ (land L) q v).2 ⬝ᵥ w.2 =
      -((fderiv ℝ (launch L) q v).2 ⬝ᵥ w.1.2) := by
  have ha := (h.cd_land.differentiableAt one_ne_zero).hasFDerivAt.snd
  have hb := (h.cd_launch.differentiableAt one_ne_zero).hasFDerivAt.snd
  have hh := ((hc.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt
  have lhs := ((ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp q hh).sub
    ((dotProductB.flip w.2).hasFDerivAt.comp q ha)
  have rhs := ((ContinuousLinearMap.apply ℝ ℝ along).hasFDerivAt.comp q hh).mul
    (((dotProductB.flip w.1.2).hasFDerivAt.comp q hb).const_sub w.1.1)
  have eq := DFunLike.congr_fun (lhs.unique (rhs.congr_of_eventuallyEq
    (h.eventually.mono fun z hz => leg_formula hz.pos.ne' w))) v
  change _ = lu L q * _ + pair (launch L q) w * _ at eq
  rw [hw, hu, zero_mul, add_zero, one_mul] at eq
  exact eq

lemma jacobi (h : LegAt f L q) (he : launch L q = d)
    (hu : UnitFixed f d) (hc : ContDiffAt ℝ 2 f d) :
    Jacobi f d (form L q) (fderiv ℝ (launch L) q) := by
  subst d
  have hL := h.cd_of (by decide) hc
  have hl := h.cd_launch.differentiableAt one_ne_zero
  have unit := lu_unit h hu
  refine ⟨hL.isSymmSndFDerivAt (by simp), hu, ⟨?_, ?_⟩, d_launch_fst hl, ?_, ?_, ?_,
    bend_leg h rfl hu hc⟩
  · exact LeftInverse.injective h.d_right
  · intro y
    exact ⟨_, h.invertible.injective (h.d_right _)⟩
  · intro v
    rw [step, h.d_land]
    have hd := (h.cd_land.differentiableAt one_ne_zero).hasFDerivAt.fst.snd
    exact DFunLike.congr_fun (hd.unique (hasFDerivAt_id (𝕜 := ℝ) q).snd) v
  · intro v x
    rw [eq_comm, neg_eq_iff_eq_neg]
    simpa only [src_apply, dotProduct_zero, sub_zero] using
      horizontal h hL unit v (src (launch L q).2 x) (alpha_src (launch L q) x)
  · intro v y
    rw [step, h.d_land, eq_comm]
    simpa only [dst_apply, Prod.snd_zero, dotProduct_zero, neg_zero, sub_eq_zero] using
      horizontal h hL unit v (dst y) (alpha_dst (launch L q) y)

end

/-! ## Jacobi algebra -/

section

variable {f : Phase → Phase} {d : Phase} {H : Form} {j : Ends →L[ℝ] Phase}

lemma ext_phase (d : Phase) {m n : Phase} (ha : alpha d m = alpha d n)
    (hx : m.1.2 = n.1.2) (hp : ∀ x, m.2 ⬝ᵥ plane x = n.2 ⬝ᵥ plane x) : m = n := by
  rw [alpha_apply, alpha_apply, pair, pair, hx] at ha
  refine Prod.ext (Prod.ext (sub_left_inj.mp ha) hx) ?_
  funext i
  simpa using hp (plane.symm (Pi.single i 1))

lemma alpha_both (d : Phase) (x : Side) : alpha d (both d.2 x) = 0 := by
  rw [both_apply, cmap_add, alpha_src, alpha_dst, add_zero]

lemma alpha_along (d : Phase) : alpha d along = 1 := by
  simp [alpha_apply, along, pair]

namespace Jacobi

variable (h : Jacobi f d H j)
include h

lemma alpha_step (v : Phase) : alpha d (step f d v) = alpha d v := h.unit.2 v

lemma alpha_j (v : Ends) : alpha d (j v) = alpha d v := by
  rw [alpha_apply, alpha_apply, pair, pair, h.launch]

/-- Synchronizing two end variations to obtain consecutive steps. -/
lemma glue (v w : Ends) (ha : alpha d v = alpha d w) (hx : v.2 = w.1.2) :
    step f d (j v) = j w ↔ ∀ x, H v (dst x) + H w (src d.2 x) = 0 := by
  constructor
  · intro e x
    rw [← h.right, e, h.left, neg_add_cancel]
  · intro he
    apply ext_phase d
    · rw [h.alpha_step, h.alpha_j, h.alpha_j, ha]
    · rw [h.land, h.launch]; exact hx
    · intro x
      rw [h.right, h.left, ← add_eq_zero_iff_eq_neg]
      exact he x

lemma injective_B : Injective (B d.2 H) := by
  refine (clm_inj _).mpr fun y hy => ?_
  have hj : j (dst y) = 0 := by
    apply ext_phase d
    · rw [h.alpha_j, alpha_dst, cmap_zero]
    · rw [h.launch]; rfl
    · intro x
      rw [h.left, ← B_inner, hy, inner_zero_right]
      simp
  rw [← cmap_zero j] at hj
  have : plane y = 0 := congrArg Prod.snd (h.bijective.injective hj)
  exact plane.injective (this.trans (map_zero plane).symm)

lemma fixed_iff (v : Ends) (hx : v.2 = v.1.2) :
    step f d (j v) = j v ↔ ∀ x, H v (both d.2 x) = 0 := by
  rw [h.glue v v rfl hx]
  simp only [both_apply, cmap_add]
  exact forall_congr' fun _ => by rw [add_comm]

end Jacobi

/-- Trial center variation with `alpha` one. -/
def trial (η : V 2) (x : Side) : Ends := along + both η x

lemma trial_pass (η : V 2) (x : Side) : (trial η x).2 = (trial η x).1.2 := by
  simp [trial, along, both_apply, src_apply, dst_apply]

lemma alpha_trial (d : Phase) (x : Side) : alpha d (trial d.2 x) = 1 := by
  rw [trial, cmap_add, alpha_along, alpha_both, add_zero]

lemma Jacobi.lift {n : Phase} {v : Ends}
    (h : Jacobi f d H j) (hx : n.1.2 = v.1.2)
    (hy : (step f d n).1.2 = v.2) (ha : alpha d n = alpha d v) :
    n = j v := by
  obtain ⟨w, rfl⟩ := h.bijective.surjective n
  rw [h.launch] at hx
  rw [h.land] at hy
  rw [h.alpha_j, alpha_apply, alpha_apply, pair, pair, hx] at ha
  have : w = v := Prod.ext (Prod.ext (sub_left_inj.mp ha) hx) hy
  rw [this]

lemma Sym.trial_cost (hs : Sym H) (η : V 2) (x : Side)
    (h : ∀ y, H (trial η x) (both η y) = 0) :
    H (trial η x) (trial η x) + H (both η x) (both η x) = H along along := by
  have h₁ : H along (both η x) + H (both η x) (both η x) = 0 := by
    rw [← form_add]; exact h x
  rw [Hinge.trial, cmap_add, show H (along + _) _ = 0 from h x, add_zero,
    form_add, hs (both η x) along, add_assoc, h₁, add_zero]

/-- For an invariant center tangent, the pure longitudinal Hessian
is the center bend plus a transverse cost. -/
lemma Jacobi.correction (h : Jacobi f d H j)
    (n : Phase) (hs : step f d n = n) (ha : alpha d n = 1)
    (x : Side) (hx : n.1.2 = plane x) :
    bend f d n + H (both d.2 x) (both d.2 x) = H along along := by
  have he : n.1.2 = (trial d.2 x).1.2 := by
    simp [hx, trial, along, both_apply, src_apply, dst_apply]
  have hn : n = j (trial d.2 x) :=
    h.lift he (by rw [hs, he, trial_pass]) (by rw [ha, alpha_trial])
  subst n
  rw [h.bend_j]
  exact h.sym.trial_cost _ _ ((h.fixed_iff _ (trial_pass ..)).mp hs)

lemma block_surj {A : Block} (h : Injective A) : Surjective A :=
  (LinearMap.injective_iff_surjective (f := A.toLinearMap)).mp h

/-- The Hessian restricted to matching ends is positive transversally
and negative longitudinally. -/
structure Saddle (η : V 2) (H : Form) : Prop where
  pos : ∀ x, x ≠ 0 → 0 < H (both η x) (both η x)
  neg : H along along < 0

lemma Saddle.trial {η : V 2} (h : Saddle η H) :
    ∃ x, ∀ y, H (Hinge.trial η x) (both η y) = 0 := by
  have hi : Injective (block H (both η) (both η)) := by
    refine (clm_inj _).mpr fun x hx => ?_
    by_contra hn
    have := h.pos x hn
    rw [← block_inner, hx, inner_zero_right] at this
    exact lt_irrefl _ this
  let b := (InnerProductSpace.toDual ℝ Side).symm ((H along).comp (both η))
  have hb (y) : ⟪b, y⟫ = H along (both η y) :=
    InnerProductSpace.toDual_symm_apply
  obtain ⟨x, hx⟩ := block_surj hi (-b)
  refine ⟨x, fun y => ?_⟩
  rw [Hinge.trial, form_add, ← block_inner, hx, real_inner_comm, inner_neg_left,
    hb, add_neg_cancel]

/-- A linear center, positively pointing, with strict negative bend. -/
def Center (f : Phase → Phase) (d : Phase) : Prop :=
  ∃ n, step f d n = n ∧ 0 < alpha d n ∧ bend f d n < 0

lemma Jacobi.center (h : Jacobi f d H j) (hs : Saddle d.2 H) : Center f d := by
  obtain ⟨x, hx⟩ := hs.trial
  have hf := (h.fixed_iff _ (trial_pass ..)).mpr hx
  refine ⟨_, hf, ?_, ?_⟩
  · rw [h.alpha_j, alpha_trial]; exact zero_lt_one
  · have hpos : 0 ≤ H (both d.2 x) (both d.2 x) := by
      rcases eq_or_ne x 0 with rfl | hn
      · rw [cmap_zero, cmap_zero]
      · exact (hs.pos x hn).le
    rw [h.bend_j]
    apply lt_of_le_of_lt (le_add_of_nonneg_right hpos)
    rw [h.sym.trial_cost _ _ hx]
    exact hs.neg

/-- Transverse end variation parametrized by the two positions. -/
def pairEnds (η : V 2) : (Side × Side) →L[ℝ] Ends :=
  open ContinuousLinearMap in
    (src η).comp (fst ..) + dst.comp (snd ..)

lemma pairEnds_apply (η : V 2) (x y : Side) :
    pairEnds η (x, y) = src η x + dst y := rfl

lemma alpha_pair (d : Phase) (p : Side × Side) : alpha d (pairEnds d.2 p) = 0 := by
  rcases p with ⟨x, y⟩
  rw [pairEnds_apply, cmap_add, alpha_src, alpha_dst, add_zero]

lemma pairEnds_coord (η : V 2) (p : Side × Side) :
    pairEnds η p = ((η ⬝ᵥ plane p.1, plane p.1), plane p.2) := by
  rcases p with ⟨x, y⟩
  simp [pairEnds_apply, src_apply, dst_apply]

lemma injective_pairEnds (η : V 2) : Injective (pairEnds η) := by
  intro p q h
  rw [pairEnds_coord, pairEnds_coord] at h
  exact Prod.ext (plane.injective (congrArg (fun z : Ends => z.1.2) h))
    (plane.injective (congrArg Prod.snd h))

/-- Gluing transverse variations gives a tridiagonal recurrence. -/
lemma Jacobi.glue_pair (h : Jacobi f d H j) (x y z : Side)
    (he : adj (B d.2 H) x + D d.2 H y + B d.2 H z = 0) :
    step f d (j (pairEnds d.2 (x, y))) = j (pairEnds d.2 (y, z)) := by
  apply (h.glue _ _ (by rw [alpha_pair, alpha_pair])
    (by rw [pairEnds_coord, pairEnds_coord])).mpr
  intro t
  have ht : ⟪t, _⟫ = 0 := (congrArg (inner ℝ t) he).trans (inner_zero_right t)
  rw [inner_add_right, inner_add_right, h.sym.B_adj, D_inner, B_inner] at ht
  rw [pairEnds_apply, pairEnds_apply, form_add, form_add]
  rw [add_comm (H (src d.2 y) _) (H (dst y) _)] at ht
  simpa only [add_assoc] using ht

/-- Angles for a transverse step, from its two positions. -/
lemma Jacobi.angles (h : Jacobi f d H j) (m n : Phase) (x y : Side)
    (hm : alpha d m = 0) (he : step f d m = n)
    (hx : m.1.2 = plane x) (hy : n.1.2 = plane y) :
    plane.symm m.2 = -(A d.2 H x + B d.2 H y) ∧
    plane.symm n.2 = adj (B d.2 H) x + C H y := by
  subst n
  have hmv : m = j (pairEnds d.2 (x, y)) :=
    h.lift (by rw [hx, pairEnds_coord]) (by rw [hy, pairEnds_coord]) (by rw [hm, alpha_pair])
  rw [hmv, pairEnds_apply]
  constructor
  · apply ext_inner_left ℝ
    intro t
    rw [inner_neg_right, inner_add_right, A_inner, B_inner, real_inner_comm, ← plane_dot,
      plane.apply_symm_apply, h.left, form_add]
  · apply ext_inner_left ℝ
    intro t
    rw [inner_add_right, h.sym.B_adj, C_inner, real_inner_comm, ← plane_dot,
      plane.apply_symm_apply, h.right, form_add]

end

/-! ## Assembling a bridge basis -/

lemma invertible_of_inj {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {A : E →L[ℝ] F}
    (hi : Injective A) (hd : Module.finrank ℝ E = Module.finrank ℝ F) :
    A.IsInvertible := by
  have hb : Bijective A.toLinearMap :=
    ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi⟩
  exact ⟨(LinearEquiv.ofBijective _ hb).toContinuousLinearEquiv, rfl⟩

lemma det_ne {G : Block} (h : G.IsInvertible) : G.det ≠ 0 := by
  obtain ⟨e, rfl⟩ := h
  have hz := e.toLinearEquiv.det.ne_zero
  rw [LinearEquiv.coe_det] at hz
  exact hz

lemma block_contract {G : Block} (h : ‖G‖ < 1) {x : Side} (hx : x ≠ 0) :
    ‖G x‖ < ‖x‖ :=
  lt_of_le_of_lt (G.le_opNorm x) (mul_lt_of_lt_one_left (norm_pos_iff.mpr hx) h)

section

variable {f : Phase → Phase} {d : Phase} {G E : Block}

abbrev Wings := Side × Side

/-- Linear splitting of the transverse space, with forward stable block
`G` and backward unstable block `E`. -/
structure Split (f : Phase → Phase) (d : Phase) (G E : Block)
    (a : Wings →L[ℝ] Phase) : Prop where
  inj : Injective a
  horizontal : ∀ p, alpha d (a p) = 0
  move : ∀ x y, step f d (a (x, E y)) = a (G x, y)

variable {a : Wings →L[ℝ] Phase}

lemma Split.inv_backward (h : Split f d G E a) : E.IsInvertible := by
  refine invertible_of_inj ((clm_inj _).mpr fun x hx => ?_) rfl
  have hs := h.move 0 x
  rw [hx, Prod.mk_zero_zero, cmap_zero, cmap_zero] at hs
  exact congrArg Prod.snd (h.inj (hs.symm.trans (cmap_zero a).symm))

lemma Split.inv_forward (h : Split f d G E a)
    (hi : Injective (step f d)) : G.IsInvertible := by
  refine invertible_of_inj ((clm_inj _).mpr fun x hx => ?_) rfl
  have hs := h.move x 0
  rw [hx, Prod.mk_zero_zero, cmap_zero a] at hs
  have he := hi (hs.trans (cmap_zero _).symm)
  exact congrArg Prod.fst (h.inj (he.trans (cmap_zero a).symm))

lemma bp_dim : Module.finrank ℝ BP = Module.finrank ℝ Phase := by
  have he : Module.finrank ℝ Side = Module.finrank ℝ (V 2) :=
    plane.toLinearEquiv.finrank_eq
  simp only [BP, Phase, Module.finrank_prod, he]

open ContinuousLinearMap in
private lemma complete (n : Phase) (hn : 0 < alpha d n) (hi : Injective a)
    (hh : ∀ p, alpha d (a p) = 0) :
    ∃ e : BP ≃L[ℝ] Phase, ∀ t x y, e (bp t x y) = t • n + a (x, y) := by
  let t : BP →L[ℝ] ℝ := (fst ..).comp (fst ..)
  let xy : BP →L[ℝ] Wings := ((snd ..).comp (fst ..)).prod (snd ..)
  let k := t.smulRight n + a.comp xy
  have hk : Injective k := by
    refine (clm_inj _).mpr ?_
    rintro ⟨⟨r, x⟩, y⟩ h
    change r • n + a (x, y) = 0 at h
    have hz := congrArg (alpha d) h
    rw [cmap_add, hh, add_zero, cmap_smul, cmap_zero, smul_eq_mul] at hz
    obtain rfl := (mul_eq_zero.mp hz).resolve_right hn.ne'
    rw [zero_smul, zero_add] at h
    have hxy := hi (h.trans (cmap_zero a).symm)
    have hx := congrArg Prod.fst hxy
    have hy := congrArg Prod.snd hxy
    exact Prod.ext (Prod.ext rfl hx) hy
  obtain ⟨e, he⟩ := invertible_of_inj hk bp_dim
  exact ⟨e, fun t x y => DFunLike.congr_fun he (bp t x y)⟩

lemma Split.all (h : Split f d G E a) {m : Phase}
    (hm : alpha d m = 0) : ∃ x y, a (x, y) = m := by
  obtain ⟨e, he⟩ := complete along (by rw [alpha_along]; exact zero_lt_one) h.inj h.horizontal
  obtain ⟨⟨⟨t, x⟩, y⟩, hm'⟩ := e.surjective m
  have hr : t • along + a (x, y) = m := (he t x y).symm.trans hm'
  rw [← hr, cmap_add, cmap_smul, alpha_along, h.horizontal, add_zero, smul_eq_mul, mul_one] at hm
  rw [hm, zero_smul, zero_add] at hr
  exact ⟨x, y, hr⟩

lemma contracting_blocks (hi : G.IsInvertible) (hj : E.IsInvertible)
    (hg : ‖G‖ < 1) (he : ‖E‖ < 1) : Hyperbolic (G, E.inverse) := by
  refine ⟨det_ne hi, fun _ => block_contract hg, ?_⟩
  intro x hx
  have hid := hj.self_apply_inverse x
  have hn : E.inverse x ≠ 0 := fun hn => hx (by rw [← hid, hn, cmap_zero])
  exact lt_of_eq_of_lt (congrArg norm hid.symm) (block_contract he hn)

lemma Split.basis (h : Split f d G E a) (hc : Center f d)
    (hi : G.IsInvertible) (hg : ‖G‖ < 1) (he : ‖E‖ < 1) :
    ∃ k, IsBasis f d k (G, E.inverse) := by
  have ht := contracting_blocks hi h.inv_backward hg he
  obtain ⟨n, hs, hp, hn⟩ := hc
  obtain ⟨k, hk⟩ := complete n hp h.inj h.horizontal
  have hb : k longitudinal = n :=
    (hk 1 0 0).trans (by rw [one_smul, Prod.mk_zero_zero, cmap_zero, add_zero])
  refine ⟨k, ht, fun t x y => ?_, hb.symm ▸ hp, hb.symm ▸ hn⟩
  have hm := h.move x (E.inverse y)
  rw [h.inv_backward.self_apply_inverse] at hm
  change step f d _ = _
  rw [hk, hk, cmap_add, cmap_smul, hs, hm]

end

/-! ## Basis by Riccati factorization

This part is used in the weak hinge. The factorization
`T = Z + b Z⁻¹ bᵗ` of the diagonal block `T` gives geometric
solutions (stable) and an evolution equation transverse to those
solutions (unstable).
-/

def forward (b Z : Block) : Block := -(Z.inverse * adj b)
def backward (b Z : Block) : Block := -(b * Z.inverse)

def target (b Z : Block) : Block := Z - b * forward b Z

def blocks (b Z : Block) : Block × Block := (forward b Z, (backward b Z).inverse)

/-- Strictly contractive factorization. -/
structure Factor (b Z : Block) : Prop where
  inv : Z.IsInvertible
  inv_forward : (forward b Z).IsInvertible
  inv_backward : (backward b Z).IsInvertible
  norm_forward : ‖forward b Z‖ < 1
  norm_backward : ‖backward b Z‖ < 1

/-- Removing an upper triangular coupling. -/
private lemma coboundary {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
    [FiniteDimensional ℝ R] {G E : R} (hg : ‖G‖ < 1) (he : ‖E‖ < 1) (W : R) :
    ∃ M : R, M - G * M * E = W := by
  let L : R →ₗ[ℝ] R :=
    .id - (LinearMap.mulRight ℝ E).comp (LinearMap.mulLeft ℝ G)
  suffices h : Injective L from LinearMap.injective_iff_surjective.mp h W
  refine (injective_iff_map_eq_zero _).mpr fun M h => ?_
  have heq : M = G * M * E := sub_eq_zero.mp h
  by_contra hn
  have hlt : ‖G * M * E‖ < ‖M‖ := calc
    ‖G * M * E‖ ≤ ‖G‖ * ‖M‖ * (1 : ℝ) := norm_mul_le_of_le (norm_mul_le ..) he.le
    _ < ‖M‖ := by rw [mul_one]; exact mul_lt_of_lt_one_left (norm_pos_iff.mpr hn) hg
  exact hlt.ne (congrArg norm heq.symm)

section

variable {f : Phase → Phase} {d : Phase} {H : Form} {j : Ends →L[ℝ] Phase}
variable {b Z G E : Block}

/-- `p` is an unstable coordinate (second variable): if
`y = Gx + Z⁻¹(Ep)` then the gluing condition just calls
for `z = Gy + Z⁻¹p`. -/
private lemma riccati_row (hi : Z.IsInvertible)
    (hg : G = forward b Z) (he : E = backward b Z)
    {x y z : Side} (p : Side)
    (hy : y = G x + Z.inverse (E p)) (hz : z = G y + Z.inverse p) :
    adj b x + target b Z y + b z = 0 := by
  have h : Z y = -(adj b x) + E p := by
    rw [hy, hg, cmap_add, hi.self_apply_inverse, forward, neg_apply,
      mul_apply_eq_comp, cmap_neg, hi.self_apply_inverse]
  rw [hz, cmap_add, target, ← hg, sub_apply, mul_apply_eq_comp, h,
    he, backward, neg_apply, mul_apply_eq_comp]
  abel

open ContinuousLinearMap in
private lemma Jacobi.riccati_split (h : Jacobi f d H j)
    (hb : B d.2 H = b) (hd : D d.2 H = target b Z)
    (hg : G = forward b Z) (he : E = backward b Z)
    (hi : Z.IsInvertible) (ng : ‖G‖ < 1) (ne : ‖E‖ < 1) :
    ∃ a, Split f d G E a := by
  obtain ⟨M, hM⟩ := coboundary ng ne (Z.inverse * E)
  -- For stable and unstable coordinates (s, p), the corresponding
  -- positional pair is (x, Gx+Z⁻¹p), x=s+Mp.
  let x : Wings →L[ℝ] Side := fst .. + M.comp (snd ..)
  let y := G.comp x + Z.inverse.comp (snd ..)
  let xy := x.prod y
  let a := j.comp ((pairEnds d.2).comp xy)
  have hy (s p) : y (s, p) = G (x (s, p)) + Z.inverse p := rfl
  refine ⟨a, h.bijective.injective.comp ((injective_pairEnds d.2).comp (show Injective xy from ?_)),
    ?_, ?_⟩
  · rw [clm_inj]
    rintro ⟨s, p⟩ hz
    have hx : x (s, p) = 0 := congrArg Prod.fst hz
    have hz' : y (s, p) = 0 := congrArg Prod.snd hz
    rw [hy, hx, cmap_zero, zero_add] at hz'
    have hp := hi.inverse.injective (hz'.trans (cmap_zero _).symm)
    change s + M p = 0 at hx
    rw [hp, cmap_zero, add_zero] at hx
    exact Prod.ext hx hp
  · intro p
    exact (h.alpha_j _).trans (alpha_pair d _)
  · intro s p
    have hs : y (s, E p) = x (G s, p) := by
      have hr := DFunLike.congr_fun hM p
      change M p - G (M (E p)) = Z.inverse (E p) at hr
      rw [hy, ← hr]
      change G (s + M (E p)) + _ = G s + M p
      rw [cmap_add]
      abel
    change step f d (j (pairEnds d.2 (x (s, E p), y (s, E p)))) =
      j (pairEnds d.2 (x (G s, p), y (G s, p)))
    rw [hs]
    apply h.glue_pair
    rw [hb, hd]
    exact riccati_row hi hg he p (hs.symm.trans (hy ..)) (hy ..)

lemma Jacobi.basis (h : Jacobi f d H j) (hs : Saddle d.2 H)
    (hb : B d.2 H = b) (hd : D d.2 H = target b Z) (hf : Factor b Z) :
    ∃ k, IsBasis f d k (blocks b Z) := by
  obtain ⟨_, ha⟩ := h.riccati_split hb hd rfl rfl hf.inv hf.norm_forward hf.norm_backward
  exact ha.basis (h.center hs) hf.inv_forward hf.norm_forward hf.norm_backward

end

/-! ### Robustness of the factorization -/

open Set Metric

private lemma fix_on {X : Type*} [MetricSpace X] [ProperSpace X] {F : X → X}
    {x : X} {r c : ℝ} (hr : 0 < r) (hn : 0 ≤ c) (hc : c < 1)
    (h : ∀ u ∈ closedBall x r, ∀ v ∈ closedBall x r,
      dist (F u) (F v) ≤ c * dist u v)
    (hx : dist (F x) x < (1-c) * r) :
    ∃ u ∈ closedBall x r, F u = u := by
  have hx' := mem_closedBall_self (x := x) hr.le
  have hl : LipschitzOnWith ⟨c, hn⟩ F (closedBall x r) :=
    lipschitzOnWith_iff_dist_le_mul.mpr h
  obtain ⟨u, hu, hm⟩ := (isCompact_closedBall x r).exists_isMinOn ⟨x, hx'⟩
    (continuous_dist.comp_continuousOn (hl.continuousOn.prodMk continuousOn_id))
  have hv : F u ∈ closedBall x r := calc
    dist (F u) x ≤ dist (F u) (F x) + dist (F x) x := dist_triangle ..
    _ ≤ c * dist u x + (1 - c) * r := add_le_add (h _ hu _ hx') hx.le
    _ ≤ c * r + (1 - c) * r := by
      exact add_le_add_left (mul_le_mul_of_nonneg_left hu hn) _
    _ = r := by rw [← add_mul, add_sub_cancel, one_mul]
  refine ⟨u, hu, ?_⟩
  by_contra he
  exact ((hm hv).trans (h _ hv _ hu)).not_gt
    (mul_lt_of_lt_one_left (dist_pos.mpr he) hc)

private lemma eventually_fixed {ι X : Type*} [MetricSpace X] [ProperSpace X]
    {l : Filter ι} {F : ι → X → X} {P : ι → X → Prop} {x : X} {c : ℝ}
    (hx : Tendsto (fun i => F i x) l (𝓝 x))
    (hp : ∀ᶠ w in l ×ˢ 𝓝 x, P w.1 w.2) (hn : 0 ≤ c) (hc : c < 1)
    (h : ∀ i u v, P i u → P i v → dist (F i u) (F i v) ≤ c * dist u v) :
    ∀ᶠ i in l, ∃ u, P i u ∧ F i u = u := by
  obtain ⟨s, hs, t, ht, he⟩ := mem_prod_iff.mp hp
  obtain ⟨r, hr, ht'⟩ := nhds_basis_closedBall.mem_iff.mp ht
  filter_upwards [hs, hx (ball_mem_nhds _ (mul_pos (sub_pos.mpr hc) hr))]
    with i hi hx'
  have hh u (hu : u ∈ closedBall x r) : P i u := he (a := (i, u)) ⟨hi, ht' hu⟩
  obtain ⟨u, hu, he⟩ := fix_on hr hn hc (fun u hu v hv => h i u v (hh u hu) (hh v hv)) hx'
  exact ⟨u, hh u hu, he⟩

section
variable {b Z : Block}

lemma ev_inv {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : E →L[ℝ] F} (h : A.IsInvertible) :
    ∀ᶠ B in 𝓝 A, B.IsInvertible :=
  ContinuousLinearEquiv.isOpen.mem_nhds h

variable {ι : Type*} {l : Filter ι}

lemma tendsto_inverse {f : ι → Block} (hf : Tendsto f l (𝓝 Z)) (hi : Z.IsInvertible) :
    Tendsto (fun i => (f i).inverse) l (𝓝 Z.inverse) :=
  (hi.contDiffAt_map_inverse (n := 0)).continuousAt.tendsto.comp hf

lemma tendsto_adjoint {f : ι → Block} (hf : Tendsto f l (𝓝 Z)) :
    Tendsto (fun i => adj (f i)) l (𝓝 (adj Z)) :=
  (ContinuousLinearMap.adjoint.continuous.tendsto _).comp hf

lemma tendsto_forward {f g : ι → Block}
    (hf : Tendsto f l (𝓝 b)) (hg : Tendsto g l (𝓝 Z)) (hi : Z.IsInvertible) :
    Tendsto (fun i => forward (f i) (g i)) l (𝓝 (forward b Z)) :=
  ((tendsto_inverse hg hi).mul (tendsto_adjoint hf)).neg

lemma continuous_target (b : Block) (hi : Z.IsInvertible) :
    ContinuousAt (target b) Z :=
  tendsto_id.sub (tendsto_const_nhds.mul (tendsto_forward tendsto_const_nhds tendsto_id hi))

private lemma Factor.tends (h : Factor b Z) {f g : ι → Block}
    (hf : Tendsto f l (𝓝 b)) (hg : Tendsto g l (𝓝 Z))
    {U : Set (Block × Block)} (hu : U ∈ 𝓝 (blocks b Z)) {c : ℝ}
    (hc : ‖forward b Z‖ < c) :
    ∀ᶠ i in l, Factor (f i) (g i) ∧ blocks (f i) (g i) ∈ U ∧
      ‖forward (f i) (g i)‖ < c := by
  have ha := tendsto_forward hf hg h.inv
  have hb : Tendsto (fun i => backward (f i) (g i)) l (𝓝 (backward b Z)) :=
    (hf.mul (tendsto_inverse hg h.inv)).neg
  filter_upwards [hg.eventually (ev_inv h.inv), ha.eventually (ev_inv h.inv_forward),
    hb.eventually (ev_inv h.inv_backward),
    ha.norm.eventually (gt_mem_nhds h.norm_forward),
    hb.norm.eventually (gt_mem_nhds h.norm_backward),
    ha.prodMk_nhds (tendsto_inverse hb h.inv_backward) hu, ha.norm.eventually (gt_mem_nhds hc)]
    with i h₁ h₂ h₃ h₄ h₅ h₆ h₇ using ⟨⟨h₁, h₂, h₃, h₄, h₅⟩, h₆, h₇⟩

private lemma diff_alg {R : Type*} [Ring R] {u v i j : R} (b a : R)
    (hx : i * u = 1) (hy : v * j = 1) :
    b * -(i*a) - b * -(j*a) = -(b*i) * (u-v) * -(j*a) := by
  rw [neg_mul, neg_mul_neg, mul_sub, mul_assoc b i u, hx, mul_one, sub_mul,
    mul_assoc (b*i) v, ← mul_assoc v, hy, one_mul, mul_assoc b i, mul_neg, mul_neg, neg_sub_neg]

/-- The map solving for `Z`,
`F(Z) = T - b Z⁻¹ bᵗ`, contracts near a good factorization:
the Lipschitz cost is at most a backward and a forward norm multiplied. -/
private lemma Factor.contract {u v : Block} (hu : Factor b u) (hv : Factor b v)
    (T : Block) {c : ℝ} (hc : ‖forward b v‖ < c) :
    dist (T + b * forward b u) (T + b * forward b v) ≤ c * dist u v := by
  have he : b * forward b u - b * forward b v =
      backward b u * (u - v) * forward b v := by
    exact diff_alg b (adj b) hu.inv.inverse_comp_self hv.inv.self_comp_inverse
  rw [dist_add_left, dist_eq_norm, he, dist_eq_norm, mul_comm c]
  exact norm_mul_le_of_le ((norm_mul_le_of_le hu.norm_backward.le le_rfl).trans
    (le_of_eq (one_mul _))) hc.le

/-- Riccati factors with nearby blocks persist under perturbing
the diagonal `T` and mixed block `b`. -/
lemma Factor.persist (h : Factor b Z)
    {f T : ι → Block} (hf : Tendsto f l (𝓝 b)) (ht : Tendsto T l (𝓝 (target b Z)))
    {U : Set (Block × Block)} (hu : U ∈ 𝓝 (blocks b Z)) :
    ∀ᶠ i in l, ∃ z, Factor (f i) z ∧ blocks (f i) z ∈ U ∧ T i = target (f i) z := by
  obtain ⟨c, hc, hc'⟩ := exists_between h.norm_forward
  let F i z := T i + f i * forward (f i) z
  have hF : Tendsto (fun i => F i Z) l (𝓝 Z) := by
    have he : target b Z + b * forward b Z = Z := sub_add_cancel ..
    simpa only [he] using ht.add (hf.mul (tendsto_forward hf tendsto_const_nhds h.inv))
  let P i z := Factor (f i) z ∧ blocks (f i) z ∈ U ∧ ‖forward (f i) z‖ < c
  have hp : ∀ᶠ w in l ×ˢ 𝓝 Z, P w.1 w.2 :=
    h.tends (hf.comp tendsto_fst) tendsto_snd hu hc
  filter_upwards [eventually_fixed hF hp ((norm_nonneg _).trans hc.le) hc'
    (fun i u v hu hv => hu.1.contract hv.1 _ hv.2.2)] with i hi
  obtain ⟨z, hP, he⟩ := hi
  exact ⟨z, hP.1, hP.2.1, eq_sub_of_add_eq he⟩

end

/-! ## Openness of Hessian inequalities -/

/-- `T` is strictly larger than `c•I` in quadratic forms. -/
def Larger (T : Block) (c : ℝ) : Prop := ∀ x, ‖x‖ = 1 → c < ⟪x, T x⟫

lemma Larger.lt {T : Block} {c : ℝ} (h : Larger T c) {x : Side} (hx : x ≠ 0) :
    c * ‖x‖ ^ 2 < ⟪x, T x⟫ := by
  have hp := norm_pos_iff.mpr hx
  have hi := h (‖x‖⁻¹ • x) (norm_smul_inv_norm (𝕜 := ℝ) hx)
  rw [cmap_smul, real_inner_smul_left, real_inner_smul_right,
    ← mul_assoc, ← sq, inv_pow, lt_inv_mul_iff₀ (sq_pos_of_pos hp)] at hi
  rwa [mul_comm]

lemma Larger.eventually {T : Block} {c : ℝ} (h : Larger T c) :
    ∀ᶠ A in 𝓝 T, Larger A c := by
  have ho : IsOpen {p : Block × Side | c < ⟪p.2, p.1 p.2⟫} :=
    isOpen_lt continuous_const (continuous_snd.inner (continuous_fst.clm_apply continuous_snd))
  obtain ⟨u, v, hu, _, ht, hv, huv⟩ := generalized_tube_lemma
    (isCompact_singleton (x := T)) (isCompact_sphere 0 1) ho (by
      rintro ⟨A, x⟩ ⟨(rfl : A = T), hx⟩
      exact h x (mem_sphere_zero_iff_norm.mp hx))
  filter_upwards [hu.mem_nhds (ht (mem_singleton _))] with A hA
  exact fun x hx => huv (a := (A, x)) ⟨hA, hv (mem_sphere_zero_iff_norm.mpr hx)⟩

lemma inner_bound (T : Block) (x : Side) : ⟪x, T x⟫ ≤ ‖T‖ * ‖x‖ ^ 2 := by
  rw [sq, mul_left_comm]
  exact (real_inner_le_norm ..).trans (mul_le_mul_of_nonneg_left (T.le_opNorm x) (norm_nonneg x))

lemma Larger.lt_norm {T : Block} {c : ℝ} (h : Larger T c) : c < ‖T‖ := by
  obtain ⟨x, hx⟩ := exists_ne (0 : Side)
  exact lt_of_mul_lt_mul_right (lt_of_lt_of_le (h.lt hx) (inner_bound ..)) (sq_nonneg _)

lemma continuous_along : Continuous (fun H : Form => H along along) :=
  (continuous_id.clm_apply continuous_const).clm_apply continuous_const

section

variable {ι : Type*} {l : Filter ι} {H : Form} {η : V 2}
  {F : ι → Form} {p : ι → V 2}

lemma tendsto_B (hp : Tendsto p l (𝓝 η)) (hf : Tendsto F l (𝓝 H)) :
    Tendsto (fun i => B (p i) (F i)) l (𝓝 (B η H)) := by
  have h := (continuous_B.tendsto (η, H)).comp (hp.prodMk_nhds hf)
  exact h

lemma tendsto_D (hp : Tendsto p l (𝓝 η)) (hf : Tendsto F l (𝓝 H)) :
    Tendsto (fun i => D (p i) (F i)) l (𝓝 (D η H)) := by
  have h := (continuous_D.tendsto (η, H)).comp (hp.prodMk_nhds hf)
  exact h

lemma tendsto_along (hf : Tendsto F l (𝓝 H)) :
    Tendsto (fun i => F i along along) l (𝓝 (H along along)) :=
  (continuous_along.tendsto _).comp hf

lemma Strong.larger {Λ P : ℝ} (h : Strong Λ P H) : Larger (D 0 H) 2 := h.diag

lemma Strong.eventually {Λ P : ℝ} (h : Strong Λ P H) (hf : Tendsto F l (𝓝 H)) :
    ∀ᶠ i in l, Strong Λ P (F i) := by
  have hd := tendsto_D (tendsto_const_nhds (x := 0)) hf
  have hb := tendsto_B (tendsto_const_nhds (x := 0)) hf
  have ha := tendsto_along hf
  filter_upwards [hd.eventually h.larger.eventually, hb.norm.eventually (gt_mem_nhds h.tiny),
    ha.eventually_lt (hd.norm.const_mul _) h.axial] with i hi hi' hi''
  exact ⟨hi, hi', hi''⟩

def transverse (η : V 2) (H : Form) := block H (both η) (both η)

lemma saddle_iff :
    Saddle η H ↔ Larger (transverse η H) 0 ∧ H along along < 0 := by
  constructor
  · intro h
    refine ⟨fun x hx => ?_, h.neg⟩
    rw [transverse, block_inner]
    exact h.pos _ (fun e => by rw [e, norm_zero] at hx; exact zero_ne_one hx)
  · rintro ⟨hb, ha⟩
    refine ⟨fun x hx => ?_, ha⟩
    have h := hb.lt hx
    rwa [transverse, block_inner, zero_mul] at h

lemma continuous_transverse :
    Continuous (fun x : V 2 × Form => transverse x.1 x.2) :=
  continuous_block continuous_snd (continuous_both.comp continuous_fst)
    (continuous_both.comp continuous_fst)

lemma Saddle.eventually (h : Saddle η H) (hp : Tendsto p l (𝓝 η))
    (hf : Tendsto F l (𝓝 H)) :
    ∀ᶠ i in l, Saddle (p i) (F i) := by
  have ht := (continuous_transverse.tendsto (η, H)).comp (hp.prodMk_nhds hf)
  filter_upwards [ht.eventually (saddle_iff.mp h).1.eventually,
    (tendsto_along hf).eventually (gt_mem_nhds h.neg)] with i hi hi'
  exact saddle_iff.mpr ⟨hi, hi'⟩

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Hinge
