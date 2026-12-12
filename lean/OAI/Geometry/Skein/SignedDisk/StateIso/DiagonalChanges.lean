import OAI.Geometry.Skein.SignedDisk.StateIso.CylinderChart

/-!
Diagonal changes of space and time coordinates preserve regularity of the projected slices.
-/

/-! Sharpness in fibres transports under diagonal changes of coordinates, even nonlinear in x. -/

namespace OAI.Geometry.Skein.SignedDisk.StateIso

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Function Filter
open scoped _root_.Topology _root_.Manifold
open Skein TangleCategory
open _root_.OAI.Geometry.Skein.FramedFamily hiding ModelSpace
open Projection

abbrev framedLink (B : TangleCategory.Frame TangleSpace) : FramedCurve :=
  ⟨TangleCategory.support B, fun x => Projection.planeEquiv.symm.toContinuousLinearMap ∘L B x⟩

def SharpProjection (B : TangleCategory.Frame TangleSpace) : Prop := ∀ x, (framedLink B).GenericAt x

variable {B C : TangleCategory.Frame TangleSpace} {e : Diffeo TangleSpace TangleSpace}
variable {x : ℝ}

lemma sharp_off_support (h : ∀ q, (x, q) ∉ TangleCategory.support B) : (framedLink B).GenericAt x :=
  ⟨fun p m => (h p m).elim, fun p _ m => (h p m).elim⟩

structure Diagonal (e : Diffeo TangleSpace TangleSpace) (f : ℝ → ℝ) (t : ℝ) : Prop where
  map_eq (x q) : e (x, q) = (f x, t • q)
  scale_ne_zero : t ≠ 0

variable {f : ℝ → ℝ} {t : ℝ}

namespace Diagonal
variable (h : Diagonal e f t)
include h

lemma injective : Injective f := by
  intro x y eq
  apply congrArg Prod.fst (a₂ := (y, 0)) (a₁ := (x, (0 : TransversePlane)))
  apply e.injective
  change e _ = e _
  rw [h.map_eq, h.map_eq, eq]

lemma onto : Surjective f := by
  intro x
  obtain ⟨⟨y, q⟩, w⟩ : ∃ v, e v = (x, 0) := e.surjective _
  rw [h.map_eq] at w
  exact ⟨y, congrArg Prod.fst w⟩

lemma symm : Diagonal e.symm (invFun f) (t⁻¹) := by
  refine ⟨fun x q => ?_, inv_ne_zero h.scale_ne_zero⟩
  apply e.injective
  change e _ = e _
  rw [e.apply_symm_apply, h.map_eq, rightInverse_invFun h.onto x, smul_inv_smul₀ h.scale_ne_zero]

lemma diff : Differentiable ℝ f := by
  have de : Differentiable ℝ (e : Projection.Space → Projection.Space) := fun v =>
    ((smoothAt_self_iff TangleSpace.atlas.dim TangleSpace.atlas.dim _ _).mp
      (localDiffeoAt_diffeo e v).smoothAt).self_of_nhds.differentiableAt (by simp)
  have ed : f = fun x => (e (x,0)).1 := funext fun x => by rw [h.map_eq]
  rw [ed]
  exact (de.comp (differentiable_id.prodMk (differentiable_const 0))).fst

omit h in
def jet (r t : ℝ) : Projection.Space →L[ℝ] Projection.Space :=
  (r • ContinuousLinearMap.fst ℝ ℝ TransversePlane).prod
    (t • ContinuousLinearMap.snd ℝ ℝ TransversePlane)

omit h in
lemma run (r t : ℝ) (v : Projection.Space) : jet r t v = (r*v.1, t*v.2.1, t*v.2.2) := rfl

lemma has (x q) :
    HasFDerivAt (e : Projection.Space → Projection.Space) (jet (deriv f x) t) (x, q) := by
  rw [show (e : Projection.Space → Projection.Space) = (fun v => ((f ∘ Prod.fst) v, t • v.2)) from
    funext fun v => h.map_eq v.1 v.2]
  exact ((h.diff x).hasDerivAt.comp_hasFDerivAt _ hasFDerivAt_fst).prodMk
    (hasFDerivAt_snd.const_smul t)

lemma djet (x q) : derivAt TangleSpace TangleSpace e (x, q) = jet (deriv f x) t :=
  (d_self TangleSpace.atlas.dim TangleSpace.atlas.dim _ _).trans (h.has x q).fderiv

lemma ratio (x) : deriv f x ≠ 0 := by
  have k := (localDiffeoAt_diffeo e (x, 0)).bij.1
  rw [h.djet] at k
  intro n
  rw [n] at k
  change Injective (jet 0 t) at k
  exact one_ne_zero (α := ℝ) (congrArg Prod.fst (show (1, 0) = ((0, 0) : Projection.Space) from
    k (by rw [run,run,zero_mul,zero_mul])))

end Diagonal

open Diagonal

private lemma vx_jet (e : Projection.Space →L[ℝ] TransversePlane) (r t : ℝ) :
    vx (e ∘L jet r t) = (t*t)*vx e := by
  have p : jet r t e₂ = t • e₂ := by ext <;> simp [run,e₂]
  have q : jet r t e₃ = t • e₃ := by ext <;> simp [run,e₃]
  simp [vx, p, q, det]; ring

private lemma vy_jet (e : Projection.Space →L[ℝ] TransversePlane) (r t : ℝ) :
    vy (e ∘L jet r t) = (t*r)*vy e := by
  have p : jet r t e₁ = r • e₁ := by ext <;> simp [run,e₁]
  have q : jet r t e₃ = t • e₃ := by ext <;> simp [run,e₃]
  simp [vy, p, q, det]; ring

private lemma vz_jet (e : Projection.Space →L[ℝ] TransversePlane) (r t : ℝ) :
    vz (e ∘L jet r t) = (r*t)*vz e := by
  have p : jet r t e₁ = r • e₁ := by ext <;> simp [run,e₁]
  have q : jet r t e₂ = t • e₂ := by ext <;> simp [run,e₂]
  simp [vz, p, q, det]; ring

private lemma offset_jet (e : Projection.Space →L[ℝ] TransversePlane) (r t : ℝ) :
    jet r t (tangent (e ∘L jet r t)) = (r*t*t) • tangent e := by
  ext <;> simp [run, tangent, vx_jet, vy_jet, vz_jet] <;> ring

def DiagramGerm (e : Diffeo TangleSpace TangleSpace) (B C : TangleCategory.Frame TangleSpace)
    (x : ℝ) :
    Prop :=
  ∀ᶠ y in 𝓝 x, ∀ q, pullFrame TangleSpace e C (y, q) = B (y, q)

namespace DiagramGerm
variable (p : DiagramGerm e B C x) (h : Diagonal e f t)
include p h

lemma symm : DiagramGerm e.symm C B (f x) := by
  have ct := h.symm.diff.continuous.tendsto (f x)
  rw [leftInverse_invFun h.injective x] at ct
  refine (ct.eventually p).mono fun y eq q => ?_
  apply ((localDiffeoAt_diffeo e.symm (y, q)).pullFrame_inverse
    (.of_forall (p := fun z => (e ∘ e.symm) z = z) (fun z => e.apply_symm_apply z))).mpr
  rw [h.symm.map_eq]
  exact eq _

lemma mem {q : TransversePlane} :
    q ∈ (framedLink B).fiber x ↔ t • q ∈ (framedLink C).fiber (f x) := by
  change (x, q) ∈ TangleCategory.support B ↔ (f x, t • q) ∈ TangleCategory.support C
  rw [← h.map_eq]
  exact (localDiffeoAt_diffeo e _).same (mem_of_mem_nhds p _)

lemma fr (q) :
    (framedLink B).conormal (x, q) =
      (framedLink C).conormal (f x, t • q) ∘L jet (deriv f x) t := by
  change Projection.planeEquiv.symm.toContinuousLinearMap ∘L B (x, q) = _
  rw [← mem_of_mem_nhds p q, pullFrame_eq, h.djet, h.map_eq]
  rfl

lemma x_eq (q) :
    vx ((framedLink B).conormal (x, q)) =
      (t*t)*vx ((framedLink C).conormal (f x, t • q)) := by
  rw [p.fr h, vx_jet]

lemma breaks {q} (k : (framedLink C).simpleFold (f x, t • q)) :
    (framedLink B).simpleFold (x, q) := by
  rw [← h.map_eq] at k
  obtain ⟨m, d, l, a⟩ := k
  have n := (d.hasFDerivAt.comp _ (h.has x q)).const_mul (t*t)
  have g : ∀ᶠ y in 𝓝 x, DiagramGerm e B C y := eventually_eventually_nhds.mpr p
  refine ⟨_, n.differentiableAt, ?_, ?_⟩
  · filter_upwards [continuousAt_fst.eventually g,
      (h.has x q).continuousAt.eventually l] with ⟨y, z⟩ r s i
    change DiagramGerm e B C y at r
    change _ * m (e (y, z)) = _
    rw [h.map_eq] at s ⊢
    rw [r.x_eq h, s ((r.mem h).mp i)]
  rw [n.fderiv, p.fr h]
  change (t*t)*fderiv ℝ m (e (x, q)) (jet _ _ (tangent (_ ∘L jet _ _))) ≠ 0
  rw [offset_jet, map_smul, smul_eq_mul, ← h.map_eq]
  apply mul_ne_zero (mul_ne_zero h.scale_ne_zero h.scale_ne_zero)
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (h.ratio x) h.scale_ne_zero) h.scale_ne_zero) a

lemma slope (q) :
    (framedLink B).slope (x, q) =
      (t*deriv f x/(t*t))*(framedLink C).slope (f x, t • q) := by
  unfold FramedCurve.slope
  rw [p.fr h, vx_jet, vy_jet, mul_div_mul_comm]

lemma sharp (k : (framedLink C).GenericAt (f x)) : (framedLink B).GenericAt x := by
  have inj : Injective (fun q : TransversePlane => t • q) :=
    LeftInverse.injective (g := fun q => t⁻¹ • q) fun q => inv_smul_smul₀ h.scale_ne_zero q
  have y {a b : TransversePlane} (w : a.1 = b.1) : (t • a).1 = (t • b).1 := congrArg (t * ·) w
  have nz := mul_ne_zero h.scale_ne_zero (h.ratio x)
  have nz' := mul_ne_zero h.scale_ne_zero h.scale_ne_zero
  constructor
  · intro a m z
    rw [p.x_eq h, mul_eq_zero, or_iff_right nz'] at z
    obtain ⟨i, d, t, c⟩ := k.fold _ ((p.mem h).mp m) z
    refine ⟨?_, p.breaks h d, fun _ n ne => ?_,
      fun _ n _ n' g => inj (c ((p.mem h).mp n) ((p.mem h).mp n') (y g))⟩
    · rw [p.fr h, vy_jet]
      exact mul_ne_zero nz i
    rw [p.x_eq h]
    exact mul_ne_zero nz' (t _ ((p.mem h).mp n) (inj.ne ne))
  intro a b m n d w
  obtain ⟨g, c⟩ := k.crossing _ _ ((p.mem h).mp m) ((p.mem h).mp n) (inj.ne d) (y w)
  rw [p.slope h, p.slope h]
  refine ⟨mt (mul_left_cancel₀ (div_ne_zero nz nz')) g, ?_⟩
  intro _ i j l _ o r z
  exact c _ ((p.mem h).mp i) (inj.ne j) (inj.ne l)
    _ ((p.mem h).mp o) (inj.ne r) (y z)

lemma sharp_iff : (framedLink B).GenericAt x ↔ (framedLink C).GenericAt (f x) :=
  ⟨fun k => (p.symm h).sharp h.symm (by rw [leftInverse_invFun h.injective x]; exact k),
   p.sharp h⟩

end DiagramGerm

lemma Diagonal.sharpProjection (h : Diagonal e f t) (k : pullFrame TangleSpace e C = B) :
    SharpProjection B ↔ SharpProjection C := by
  have p (x) : DiagramGerm e B C x := .of_forall fun _ _ => congrFun k _
  rw [SharpProjection, SharpProjection, h.onto.forall (p := (framedLink C).GenericAt)]
  exact forall_congr' fun x => (p x).sharp_iff h

end

end OAI.Geometry.Skein.SignedDisk.StateIso
