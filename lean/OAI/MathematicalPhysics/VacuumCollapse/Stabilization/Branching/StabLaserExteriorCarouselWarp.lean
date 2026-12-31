module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Wedge.StabPlayTailTangent
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Lilt
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Operator.Prod
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching

open scoped Names

open_stabilization_methods

/-!
# Eulerian estimates via a moving chart

`Warped` is a local test on fields and their variations in moving, possibly anisotropically
rescaled coordinates. Fields and changes of coordinates run over parameter families. We
organize first variations using `TJetAt`, genuine smooth paths through first order. Eulerian
variations (at fixed coordinates) enter via `Warp.linear_iff`.

Given local chart hypotheses `Warp`, differentiating a field costs one inverse scale, including
for its variation (`Warp.fderiv`). Returning a variation itself to fixed coordinates also
costs one inverse scale (`Warp.unfollow`). Estimates for the unscaled field jets have the
expected order-dependent cost.

No global compatibility hypotheses are needed. Nor, in these results, do we need to assume joint
regularity of the field in the original coordinates: we can descend it from the test.

## Setup

`Ride`: without distinguishing parameters. We ask for derivative control and an estimate for
the inverse Jacobian as a function on the moving chart domain. This estimate avoids accumulating
extra cost for repeated derivatives or for taking variations. Regular charts satisfy it, as do
anisotropic linear rescalings, and it propagates under composition.

`Warp`: with parameters, for use with the field criteria.

## Lenses

A `Lens` is a test chart for estimates at a point in the reference spacetime. On the band
it zooms according to the anisotropic sector scaling; on the flat it is a trivial chart.
`B.Uses` indexes these tests; `Board.Sound.uses` and `Board.sound_of_uses` give the combined
flat/band characterization.

`Lens.ride` additionally moves the lens according to a `Lilt` and its variation, to test
a field near the corresponding point in current spacetime.
`Board.Motion.warp_tangent` supports the moving part; the complete `Warp` results for
these lenses are given with the geometry.

-/

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped SmoothBranching.Ultra.Grow

section
namespace Stab.Laser.Exterior
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Exterior

open Filter Topology SmoothBranching.Ultra SmoothBranching.Wedge
open scoped ContDiff SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable {X E P : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {β : Budget} {w a c : Hy ℝ}

attribute [local irreducible] AllJetAt

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Wedge.TJetAt.at_vector {f : Hy (ℝ → X → P →L[ℝ] E)} {x : Hy X}
    (hf : TJetAt β w a f x) (v : P) : TJetAt β w a (fun s y => f s y v) x :=
  hf.map (.apply ℝ E v)

lemma all_cd {f : Hy (X → E)} {x : Hy X} (h : AllJetAt β a f x) (k : ℕ) :
    Ev (ContDiffAt ℝ k f x) := by unfold AllJetAt at h; exact (h k).cd

/-! ## Charts -/

structure Ride (β : Budget) (w c : Hy ℝ) (Y : Hy (ℝ → X → X)) (x : Hy X) : Prop where
  one : 1 ≲[β] c
  centered : TJetAt β w 1 (fun s y => Y s y - Y 0 x) x
  inverse : ∃ L : Hy (ℝ → X → (X →L[ℝ] X)), TJetAt β w c L x ∧
    Ev (∀ᶠ q in 𝓝 ((0:ℝ), x), (fderiv ℝ (Y q.1) q.2).comp (L q.1 q.2) = .id ℝ X)

namespace Ride

open Function
variable {Y : Hy (ℝ → X → X)} {x : Hy X}

lemma mono_budget {β' : Budget} (h : Ride β w c Y x) (le : β ≤ β') :
    Ride β' w c Y x :=
  let ⟨L, hL, hL'⟩ := h.inverse
  ⟨h.one.mono le, h.centered.mono_budget le, L, hL.mono_budget le, hL'⟩

lemma mono {c' : Hy ℝ} (h : Ride β w c Y x) (hc : c ≲[β] c') : Ride β w c' Y x :=
  let ⟨L, hL, hL'⟩ := h.inverse
  ⟨h.one.trans hc, h.centered, L, hL.mono hc, hL'⟩

lemma congr_point {z : Hy X} (h : Ride β w c Y x) (he : Ev (x = z)) :
    Ride β w c Y z := by
  obtain ⟨L, hL, hL'⟩ := h.inverse
  refine ⟨h.one, (h.centered.congr_point he).congr ?_, L, hL.congr_point he, ?_⟩
  · filter_upwards [he] with i e; rw [e]
  filter_upwards [he, hL'] with i e g; rwa [← e]

lemma cd (h : Ride β w c Y x) (k : ℕ) : Ev (ContDiffAt ℝ k (uncurry Y) (0, x)) := by
  filter_upwards [h.centered.cd k] with i hc
  simpa only [uncurry, sub_add_cancel] using! hc.add (contDiffAt_const (c := Y 0 x))

lemma speed (h : Ride β w c Y x) : AllJetAt β w (delta Y) x := by
  refine (h.centered.tan.mono (by ugrow [])).congr (.of_forall (.of_forall fun y => ?_))
  exact (deriv_sub_const ..).symm

lemma ediff {f : Hy (ℝ → X → E)}
    (h : Ev (ContDiffAt ℝ ((1:ℕ):ℕ∞ω) (uncurry f) (0, x))) :
    Ev (∀ᶠ q in 𝓝 ((0:ℝ), x), DifferentiableAt ℝ (f q.1) q.2) := by
  filter_upwards [h] with i hi
  filter_upwards [hi.eventually (by decide)] with q hq
  exact (hq.differentiableAt (by decide)).comp (f := fun y => (q.1, y)) q.2
    ((differentiableAt_const _).prodMk differentiableAt_id)

lemma comp {Z : Hy (ℝ → X → X)} {c' : Hy ℝ}
    (g : Ride β w c' Z (Y 0 x)) (h : Ride β w c Y x) :
    Ride β w (c*c') (fun s => Z s ∘ Y s) x := by
  obtain ⟨L, hL, hL'⟩ := h.inverse
  obtain ⟨M, hM, hM'⟩ := g.inverse
  refine ⟨by simpa only [one_mul] using h.one.mul g.one, g.centered.comp_centered h.centered,
    _, hL.bilinear (.compL ..) (hM.comp_centered h.centered), ?_⟩
  filter_upwards [hL', hM', ediff (h.cd 1), ediff (g.cd 1), h.cd 0] with i hL hM d e u
  filter_upwards [hL, d, (continuousAt_fst.prodMk u.continuousAt).eventually (hM.and e)]
    with q hL d q'
  simp only [uncurry] at q'
  rw [fderiv_comp _ q'.2 d, ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_assoc,
    ← ContinuousLinearMap.comp_assoc (fderiv ℝ (Y q.1) q.2), hL, ContinuousLinearMap.id_comp]
  exact q'.1

section
variable [FiniteDimensional ℝ X]

/-! Descend smoothness through a chart. -/

omit [FiniteDimensional ℝ X] in
lemma surj (h : Ride β w c Y x) : Ev (Surjective (fderiv ℝ (Y 0) x)) := by
  obtain ⟨L, -, hi⟩ := h.inverse
  filter_upwards [hi] with i e
  exact fun y => ⟨L 0 x y, DFunLike.congr_fun e.self_of_nhds y⟩

lemma descend {j : ℕ∞ω} {g : X → X} {y : X} {f : X → E} (hj : j ≠ 0)
    (hc : ContDiffAt ℝ j g y) (hs : Surjective (fderiv ℝ g y))
    (hf : ContDiffAt ℝ j (f ∘ g) y) :
    ContDiffAt ℝ j f (g y) := by
  let L := (LinearEquiv.ofBijective (fderiv ℝ g y).toLinearMap
    ⟨LinearMap.injective_iff_surjective.mpr hs, hs⟩).toContinuousLinearEquiv
  have hd : HasFDerivAt g (↑L : X →L[ℝ] X) y := (hc.differentiableAt hj).hasFDerivAt
  rw [← hc.localInverse_apply_image hd hj] at hf
  refine (hf.comp (g y) (hc.to_localInverse hd hj)).congr_of_eventuallyEq ?_
  exact ((hc.hasStrictFDerivAt' hd hj).eventually_right_inverse).mono fun _ hz => congrArg f hz.symm

lemma descend_base {f : Hy (X → E)} (h : Ride β w c Y x)
    (hf : ∀ k : ℕ, Ev (ContDiffAt ℝ k (f ∘ Y 0) x)) (k : ℕ) :
    Ev (ContDiffAt ℝ k f (Y 0 x)) := by
  filter_upwards [hf (k+1), h.cd (k+1), h.surj] with i hf hc hs
  exact (descend (by simp) (hc.comp x (contDiffAt_const.prodMk contDiffAt_id)) hs hf).of_le
    (Nat.cast_le.mpr k.le_succ)

lemma descended {f : Hy (ℝ → X → E)} (h : Ride β w c Y x)
    (hf : TJetAt β w a (fun s => f s ∘ Y s) x) (k : ℕ) :
    Ev (ContDiffAt ℝ k (uncurry f) (0, Y 0 x)) := by
  filter_upwards [hf.cd (k+1), h.cd (k+1), h.surj] with i hf hc hs
  refine (descend (f := uncurry f) (by simp) (contDiffAt_fst.prodMk hc) ?_ hf).of_le
    (Nat.cast_le.mpr k.le_succ)
  have hd := (hc.differentiableAt (by simp)).hasFDerivAt
  rw [(hasFDerivAt_fst.prodMk hd).fderiv]
  rintro ⟨r, u⟩
  let M := fderiv ℝ (uncurry Y) (0, x)
  have h0 : HasFDerivAt (Y 0) (M.comp _) x :=
    hd.comp x ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _))
  obtain ⟨v, hv⟩ := hs (u - M (r, 0))
  rw [h0.fderiv] at hv
  change M (0, v) = _ at hv
  refine ⟨(r, v), Prod.ext rfl ?_⟩
  change M (r, v) = u
  rw [show (r, v) = (0, v)+(r, 0) by simp, map_add, hv, sub_add_cancel]

protected lemma fderiv {f : Hy (ℝ → X → E)} (h : Ride β w c Y x)
    (hf : TJetAt β w a (fun s => f s ∘ Y s) x) :
    TJetAt β w (a*c) (fun s => fderiv ℝ (f s) ∘ Y s) x := by
  obtain ⟨L, hL, hL'⟩ := h.inverse
  refine (hf.fderiv.bilinear (.compL ..) hL).congr ?_
  filter_upwards [hL', ediff (h.cd 1), ediff (h.descended hf 1), h.cd 0] with i hinv d e u
  filter_upwards [hinv, d, (continuousAt_fst.prodMk u.continuousAt).eventually e] with q hinv d e
  simp only [uncurry] at e
  simp only [uncurry, comp_apply, fderiv_comp _ e d, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.comp_assoc, hinv, ContinuousLinearMap.comp_id]

lemma base_fderiv {f : Hy (X → E)} (h : Ride β w c Y x)
    (hf : AllJetAt β a (f ∘ Y 0) x) :
    AllJetAt β (a*c) (fderiv ℝ f ∘ Y 0) x := by
  obtain ⟨L, hL, hL'⟩ := h.inverse
  refine (hf.fderiv.bilinear (.compL ..) hL.base).congr ?_
  filter_upwards [hL', ediff (h.cd 1), h.cd 0,
    h.descend_base (all_cd hf) 1] with i hinv d u e
  have g : Tendsto (Y 0) (𝓝 x) (𝓝 (Y 0 x)) :=
    u.continuousAt.tendsto.comp (tendsto_const_nhds.prodMk_nhds tendsto_id)
  filter_upwards [(tendsto_const_nhds.prodMk_nhds tendsto_id).eventually (hinv.and d),
    g.eventually (e.eventually (by decide))] with q hq e
  simp only [id_eq] at hq
  rw [fderiv_comp _ (e.differentiableAt (by decide)) hq.2, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.comp_assoc, hq.1, ContinuousLinearMap.comp_id]
  rfl

lemma raw_base {f : Hy (X → E)} (h : Ride β w c Y x)
    (hf : AllJetAt β a (f ∘ Y 0) x) (k : ℕ) :
    JetAt β k (a*c^k) f (Y 0 x) := by
  induction k generalizing E a with
  | zero =>
    simp only [pow_zero, mul_one]
    refine .of_order_zero ?_ hf.val
    simpa using h.descend_base (all_cd hf) 0
  | succ k ih =>
    simp only [pow_succ', ← mul_assoc]
    refine (ih (h.base_fderiv hf)).of_hasFDerivAt (hf.val.trans ?_) ?_
    · have hk := h.one.pow k; simp only [one_pow] at hk
      ugrow [h.one, hk]
    filter_upwards [h.descend_base (all_cd hf) 1] with i hi
    exact (hi.eventually (by decide)).mono fun _ hy => (hy.differentiableAt (by decide)).hasFDerivAt

lemma unfollow {f : Hy (ℝ → X → E)} (h : Ride β w c Y x)
    (hf : TJetAt β w a (fun s => f s ∘ Y s) x) :
    AllJetAt β (w*a*c) (delta f ∘ Y 0) x := by
  refine ((hf.tan.mono (by ugrow [h.one])).sub
    (((h.fderiv hf).base.clm_apply h.speed).mono (by ugrow []))).congr ?_
  filter_upwards [h.cd 1, h.descended hf 1] with i d e
  have t : Tendsto (fun y => ((0:ℝ), y)) (𝓝 x) _ :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [t.eventually (d.eventually (by decide)),
    t.eventually ((continuousAt_fst.prodMk d.continuousAt).eventually (e.eventually (by decide)))]
    with y d e
  exact eq_sub_of_add_eq (delta_apply (e.differentiableAt (by decide))
    (hasDerivAt_delta (d.differentiableAt (by decide))).differentiableAt).deriv.symm

end

lemma regular [CompleteSpace X] {L : Hy (X →L[ℝ] X)}
    (h : TJetAt β w 1 (fun s y => Y s y - Y 0 x) x)
    (hL : ‖L‖ ≲[β] 1) (hi : Ev ((fderiv ℝ (Y 0) x).comp L = .id ℝ X)) :
    Ride β w 1 Y x := by
  have hc : TJetAt β w 1 (fun _ (_ : X) => L) x := .const hL
  have hd : TJetAt β w 1 (fun s => fderiv ℝ (Y s)) x :=
    h.fderiv.congr (.of_forall (.of_forall fun q => (fderiv_sub_const ..).symm))
  have hj := (hd.mul hc).mono (b := 1) (by ugrow [])
  have hn : Near (𝓝 1) (fderiv ℝ (Y 0) x * L) :=
    (Near.const _).congr (hi.mono fun h => h.symm)
  refine ⟨.refl _, h, _, (hc.mul (hj.smooth (contDiffAt_ringInverse ℝ 1) hn)).mono
    (by ugrow []), ?_⟩
  filter_upwards [hj.ev (p := IsUnit) hn (Units.isOpen.mem_nhds isUnit_one)] with i hi
  filter_upwards [hi] with q hq
  change fderiv ℝ (Y q.1) q.2 * (L * Ring.inverse _) = 1
  rw [← mul_assoc, Ring.mul_inverse_cancel _ hq]

lemma of_inverse [FiniteDimensional ℝ X] {Z : Hy (X → X)}
    (h : TJetAt β w 1 (fun s y => Y s y - Y 0 x) x)
    (hz : AllJetAt β 1 (fun y => Z y - Z (Y 0 x)) (Y 0 x))
    (hi : Ev (Z ∘ Y 0 =ᶠ[𝓝 x] id)) :
    Ride β w 1 Y x := by
  refine regular h (L := fderiv ℝ Z (Y 0 x))
    (by simpa only [fderiv_sub_const] using hz.fderiv.val) ?_
  filter_upwards [hi, all_cd h.base 1, all_cd hz 1] with i hi hc hd
  have h1 : DifferentiableAt ℝ (Y 0) x := by
    simpa using (hc.differentiableAt (by decide)).add_const (Y 0 x)
  have h2 : DifferentiableAt ℝ Z (Y 0 x) := by
    simpa using (hd.differentiableAt (by decide)).add_const (Z (Y 0 x))
  have e := hi.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ h2 h1, fderiv_id] at e
  have he : LeftInverse (fderiv ℝ Z (Y 0 x)) (fderiv ℝ (Y 0) x) := DFunLike.congr_fun e
  have hs : Surjective (fderiv ℝ (Y 0) x) :=
    (fderiv ℝ (Y 0) x).toLinearMap.injective_iff_surjective.mp he.injective
  exact ContinuousLinearMap.ext (he.rightInverse_of_surjective hs)

lemma centered_id : AllJetAt β 1 (fun y => y - x) x := by
  simpa only [sub_eq_add_neg, add_comm] using AllJetAt.comp_add_left (-x) (f := fun y => y)
    (.id (by simp only [neg_add_cancel, norm_zero]; exact .zero))

lemma affine {L M : Hy (X →L[ℝ] X)} (v : Hy X)
    (hL : ‖L‖ ≲[β] 1) (hM : ‖M‖ ≲[β] c) (hi : Ev (L.comp M = .id ℝ X))
    (hc : 1 ≲[β] c) :
    Ride β w c (fun _ y => v + L y) x where
  one := hc
  centered := by
    refine .stationary ?_
    simpa using centered_id.clm_comp hL
  inverse := by
    refine ⟨_, .const hM, ?_⟩
    filter_upwards [hi] with i hi
    exact .of_forall fun q => by rw [fderiv_const_add, L.fderiv]; exact hi

lemma centered_clm (L : X →L[ℝ] E) :
    TJetAt β w 1 (fun _ y => L y - L x) x :=
  (TJetAt.stationary (centered_id.map L)).congr (.of_forall (.of_forall fun _ => (map_sub ..).symm))

lemma augment (e : P ≃L[ℝ] X × E) (p : Hy P) (h : Ride β w c Y (e p).1) :
    Ride β w c (fun s q => e.symm (Y s (e q).1, (e q).2)) p := by
  let A := (ContinuousLinearMap.fst ℝ X E).comp e.toContinuousLinearMap
  let B := (ContinuousLinearMap.snd ℝ X E).comp e.toContinuousLinearMap
  let F := e.symm.toContinuousLinearMap
  refine ⟨h.one, ?_, ?_⟩
  · refine (((TJetAt.comp_centered (f := fun _ => A) h.centered (centered_clm A)).prodMk
      (centered_clm B)).map F).congr (.of_forall (.of_forall fun q => (map_sub _ _ _).symm))
  obtain ⟨L, hL, hL'⟩ := h.inverse
  refine ⟨fun s q => F.comp (((L s (A q)).comp A).prod B), ?_, ?_⟩
  · have hm := (TJetAt.comp_centered (f := fun _ => A) hL (centered_clm A)).map
      ((ContinuousLinearMap.compL ℝ P X X).flip A)
    exact ((hm.prodMk (.const (c := B) (by ugrow [h.one]))).map (E := (P →L[ℝ] X) × (P →L[ℝ] E))
      (F := P →L[ℝ] X × E)
      (ContinuousLinearMap.prodₗᵢ ℝ (E := P)
        (𝕜 := ℝ) (F := X) (G := E)).toLinearIsometry.toContinuousLinearMap).map
      (E := P →L[ℝ] X × E) (F := P →L[ℝ] P)
      (ContinuousLinearMap.compL ℝ P (X × E) P F)
  filter_upwards [hL', ediff (h.cd 1)] with i hi hd
  filter_upwards [(continuousAt_fst.prodMk (A.continuous.continuousAt.comp continuousAt_snd)).eventually
    (hi.and hd)] with q hq
  have dj := F.hasFDerivAt.comp q.2 ((hq.2.hasFDerivAt.comp q.2 A.hasFDerivAt).prodMk B.hasFDerivAt)
  refine ContinuousLinearMap.ext fun v => ?_
  change fderiv ℝ (F ∘ fun z => ((Y q.1 ∘ A) z, B z)) q.2 (F ((L q.1 (A q.2)) (A v), B v)) = v
  rw [dj.fderiv]
  have hc := DFunLike.congr_fun hq.1 (A v)
  simp [A, B, F] at hc ⊢
  simp [hc]

end Ride

/-! ## Families -/

def Warp (β : Budget) (w c : Hy ℝ) (Y : Hy (ℝ → P → X → X)) (p : Hy P) (x : Hy X) : Prop :=
  Ride β w c (fun s u => (u.1, Y s u.1 u.2)) (p, x)

abbrev Warped (β : Budget) (w a : Hy ℝ) (Y : Hy (ℝ → P → X → X))
    (f : Hy (ℝ → P → X → E)) (p : Hy P) (x : Hy X) :=
  TJetAt β w a (fun s u => f s u.1 (Y s u.1 u.2)) (p, x)

namespace Warp

open Function

variable {Y : Hy (ℝ → P → X → X)} {f : Hy (ℝ → P → X → E)}
  {p : Hy P} {x : Hy X}

lemma joint (h : Warp β w c Y p x) :
    Ride β w c (fun s u => (u.1, Y s u.1 u.2)) (p, x) := h

lemma one (h : Warp β w c Y p x) : 1 ≲[β] c := h.joint.one

lemma centered (h : Warp β w c Y p x) :
    TJetAt β w 1 (fun s u => Y s u.1 u.2 - Y 0 p x) (p, x) :=
  h.joint.centered.snd

lemma warped (h : Warp β w c Y p x)
    (hf : TJetAt β w a (fun s => uncurry (f s)) (p, Y 0 p x)) :
    Warped β w a Y f p x :=
  hf.comp_centered (f := fun s (u : P × X) => (u.1, Y s u.1 u.2)) h.joint.centered

section
variable [FiniteDimensional ℝ P] [FiniteDimensional ℝ X]
variable (h : Warp β w c Y p x)
include h

lemma cd (hf : Warped β w a Y f p x) (k : ℕ) :
    Ev (ContDiffAt ℝ k (fun q : ℝ × P × X => f q.1 q.2.1 q.2.2) (0, p, Y 0 p x)) :=
  h.joint.descended (f := fun s => uncurry (f s)) hf k

lemma unfollow (hf : Warped β w a Y f p x) :
    AllJetAt β (w*a*c) (fun u => delta (fun s => f s u.1) (Y 0 u.1 u.2)) (p, x) :=
  h.joint.unfollow (f := fun s => uncurry (f s)) hf

lemma raw_base {g : Hy (P → X → E)}
    (hg : AllJetAt β a (fun u => g u.1 (Y 0 u.1 u.2)) (p, x)) (k : ℕ) :
    JetAt β k (a*c^k) (uncurry g) (p, Y 0 p x) :=
  h.joint.raw_base (f := uncurry g) hg k

lemma raw (hf : Warped β w a Y f p x) (k : ℕ) :
    JetAt β k (a*c^k) (uncurry (f 0)) (p, Y 0 p x) ∧
    JetAt β k (w*a*c^(k+1)) (fun u => delta (fun s => f s u.1) u.2) (p, Y 0 p x) := by
  refine ⟨h.raw_base hf.base k, ?_⟩
  simp only [pow_succ', ← mul_assoc]
  exact h.raw_base (g := fun q => delta (fun s => f s q)) (h.unfollow hf) k

protected lemma fderiv (hf : Warped β w a Y f p x) :
    Warped β w (a*c) Y (fun s q => fderiv ℝ (f s q)) p x := by
  have hd := h.joint.fderiv (f := fun s => uncurry (f s)) hf
  refine (hd.map ((ContinuousLinearMap.compL ℝ X (P × X) E).flip (.inr ..))).congr ?_
  filter_upwards [Ride.ediff (f := fun s => uncurry (f s)) (h.cd hf 1), h.joint.cd 0] with i hi hj
  filter_upwards [(continuousAt_fst.prodMk hj.continuousAt).eventually hi] with q hq
  exact (hq.hasFDerivAt.comp (Y q.1 q.2.1 q.2.2)
    ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _))).fderiv

omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ X] in
lemma follow_delta
    (hf : Ev (ContDiffAt ℝ ((1:ℕ):ℕ∞ω) (fun q : ℝ × P × X => f q.1 q.2.1 q.2.2) (0, p, Y 0 p x))) :
    Ev (delta (fun s u => f s u.1 (Y s u.1 u.2)) =ᶠ[𝓝 (p, x)]
      fun u => along (Y 0 u.1) (delta (fun s => Y s u.1))
        (f 0 u.1) (delta (fun s => f s u.1)) u.2) := by
  filter_upwards [hf, h.joint.cd 1] with i hi hj
  have t : Tendsto (fun u => ((0:ℝ), u)) (𝓝 (p, x)) _ :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [t.eventually (hj.eventually (by decide)),
    t.eventually ((continuousAt_fst.prodMk hj.continuousAt).eventually (hi.eventually (by decide)))]
    with u hj hi
  refine (delta_apply (f := fun s => f s u.1) (v := fun s => Y s u.1 u.2) ?_ ?_).deriv
  · exact (hi.differentiableAt (by decide)).comp (f := fun q : ℝ × X => (q.1, u.1, q.2)) (0, Y 0 u.1 u.2)
      (differentiableAt_fst.prodMk ((differentiableAt_const _).prodMk differentiableAt_snd))
  exact (hasDerivAt_delta (hj.differentiableAt (by decide))).differentiableAt.snd

lemma follow (hf : Warped β w a Y f p x) :
    AllJetAt β (w*a) (fun u => along (Y 0 u.1) (delta (fun s => Y s u.1))
      (f 0 u.1) (delta (fun s => f s u.1)) u.2) (p, x) :=
  hf.tan.congr ((h.follow_delta (h.cd hf 1)).mono fun e => e.symm)

lemma follow_iff :
    Warped β w a Y f p x ↔
    (∀ k : ℕ, Ev (ContDiffAt ℝ k (fun q : ℝ × P × X => f q.1 q.2.1 q.2.2) (0, p, Y 0 p x))) ∧
    AllJetAt β a (fun u => f 0 u.1 (Y 0 u.1 u.2)) (p, x) ∧
    AllJetAt β (w*a) (fun u => along (Y 0 u.1) (delta (fun s => Y s u.1))
      (f 0 u.1) (delta (fun s => f s u.1)) u.2) (p, x) := by
  refine ⟨fun hf => ⟨h.cd hf, hf.base, h.follow hf⟩, ?_⟩
  rintro ⟨hc, hb, ht⟩
  refine ⟨fun k => ?_, hb, ht.congr (h.follow_delta (hc 1))⟩
  filter_upwards [hc k, h.joint.cd k] with i hi hj using
    hi.comp ((0:ℝ), p, x) (contDiffAt_fst.prodMk hj)

lemma fderiv_base {g : Hy (P → X → E)}
    (hg : AllJetAt β a (fun u => g u.1 (Y 0 u.1 u.2)) (p, x)) :
    AllJetAt β (a*c) (fun u => fderiv ℝ (g u.1) (Y 0 u.1 u.2)) (p, x) := by
  have hd := h.joint.base_fderiv (f := uncurry g) hg
  refine (hd.map ((ContinuousLinearMap.compL ℝ X (P × X) E).flip (.inr ..))).congr ?_
  filter_upwards [h.joint.descend_base (f := uncurry g) (all_cd hg) 1,
    h.joint.cd 0] with i hi hj
  filter_upwards [(tendsto_const_nhds.prodMk_nhds tendsto_id).eventually
    (hj.continuousAt.eventually (hi.eventually (by decide)))] with u hu
  exact ((hu.differentiableAt (by decide)).hasFDerivAt.comp (Y 0 u.1 u.2)
    ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _))).fderiv

lemma linear_iff {g dg : Hy (P → X → E)} :
    Warped β w a Y (fun s => g+s • dg) p x ↔
    AllJetAt β a (fun u => g u.1 (Y 0 u.1 u.2)) (p, x) ∧
    AllJetAt β (w*a) (fun u => along (Y 0 u.1) (delta (fun s => Y s u.1))
      (g u.1) (dg u.1) u.2) (p, x) := by
  rw [h.follow_iff]
  simp only [zero_smul, add_zero]
  have e (f g : P → X → E) (p : P) : delta (fun s => (f+s • g) p) = g p :=
    funext fun _ => (hasDerivAt_linearize ..).deriv
  simp only [e]
  refine and_iff_right_of_imp ?_
  rintro ⟨hb, ht⟩ k
  have hv : AllJetAt β w (fun u => delta (fun s => Y s u.1) u.2) (p, x) :=
    (h.centered.tan.mono (by ugrow [])).congr (.of_forall (.of_forall fun _ => (deriv_sub_const ..).symm))
  have hd : AllJetAt β ((a*c)*w) (fun u => dg u.1 (Y 0 u.1 u.2)) (p, x) := by
    simpa only [along, add_sub_cancel_right] using
      (ht.mono (by ugrow [h.one])).sub ((h.fderiv_base hb).clm_apply hv)
  filter_upwards [h.joint.descend_base (f := uncurry g) (all_cd hb) k,
    h.joint.descend_base (f := uncurry dg) (all_cd hd) k] with i hi hj
  exact (hi.comp ((0:ℝ), p, Y 0 p x) contDiffAt_snd).add
    (contDiffAt_fst.smul (hj.comp (f := Prod.snd) _ contDiffAt_snd))

end

lemma comp {Z : Hy (ℝ → P → X → X)} {d : Hy ℝ}
    (g : Warp β w d Z p (Y 0 p x)) (h : Warp β w c Y p x) :
    Warp β w (c*d) (fun s q => Z s q ∘ Y s q) p x :=
  g.joint.comp (Z := fun s u => (u.1, Z s u.1 u.2)) h.joint

lemma of_ride {Z : Hy (ℝ → X → X)} (h : Ride β w c Z x) :
    Warp β w c (fun s (_ : P) => Z s) p x :=
  Ride.augment (.prodComm ℝ P X) (p, x) h

lemma raw_linear [FiniteDimensional ℝ P] [FiniteDimensional ℝ X]
    (h : Warp β w c Y p x) {g dg : Hy (P → X → E)}
    (hf : Warped β w a Y (fun s => g+s • dg) p x) (k : ℕ) :
    JetAt β k (a*c^k) (uncurry g) (p, Y 0 p x) ∧
    JetAt β k (w*a*c^(k+1)) (uncurry dg) (p, Y 0 p x) := by
  simpa only [zero_smul, add_zero, delta, Pi.add_apply, Pi.smul_apply,
    (hasDerivAt_linearize ..).deriv] using! h.raw hf k

lemma congr [FiniteDimensional ℝ P] [FiniteDimensional ℝ X]
    (h : Warp β w c Y p x) (hf : Warped β w a Y f p x)
    {g : Hy (ℝ → P → X → E)}
    (hc : ∀ k : ℕ, Ev (ContDiffAt ℝ k (fun q : ℝ × P × X => g q.1 q.2.1 q.2.2) (0, p, Y 0 p x)))
    (he : Ev (∀ᶠ u in 𝓝 (p, Y 0 p x), Teq (fun s => f s u.1 u.2) (fun s => g s u.1 u.2))) :
    Warped β w a Y g p x := by
  refine hf.congr_teq (fun k => ?_) ?_
  · filter_upwards [hc k, h.joint.cd k] with i hi hj using
      hi.comp ((0:ℝ), p, x) (contDiffAt_fst.prodMk hj)
  filter_upwards [hc 1, h.joint.cd 1, h.cd hf 1, he] with i hc hj hd he
  have t : Tendsto (fun u => ((0:ℝ), u)) (𝓝 (p, x)) _ :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have s := (continuousAt_fst.prodMk hj.continuousAt).tendsto.comp t
  filter_upwards [s.eventually (hc.eventually (by decide)), s.eventually (hd.eventually (by decide)),
    t.eventually (hj.eventually (by decide)), s.snd_nhds.eventually he.eventually_nhds]
    with u hc hd hj he
  exact (Teq.apply (f := fun s => uncurry (f s)) (g := fun s => uncurry (g s))
    (.refl (hasDerivAt_delta (hj.differentiableAt (by decide))).differentiableAt)
    (hd.differentiableAt (by decide)) (hc.differentiableAt (by decide)) he).symm

end Warp

/-! ## Spacetime and angle -/

open SmoothBranching.Stab.Laser.Next

def padY (Y : ℝ → P → Sp → Sp) (s : ℝ) (q : P) : Pad → Pad :=
  Prod.map (Y s q) id

namespace Warp

open SmoothBranching.WJ

variable {Y : Hy (ℝ → P → Sp → Sp)} {p : Hy P} {x : Hy Sp} {t : Hy ℝ}
variable {f : Hy (ℝ → P → Sp → E)} {v : Hy (ℝ → P → Pad → E)}

lemma pad (h : Warp β w c Y p x) (t : Hy ℝ) :
    Warp β w c (padY Y) p (x, t) :=
  Ride.augment (.symm (.prodAssoc ℝ P Sp ℝ)) (p, x, t) h.joint

lemma lift (hf : Warped β w a Y f p x) (t : Hy ℝ) :
    Warped β w a (padY Y) (fun s q z => f s q z.1) p (x, t) :=
  hf.comp_centered (f := fun _ (u : P × Pad) => (u.1, u.2.1)) (x := (p, x, t))
    (g := fun s u => f s u.1 (Y s u.1 u.2)) (.prodMk
      (Ride.centered_clm (x := (p, x, t)) (.fst ..))
      (Ride.centered_clm (x := (p, x, t)) ((ContinuousLinearMap.fst ..).comp (.snd ℝ P Pad))))

variable [FiniteDimensional ℝ P] (h : Warp β w c Y p x)
include h

protected lemma pd (hf : Warped β w a Y f p x) (i : Fin 4) :
    Warped β w (a*c) Y (fun s q => SmoothBranching.pd i (f s q)) p x :=
  (h.fderiv hf).at_vector (Pi.single i 1)

protected lemma grad (hf : Warped β w a Y f p x) :
    Warped β w (a*c) Y (fun s q => SmoothBranching.grad (f s q)) p x :=
  TJetAt.pi (fun i => h.pd hf i)

protected lemma hess (hf : Warped β w a Y f p x) :
    Warped β w (a*c^2) Y (fun s q => hess (f s q)) p x := by
  simp only [pow_two, ←mul_assoc]
  exact TJetAt.pi fun i => TJetAt.pi fun j => h.pd (h.pd hf j) i

protected lemma j1 (hf : Warped β w a Y f p x) :
    Warped β w (a*c) Y (fun s q => j1 (f s q)) p x :=
  (hf.mono (by ugrow [h.one])).prodMk (h.grad hf)

protected lemma j2 (hf : Warped β w a Y f p x) :
    Warped β w (a*c^2) Y (fun s q => j2 (f s q)) p x :=
  ((h.j1 hf).mono (by ugrow [h.one])).prodMk (h.hess hf)

protected lemma jCov {φ : Hy (ℝ → P → Sp → ℝ)} (hf : Warped β w a Y φ p x) :
    Warped β w (a*c^2) Y (fun s q => jCov (φ s q)) p x :=
  ((h.grad hf).mono (by ugrow [h.one])).prodMk (h.hess hf)

protected lemma dSpace (hv : Warped β w a (padY Y) v p (x, t)) (i : Fin 4) :
    Warped β w (a*c) (padY Y) (fun s q => dSpace i (v s q)) p (x, t) :=
  ((h.pad t).fderiv hv).at_vector (Pi.single i 1, 0)

protected lemma dTheta (hv : Warped β w a (padY Y) v p (x, t)) :
    Warped β w a (padY Y) (fun s q => dTheta (v s q)) p (x, t) := by
  refine (hv.fderiv.at_vector (0, 0, 1)).congr ?_
  filter_upwards [Ride.ediff (hv.cd 1),
    Ride.ediff (f := fun s => Function.uncurry (v s)) ((h.pad t).cd hv 1),
    (h.pad t).joint.cd 0] with i hi hv hc
  filter_upwards [hi, (continuousAt_fst.prodMk hc.continuousAt).eventually hv]
    with ⟨s, q, z, t⟩ hd he
  have hg : DifferentiableAt ℝ (v s q) (Y s q z, t) :=
    he.comp (f := fun u => (q, u)) _ ((differentiableAt_const _).prodMk differentiableAt_id)
  have h1 := hd.hasFDerivAt.comp_hasDerivAt (f := fun r => (q, z, r)) (f' := (0, 0, 1)) t
    ((hasDerivAt_const _ q).prodMk ((hasDerivAt_const _ z).prodMk (hasDerivAt_id' t)))
  exact (hg.hasFDerivAt.comp_hasDerivAt (f := fun r => (Y s q z, r)) (f' := (0, 1)) t
    ((hasDerivAt_const _ (Y s q z)).prodMk (hasDerivAt_id' t))).unique h1

protected lemma jFast (hv : Warped β w a (padY Y) v p (x, t)) :
    Warped β w (a*c^2) (padY Y) (fun s q => jFast (v s q)) p (x, t) := by
  simp only [pow_two, ←mul_assoc]
  have hc : a*c ≲[β] a*c*c := by ugrow [h.one]
  have ha : a ≲[β] a*c*c := by ugrow [h.one]
  have ht := h.dTheta hv
  refine TJetAt.prodMk (.prodMk (.prodMk (hv.mono ha) ?_) ?_)
    (.prodMk (.prodMk (ht.mono ha) ?_) ((h.dTheta ht).mono ha))
  · exact TJetAt.pi fun i => (h.dSpace hv i).mono hc
  · exact TJetAt.pi fun i => TJetAt.pi fun j => h.dSpace (h.dSpace hv j) i
  · exact TJetAt.pi fun i => (h.dSpace ht i).mono hc

end Warp
end Stab.Laser.Exterior
end

namespace Stab.Laser.Exterior
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Exterior

open Filter Topology SmoothBranching.Ultra SmoothBranching.Wedge SmoothBranching.Stab.Laser.Next
open scoped ContDiff SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable {θ : Turf} {P R : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup R] [NormedSpace ℝ R]

attribute [local irreducible] AllJetAt

/-! ## Test lenses -/

structure Lens where
  r : ℝ
  cam : Sp → Sp
  dot : Sp
  deriving Inhabited

def Lens.x (ℓ : Lens) := ℓ.cam ℓ.dot

def Lens.flat (x : Sp) : Lens := ⟨1, id, x⟩

@[simp] lemma Lens.flat_x (x : Sp) : (flat x).x = x := rfl

def Lens.ride (ℓ : Lens) (l dl : P → Lilt θ) (s : ℝ) (q : P) (y : Sp) :=
  (l q).Y (ℓ.cam y) + s • (dl q).ξ (ℓ.cam y)

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ultra.AllJetAt.shift_ev {β : Budget} {a b : Hy ℝ}
    {f g : Hy (P → R)} {p q : Hy P} (hf : AllJetAt β a f p)
    (he : Ev (a = b ∧ f = g ∧ p = q)) : AllJetAt β b g q :=
  ((hf.congr_point he.right.right).mono (β.of_bound
    (.of_abs_le (he.left.mono fun e => (congrArg abs e).le)))).congr <|
    he.right.left.mono fun h => .of_forall (congrFun h.symm)

namespace Board

variable (B : Board θ)

def focus (z : Sp) : Lens := ⟨B.S.ρ (sp z), B.cam z, 0⟩

def Uses (ℓ : Lens) : Prop :=
  (∃ x ∈ B.flat, ℓ = .flat x) ∨ ∃ z ∈ B.S.band, ℓ = B.focus z

@[simp] lemma cam_zero (z : Sp) : B.cam z 0 = B.X z := by simp [cam, Sector.zoom]

@[simp] lemma focus_x (z : Sp) : (B.focus z).x = B.X z := B.cam_zero z
@[simp] lemma fee_X (z : ℂ) (x : Sp) : B.fee z (B.X x) = B.fee z x := rfl

variable {B}

lemma uses_flat {x : Sp} (hx : x ∈ B.flat) : B.Uses (.flat x) := .inl ⟨_, hx, rfl⟩
lemma uses_focus {x : Sp} (hx : x ∈ B.S.band) : B.Uses (B.focus x) := .inr ⟨_, hx, rfl⟩

lemma Basic.used (h : B.Basic) {ℓ : Lens} (he : B.Uses ℓ) : ℓ.x ∈ B.E := by
  rcases he with (⟨x, hx, rfl⟩|⟨x, hx, rfl⟩)
  · exact hx.1
  rw [focus_x]
  exact h.sector_sub ⟨_, hx.1, rfl⟩

lemma exists_uses {x : Sp} (hx : x ∈ B.E) : ∃ ℓ, B.Uses ℓ ∧ ℓ.x = x := by
  by_cases h : x ∈ B.band
  · obtain ⟨z, hz, rfl⟩ := h
    exact ⟨_, uses_focus hz, B.focus_x _⟩
  exact ⟨_, uses_flat ⟨hx, h⟩, rfl⟩

variable {β : Budget} {a : Hy ℝ} {z : Hy ℂ} {U : Set P} {d : ℝ} {p : Hy P} {ℓ : Hy Lens}

lemma split_uses (he : Ev (B.Uses ℓ)) :
    (∃ x : Hy Sp, Ev (x ∈ B.flat) ∧ Ev (ℓ = .flat x)) ∨
    (∃ x : Hy Sp, Ev (x ∈ B.S.band) ∧ Ev (ℓ = B.focus x)) := by
  simpa only [Uses, ev_or, ev_exists, ev_and] using he

lemma Sound.uses {f : Hy (P → Sp → R)} (hf : B.Sound β a z U d f) (hp : Ev (p ∈ U))
    (he : Ev (B.Uses ℓ)) :
    AllJetAt β (a * (B.fee z ℓ.x * ℓ.r ^ d)) (fun u => f u.1 (ℓ.cam u.2)) (p, ℓ.dot) := by
  rcases split_uses he with (⟨x, hx, h⟩|⟨x, hx, h⟩)
  · refine (hf.flat p hp x hx).shift_ev ?_
    filter_upwards [h] with i e; rw [e]; simp [Lens.flat, Lens.x]; rfl
  refine (hf.band p hp x hx).shift_ev ?_
  filter_upwards [h] with i e
  rw [e, focus_x, fee_X]
  exact ⟨rfl, rfl, rfl⟩

lemma sound_of_uses {f : Hy (P → Sp → R)}
    (h : ∀ (p : Hy P), Ev (p ∈ U) → ∀ ℓ : Hy Lens, Ev (B.Uses ℓ) →
      AllJetAt β (a * (B.fee z ℓ.x * ℓ.r ^ d)) (fun u => f u.1 (ℓ.cam u.2)) (p, ℓ.dot)) :
    B.Sound β a z U d f := by
  constructor
  · intro p hp x hx
    simpa [Lens.flat, Lens.x] using! h p hp (.flat x) (hx.mono uses_flat)
  · intro p hp x hx
    simpa using! h p hp (B.focus x) (hx.mono uses_focus)

lemma SoundA.uses {f : Hy (P → Pad → R)} (hf : B.SoundA β a z U d f) (hp : Ev (p ∈ U))
    (he : Ev (B.Uses ℓ)) (t : Hy ℝ) :
    AllJetAt β (a * (B.fee z ℓ.x * ℓ.r ^ d))
      (fun u => f u.1 (ℓ.cam u.2.1, u.2.2)) (p, ℓ.dot, t) := by
  rcases split_uses he with (⟨x, hx, h⟩|⟨x, hx, h⟩)
  · refine (hf.flat p hp x hx t).shift_ev ?_
    filter_upwards [h] with i e; rw [e]; simp [Lens.flat, Lens.x]; rfl
  refine (hf.band p hp x hx t).shift_ev ?_
  filter_upwards [h] with i e
  rw [e, focus_x, fee_X]
  exact ⟨rfl, rfl, rfl⟩

lemma soundA_of_uses {f : Hy (P → Pad → R)}
    (h : ∀ (p : Hy P), Ev (p ∈ U) → ∀ ℓ : Hy Lens, Ev (B.Uses ℓ) → ∀ t : Hy ℝ,
      AllJetAt β (a * (B.fee z ℓ.x * ℓ.r ^ d))
        (fun u => f u.1 (ℓ.cam u.2.1, u.2.2)) (p, ℓ.dot, t)) :
    B.SoundA β a z U d f := by
  constructor
  · intro p hp x hx t
    simpa [Lens.flat, Lens.x] using! h p hp (.flat x) (hx.mono uses_flat) t
  · intro p hp x hx t
    simpa using! h p hp (B.focus x) (hx.mono uses_focus) t

lemma RaySound.uses {f : Hy (P → Sp → R)} {s : ℝ}
    (hf : B.RaySound β a z U s d f) (hp : Ev (p ∈ U))
    (he : Ev (B.Uses ℓ)) (hr : Ev (ℓ.x ∈ B.rays s)) :
    AllJetAt β (a * (B.fee z ℓ.x * ℓ.r ^ d)) (fun u => f u.1 (ℓ.cam u.2)) (p, ℓ.dot) := by
  rcases split_uses he with (⟨x, hx, h⟩|⟨x, hx, h⟩)
  · have hu : Ev (x ∈ B.rays s) := (h.and hr).mono fun ⟨e, g⟩ => by rw [e] at g; exact g
    refine (hf.flat p hp x (hx.and hu)).shift_ev ?_
    filter_upwards [h] with i e; rw [e]; simp [Lens.flat, Lens.x]; rfl
  have hu : Ev (B.X x ∈ B.rays s) := (h.and hr).mono fun ⟨e, g⟩ => by rwa [e, focus_x] at g
  refine (hf.band p hp x hx hu).shift_ev ?_
  filter_upwards [h] with i e
  rw [e, focus_x, fee_X]
  exact ⟨rfl, rfl, rfl⟩

lemma raySound_of_uses {f : Hy (P → Sp → R)} {s : ℝ}
    (h : ∀ (p : Hy P), Ev (p ∈ U) → ∀ ℓ : Hy Lens, Ev (B.Uses ℓ) → Ev (ℓ.x ∈ B.rays s) →
      AllJetAt β (a * (B.fee z ℓ.x * ℓ.r ^ d)) (fun u => f u.1 (ℓ.cam u.2)) (p, ℓ.dot)) :
    B.RaySound β a z U s d f := by
  constructor
  · intro p hp x hx
    simpa [Lens.flat, Lens.x] using! h p hp (.flat x) (hx.left.mono uses_flat) hx.right
  · intro p hp x hx hr
    simpa using! h p hp (B.focus x) (hx.mono uses_focus) (by simpa)

/-! ## Moving the lens -/

structure Motion (B : Board θ) (β : Budget) (U : Set P) (l : Hy (P → Lilt θ)) : Prop where
  isOpen : IsOpen U
  fit : Ev (∀ q ∈ U, B.Fitted (l q))
  ξ : B.All β 1 1 U (fun q => (l q).ξ)
  ζ : B.All β 1 1 U (fun q => (l q).ζ)

namespace Motion

variable {l : Hy (P → Lilt θ)} {w : Hy ℝ}
variable (h : B.Motion β U l) (hp : Ev (p ∈ U))
include h hp

lemma jet_ξ (x : Hy Sp) : AllJetAt β 1 (fun u => (l u.1).ξ u.2) (p, x) := by
  simpa [fee] using! h.ξ p hp x

lemma jet_ζ (x : Hy Sp) : AllJetAt β 1 (fun u => (l u.1).ζ u.2) (p, x) := by
  simpa [fee] using! h.ζ p hp x

lemma inverse (x : Hy Sp) :
    Ev ((fun u => (u.1, (l u.1).Z u.2)) ∘ (fun u => (u.1, (l u.1).Y u.2)) =ᶠ[𝓝 (p, x)] id) := by
  filter_upwards [h.fit, hp] with i hi hp
  exact (continuousAt_fst.eventually (h.isOpen.mem_nhds hp)).mono fun _ hu =>
    Prod.ext rfl ((hi _ hu).left _)

omit h hp in
lemma centered_Y {f : Hy (P → Sp → Sp)} {x : Hy Sp}
    (hf : AllJetAt β 1 (fun u => f u.1 u.2) (p, x)) :
    AllJetAt β 1 (fun u => (u.1, u.2 + f u.1 u.2) - (p, x + f p x)) (p, x) := by
  have hu : AllJetAt β 1 (fun u => u - (p, x)) (p, x) := Ride.centered_id
  refine (hu.fst.prodMk (hu.snd.add (hf.sub (.const hf.val)))).congr ?_
  exact .of_forall (.of_forall fun u => Prod.ext rfl (add_sub_add_comm ..))

variable [FiniteDimensional ℝ P]

lemma warp_tangent {v : Hy (P → Sp → Sp)} {x : Hy Sp}
    (hv : AllJetAt β w (fun u => v u.1 u.2) (p, x)) :
    Warp β w 1 (fun s q y => (l q).Y y + s • v q y) p x := by
  refine Ride.of_inverse (Z := fun u => (u.1, (l u.1).Z u.2)) ?_
    (centered_Y (f := fun q => (l q).ζ) (h.jet_ζ hp _)) ?_
  · have hh := centered_Y (f := fun q => (l q).ξ) (h.jet_ξ hp x)
    refine (TJetAt.linearize hh
      (.prodMk .zero (hv.mono (by ugrow [])))).congr ?_
    exact .of_forall (by simp [Lilt.Y, add_sub_right_comm])
  · simpa using! h.inverse hp x

lemma warp_stationary (x : Hy Sp) : Warp β w 1 (fun _ q => (l q).Y) p x := by
  simpa using! h.warp_tangent hp (v := fun _ _ => 0) (x := x) (w := w) .zero

end Motion
end Board

namespace Lens

variable (ℓ : Lens) (l dl : P → Lilt θ) (q : P)
omit [NormedAddCommGroup P] [NormedSpace ℝ P]

lemma ride_zero (y : Sp) : ride ℓ l dl 0 q y = (l q).Y (ℓ.cam y) := by simp [ride]

lemma ride_delta (y : Sp) : delta (fun s => ride ℓ l dl s q) y = (dl q).ξ (ℓ.cam y) :=
  (hasDerivAt_linearize ..).deriv

lemma rideA_zero (y : Pad) : padY (ride ℓ l dl) 0 q y = (l q).YA (ℓ.cam y.1, y.2) :=
  Prod.ext (ride_zero ..) rfl

lemma rideA_delta (y : Pad) :
    delta (fun s => padY (ride ℓ l dl) s q) y = (dl q).ξA (ℓ.cam y.1, y.2) :=
  ((hasDerivAt_linearize ((l q).Y (ℓ.cam y.1)) ((dl q).ξ (ℓ.cam y.1))).prodMk
    (hasDerivAt_const (0:ℝ) y.2)).deriv

end Lens

namespace Warp

variable [FiniteDimensional ℝ P] {β : Budget} {w c a : Hy ℝ} {ℓ : Hy Lens}
  {l dl : Hy (P → Lilt θ)} {p : Hy P} {t : Hy ℝ}

lemma ride_iff (h : Warp β w c (ℓ.ride l dl) p ℓ.dot) {f df : Hy (P → Sp → R)} :
    Warped β w a (ℓ.ride l dl) (fun s => f+s • df) p ℓ.dot ↔
    AllJetAt β a (fun u => f u.1 ((l u.1).Y (ℓ.cam u.2))) (p, ℓ.dot) ∧
    AllJetAt β (w*a) (fun u => (l u.1).follow (dl u.1) (f u.1) (df u.1) (ℓ.cam u.2)) (p, ℓ.dot) := by
  rw [h.linear_iff]
  simp only [along, Lens.ride_zero, Lens.ride_delta]
  rfl

lemma rideA_iff (h : Warp β w c (ℓ.ride l dl) p ℓ.dot) {f df : Hy (P → Pad → R)} :
    Warped β w a (padY (ℓ.ride l dl)) (fun s => f+s • df) p (ℓ.dot, t) ↔
    AllJetAt β a (fun u => f u.1 ((l u.1).YA (ℓ.cam u.2.1, u.2.2))) (p, ℓ.dot, t) ∧
    AllJetAt β (w*a) (fun u =>
      (l u.1).followA (dl u.1) (f u.1) (df u.1) (ℓ.cam u.2.1, u.2.2)) (p, ℓ.dot, t) := by
  rw [(h.pad t).linear_iff]
  simp only [along, Lens.rideA_zero, Lens.rideA_delta]
  rfl

lemma ride_follow (h : Warp β w c (ℓ.ride l dl) p ℓ.dot) {f : Hy (ℝ → P → Sp → R)}
    (hf : Warped β w a (ℓ.ride l dl) f p ℓ.dot) :
    AllJetAt β (w*a) (fun u =>
      (l u.1).follow (dl u.1) (f 0 u.1) (delta (fun s => f s u.1)) (ℓ.cam u.2)) (p, ℓ.dot) := by
  simpa only [along, Lens.ride_zero, Lens.ride_delta] using! h.follow hf

lemma rideA_follow (h : Warp β w c (ℓ.ride l dl) p ℓ.dot) {f : Hy (ℝ → P → Pad → R)}
    (hf : Warped β w a (padY (ℓ.ride l dl)) f p (ℓ.dot, t)) :
    AllJetAt β (w*a) (fun u =>
      (l u.1).followA (dl u.1) (f 0 u.1) (delta (fun s => f s u.1))
        (ℓ.cam u.2.1, u.2.2)) (p, ℓ.dot, t) := by
  simpa only [along, Lens.rideA_zero, Lens.rideA_delta] using! (h.pad t).follow hf

end Warp
end Stab.Laser.Exterior

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching
