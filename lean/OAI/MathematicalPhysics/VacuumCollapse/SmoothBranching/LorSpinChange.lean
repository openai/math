module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Spin.Transport
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Geometric
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Naturality of screen transport

Under local conformal changes, the isometry of screens given
by `Change.frame` intertwines the transports.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
@[expose] public section
noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

section
namespace Bichar

open _root_.Set Spin _root_.Matrix
open scoped Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

variable {g h : Met} {C : Change} {p : V 3} {z : V 4}

namespace Change.At

variable (c : C.At g h z)
include c

lemma link (hp : p ≠ 0) :
    Link (g z) p (h (C.f z)) (C.push g z p) (C.frame z) :=
  Link.of_lift ⟨c.source.sliced, hp⟩ ⟨c.target.sliced, c.push_ne' hp⟩ c.eqn.self_of_nhds.symm
    (c := C.w z * (C.jac z *ᵥ tang (g z) p) 0) (by
      rw [frame, smul_mulVec]; rw [mul_smul, ← c.tang_push' hp])

lemma frame_det_pos (hd : 0 < (C.jac z).det) : 0 < (C.frame z).det := by
  rw [frame, det_smul]; exact mul_pos (pow_pos c.pos _) hd

lemma cd_frame : ContDiffAt ℝ 1 C.frame z :=
  c.cd_w.smul (c.cd.jacmat le_rfl)

end Change.At

end Bichar
end

section
namespace Spin

open _root_.Set Bichar _root_.Matrix
open scoped Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

/-- Infinitesimal screen parallelism, allowing representatives modulo ray tangent. -/
structure Tracks (g : Met) (z : ℝ → V 4) (p : V 3) (x : ℝ → V 4) (t : ℝ) : Prop where
  diff : DifferentiableAt ℝ x t
  perp : bil (g (z t)) (tang (g (z t)) p) (x t) = 0
  zero : proj (g (z t)) p (covariant g z x t) = 0

variable {g h : Met} {z x y : ℝ → V 4} {p : V 3} {t s : ℝ} {C : Change} {a : Phase}

namespace Tracks

lemma sub (hx : Tracks g z p x t) (hy : Tracks g z p y t) :
    Tracks g z p (fun u => x u - y u) t where
  diff := hx.diff.sub hy.diff
  perp := by rw [bil_sub_right, hx.perp, hy.perp, sub_self]
  zero := by rw [covariant_sub hx.diff hy.diff, proj_sub, hx.zero, hy.zero, sub_self]

lemma comp {τ : ℝ → ℝ} (hx : Tracks g z p x (τ t))
    (dz : DifferentiableAt ℝ z (τ t)) (d : DifferentiableAt ℝ τ t) :
    Tracks g (z ∘ τ) p (x ∘ τ) t where
  diff := hx.diff.comp t d
  perp := hx.perp
  zero := by
    rw [covariant_comp dz hx.diff d, Function.comp_apply, proj_smul, hx.zero, smul_zero]

lemma congr (hx : Tracks g z p x t) {w : ℝ → V 4} (e : z t = w t)
    (d : deriv z t = deriv w t) : Tracks g w p x t where
  diff := hx.diff
  perp := e ▸ hx.perp
  zero := by rw [covariant, ← e, ← d]; exact hx.zero

variable [CurvatureAPI]

lemma constant (r : Regular g (z t)) (hp : p ≠ 0) (dz : DifferentiableAt ℝ z t)
    (hx : Tracks g z p x t) :
    HasDerivAt (fun u => bil (g (z u)) (x u) (x u)) 0 t := by
  have b : Beam (g (z t)) p := ⟨r.sliced, hp⟩
  have d := hasDerivAt_bil r dz hx.diff hx.diff
  rwa [← b.bil_proj_right hx.perp (covariant g z x t), ← bil_proj_left hx.perp, hx.zero,
       bil_zero_left, bil_zero_right, zero_add] at d

lemma unique {p : ℝ → V 3}
    (reg : ∀ u ∈ uIcc s t, Regular g (z u) ∧ p u ≠ 0 ∧ DifferentiableAt ℝ z u)
    (hx : ∀ u ∈ uIcc s t, Tracks g z (p u) x u)
    (hy : ∀ u ∈ uIcc s t, Tracks g z (p u) y u)
    (hs : proj (g (z s)) (p s) (x s) = proj (g (z s)) (p s) (y s)) :
    proj (g (z t)) (p t) (x t) = proj (g (z t)) (p t) (y t) := by
  have b u (hu : u ∈ uIcc s t) : Beam (g (z u)) (p u) := ⟨(reg u hu).1.sliced, (reg u hu).2.1⟩
  have d u (hu : u ∈ uIcc s t) := (hx u hu).sub (hy u hu)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u hu => (d u hu).constant (reg u hu).1 (reg u hu).2.1 (reg u hu).2.2)
    intervalIntegrable_const
  rw [intervalIntegral.integral_zero, ← (b s left_mem_uIcc).bil_proj (d s left_mem_uIcc).perp
        (d s left_mem_uIcc).perp, proj_sub, hs, sub_self, bil_zero_left, sub_zero,
      ← (b t right_mem_uIcc).bil_proj (d t right_mem_uIcc).perp (d t right_mem_uIcc).perp] at e
  rw [← sub_eq_zero, ← proj_sub]
  by_contra hn
  exact ((b t right_mem_uIcc).sliced.bil_pos (proj_time ..) hn).ne e

lemma par (L : Lives g s a t) {v : V 4} (hv : bil (g (tx s a.1)) (tang (g (tx s a.1)) a.2) v = 0) :
    Tracks g (event g s a) (momentum g s a t) (fun u => Spin.par g s a u *ᵥ v) t where
  diff := (par_mulVec_deriv L _).differentiableAt
  perp := (par_link L).mulVec_perp hv
  zero := by rw [covariant_par L, proj_eq (x := 0) _ _ rfl]

end Tracks

variable [CurvatureAPI] [ConformalAPI]

lemma covariant_map (c : C.At g h (z t)) (dz : DifferentiableAt ℝ z t)
    (dx : DifferentiableAt ℝ x t) (hp : bil (g (z t)) (deriv z t) (x t) = 0) :
    covariant h (C.f ∘ z) (fun u => C.frame (z u) *ᵥ x u) t =
      C.frame (z t) *ᵥ covariant g z x t -
        fderiv ℝ C.w (z t) (x t) • (C.jac (z t) *ᵥ deriv z t) := by
  have J : ContDiffAt ℝ 1 C.jac (z t) := c.cd.jacmat le_rfl
  have dw := (c.cd_w.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t dz.hasDerivAt
  have dJ := (J.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t dz.hasDerivAt
  have df := (c.cd.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt t dz.hasDerivAt
  have dm := dw.smul (dJ.matrix_mulVec dx.hasDerivAt)
  change HasDerivAt (fun u => C.w (z u) • (C.jac (z u) *ᵥ x u)) _ _ at dm
  have e := c.conn _ _ hp
  simp only [Change.frame, smul_mulVec]
  rw [covariant, df.deriv, ← C.jac_mulVec, covariant]
  rw [dm.deriv, Coord.christApply_smul_right, mulVec_add]
  rw [smul_sub, sub_eq_iff_eq_add] at e
  simp only [Function.comp_apply, smul_add] at e ⊢
  rw [e]
  abel

lemma Tracks.map (hx : Tracks g z p x t) (c : C.At g h (z t)) (hp : p ≠ 0)
    (dz : HasDerivAt z (tang (g (z t)) p) t) :
    Tracks h (C.f ∘ z) (C.push g (z t) p) (fun u => C.frame (z u) *ᵥ x u) t where
  diff :=
    (((c.cd_frame.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t dz).matrix_mulVec
      hx.diff.hasDerivAt).differentiableAt
  perp := (c.link hp).mulVec_perp hx.perp
  zero := by
    have r : bil (g (z t)) (deriv z t) (x t) = 0 := dz.deriv.symm ▸ hx.perp
    have l := (c.link hp).send_proj (covariant g z x t)
    rw [hx.zero, send, mulVec_zero, proj_eq (x := 0) _ _ rfl] at l
    rw [covariant_map c dz.differentiableAt hx.diff r, dz.deriv, c.tang_push' hp,
        Function.comp_apply, proj_sub, proj_smul, proj_smul, proj_tang,
        smul_zero, smul_zero, sub_zero]
    exact l.symm

end Spin
end

namespace Bichar

open Spin _root_.Matrix _root_.Set
open scoped Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

variable {g h : Met} {C : Change} {a : Phase} {s t : ℝ} {U : Set (V 4)} {x : V 4}
variable [CurvatureAPI] [ConformalAPI]

namespace Through

/-- Equivariance of screen transport. -/
lemma move_map (L : Through g U s a t) (c : ∀ z ∈ U, C.At g h z)
    (hx : Trans a.2 x) :
    let z := tx s a.1
    let w := event g s a t
    move h (C.time z) (C.phase g s a) (C.time w)
      (send (h (C.f z)) (C.push g z a.2) (C.frame z) x)
      = send (h (C.f w)) (C.push g w (momentum g s a t)) (C.frame w) (move g s a t x) := by
  let z₀ := tx s a.1
  let s' := C.time z₀
  let b := C.phase g s a
  let y := send (h (C.f z₀)) (C.push g z₀ a.2) (C.frame z₀) x
  have l := (c _ L.start).link L.lives.start.2
  have vy : bil (h (tx s' b.1)) (tang (h (tx s' b.1)) b.2) y = 0 := by
    rw [show tx s' b.1 = C.f z₀ from C.tx_phase ..]
    exact l.dst.bil_zero (l.send_trans hx)

  let z := event g s a
  let τ := C.time ∘ z
  let p u := C.push g (z u) (momentum g s a u)
  let P u := par h s' b (τ u) *ᵥ y
  let Q u := C.frame (z u) *ᵥ par g s a u *ᵥ x

  have aC u (hu : u ∈ uIcc s t) := c _ (L.sub hu).finish
  have hp u (hu : u ∈ uIcc s t) : momentum g s a u ≠ 0 := (L.sub hu).lives.finish.2
  have d u (hu : u ∈ uIcc s t) : HasDerivAt (C.f ∘ z)
      (C.jac (z u) *ᵥ tang (g (z u)) (momentum g s a u)) u := by
    rw [C.jac_mulVec]
    exact ((aC u hu).cd.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt u
      (L.sub hu).lives.base_deriv

  have e u (hu : u ∈ uIcc s t) : ray h s' b (τ u) = C.phase g u (ray g s a u) :=
    ((L.sub hu).map_ray c).2
  have m u (hu : u ∈ uIcc s t) : momentum h s' b (τ u) = p u := congrArg Prod.snd (e u hu)
  have w u (hu : u ∈ uIcc s t) : event h s' b (τ u) = C.f (z u) := by
    rw [event, e u hu]; exact C.tx_phase ..

  have track u (hu : u ∈ uIcc s t) : Tracks h (C.f ∘ z) (p u) P u := by
    have L' : Lives h s' b (τ u) := ((L.sub hu).map_ray c).1.lives
    have dτ : HasDerivAt τ _ u := hasDerivAt_pi.mp (d u hu) 0
    have df : HasDerivAt (event h s' b)
        (tang (h (event h s' b (τ u))) (momentum h s' b (τ u))) (τ u) := L'.base_deriv
    rw [← m u hu]
    refine ((Tracks.par L' vy).comp df.differentiableAt dτ.differentiableAt).congr (w u hu) ?_
    rw [(df.scomp u dτ).deriv, w u hu, m u hu, (d u hu).deriv]
    exact ((aC u hu).tang_push' (hp u hu)).symm

  have track' u (hu : u ∈ uIcc s t) : Tracks h (C.f ∘ z) (p u) Q u :=
    (Tracks.par (L.sub hu).lives (l.src.bil_zero hx)).map (aC u hu) (hp u hu)
      (L.sub hu).lives.base_deriv
  have k : Spin.proj (h (C.f (z t))) (p t) (P t) = Spin.proj (h (C.f (z t))) (p t) (Q t) := by
    refine Tracks.unique (g := h) (z := C.f ∘ z) (x := P) (y := Q) (p := p) (s := s)
      (fun u hu => ⟨(aC u hu).target, (aC u hu).push_ne' (hp u hu),
      (d u hu).differentiableAt⟩) track track' ?_
    have es : τ s = s' := by simp [τ, s', z₀, z, event]
    simp only [P, Q, p, es, par_self, one_mulVec, Function.comp_apply, z, event, momentum,
      ray_self]
    exact proj_proj ..

  change Spin.proj (h (event h s' b (τ t))) (momentum h s' b (τ t)) (P t) = _
  rw [w t right_mem_uIcc, m t right_mem_uIcc, k]
  exact (((aC t right_mem_uIcc).link (hp t right_mem_uIcc)).send_proj (par g s a t *ᵥ x)).symm

lemma moved_map (L : Through g U s a t) (c : ∀ z ∈ U, C.At g h z)
    {e : Pair} (he : ∀ i, Trans a.2 (e i)) :
    let z := tx s a.1
    let w := event g s a t
    moved h (C.time z) (C.phase g s a) (C.time w)
      (sent (h (C.f z)) (C.push g z a.2) (C.frame z) e)
      = sent (h (C.f w)) (C.push g w (momentum g s a t)) (C.frame w) (moved g s a t e) :=
  funext fun i => L.move_map c (he i)

end Through

end Bichar

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
