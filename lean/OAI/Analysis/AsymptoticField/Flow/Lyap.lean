module

public import OAI.Analysis.AsymptoticField.Material
public import OAI.Analysis.AsymptoticField.Flow.Room
public import OAI.Analysis.AsymptoticField.NearlyInternalFunctions
public import OAI.Analysis.AsymptoticField.DirectionalDerivative
public import OAI.Analysis.AsymptoticField.Point
import OAI.Analysis.AsymptoticField.MatrixCD
import OAI.Analysis.AsymptoticField.Chain
import OAI.Analysis.AsymptoticField.MVT
import OAI.Analysis.AsymptoticField.Flow.Definition
import OAI.Analysis.AsymptoticField.MatrixNorm
import OAI.Analysis.AsymptoticField.Ultrametric

/-!
# Variations in moving coordinates

A path x and a tangent y along it, both with errors. For a map G
of spacetime to space, work with G(t,x) and its first variation DG(t,x) y,
using here and below spatial D. G needn't be invertible or perfectly
transported by the reference velocity u.

The derivative of this tangent has three terms:

* defect: D[(∂ₜ + u·∇)G] y;
* linear: DG (y' - Du y);
* curvature: D²G (x' - u, y).

Only regularity at (t,x) is needed to compute. Taking small relative bounds
along x gives the stability lemma `Material.variation`. We can also charge
the log-growth or transfer estimates to a new chart (see `Trajectory.Mapper`).

`Lyap`: gauge of three transported scalars. Even with the path
following a different velocity, we can prove a quantitative
near-conservation law also at the linearized level; no stability
assumption needed to start with, the logic runs in the other direction.

For example use as gauge the inverse map to the program. Its advection
velocity is the program field. This removes program growth along the
**actual** trajectory.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

@[expose] public noncomputable section

namespace Flow

open Set Function Filter
open scoped Topology Matrix Matrix.Norms.Elementwise FastCol

variable [Scale]

/-! ## General estimate -/

namespace Material

section Drift

variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
variable {t : 𝓡} {u : AsymptoticVector3 → AsymptoticVector3}
  {x : AsymptoticVector3} {G : 𝓡 → AsymptoticVector3 → Y}

theorem rate_regular (hg : RegularAt (uncurry G) (t, x)) (hu : RegularAt u x) :
    RegularAt (Material.rate t u G) x :=
  (hg.cdir (1, u x)).comp (f := fun z => ((t, z), 1, u z))
    (((RegularAt.const _).prod RegularAt.id).prod ((RegularAt.const _).prod hu))

theorem dirDerivWithin_drift (u : AsymptoticVector3 → AsymptoticVector3)
    (hg : RegularAt (uncurry G) (t, x)) (x' : AsymptoticVector3) :
    dirDerivWithin univ (1, x') (uncurry G) (t, x) =
      Material.rate t u G x + dirDerivWithin univ (x' - u x) (G t) x := by
  rw [Material.rate, show dirDerivWithin univ _ (G t) _ =
    _ from hg.dirDerivWithin_right _, ← dirDerivWithin_add_dir]
  simp

end Drift

/-- Tangent in the G-frame: spatial derivative applied to the tangent input. -/
def tangent (G : 𝓡 → AsymptoticVector3 → AsymptoticVector3)
    (p : (𝓡 × AsymptoticVector3) × AsymptoticVector3) : AsymptoticVector3 :=
  dirDerivWithin univ p.2 (G p.1.1) p.1.2

variable {S : Set (𝓡 × AsymptoticVector3)} {G : 𝓡 → AsymptoticVector3 → AsymptoticVector3}

theorem reg_tangent (hs : IsOpen S) (hg : RegularOn (uncurry G) S) :
    RegularOn (tangent G) (S ×ˢ univ) :=
  (((hg.jacobianWithin_slice hs).comp RegularOn.id.fst
    (fun _ hp => hp.1)).mulVec RegularOn.id.snd).congr
    fun _ _ => (jacobianWithin_mulVec ..).symm

/-- Evolution of the tangent: defect + linear + curvature. -/
theorem cdat_tangent {t : 𝓡} {u : AsymptoticVector3 → AsymptoticVector3} {x : AsymptoticVector3}
    (hg : RegularAt (uncurry G) (t, x)) (hu : RegularAt u x)
    (y x' y' : AsymptoticVector3) :
    HasRegularDerivAlongAt ((t, x), y) ((1, x'), y') (tangent G)
      (dirDerivWithin univ y (Material.rate t u G) x +
       dirDerivWithin univ (y' - dirDerivWithin univ y u x) (G t) x +
       dirDerivWithin univ (x' - u x) (dirDerivWithin univ y (G t)) x) := by
  let J := fun s => jacobianWithin univ (G s)
  have j : RegularAt (uncurry J) (t, x) := Material.spatial_jacobianWithin hg
  rw [show tangent G = (fun p => uncurry J p.1 *ᵥ p.2) from
    funext fun _ => (jacobianWithin_mulVec ..).symm]
  refine ((HasRegularDerivAlongAt.id.fst.after
    (uncurry J) j).mulVec HasRegularDerivAlongAt.id.snd).of_eq ?_
  rw [dirDerivWithin_drift u j, Material.rate_jacobianWithin hu hg]
  dsimp only [uncurry, J]
  rw [Matrix.add_mulVec, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, jacobianWithin_mulVec,
    (Material.slice hg).dirDerivWithin_of_jacobianWithin, ← jacobianWithin_mulVec
      (f := G t) (v := y' - _), Matrix.mulVec_sub,
    jacobianWithin_mulVec (f := u)]
  abel

/-- Small relative errors close a variation bound in moving coordinates.
No control on the trajectory itself, provided it stays in S. -/
theorem variation {a b : 𝓡} {u : 𝓡 → AsymptoticVector3 → AsymptoticVector3}
    {x x' y y' : 𝓡 → AsymptoticVector3} {R : ℝ}
    (hs : IsOpen S) (hg : RegularOn (uncurry G) S)
    (nx : NearlyInternalOn x (uIcc a b)) (ny : NearlyInternalOn y (uIcc a b))
    (dx : ∀ t ∈ uIcc a b, HasDerivWithinAt x (x' t) (uIcc a b) t)
    (dy : ∀ t ∈ uIcc a b, HasDerivWithinAt y (y' t) (uIcc a b) t)
    (stays : ∀ t ∈ uIcc a b, (t, x t) ∈ S)
    (hu : ∀ t ∈ uIcc a b, RegularAt (u t) (x t))
    (small : ∀ t ∈ uIcc a b,
      let budget := R * ‖dirDerivWithin univ (y t) (G t) (x t)‖
      ‖dirDerivWithin univ (y t) (Material.rate t (u t) G) (x t)‖ ≤ budget ∧
      ‖dirDerivWithin univ (y' t - dirDerivWithin univ (y t) (u t) (x t)) (G t) (x t)‖ ≤ budget ∧
      ‖dirDerivWithin univ (x' t - u t (x t)) (dirDerivWithin univ (y t) (G t)) (x t)‖ ≤ budget)
    (hR : 0 ≤ R) (gap : R * ‖b - a‖ < 1) :
    let z := fun t => dirDerivWithin univ (y t) (G t) (x t)
    ‖z b‖ ≤ ‖z a‖ ∧ ‖z b - z a‖ ≤ R * ‖b - a‖ * ‖z a‖ := by
  intro z
  have n : NearlyInternalOn z (uIcc a b) :=
    (reg_tangent hs hg).ni.comp ((NearlyInternalOn.id.prod nx).prod ny)
      fun t ht => ⟨stays t ht, trivial⟩
  exact n.small_gronwall
    (fun t ht => (cdat_tangent (hg.regAt (hs.mem_nhds (stays t ht))) (hu t ht)
      (y t) (x' t) (y' t)).along (γ := fun s => ((s, x s), y s))
      ((hasDerivWithinAt_timeGraph (dx t ht)).prodMk (dy t ht)))
    (fun t ht => let h := small t ht; um_add (um_add h.1 h.2.1) h.2.2)
    hR gap

end Material

/-! ## Exactly advected gauges

For a reference field H. Today's actual trajectory y and
variation d along it may be driven by two different fields v, K.
-/

/-- A triple of transported scalars on an open set. -/
structure Lyap (q H : 𝓡 → AsymptoticVector3 → AsymptoticVector3)
    (S : Set (𝓡 × AsymptoticVector3)) : Prop where
  isOpen : IsOpen S
  reg : RegularOn (Function.uncurry q) S
  space {t x} : (t, x) ∈ S → RegularAt (H t) x
  rate {t x} : (t, x) ∈ S → Material.rate t (H t) q x = 0

namespace Lyap

/-- Measured variation. -/
def z (q : 𝓡 → AsymptoticVector3 → AsymptoticVector3)
    (y d : 𝓡 → AsymptoticVector3) (t : 𝓡) : AsymptoticVector3 :=
  jacobianWithin univ (q t) (y t) *ᵥ d t

/-- Sufficient condition to control linear amplification at a point.
`v` is the actual field. `K` gives the linearization, for example `K = v`
or `K = H`. Spatial arguments only (fields already evaluated at a time).
Two smallness conditions: position drift paired with coordinate curvature,
and deviation of the linearization itself. -/
structure Cheap (q H v K : AsymptoticVector3 → AsymptoticVector3)
    (x : AsymptoticVector3) (R : ℝ) : Prop where
  curve (d) : ‖dirDerivWithin univ d (jacobianWithin univ q) x *ᵥ (v x - H x)‖ ≤
    R * ‖jacobianWithin univ q x *ᵥ d‖
  linear (d) : ‖jacobianWithin univ q x *ᵥ
    ((jacobianWithin univ K x - jacobianWithin univ H x) *ᵥ d)‖ ≤
    R * ‖jacobianWithin univ q x *ᵥ d‖

variable {q H v K : 𝓡 → AsymptoticVector3 → AsymptoticVector3} {S : Set (𝓡 × AsymptoticVector3)}
variable {a b t : 𝓡} {x : AsymptoticVector3} {y d : 𝓡 → AsymptoticVector3} {R : ℝ}

private theorem regAt (g : Lyap q H S) (hx : (t, x) ∈ S) :
    RegularAt (uncurry q) (t, x) :=
  g.reg.regAt (g.isOpen.mem_nhds hx)

theorem advects (g : Lyap q H S) (hx : (t, x) ∈ S) :
    Material.rate t (H t) q =ᶠ[𝓝 x] fun _ => 0 :=
  (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually
    (show ∀ᶠ p in 𝓝 (t, x), p ∈ S from g.isOpen.mem_nhds hx) |>.mono fun _ hz => g.rate hz

theorem from_inv {I U} {f : 𝓡 → AsymptoticVector3 → AsymptoticVector3} (oi : IsOpen I) (ou : IsOpen U)
    (reg : RegularOn (Function.uncurry q) (I ×ˢ U))
    (space : ∀ t ∈ I, ∀ x ∈ U, RegularAt (H t) x)
    (inv : ∀ t ∈ I, BijOn (f t) U U ∧ LeftInvOn (q t) (f t) U)
    (ode : ∀ t ∈ I, ∀ x ∈ U, HasDerivAt (fun s => f s x) (H t (f t x)) t) :
    Lyap q H (I ×ˢ U) := by
  refine ⟨oi.prod ou, reg, fun h => space _ h.1 _ h.2, ?_⟩
  intro t x h
  obtain ⟨z, hz, rfl⟩ := (inv t h.1).1.surjOn h.2
  have r := reg.regAt ((oi.prod ou).mem_nhds h)
  have d := (r.cdat (1, H t (f t z))).along
    (hasDerivWithinAt_timeGraph ((ode t h.1 z hz).hasDerivWithinAt (s := univ)))
  exact (d.hasDerivAt univ_mem).unique ((hasDerivAt_const t z).congr_of_eventuallyEq
    (eventually_of_mem (oi.mem_nhds h.1) fun _ hs => (inv _ hs).2 hz))

theorem drift (g : Lyap q H S)
    (hy : CTraj v y (uIcc a b)) (stays : ∀ t ∈ uIcc a b, (t, y t) ∈ S)
    (speed : ∀ t ∈ uIcc a b, ‖jacobianWithin univ (q t) (y t) *ᵥ (v t (y t) - H t (y t))‖ ≤ R) :
    ‖q b (y b) - q a (y a)‖ ≤ R * ‖b - a‖ := by
  rw [mul_comm]
  refine (g.reg.ni.comp (NearlyInternalOn.id.prod hy.ni) stays).norm_sub_le'
    (fun t ht => ?_) speed
  have r := g.regAt (stays t ht)
  refine ((r.cdat _).along (hasDerivWithinAt_timeGraph (hy.deriv t ht))).congr_deriv ?_
  rw [Material.dirDerivWithin_drift (H t) r, g.rate (stays t ht), zero_add, jacobianWithin_mulVec]

theorem determinant (g : Lyap q v S)
    (hy : CTraj v y (uIcc a b)) (stays : ∀ t ∈ uIcc a b, (t, y t) ∈ S)
    (div : ∀ t ∈ uIcc a b, cdiv univ (v t) (y t) = 0) :
    (jacobianWithin univ (q b) (y b)).det = (jacobianWithin univ (q a) (y a)).det := by
  have r : RegularOn (uncurry fun t x => (jacobianWithin univ (q t) x).det) S :=
    (g.reg.jacobianWithin_slice g.isOpen).det
  refine (r.ni.comp (NearlyInternalOn.id.prod hy.ni) stays).eq_of_deriv_zero fun t ht => ?_
  have h := stays t ht
  have c : Material.Change t (v t) (fun _ => 0) q (y t) :=
    ⟨g.space h, .const _, g.regAt h, g.advects h⟩
  refine (((r.regAt (g.isOpen.mem_nhds h)).cdat _).along
    (hasDerivWithinAt_timeGraph (hy.deriv t ht))).congr_deriv
    (c.rate_det.trans ?_)
  rw [div t ht]
  simp [cdiv, dirDerivWithin_const]

theorem variation (g : Lyap q H S)
    (hy : CTraj v y (uIcc a b)) (stays : ∀ t ∈ uIcc a b, (t, y t) ∈ S)
    (hd : CTraj (clin K y) d (uIcc a b))
    (small : ∀ t ∈ uIcc a b, Cheap (q t) (H t) (v t) (K t) (y t) R)
    (hR : 0 ≤ R) (gap : R * ‖b - a‖ < 1) :
    ‖z q y d b‖ ≤ ‖z q y d a‖ ∧
    ‖z q y d b - z q y d a‖ ≤ R * ‖b - a‖ * ‖z q y d a‖ := by
  simp only [z, jacobianWithin_mulVec]
  refine Material.variation g.isOpen g.reg hy.ni hd.ni hy.deriv hd.deriv stays
    (fun t ht => g.space (stays t ht)) ?_ hR gap
  intro t ht
  dsimp only
  have h := stays t ht
  refine ⟨?_, ?_, ?_⟩
  · rw [← cds_singleton, cds_congr_nhds (g.advects h), cds_singleton, dirDerivWithin_const, norm_zero]
    positivity
  · have e := (small t ht).linear (d t)
    rw [Matrix.sub_mulVec] at e
    simpa only [clin_eq_dirDerivWithin, jacobianWithin_mulVec] using e
  · have r := Material.slice (g.regAt h)
    rw [r.dirDerivWithin_comm, ← r.dirDerivWithin_of_jacobianWithin]
    simpa only [jacobianWithin_mulVec] using (small t ht).curve (d t)

theorem invariant (g : Lyap q v S)
    (hy : CTraj v y (uIcc a b)) (stays : ∀ t ∈ uIcc a b, (t, y t) ∈ S)
    (hd : CTraj (clin v y) d (uIcc a b)) :
    jacobianWithin univ (q b) (y b) *ᵥ d b = jacobianWithin univ (q a) (y a) *ᵥ d a := by
  have h := (g.variation hy stays hd (R := 0)
    (fun _ _ => ⟨by simp, by simp⟩) le_rfl (by simp)).2
  simpa [sub_eq_zero, z] using h

/-! ## Cost estimates

Wrap a variation estimate by Jacobian bounds; the matrices are
the spatial differentials of the gauge at the two ends.
-/

theorem cost_bound {A B : AsymptoticMatrix3} {x y : AsymptoticVector3} {M N : ℝ}
    (bound : ‖B *ᵥ y‖ ≤ ‖A *ᵥ x‖) (jac : ‖A‖ ≤ M)
    (hn : 0 ≤ N) (inv : ∀ z, ‖z‖ ≤ N * ‖B *ᵥ z‖) :
    ‖y‖ ≤ N * M * ‖x‖ := by
  rw [mul_assoc]
  refine (inv y).trans (mul_le_mul_of_nonneg_left (bound.trans ?_) hn)
  exact (norm_mulVec_le ..).trans (mul_le_mul_of_nonneg_right jac (norm_nonneg _))

theorem cost_via_det {A B : AsymptoticMatrix3} {x y : AsymptoticVector3} {M : ℝ}
    (bound : ‖B *ᵥ y‖ ≤ ‖A *ᵥ x‖)
    (jac : ‖A‖ ≤ M) (jac' : ‖B‖ ≤ M) (det : B.det = 1) :
    ‖y‖ ≤ M ^ 3 * ‖x‖ := by
  rw [pow_succ]
  exact cost_bound bound jac (sq_nonneg M) (norm_le_mulVec (by simp [det]) jac')

section

/-! Criteria for the cheapness hypothesis. It can be important to
test the curvature **relative to the Jacobian**; see `cheap'`. -/

variable {g u w L : AsymptoticVector3 → AsymptoticVector3} {D N : ℝ}

theorem cheap'
    (inv : ∀ d, ‖d‖ ≤ N * ‖jacobianWithin univ g x *ᵥ d‖)
    (hess : ∀ d, ‖dirDerivWithin univ d (jacobianWithin univ g) x‖ ≤
      D * ‖jacobianWithin univ g x *ᵥ d‖)
    (pos : D * ‖w x - u x‖ ≤ R)
    (lin : ‖jacobianWithin univ g x‖ * N * ‖jacobianWithin univ L x - jacobianWithin univ u x‖ ≤ R) :
    Cheap g u w L x R := by
  constructor
  · intro d
    refine (norm_mulVec_le ..).trans ((mul_le_mul_of_nonneg_right
      (hess d) (norm_nonneg _)).trans ?_)
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right pos (norm_nonneg _)
  · intro d
    refine (norm_mulVec_le ..).trans (le_trans ?_
      (mul_le_mul_of_nonneg_right lin (norm_nonneg _)))
    exact (mul_le_mul_of_nonneg_left
      ((norm_mulVec_le ..).trans (mul_le_mul_of_nonneg_left (inv d) (norm_nonneg _)))
      (norm_nonneg _)).trans_eq (by ring)

theorem cheap (hD : 0 ≤ D)
    (inv : ∀ d, ‖d‖ ≤ N * ‖jacobianWithin univ g x *ᵥ d‖)
    (hess : ∀ d, ‖dirDerivWithin univ d (jacobianWithin univ g) x‖ ≤ D * ‖d‖)
    (pos : D * N * ‖w x - u x‖ ≤ R)
    (lin : ‖jacobianWithin univ g x‖ * N * ‖jacobianWithin univ L x - jacobianWithin univ u x‖ ≤ R) :
    Cheap g u w L x R :=
  cheap' inv (fun d => by
    rw [mul_assoc]
    exact (hess d).trans (mul_le_mul_of_nonneg_left (inv d) hD)) pos lin

end

end Lyap

end Flow

end

end OAI.Analysis.AsymptoticField
