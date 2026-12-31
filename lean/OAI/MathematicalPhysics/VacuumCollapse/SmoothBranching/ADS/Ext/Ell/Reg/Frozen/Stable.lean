module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Reg.Frozen.Model
import Mathlib.Data.Set.Finite.List

/-!
# Schauder stability of the model systems

We prove that our algebraic tests on the principal symbols imply
stability, by using the Liouville theorem from `Reg.Model`.

1. Magnification calculations. Zoom, centering on the boundary or
   away from it, with Taylor polynomial subtracted.
2. Blow-up limit at an infinitesimal pair. Compactness gives
   a Liouville problem on the full or half-space.
3. Conclusion: a smallness improvement in Hölder norms, for all
   nearby symbols. See `Frozen.stable`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Reg.Frozen

set_option autoImplicit false

noncomputable section

open Filter Set Metric Ultra
open scoped Topology FastInstances FastInstances.Normed

variable {n : ℕ} {E G F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {s : Option (Fin n)} {α : ℝ}

/-!
## Part 1. Magnifying at a pair

This part gives the scaling computations for the stability proof.
Suppose we have a bounded solution to a frozen problem, with small
errors. On zooming in around a point, subtracting a Taylor polynomial,
and renormalizing at the scale dictated by the Hessian Hölder bound,
we again get a solution with small errors. At a boundary we center at
a boundary point, thus also controlling the boundary condition via
its Taylor remainder.

The next part takes a blow-up limit.
-/

section
open SmoothBranching.Extensions

/-! ### Quadratic polynomial -/

def quad (a : E) (L : V n →L[ℝ] E) (H : V n →L[ℝ] V n →L[ℝ] E) (y : V n) : E :=
  a + L y + (2:ℝ)⁻¹ • H y y

theorem cd_quad {a : E} {L : V n →L[ℝ] E} {H : V n →L[ℝ] V n →L[ℝ] E} :
    ContDiff ℝ 2 (quad a L H) := by
  unfold quad; fun_prop

theorem has_quad {a : E} {L : V n →L[ℝ] E} {H : V n →L[ℝ] V n →L[ℝ] E}
    (hs : ∀ y z, H y z = H z y) (y : V n) :
    HasFDerivAt (quad a L H) (L + H y) y := by
  refine (L.hasFDerivAt.const_add _).add ?_
  have eq : H y = (2:ℝ)⁻¹ • (H y + H.flip y) := by
    rw [show H.flip y = H y from ContinuousLinearMap.ext (fun z => hs z y),
      ← two_smul ℝ, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]
  rw [eq]
  exact (H.hasFDerivAt.clm_apply (hasFDerivAt_id y)).const_smul _

def pol (u : V n → E) (x y : V n) : E :=
  quad (u x) (fderiv ℝ u x) (fderiv ℝ (fderiv ℝ u) x) (y-x)

def coordGrad : (V n →L[ℝ] E) →L[ℝ] Grad n E :=
  .pi (fun i => .apply ℝ E (e i))

variable {u : V n → E} {x y : V n}

theorem cd_pol : ContDiffAt ℝ 2 (pol u x) y :=
  (cd_quad.comp (contDiff_id.sub contDiff_const)).contDiffAt

theorem pol_self (u : V n → E) (x : V n) : pol u x x = u x := by
  simp [pol, quad]

theorem grad_pol (h : ContDiffAt ℝ 2 u x) (y : V n) :
    grad (pol u x) y = grad u x + fderiv ℝ (grad u) x (y-x) := by
  change coordGrad (fderiv ℝ (pol u x) y) =
    coordGrad (fderiv ℝ u x) + fderiv ℝ (coordGrad ∘ fderiv ℝ u) x (y-x)
  have hd := (h.fderiv_right (m := 1) le_rfl).differentiableAt (by simp)
  have hp : HasFDerivAt (pol u x) (fderiv ℝ u x + fderiv ℝ (fderiv ℝ u) x (y-x)) y :=
    (has_quad (h.isSymmSndFDerivAt (by simp)) _).comp y ((hasFDerivAt_id y).sub_const x)
  rw [hp.fderiv, map_add, (coordGrad.hasFDerivAt.comp x hd.hasFDerivAt).fderiv]
  rfl

theorem hess_pol (h : ContDiffAt ℝ 2 u x) (y : V n) :
    hess (pol u x) y = hess u x := by
  funext i
  rw [← pd_grad cd_pol, ← pd_grad h, funext (grad_pol h), pd, pd]
  let L := fderiv ℝ (grad u) x
  have hq : HasFDerivAt (fun z => grad u x + L (z-x)) L y :=
    (L.hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const x)).const_add _
  rw [hq.fderiv]

/-! ### Assembling HB bounds -/

variable {k : ℕ} {R δ C : ℝ} {t : Set (V n)}

public theorem hb_zero (hd : ∀ x ∈ t, ContDiffAt ℝ 0 u x)
    (hb : ∀ x ∈ t, ‖u x‖ ≤ C)
    (hh : ∀ x ∈ t, ∀ y ∈ t, ‖u x - u y‖ ≤ C * dist x y ^ α) :
    HB α 0 t u C where
  cd := hd
  bound l hl := by cases l with
    | nil => exact hb
    | cons => simp at hl
  holder l hl := by cases l with
    | nil => exact hh
    | cons => simp at hl

public theorem hb_step (hd : ∀ x ∈ t, ContDiffAt ℝ (k+1) u x)
    (hb : ∀ x ∈ t, ‖u x‖ ≤ C)
    (hh : ∀ x ∈ t, ∀ y ∈ t, ‖u x - u y‖ ≤ C * dist x y ^ α)
    (hp : ∀ i, HB α k t (pd i u) C) :
    HB α (k+1) t u C where
  cd := by simpa only [Nat.cast_succ]
  bound l hl := by
    cases l using List.reverseRecOn with
    | nil => exact hb
    | append_singleton l i =>
      rw [pds_append]
      exact (hp i).bound l (by simpa using hl)
  holder l hl := by
    cases l using List.reverseRecOn with
    | nil => exact hh
    | append_singleton l i =>
      rw [pds_append]
      exact (hp i).holder l (by simpa using hl)

def incCost (n : ℕ) (α R C : ℝ) :=
  max C (max (n * C * R) (n * C * (R+R)^(1-α)))

public theorem split_dist (hα : α ∈ Ioo 0 1) {d : ℝ} (hd : 0 ≤ d) :
    d^(1-α) * d^α = d := by
  rcases hd.eq_or_lt with rfl|h
  · rw [Real.zero_rpow hα.1.ne', mul_zero]
  · rw [← Real.rpow_add h, sub_add_cancel, Real.rpow_one]

public theorem patch_zero (s : Option (Fin n)) (hR : 0 < R) :
    (0 : V n) ∈ patch s R := ⟨mem_ball_self hR, dom_zero s⟩

theorem hb_mvt (hα : α ∈ Ioo 0 1) (hR : 0 < R) (hC : 0 ≤ C)
    (hd : ∀ x ∈ patch s R, ContDiffAt ℝ (k+1) u x)
    (hz : u 0 = 0) (hp : ∀ i, HB α k (patch s R) (pd i u) C) :
    HB α (k+1) (patch s R) u (incCost n α R C) := by
  have hm x y := @mvt _ _ _ _ u x y _ C (patch_convex s R)
    (fun x hx => (hd x hx).differentiableAt (by simp))
    (fun x hx i => (hp i).val x hx)
  have hn := mul_nonneg (Nat.cast_nonneg n) hC
  refine hb_step hd (fun x hx => ?_) (fun x hx y hy => ?_)
    fun i => (hp i).mono (le_max_left ..)
  · simpa only [hz, sub_zero] using (hm _ _ hx (patch_zero s hR)).trans
      ((mul_le_mul_of_nonneg_left (mem_ball.mp hx.1).le hn).trans
        (show _ ≤ incCost n α R C from le_max_of_le_right (le_max_left ..)))
  · have hxy := (dist_triangle_right x y 0).trans
      (add_le_add (mem_ball.mp hx.1).le (mem_ball.mp hy.1).le)
    refine (hm _ _ hx hy).trans ?_
    calc
      _ = n*C * dist x y^(1-α) * dist x y^α := by rw [mul_assoc (↑n*C), split_dist hα dist_nonneg]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_of_le_right (le_max_of_le_right
        (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow dist_nonneg hxy (sub_nonneg.mpr hα.2.le)) hn))) (by positivity)

public def cost (n : ℕ) (α R : ℝ) :=
  incCost n α R (incCost n α R (max 1 (R^α)))

omit [NormedSpace ℝ E] in
public theorem hess_entry (H : Hess n E) (i j) : ‖H i j‖ ≤ ‖H‖ :=
  (norm_le_pi_norm _ j).trans (norm_le_pi_norm _ i)

theorem hb_cost (hα : α ∈ Ioo 0 1) (hR : 0 < R)
    (hd : ∀ x ∈ patch s R, ContDiffAt ℝ 2 u x)
    (hz : u 0 = 0) (hg : grad u 0 = 0) (hh : hess u 0 = 0)
    (hq : ∀ x ∈ patch s R, ∀ y ∈ patch s R,
      ‖hess u x - hess u y‖ ≤ dist x y ^ α) :
    HB α 2 (patch s R) u (cost n α R) := by
  have h0 : 0 ≤ max 1 (R^α) := le_max_of_le_left zero_le_one
  refine hb_mvt hα hR (le_max_of_le_left h0) hd hz fun j => ?_
  have hd' x hx := (hd x hx).pd (m := 1) j le_rfl
  refine hb_mvt hα hR h0 hd' (congrFun hg j) fun i =>
    hb_zero (fun x hx => (hd' x hx).pd i le_rfl) ?_ ?_
  · intro x hx
    have hb := hq x hx 0 (patch_zero s hR)
    rw [hh, sub_zero] at hb
    exact (hess_entry _ i j).trans (hb.trans (le_max_of_le_right
      (Real.rpow_le_rpow dist_nonneg (mem_ball.mp hx.1).le hα.1.le)))
  · intro x hx y hy
    exact (hess_entry _ i j).trans ((hq x hx y hy).trans
      (le_mul_of_one_le_left (by positivity) (le_max_left ..)))

/-! ### Rescaling a trial function -/

public structure Trial (α : ℝ) (s : Option (Fin n)) (δ : ℝ)
    (A : BulkSym n E G) (B : BoundarySym n E F) (R : ℝ) (u : V n → E) : Prop where
  norm : HB α 2 (patch s (R+1)) u 1
  small : ∀ x ∈ patch s (R+1), ‖u x‖ ≤ δ
  residual : HB α 0 (patch s (R+1)) (fun x => A (hess u x)) δ
  boundary : ∃ g, HB α 1 (patch s (R+1)) g δ ∧
    ∀ x ∈ ball 0 (R+1) ∩ edge s, B (grad u x) = g x

variable {A : BulkSym n E G} {B : BoundarySym n E F} {r : ℝ}

public theorem Trial.cd (h : Trial α s δ A B R u) (hx : x ∈ patch s (R+1)) :
    ContDiffAt ℝ 2 u x := h.norm.cd x hx

theorem Trial.diff (h : Trial α s δ A B R u)
    (hx : x ∈ patch s (R+1)) (hy : y ∈ patch s (R+1)) :
    ‖hess u x - hess u y‖ ≤ dist x y ^ α :=
  have h0 := Real.rpow_nonneg (dist_nonneg (x := x) (y := y)) α
  (pi_norm_le_iff_of_nonneg h0).mpr fun i => (pi_norm_le_iff_of_nonneg h0).mpr fun j =>
    (h.norm.holder [i, j] le_rfl x hx y hy).trans_eq (one_mul _)

theorem edge_line (hx : x ∈ edge s) (hy : y ∈ edge s) (t : ℝ) :
    x + t • (y-x) ∈ edge s := by
  cases s with
  | none => exact hx.elim
  | some ν =>
    change x ν = 0 at hx
    change y ν = 0 at hy
    change x ν + t * (y ν - x ν) = 0
    rw [hx, hy, sub_self, mul_zero, add_zero]

theorem along (h : DifferentiableAt ℝ u x) (v : V n) :
    HasDerivAt (fun t : ℝ => u (x + t • v)) (fderiv ℝ u x v) 0 := by
  have h₀ : HasFDerivAt u (fderiv ℝ u x) (x + (0:ℝ) • v) := by
    rw [zero_smul, add_zero]; exact h.hasFDerivAt
  exact h₀.comp_hasDerivAt 0 (line ..)

theorem Trial.rem_side (h : Trial α s δ A B R u) (hα : 0 ≤ α)
    (hx : x ∈ patch s (R+1)) (hy : y ∈ patch s (R+1))
    (he : x ∈ edge s) (he' : y ∈ edge s) :
    ‖B (grad (u - pol u x) y)‖ ≤ n * δ * dist y x ^ α * dist y x := by
  obtain ⟨g, hg, hb⟩ := h.boundary
  let c (t : ℝ) := x + t • (y-x)
  have hc : ∀ᶠ t in 𝓝 (0:ℝ), c t ∈ ball 0 (R+1) :=
    (line x (y-x) 0).continuousAt.eventually (isOpen_ball.mem_nhds
      (by simpa using hx.1))
  have hder : B (fderiv ℝ (grad u) x (y-x)) = fderiv ℝ g x (y-x) :=
    (B.hasFDerivAt.comp_hasDerivAt 0 (along (diff_grad (h.cd hx)) (y-x))).unique
      ((along (hg.differentiableAt x hx) (y-x)).congr_of_eventuallyEq (hc.mono
        fun t ht => hb _ ⟨ht, edge_line he he' t⟩))
  rw [grad_sub (h.cd hy) cd_pol, grad_pol (h.cd hx), map_sub, map_add,
    hder, hb x ⟨hx.1, he⟩, hb y ⟨hy.1, he'⟩, ← sub_sub]
  exact hg.taylor hα (patch_convex ..) hx hy

public def magnify (α : ℝ) (u : V n → E) (x : V n) (r : ℝ) : V n → E :=
  (r^2 * r^α)⁻¹ • ((u - pol u x) ∘ zoom x r)

namespace Trial

public theorem hessian (h : Trial α s δ A B R u) (hr : 0 < r)
    (hx : x ∈ patch s (R+1)) (hy : zoom x r y ∈ patch s (R+1)) :
    hess (magnify α u x r) y =
      (r^α)⁻¹ • (hess u (zoom x r y) - hess u x) := by
  rw [magnify, hess_smul, hess_zoom, hess_sub (h.cd hy) cd_pol,
    hess_pol (h.cd hx), smul_smul, mul_inv_rev, mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero 2 hr.ne'), mul_one]

public theorem holder (h : Trial α s δ A B R u) (hr : 0 < r) {z : V n}
    (hx : x ∈ patch s (R+1)) (hy : zoom x r y ∈ patch s (R+1))
    (hz : zoom x r z ∈ patch s (R+1)) :
    ‖hess (magnify α u x r) y - hess (magnify α u x r) z‖ ≤ dist y z ^ α := by
  rw [h.hessian hr hx hy, h.hessian hr hx hz, ← smul_sub, sub_sub_sub_cancel_right,
    norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity)]
  refine (h.diff hy hz).trans_eq ?_
  rw [dist_zoom, abs_of_pos hr, Real.mul_rpow hr.le dist_nonneg]

public theorem dist_center (hr : 0 < r) (x y : V n) :
    dist (zoom x r y) x = r * ‖y‖ := by
  rw [zoom, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]

public theorem bulk_bound (h : Trial α s δ A B R u) (hr : 0 < r)
    (hx : x ∈ patch s (R+1)) (hy : zoom x r y ∈ patch s (R+1)) :
    ‖A (hess (magnify α u x r) y)‖ ≤ δ * ‖y‖ ^ α := by
  rw [h.hessian hr hx hy, map_smul, map_sub, norm_smul,
    Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity)]
  refine (h.residual.diff _ hy _ hx).trans_eq ?_
  rw [dist_center hr, Real.mul_rpow hr.le (norm_nonneg _), mul_left_comm]

public theorem side_bound (h : Trial α s δ A B R u) (hα : 0 ≤ α) (hr : 0 < r)
    (hx : x ∈ patch s (R+1)) (hy : zoom x r y ∈ patch s (R+1))
    (he : x ∈ edge s) (he' : zoom x r y ∈ edge s) :
    ‖B (grad (magnify α u x r) y)‖ ≤ n * δ * ‖y‖ ^ α * ‖y‖ := by
  rw [magnify, grad_smul, grad_zoom, map_smul, map_smul, norm_smul, norm_smul,
    Real.norm_of_nonneg hr.le, Real.norm_of_nonneg (by positivity),
    inv_mul_le_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left (h.rem_side hα hx hy he he') hr.le).trans_eq ?_
  rw [dist_center hr, Real.mul_rpow hr.le (norm_nonneg _)]
  ring

public theorem hb (h : Trial α s δ A B R u) (hα : α ∈ Ioo 0 1) (hr : 0 < r)
    {t : Option (Fin n)} {L : ℝ} (hL : 0 < L)
    (hm : MapsTo (zoom x r) (patch t L) (patch s (R+1))) :
    HB α 2 (patch t L) (magnify α u x r) (cost n α L) := by
  have hz := hm (patch_zero t hL)
  have hx := zoom_zero x r ▸ hz
  refine hb_cost hα hL (fun y hy => ?_) ?_ ?_ ?_
    (fun _ hy _ hw => h.holder hr hx (hm hy) (hm hw))
  · exact (((h.cd (hm hy)).sub (cd_pol (u := u) (x := x))).comp y
      (contDiff_zoom x r).contDiffAt).const_smul (r^2 * r^α)⁻¹
  · rw [magnify, Pi.smul_apply, Function.comp_apply, zoom_zero, Pi.sub_apply,
      pol_self, sub_self, smul_zero]
  · rw [magnify, grad_smul, grad_zoom, zoom_zero, grad_sub (h.cd hx) cd_pol,
      grad_pol (h.cd hx), sub_self, map_zero, add_zero, sub_self, smul_zero, smul_zero]
  · rw [h.hessian hr hx hz, zoom_zero, sub_self, smul_zero]

end Trial

end

/-!
## Part 2. Stability: blow-up at a tiny pair

If the error is infinitesimal, we claim the Hessian Hölder quotient
at any infinitesimal pair is infinitesimal. Indeed, zoom around
one point of the pair and divide at the natural scale after
subtracting the Taylor polynomial. Compactness gives a solution
on the full space with globally Hölder Hessian. (Near the boundary,
recenter there, obtaining instead a half-space solution.)

By our Liouville theorem, that Hessian is constant; this proves the claim.
-/

section

/-! ### Where to center the zoom -/

structure View (s t : Option (Fin n)) (R r : Hy ℝ) (c : Hy (V n)) : Prop where
  pos : Ev (0 < r)
  same : ∀ ν, t = some ν → s = some ν
  maps : ∀ y : Hy (V n), ‖y‖ ≲ 1 →
    Ev (zoom c r y ∈ patch s (R+1) ↔ y ∈ domain t)
  edge : ∀ y ∈ edge t, Ev (c ∈ edge s ∧ zoom c r y ∈ edge s)

variable {t : Option (Fin n)} {R r : Hy ℝ} {x c : Hy (V n)}

theorem zoom_ball (hr : Ev (0 < r)) (hr' : r ≺ 1) (hx : Ev (x ∈ ball 0 R))
    (hc : dist x c ≲ r)
    (y : Hy (V n)) (hy : ‖y‖ ≲ 1) :
    Ev (zoom c r y ∈ ball 0 (R+1)) := by
  have ha : Halo c (zoom c r y) := by
    apply Bound.trans_strict _ hr'
    simpa only [mul_one] using
      (Bound.of_ev_eq (hr.mono (fun h => Trial.dist_center h c y))).trans (.mul .rfl hy)
  have hb : Halo c x := hc.trans_strict hr'
  filter_upwards [hx, (hb.symm.trans ha).ball zero_lt_one] with _ hx hy
  exact mem_ball.mpr ((dist_triangle _ x _).trans_lt
    ((add_lt_add (mem_ball.mp hy) (mem_ball.mp hx)).trans_eq (add_comm ..)))

theorem view (hr : Ev (0 < r)) (hr' : r ≺ 1) (hx : Ev (x ∈ patch s R)) :
    ∃ t, ∃ c : Hy (V n), dist x c ≲ r ∧ View s t R r c := by
  have hd : dist x x ≲ r := by simpa only [dist_self] using Bound.zero (y := @r)
  cases s with
  | none =>
    refine ⟨none, x, hd, hr, fun _ => id, fun y hy => ?_, fun _ he => he.elim⟩
    exact (zoom_ball hr hr' hx.left hd y hy).mono fun h =>
      ⟨fun _ => trivial, fun _ => ⟨h, trivial⟩⟩
  | some ν =>
    by_cases h : x ν ≲ r
    · let c : Hy (V n) := x - x ν • e ν
      have hc : dist x c ≲ r := by
        simpa only [c, dist_eq_norm, sub_sub_cancel, norm_smul, e, Pi.norm_single,
          norm_one, mul_one, Real.norm_eq_abs] using h.abs
      have ht : Ev (Tan (some ν) c) := by
        refine .of_forall fun μ hμ => ?_
        obtain rfl := Option.some.inj hμ
        simp [c, e]
      refine ⟨some ν, c, hc, hr, fun _ => id, fun y hy => ?_, fun y hy => ?_⟩
      · filter_upwards [zoom_ball hr hr' hx.left hc y hy, ht, hr] with _ hb ht hr
        exact (and_iff_right hb).trans (ht.dom_zoom hr y)
      · filter_upwards [ht, hr] with _ ht hr
        exact ⟨ht _ rfl, (ht.edge_zoom hr y).mpr hy⟩
    · refine ⟨none, x, hd, hr, by simp, fun y hy => ?_, fun _ he => he.elim⟩
      have hcoord : y ν ≲ 1 :=
        (Bound.of_abs_le (.of_forall ((norm_le_pi_norm y ν).trans (le_abs_self _)))).trans hy
      have hl : r * y ν ≺ x ν := by
        apply Bound.trans_strict _ h
        simpa only [mul_one] using (Bound.refl r).mul hcoord
      filter_upwards [hx, zoom_ball hr hr' hx.left hd y hy, hl.lt] with _ hx hb hl
      refine ⟨fun _ => trivial, fun _ => ⟨hb, ?_⟩⟩
      rw [abs_of_nonneg (show 0 ≤ x ν from hx.2), abs_lt] at hl
      exact neg_le_iff_add_nonneg'.mp hl.1.le

theorem View.center (h : View s t R r c) : Ev (c ∈ patch s (R+1)) := by
  simpa only [zoom_zero] using (h.maps 0 (.const _)).mono fun hm => hm.mpr (dom_zero t)

theorem View.standard (h : View s t R r c) {y} (hy : y ∈ domain t) :
    Ev (zoom c r y ∈ patch s (R+1)) :=
  (h.maps y (.const _)).mono fun hm => hm.mpr hy

theorem View.patch (h : View s t R r c) (L : ℝ) :
    Ev (MapsTo (zoom c r) (patch t L) (patch s (R+1))) := by
  refine ev_forall.mpr fun y => ev_imp.mpr fun hy => ?_
  have hb : ‖y‖ ≲ 1 := bound_one_iff.mpr ⟨L, by
    simpa using hy.left.mono (fun hy => (mem_ball.mp hy).le)⟩
  filter_upwards [hy, h.maps y hb] with _ hy hm using hm.mpr hy.2

/-! ### Zoom limit -/

theorem near_eval {L : E →L[ℝ] F} {l : Hy (E →L[ℝ] F)}
    {X : E} {z : Hy E} (h : Near (𝓝 L) l) (h' : Near (𝓝 X) z) :
    Near (𝓝 (L X)) (l z) :=
  (continuous_fst.clm_apply continuous_snd).continuousAt.tendsto.comp
    (h.tendsto.prodMk_nhds h'.tendsto)

public structure Seq (α : ℝ) (s : Option (Fin n)) (g : Mat n n)
    (A : BulkSym n E G) (B : BoundarySym n E F) (R : Hy ℝ)
    (u : Hy (V n → E)) where
  alpha : α ∈ Ioo 0 1
  test : Test s g A B
  δ : Hy ℝ
  a : Hy (BulkSym n E G)
  b : Hy (BoundarySym n E F)
  hδ : Near (𝓝 0) δ
  ha : Near (𝓝 A) a
  hb : Near (𝓝 B) b
  run : Ev (Trial α s δ a b R u)

namespace Seq

variable [Seeley.Theory] [FiniteDimensional ℝ E]
variable {g : Mat n n} {A : BulkSym n E G} {B : BoundarySym n E F} {u : Hy (V n → E)}
variable (h : Seq α s g A B R u) (v : View s t R r c)

include h v

local notation "w" => magnify α u c r
local notation "W" => extend t (shadow w)

theorem limit (y) (hy : y ∈ domain t) :
    ContDiffAt ℝ 2 W y ∧ ∀ z : Hy (V n), Near (𝓝 y) z → Ev (z ∈ domain t) →
      Near (𝓝 (state W y)) (state w z) := by
  obtain ⟨L, hL⟩ := exists_gt (dist y 0)
  have he : Ev (HB α 2 (patch t L) w (cost n α L)) := by
    filter_upwards [h.run, v.pos, v.patch L] with _ hh hr hm
      using hh.hb h.alpha hr (dist_nonneg.trans_lt hL) hm
  obtain ⟨hw, hj⟩ := fatou h.alpha.1 (convex_ball ..) isOpen_ball he
  have hm : y ∈ patch t L := ⟨hL, hy⟩
  exact ⟨hw.cd y hm, fun z hz hz' =>
    hj.near_state hm ((halo_std ..).mpr hz)
      ((hz.ev (isOpen_ball.mem_nhds hm.1)).and hz')⟩

theorem at_hess {y} (hy : y ∈ domain t) :
    Near (𝓝 (hess W y)) (hess w y) :=
  ((h.limit v y hy).2 _ tendsto_const_nhds (.of_forall hy)).map continuous_snd.snd.continuousAt

theorem sol : Sol t A B W where
  cd y hy := (h.limit v y hy).1
  bulk y hy := by
    apply norm_le_zero_iff.mp
    have hz : Near (𝓝 0) (h.δ * ‖y‖^α) := by
      simpa only [Near, zero_mul] using h.hδ.tendsto.mul_const (‖y‖^α)
    apply le_of_tendsto_of_tendsto
      (near_eval h.ha (h.at_hess v hy)).tendsto.norm hz.tendsto
    filter_upwards [h.run, v.pos, v.center, v.standard hy] with _ hh hr hc hy
      using hh.bulk_bound hr hc hy
  side y hy := by
    apply norm_le_zero_iff.mp
    have hz : Near (𝓝 0) (n * h.δ * ‖y‖^α * ‖y‖) := by
      simpa only [Near, mul_zero, zero_mul] using
        ((h.hδ.tendsto.const_mul (n:ℝ)).mul_const (‖y‖^α)).mul_const ‖y‖
    have hm := edge_subset _ hy
    have hg : Near (𝓝 (grad W y)) (grad w y) :=
      ((h.limit v y hm).2 _ tendsto_const_nhds (.of_forall hm)).map continuous_snd.fst.continuousAt
    apply le_of_tendsto_of_tendsto (near_eval h.hb hg).tendsto.norm hz.tendsto
    filter_upwards [h.run, v.pos, v.center, v.standard hm, v.edge y hy]
      with _ hh hr hc hy he using hh.side_bound h.alpha.1.le hr hc hy he.1 he.2

theorem constant :
    ∀ y ∈ domain t, ∀ z ∈ domain t, hess W y = hess W z := by
  have ht : Test t g A B :=
    ⟨h.test.spd, h.test.bulk, fun ν he => h.test.side ν (v.same ν he)⟩
  refine (h.sol v).hess_constant ht h.alpha.2 fun y hy z hz =>
    le_of_tendsto ((h.at_hess v hy).tendsto.sub (h.at_hess v hz).tendsto).norm ?_
  filter_upwards [h.run, v.pos, v.center, v.standard hy, v.standard hz]
    with _ hh hr hc hy hz using hh.holder hr hc hy hz

theorem rescaled (hx : Ev (x ∈ patch s R)) (hd : dist x c ≲ r) :
    Near (𝓝 (hess W 0)) ((r^α)⁻¹ • (hess u x - hess u c)) := by
  let z : Hy (V n) := r⁻¹ • (x - c)
  have hb : ‖z‖ ≲ 1 := by
    obtain ⟨C, _, hd⟩ := hd
    refine bound_one_iff.mpr ⟨C, ?_⟩
    filter_upwards [hd, v.pos] with _ hd hr
    rw [abs_of_pos hr, abs_of_nonneg dist_nonneg] at hd
    rw [abs_of_nonneg (norm_nonneg _), show z = r⁻¹ • (x - c) by rfl,
      norm_smul, ← dist_eq_norm, Real.norm_of_nonneg (by positivity),
      inv_mul_le_iff₀ hr, mul_comm]
    exact hd
  have he : Ev (zoom c r z = x) := v.pos.mono fun hr => zoom_inv c hr.ne' x
  have hz : Ev (zoom c r z ∈ patch s (R+1)) := by
    filter_upwards [hx, he] with _ hx he
    rw [he]
    exact patch_mono (le_add_of_nonneg_right zero_le_one) hx
  have hm : Ev (z ∈ domain t) := by
    filter_upwards [v.maps z hb, hz] with _ hh hz using hh.mp hz
  have ht := near_st hb
  have hm' := (dom_closed t).mem_of_tendsto ht.tendsto hm
  have hl : Near (𝓝 (hess W (st z))) (hess w z) :=
    ((h.limit v _ hm').2 _ ht hm).map continuous_snd.snd.continuousAt
  rw [h.constant v _ (dom_zero t) _ hm']
  refine hl.tendsto.congr' ?_
  filter_upwards [h.run, v.pos, v.center, hz, he] with _ hh hr hc hz he
    using (hh.hessian hr hc hz).trans (by rw [he])

omit v in
public theorem tiny_pair {y : Hy (V n)}
    (hx : Ev (x ∈ patch s R)) (hy : Ev (y ∈ patch s R))
    (ht : dist x y ≺ 1) (hne : Ev (0 < dist x y)) {ε : ℝ} (hε : 0 < ε) :
    Ev (‖hess u x - hess u y‖ ≤ ε * dist x y ^ α) := by
  obtain ⟨t, c, hd, v⟩ := view hne ht hx
  have hd' : dist y c ≲ dist x y :=
    (Bound.of_le (.of_forall dist_nonneg) (.of_forall (dist_triangle_left y c x))).trans
      (.add .rfl hd)
  have hl := ((h.rescaled v hx hd).tendsto.sub (h.rescaled v hy hd').tendsto).norm
  rw [sub_self, norm_zero] at hl
  filter_upwards [hl.eventually (ge_mem_nhds hε), hne] with i hi hp
  rw [← smul_sub, sub_sub_sub_cancel_right, norm_smul,
    Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity)] at hi
  exact hi.trans_eq (mul_comm ..)

end Seq

end

/-!
## Part 3. The algebraic tests imply stability

We verify the smallness-improvement property for all nearby symbols.
If the residuals and sup norm are infinitesimal, so are all derivatives
(and lower Hölder seminorms) on slightly smaller balls, by elementary
estimates or compactness. The top-order Hölder bound on infinitesimal
pairs uses our blow-up argument.
-/

section

/-! ### Translation -/

section
variable {R : ℝ} {x y : V n}

theorem patch_add (hx : x ∈ patch s R) (hy : y ∈ patch s 1) :
    zoom x 1 y ∈ patch s (R+1) := by
  rw [zoom, one_smul]
  refine ⟨mem_ball_zero_iff.mpr ((norm_add_le ..).trans_lt (add_lt_add
    (mem_ball_zero_iff.mp hx.1) (mem_ball_zero_iff.mp hy.1))), ?_⟩
  cases s with
  | none => exact trivial
  | some ν => exact add_nonneg (show 0 ≤ x ν from hx.2) (show 0 ≤ y ν from hy.2)

public theorem hb_translate {k : ℕ} {C : ℝ} {u : V n → E} {t w : Set (V n)}
    (h : HB α k t u C) (hm : MapsTo (zoom x 1) w t) :
    HB α k w (u ∘ zoom x 1) C where
  cd z hz := (h.cd _ (hm hz)).comp z (contDiff_zoom x 1).contDiffAt
  bound l hl z hz := by
    rw [pds_zoom, one_pow, one_smul]
    exact h.bound l hl _ (hm hz)
  holder l hl z hz y hy := by
    simpa only [pds_zoom, one_pow, one_smul, dist_zoom, abs_one, one_mul] using
      h.holder l hl _ (hm hz) _ (hm hy)

theorem bigger (hx : x ∈ patch s R) : x ∈ patch s (R+1) :=
  patch_mono (le_add_of_nonneg_right zero_le_one) hx

theorem patch_uniq (s : Option (Fin n)) (R : ℝ) : UniqueDiffOn ℝ (patch s R) := by
  rw [patch, inter_comm]
  exact (dom_uniq s).inter isOpen_ball

end

/-! ### All pairs -/

variable {g : Mat n n} {A : BulkSym n E G} {B : BoundarySym n E F}

namespace Seq

variable [FiniteDimensional ℝ E]
variable {u : Hy (V n → E)} {R : Hy ℝ}
variable (h : Seq α s g A B R u) {x y : Hy (V n)} {ε : ℝ}

include h

theorem value (hx : Ev (x ∈ patch s R)) (l : List (Fin n)) (hl : l.length ≤ 2) :
    Near (𝓝 0) (pds l u x) := by
  have hb : Ev (HB α 2 (patch s 1) (u ∘ zoom x 1) 1) := by
    filter_upwards [h.run, hx] with _ hh hx
      using hb_translate hh.norm (fun _ hy => patch_add hx hy)
  have he : EqOn (fun _ => (0:E)) (shadow (u ∘ zoom x 1)) (patch s 1) := by
    intro y hy
    refine (st_eq (squeeze_zero_norm' ?_ h.hδ.tendsto)).symm
    filter_upwards [h.run, hx] with _ hh hx using hh.small _ (patch_add hx hy)
  obtain ⟨_, hj⟩ := fatou_of_ext h.alpha.1 (patch_convex ..) (patch_uniq _ _)
    hb (fun _ _ => contDiffAt_const) he
  have hz : pds l (fun _ => (0:E)) (0 : V n) = 0 := by
    by_cases hn : l = []
    · subst l; rfl
    exact pds_const hn _
  simpa only [hz, pds_zoom, one_pow, one_smul, zoom_zero] using
    hj.at_self (patch_zero s zero_lt_one) l hl

omit [FiniteDimensional ℝ E] in
theorem close_low (hx : Ev (x ∈ patch s R)) (hy : Ev (y ∈ patch s R))
    (hd : Near (𝓝 0) (dist x y))
    (l : List (Fin n)) (hl : l.length < 2) (hε : 0 < ε) :
    Ev (‖pds l u x - pds l u y‖ ≤ ε * dist x y ^ α) := by
  have ht : Near (𝓝 0) (n * 1 * dist x y ^ (1-α)) := by
    simpa only [Near, mul_zero] using (hd.tendsto.rpow_const_nhds_zero
      (sub_pos.mpr h.alpha.2)).const_mul (n * 1 : ℝ)
  filter_upwards [h.run, hx, hy, ht.ev (ge_mem_nhds hε)] with _ hh hx hy hb
  have hp := hh.norm.pds (m := 1) l (by omega)
  apply (mvt (patch_convex ..) hp.differentiableAt
    (fun z hz i => (hp.pd i).val z hz) (bigger hx) (bigger hy)).trans
  simpa only [mul_assoc (n*1:ℝ), split_dist h.alpha dist_nonneg] using
    mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg (dist_nonneg (x := x) (y := y)) α)

variable [Seeley.Theory]

theorem pair (hx : Ev (x ∈ patch s R)) (hy : Ev (y ∈ patch s R))
    (l : List (Fin n)) (hl : l.length ≤ 2) (hε : 0 < ε) :
    Ev (‖pds l u x - pds l u y‖ ≤ ε * dist x y ^ α) := by
  by_cases he : Ev (x = y)
  · filter_upwards [he] with _ he
    rw [he, sub_self, norm_zero]
    positivity
  have hp : Ev (0 < dist x y) := (ev_not.mpr he).mono dist_pos.mpr
  by_cases hd : Halo y x
  · rcases hl.lt_or_eq with hl'|hl'
    · refine h.close_low hx hy (Metric.tendsto_nhds.mpr fun r hr => ?_) l hl' hε
      filter_upwards [hd.ball hr] with _ hx
      simpa [Real.dist_eq] using hx
    · obtain ⟨i, j, rfl⟩ : ∃ i j, l = [i, j] := by
        match l with
        | [i, j] => exact ⟨i, j, rfl⟩
        | [] | [_] | _::_::_::_ => simp at hl'
      filter_upwards [h.tiny_pair hx hy hd hp hε] with _ hb using
        (hess_entry _ i j).trans hb
  · rw [halo_iff] at hd
    push Not at hd
    obtain ⟨r, hr, hd⟩ := hd
    have ht := ((h.value hx l hl).tendsto.sub (h.value hy l hl).tendsto).norm
    rw [sub_self, norm_zero] at ht
    have hr' : 0 < ε * r^α := by positivity
    filter_upwards [ev_not.mpr hd, ht.eventually (ge_mem_nhds hr')] with _ hd hb
    exact hb.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hr.le (not_lt.mp hd) h.alpha.1.le) hε.le)

theorem improved (hε : 0 < ε) :
    Ev (HB α 2 (patch s R) u ε) := by
  have hb : Ev (∀ l, List.length l ≤ 2 → ∀ x ∈ patch s R, ‖pds l u x‖ ≤ ε) := by
    refine (eventually_all_finite (List.finite_length_le (Fin n) 2)).mpr fun l hl =>
      ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
    exact (h.value hx l hl).tendsto.norm.eventually (ge_mem_nhds (by rwa [norm_zero]))
  have hh : Ev (∀ l, List.length l ≤ 2 → ∀ x ∈ patch s R, ∀ y ∈ patch s R,
      ‖pds l u x - pds l u y‖ ≤ ε * dist x y ^ α) :=
    (eventually_all_finite (List.finite_length_le (Fin n) 2)).mpr fun l hl =>
      ev_forall.mpr fun x => ev_imp.mpr fun hx =>
        ev_forall.mpr fun y => ev_imp.mpr fun hy => h.pair hx hy l hl hε
  filter_upwards [h.run, hb, hh] with _ hu hb hh
    using ⟨fun _ hx => hu.cd (bigger hx), hb, hh⟩

end Seq

theorem improves_near [Seeley.Theory] [FiniteDimensional ℝ E]
    (hα : α ∈ Ioo 0 1) (ht : Test s g A B) :
    ∀ᶠ p in 𝓝 (A, B), Improves α s p.1 p.2 := by
  refine eventually_iff_near.mpr fun p hp => ?_
  have ha : Near (𝓝 A) p.1 := hp.map continuous_fst.continuousAt
  have hb : Near (𝓝 B) p.2 := hp.map continuous_snd.continuousAt
  let δ : Hy ℝ := 1 / (UIdx.index + 1 : ℝ)
  have hi : Near atTop UIdx.index := near_atTop.mpr ev_index
  have hd : Near (𝓝 0) δ := hi.map tendsto_one_div_add_atTop_nhds_zero_nat
  have h : Ev (∀ R u, Trial α s δ p.1 p.2 R u → HB α 2 (patch s R) u (1/256)) := by
    refine ev_forall.mpr fun R => ev_forall.mpr fun u => ev_imp.mpr fun hu => ?_
    exact (show Seq α s g A B R u from ⟨hα, ht, δ, p.1, p.2, hd, ha, hb, hu⟩).improved (by norm_num)
  filter_upwards [h] with _ h
  exact ⟨δ, by unfold δ; positivity,
    fun R _ u hn hs hr f hf he => h R u ⟨hn, hs, hr, f, hf, he⟩⟩

/-! ### Normal-normal coefficient -/

@[expose] public def nn (ν : Fin n) : E →L[ℝ] Hess n E :=
  (ContinuousLinearMap.single ℝ (fun _ => Grad n E) ν).comp
    (.single ℝ (fun _ => E) ν)

@[expose] public def nnPart (ν : Fin n) : BulkSym n E G →L[ℝ] (E →L[ℝ] G) :=
  (nn (E := E) ν).precomp G

public theorem nn_apply (ν : Fin n) (z : E) (i j) :
    nn ν z i j = if i = ν ∧ j = ν then z else 0 := by
  change (Pi.single ν (Pi.single ν z) : Hess n E) i j = _
  by_cases h : i = ν <;> simp [h, Pi.single_apply]

theorem nn_inj (hg : SPD g) (ht : BulkTest g A) (ν : Fin n) :
    Function.Injective (nnPart (E := E) (G := G) ν A) := by
  refine (injective_iff_map_eq_zero _).mpr fun z hz => ?_
  have hs (i j) : nn ν z i j = nn ν z j i := by simp only [nn_apply, and_comm]
  simpa only [nn_apply, and_self, ite_true] using ht.normal_zero (ν := ν) hg hs hz
    (fun i j hj => by rw [nn_apply, ite_eq_right (fun e => hj e.2)])

theorem normal_near [FiniteDimensional ℝ E] (hg : SPD g) (ht : BulkTest g A) :
    ∀ᶠ a in 𝓝 A, Normal s a := by
  have h (ν : Fin n) : ∀ᶠ a in 𝓝 A, Function.Injective (nnPart (E := E) (G := G) ν a) :=
    (nnPart (E := E) (G := G) ν).continuous.continuousAt.eventually
      (ContinuousLinearMap.isOpen_injective.mem_nhds (nn_inj hg ht ν))
  filter_upwards [eventually_all.mpr h] with _ ha using fun ν _ => ha ν

public theorem stable [Seeley.Theory] [FiniteDimensional ℝ E]
    (hα : α ∈ Ioo 0 1) (ht : Test s g A B) :
    (A, B) ∈ stableSet α s :=
  mem_interior_iff_mem_nhds.mpr <| (improves_near hα ht).and
    (continuous_fst.continuousAt.eventually (normal_near ht.spd ht.bulk))

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Reg.Frozen
