module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Game
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugParameter
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcLocalInv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VPrice
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# A quantitative implicit function theorem

Here we give the version used for both IFTs in the augmented evolution
problem: compact path update, and periodic seam.

Given `T` poly smooth through order n+1 (at least 2), with a fixed point
in the second variable at base parameter 0. Suppose one minus its
derivative there in the second variable is invertible with moderate
inverse (see `Strong` in `Game`). Then we have a poly smooth selection
through order n. On the negligible parameter monad this gives solutions:
the output is negligibly close to the base output, by smoothness; and at
such close points the theorem identifies the **actual** fixed point.
See `implicit_self` and the easier `implicit_zero`.

The proof uses a finite interpolation trick (`poly_fit`). To show the
selection poly smooth, fit a poly smooth map to it at finitely many
points. Add one point by applying a moderate linear map to the current
residual (so matching at earlier points is preserved). The contraction
principle, used anyhow for existence, ensures the solution error there
is bounded by twice the residual (in the normalized problem), so we
can use a uniformly bounded linear map.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug

set_option autoImplicit false
open scoped Accelerate FastAdditive
noncomputable section

open scoped VPrice

open Filter Topology Scale

variable {K : Scale} {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem stencil (L : FStride K E) {f g : ℋ (E → F)} {x : ℋ E} {r : ℕ}
    (h : ∀ i ≤ r, Ev (f (L.shift^[i] x) = g (L.shift^[i] x))) :
    Ev (L.Q r f x = L.Q r g x) := by
  induction r generalizing x with
  | zero => exact h _ le_rfl
  | succ r ih =>
    evt [ih (x := L.shift x) (fun i hi => h (i+1) (by omega)),
      ih (x := x) (fun i hi => h i (by omega))] with h j
    rw [L.step, L.step, h, j]

/-- Finite interpolation criterion: if samples on the monad
(through n+2 at a time) can be fitted by maps poly smooth through n+1,
then the map itself is poly smooth through n — because we can test by
pure finite differences. -/
public theorem poly_fit [CompleteSpace F] {x : ℋ E} {f : ℋ (E → F)} {n : ℕ∞}
    (fit : ∀ r : ℕ, r ≤ n+1 → ∀ X : ℕ → ℋ E, (∀ i, K.Negl (X i - x)) →
      ∃ g : ℋ (E → F), K.PolyAt (n+1) g x ∧ ∀ i ≤ r, Ev (f (X i) = g (X i))) :
    K.PolyAt n f x := by
  refine poly_stride fun L r le y hy => ?_
  obtain ⟨g, hg, he⟩ := fit r le (fun i => L.shift^[i] y) fun i => by
    induction i with
    | zero => exact hy
    | succ i ih =>
      simpa only [Function.iterate_succ_apply'] using L.move ih
  exact (hg.stride L le hy).congr ((stencil L he).mono Eq.symm)

private theorem send {x y : F} (h : ‖y‖ ≤ 2 * ‖x‖) :
    ∃ L : F →L[ℝ] F, ‖L‖ ≤ 2 ∧ L x = y := by
  rcases eq_or_ne x 0 with rfl|hx
  · have : y = 0 := by simpa using h
    subst y
    exact ⟨0, by norm_num, rfl⟩
  obtain ⟨l, h₁, he⟩ := exists_dual_vector'' ℝ x
  refine ⟨l.smulRight (‖x‖⁻¹ • y), ?_, ?_⟩
  · rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity : 0 < ‖x‖⁻¹)]
    exact (mul_le_of_le_one_left (by positivity) h₁).trans
      ((inv_mul_le_iff₀ (by positivity)).mpr (by rwa [mul_comm]))
  rw [ContinuousLinearMap.smulRight_apply, show l x = ‖x‖ from he,
    smul_inv_smul₀ (by positivity : ‖x‖ ≠ 0)]

private def solve (T : F → F) (q : F) :=
  localInv (fun y => T y - y) q 0

variable [CompleteSpace F]

private theorem monad_solve {T : ℋ (F → F)} {q : ℋ F}
    (h : K.Negl (T q - q))
    (lip : ∀ z w : ℋ F, K.Negl (z-q) → K.Negl (w-q) →
      Ev (dist (T z) (T w) ≤ 1/2 * dist z w))
    (y : ℋ F) (hy : K.Negl (y-q)) :
    Ev (T (solve T q) = solve T q ∧ ‖solve T q - y‖ ≤ 2 * ‖T y - y‖) := by
  have toNegl {x : ℋ F} (hx : K.g.Dom x ‖T q-q‖) : K.Negl x :=
    fun b => of_dom_bd hx (h.norm b)
  obtain ⟨z, hz, he⟩ := Gauge.dom_fixed_point .self_norm
    (fun z w hz hw => lip z w (toNegl hz) (toNegl hw))
  have nz := toNegl hz
  have unique : Ev (∀ w, T w - w = 0 → dist w q ≤ dist z q → w = z) := by
    simp only [Ev.forall_iff, Ev.imp_iff]
    intro w hw dist
    have nw := nz.mono_left (by simpa only [dist_eq_norm] using dist)
    evt [he, hw, lip w z nw nz] with he hw hl
    vprice only [he, hw, hl]
  evt [he, unique, lip z y nz hy] with he hu hl
  have h : solve T q = z := localInv_eq (sub_eq_zero.mpr he) hu
  rw [h]
  exact ⟨he, by vprice only [he, hl]⟩

open ContinuousLinearMap Metric
variable {T : ℋ (E × F → F)} {q : ℋ F} {n : ℕ∞}

omit [CompleteSpace F] in
private theorem lip (hT : K.PolyAt (n+1) T (0, q)) (hn : 1 ≤ n)
    (hd : Ev ((fderiv ℝ T (0, q)).comp (.inr ℝ E F) = 0))
    {x : ℋ E} (hx : K.Negl x) (z w : ℋ F) (hz : K.Negl (z-q)) (hw : K.Negl (w-q)) :
    Ev (dist (T (x, z)) (T (x, w)) ≤ 1/2 * dist z w) := by
  let A : ℋ (E × F → F →L[ℝ] F) := fun p => (fderiv ℝ T p).comp (.inr ℝ E F)
  have ha : K.PolyAt n A (0, q) := (hT.fderiv le_rfl).clm_comp (.const (const_m _))
  obtain ⟨b, hb⟩ := monad_overspill (K := K) (x := q) (p := fun y =>
      HasFDerivAt (fun v => T (x, v)) (A (x, y)) y ∧ ‖A (x, y)‖ ≤ 1/2) fun y hy => by
    have hp : K.Negl ((x, y)-(0, q)) := (negl_sub_origin.mpr hx).prodMk hy
    have small : K.Negl (A (x, y)) := (ha.negl hn hp).congr (hd.mono fun h => sub_eq_self.mpr h)
    refine Ev.and_iff.mpr ⟨?_, small.norm.cv.eventually (ge_mem_nhds (by norm_num))⟩
    exact ((hT.transfer hp).has (by simp)).1.mono fun h =>
      h.comp y ((hasFDerivAt_const ..).prodMk (hasFDerivAt_id _))
  evt [hb, hz.ev_ball b, hw.ev_ball b] with hb hz hw
  rw [dist_eq_norm, dist_eq_norm]
  exact Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun y hy => (hb y hy).1.hasFDerivWithinAt) (fun y hy => (hb y hy).2)
    (convex_closedBall ..) (ball_subset_closedBall hw) (ball_subset_closedBall hz)

public theorem implicit_zero (hn : 1 ≤ n)
    (hT : K.PolyAt (n+1) T (0, q))
    (hq : Ev (T (0, q) = q ∧ HasFDerivAt (𝕜 := ℝ) (fun y => T (0, y)) 0 q)) :
    ∃ g : ℋ (E → F), K.PolyAt n g 0 ∧ Ev (g 0 = q) ∧
      ∀ x : ℋ E, K.Negl x → ∀ y : ℋ F, K.Negl (y-q) → Ev (y = T (x, y) ↔ y = g x) := by
  let g : ℋ (E → F) := fun x => solve (fun y => T (x, y)) q
  have one : 1 ≤ n+1 := le_add_self
  have h0 := hq.mono And.left
  have hd : Ev ((fderiv ℝ T (0, q)).comp (.inr ℝ E F) = 0) := by
    evt [hq, (hT.has one).1] with hq d
    exact (d.comp q (inr ℝ E F).hasFDerivAt).unique hq.2
  have sol {x : ℋ E} (hx : K.Negl x) {y : ℋ F} (hy : K.Negl (y-q)) :
      Ev (T (x, g x) = g x ∧ ‖g x - y‖ ≤ 2 * ‖T (x, y) - y‖) := by
    refine monad_solve (T := fun y => T (x, y)) ?_ (lip hT hn hd hx) y hy
    exact (hT.negl one (y := (x, q)) ((negl_sub_origin.mpr hx).prodMk .refl)).congr
      (h0.mono fun h => congrArg (T (x, q) - ·) h)

  have loc (x : ℋ E) (hx : K.Negl x) (y : ℋ F) (hy : K.Negl (y-q)) :
      Ev (y = T (x, y) ↔ y = g x) := by
    evt [sol hx hy] with h
    refine ⟨fun e => ?_, fun e => by rw [e]; exact h.1.symm⟩
    vprice only [h.2, e]
  refine ⟨g, poly_fit ?_, (h0.and (loc _ Negl.zero _ Negl.refl)).mono (fun h =>
    (h.2.mp h.1.symm).symm), loc⟩
  intro r _ X hX
  suffices hs : ∀ k : ℕ, ∃ p : ℋ (E → F), K.PolyAt (n+1) p 0 ∧
      Ev (p 0 = q) ∧ ∀ i < k, Ev (g (X i) = p (X i)) from
    let ⟨p, hp, _, h⟩ := hs (r+1)
    ⟨p, hp, fun i hi => h i (Nat.lt_succ_of_le hi)⟩
  intro k; induction k with
  | zero =>
    exact ⟨fun _ => q, .const (hT.val.congr h0), Ev.all rfl, by simp⟩
  | succ k ih =>
    obtain ⟨p, hp, hp0, match_p⟩ := ih
    have fixed i := sol (negl_sub_origin.mp (hX i)) ((hp.negl one (hX i)).congr
      (hp0.mono fun h => congrArg (p (X i) - ·) h))
    -- One bounded linear correction, preserving all previous matches.
    obtain ⟨L, hL⟩ := Ev.exists_iff.mp ((fixed k).mono fun h => send h.2)
    refine ⟨fun x => p x + L (T (x, p x)-p x), ?_, ?_, ?_⟩
    · have ht := ((PolyAt.id Modt.zero).prodMk hp).thenPost
        (hT.at_eq (hp0.mono fun h => Prod.ext rfl h)) one
      exact hp.add ((ht.sub hp).clm (modt_of_bound _ (hL.mono And.left)))
    · evt [h0, hp0]
      rw [hp0, h0, sub_self, map_zero, add_zero]
    · intro i hi
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi|rfl
      · evt [match_p i hi, fixed i] with a h
        rw [← a, h.1, sub_self, map_zero, add_zero]
      · evt [hL]
        rw [hL.2, add_sub_cancel]

public theorem implicit_self (hn : 1 ≤ n)
    (hT : K.PolyAt (n+1) T (0, q)) (h0 : Ev (T (0, q) = q))
    (hs : Strong K (1 - (fderiv ℝ T (0, q)).comp (.inr ℝ E F))) :
    ∃ g : ℋ (E → F), K.PolyAt n g 0 ∧ Ev (g 0 = q) ∧
      ∀ x : ℋ E, K.Negl x → ∀ y : ℋ F, K.Negl (y-q) → Ev (y = T (x, y) ↔ y = g x) := by
  let L : ℋ (F →L[ℝ] F) := Ring.inverse (1 - (fderiv ℝ T (0, q)).comp (.inr ℝ E F))
  have hy := (PolyAt.id (n := n+1) (Modt.zero (E := E) |>.prodMk (hT.val.congr h0))).snd
  obtain ⟨g, hg, he, loc⟩ := implicit_zero hn (T := fun z => z.2 - L (z.2 - T z))
    (hy.sub ((hy.sub hT).clm hs.2))
    (by
      evt [h0, (hT.has le_add_self).1, hs.left] with h0 hd hi
      refine ⟨by rw [h0, sub_self, map_zero, sub_zero], ?_⟩
      have d := hd.comp q (inr ℝ E F).hasFDerivAt
      have dy := hasFDerivAt_id (𝕜 := ℝ) q
      refine (dy.sub (L.hasFDerivAt.comp _ (dy.sub d))).congr_fderiv ?_
      exact ContinuousLinearMap.ext fun y => sub_eq_zero.mpr (hi y).symm)
  refine ⟨g, hg, he, fun x hx y hy => ?_⟩
  evt [loc x hx y hy, hs.right] with e hi
  rw [← e, eq_comm (b := _ - _), sub_eq_self, ← L.map_zero, hi.injective.eq_iff, sub_eq_zero]

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug
