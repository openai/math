module
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Pick.Classical -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Pick.Iteration -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchySlice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyCalculus -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyDefs

/-!
# Existence, regularity persistence, stability for the quasilinear equation

See [V] A6.1. We state the results quantitatively, so that they apply
uniformly over varying coefficients, slabs, and data. No claims
on growth of constants with coefficient bounds.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave

set_option autoImplicit false
open Set

public section
noncomputable section

-- begin internal

open Pick

private lemma regime {m : ℕ} (hn : 10 ≤ m+1) {r : ℝ} (hr : 0 < r) (M : ℝ) :
    ∃ N, M ≤ N ∧ Regime m N r :=
  ⟨max M 1, le_max_left .., by omega, zero_lt_one.trans_le (le_max_right ..), hr⟩

-- end internal

variable (ι : Type) [Fintype ι]

/-- Existence on short intervals. Uniformly over bounded data and bounded
smooth coefficients with a strict hyperbolicity margin in a vertical tube
around the initial jets, one can solve to either or both sides of the initial
slice, with uniform Sobolev bounds and staying in an arbitrarily narrow tube. -/
theorem cauchy_short (n : ℕ) (hn : 10 ≤ n) (r M : ℝ) (hr : 0 < r) :
    ∃ C > 0, ∃ δ > 0, ∀ {a b t₀ : ℝ} (_ : a < b) (_ : b - a ≤ δ) (_ : t₀ ∈ Icc a b)
      {d : YData (ι → ℝ)} (_ : YHas n d) (_ : ynorm n d ≤ M)
      {Q : QEq ι} (_ : QPer (Icc a b) Q) (_ : QTube n (Icc a b) Q (fun _ => d) r M)
      {f : X 4 → ι → ℝ} (_ : HPath (n-1) (Icc a b) (slice f))
      (_ : ∀ t ∈ Icc a b, Torus.hnorm ↑(n-1 : ℕ) (slice f t) ≤ M),
    ∃ u, QSol n (Icc a b) Q f u ∧ ydata u t₀ = d ∧
      (∀ t ∈ Icc a b, ynorm n (ydata u t) ≤ C) ∧
      (∀ t ∈ Icc a b, ∀ x, ‖(ydata u t).jet x - d.jet x‖ ≤ r) := /-impl-/ by
  obtain _ | m := n
  · omega
  obtain ⟨N, le, h⟩ := regime hn hr M
  obtain ⟨C, c, res⟩ := Pick.residual ι h
  obtain ⟨ε, e, s⟩ := solve ι h
  obtain ⟨R, p, go⟩ := s _ h.pos
  have pos := h.pos
  refine ⟨R, p, min N (ε/(N+C)), by positivity, ?_⟩
  intro a b t₀ ab short ht d hd bd Q per tube f hf bf

  -- Set up the box with constant center equal to the initial data.
  have len := le_min_iff.mp short
  have bc : YBound (m+1) (Icc a b) (fun _ => d) N :=
    ⟨YPath.const hd, fun _ _ => bd.trans le⟩
  let B : Box ι m N r := ⟨⟨a, b, ab, t₀, ht⟩, len.1, Q, (fun _ => d),
    bc.lower (Nat.le_succ _), .inr ⟨_, rfl⟩, per, enlarge tube le⟩
  have inp : B.Input N d (src f) :=
    ⟨hd, bd.trans le, (src_bound hf bf).mono le, fun _ => rfl⟩

  -- Pay for this residual using shortness.
  obtain ⟨g, bg, eg⟩ := res (B := B) rfl bc
  obtain ⟨y, bnd, eq, hy, iy⟩ := go inp bc eg
    (D := 0) (by change ynorm _ (d-d) ≤ _; simp)
    ((inp.force.lower (Nat.le_succ _)).sub bg) (by
      rw [zero_add]; exact (le_div_iff₀ (add_pos pos c)).mp len.2)
  obtain ⟨u, hu, same⟩ := to_sol B h bnd.path hy eq hf
  refine ⟨u, hu, (same ht).trans iy, fun t j => ?_, fun t j => ?_⟩
  · rw [same j]; exact bnd.le t j
  · rw [same j]; exact (hy.inside t j).near

/-- Persistence of higher slice regularity on the same slab, given
the higher regularity of data, forcing and coefficients, and bounds
on the coefficients in a tube around the solution.

Thus one can get a lifespan at low regularity (`cauchy_short` at
level 10, taking a sufficiently narrow tube to leave room), then
apply this theorem to every higher level without shrinking the slab.
-/
theorem cauchy_persistence (n : ℕ) (hn : 10 ≤ n) (r M : ℝ) (hr : 0 < r) :
    ∃ C > 0, ∀ {a b t₀ : ℝ} (_ : a < b) (_ : b - a ≤ M) (_ : t₀ ∈ Icc a b)
      {Q : QEq ι} {f u : X 4 → ι → ℝ}
      (_ : QSol 10 (Icc a b) Q f u) (_ : ∀ t ∈ Icc a b, ynorm 10 (ydata u t) ≤ M)
      (_ : QPer (Icc a b) Q) (_ : QTube n (Icc a b) Q (ydata u) r M)
      (_ : YHas n (ydata u t₀)) (_ : ynorm n (ydata u t₀) ≤ M)
      (_ : HPath (n-1) (Icc a b) (slice f))
      (_ : ∀ t ∈ Icc a b, Torus.hnorm ↑(n-1 : ℕ) (slice f t) ≤ M),
    QSol n (Icc a b) Q f u ∧
      ∀ t ∈ Icc a b, ynorm n (ydata u t) ≤ C := /-impl-/ by
  induction n, hn using Nat.le_induction with
  | base =>
    refine ⟨max M 1, by positivity, ?_⟩
    intro a b t₀ _ _ _ Q f u hu bu _ _ _ _ _ _
    exact ⟨hu, fun t j => (bu t j).trans (le_max_left ..)⟩
  | succ m hm ih =>
    obtain ⟨C, c, prev⟩ := ih
    let N := max M C
    have le : M ≤ N := le_max_left ..
    have h : Regime m N r := ⟨by omega, c.trans_le (le_max_right ..), hr⟩
    obtain ⟨R, p, up⟩ := upgrade ι h
    refine ⟨R, p, ?_⟩
    intro a b t₀ ab len ht Q f u hu bu per tube hd bd hf bf

    -- First use induction for bounds at level m.
    have s := Nat.le_succ m
    have sm := Nat.sub_le_sub_right s 1
    obtain ⟨lo, hlo⟩ := prev ab len ht hu bu per
      (fun t j x z hz => (tube t j x z hz).lower s)
      (hd.lower s) ((hd.ynorm_lower s).trans bd)
      (hf.lower sm) (fun t j => ((hf.has t j).bd.lower (Nat.cast_le.mpr sm)).le.trans (bf t j))

    -- Now the center is controlled at level m, so upgrade.
    let B : Box ι m N r := ⟨⟨a, b, ab, t₀, ht⟩, len.trans le, Q, ydata u,
      ⟨lo.path, fun t j => (hlo t j).trans (le_max_right ..)⟩,
      moves_sol hu, per, enlarge tube le⟩
    have inp : B.Input N _ (src f) :=
      ⟨hd, bd.trans le, (src_bound hf bf).mono le, fun _ => rfl⟩
    have bound := up inp (from_sol B hu)
    exact ⟨⟨hu.smooth, hu.eqn, bound.path⟩, bound.le⟩

/-- Lipschitz bound on differences from a smoother reference solution.
Requires a priori bounds and staying within the hyperbolic tube. -/
theorem cauchy_difference (n : ℕ) (hn : 10 ≤ n) (r M : ℝ) (hr : 0 < r) :
    ∃ C > 0, ∀ {a b t₀ : ℝ} (_ : a < b) (_ : b - a ≤ M) (_ : t₀ ∈ Icc a b)
      {Q : QEq ι} {f g u v : X 4 → ι → ℝ}
      (_ : QSol n (Icc a b) Q f u) (_ : ∀ t ∈ Icc a b, ynorm n (ydata u t) ≤ M)
      (_ : QSol (n+1) (Icc a b) Q g v) (_ : ∀ t ∈ Icc a b, ynorm (n+1) (ydata v t) ≤ M)
      (_ : QPer (Icc a b) Q) (_ : QTube n (Icc a b) Q (ydata v) r M)
      (_ : ∀ t ∈ Icc a b, ∀ x, ‖(ydata u t).jet x - (ydata v t).jet x‖ ≤ r)
      {e : ℝ} (_ : ynorm n (ydata u t₀ - ydata v t₀) ≤ e)
      (_ : HPath (n-1) (Icc a b) (slice (f - g)))
      (_ : ∀ t ∈ Icc a b, Torus.hnorm ↑(n-1 : ℕ) (slice (f - g) t) ≤ e),
    ∀ t ∈ Icc a b, ynorm n (ydata u t - ydata v t) ≤ C * e := /-impl-/ by
  obtain _ | m := n
  · omega
  obtain ⟨N, le, h⟩ := regime hn hr M
  obtain ⟨C, c, cmp⟩ := high_compare ι h
  refine ⟨C, c, ?_⟩
  intro a b t₀ ab len ht Q f g u v hu bu hv bv per tube close e hd hf bf
  have s := Nat.le_succ m
  have ref : YBound (m+2) (Icc a b) (ydata v) N := YBound.mono ⟨hv.path, bv⟩ le
  let B : Box ι m N r := ⟨⟨a, b, ab, t₀, ht⟩, len.trans le, Q, ydata v,
    ref.lower (by omega), moves_sol hv, per, enlarge tube le⟩
  have adm : B.Admissible (ydata u) := by
    have low := (YBound.mono ⟨hu.path, bu⟩ le).lower s
    exact ⟨low.path, fun t j => ⟨j, low.path.has _ j,
      (low.le t j).trans (le_add_of_nonneg_right zero_le_one), close t j⟩, moves_sol hu⟩
  exact cmp adm hu.path ref (from_sol B hu) (from_sol B hv) hd
    (by rw [src_sub]; exact src_bound hf bf)

/-- Given a smoother solution on a finite slab, get existence and stability
there on perturbing its data and forcing. We do not assume bounds on its
forcing (only the perturbation of it) in the hypotheses controlling the
tolerance. -/
theorem cauchy_near (n : ℕ) (hn : 10 ≤ n) (r M : ℝ) (hr : 0 < r) :
    ∃ C > 0, ∃ ε > 0,
    ∀ {a b t₀ : ℝ} (_ : a < b) (_ : b - a ≤ M) (_ : t₀ ∈ Icc a b)
      {Q : QEq ι} {f g v : X 4 → ι → ℝ} {d : YData (ι → ℝ)}
      (_ : QSol (n+1) (Icc a b) Q g v) (_ : ∀ t ∈ Icc a b, ynorm (n+1) (ydata v t) ≤ M)
      (_ : QPer (Icc a b) Q) (_ : QTube n (Icc a b) Q (ydata v) r M)
      {e : ℝ} (_ : e ≤ ε)
      (_ : YHas n d) (_ : ynorm n (d - ydata v t₀) ≤ e)
      (_ : HPath (n-1) (Icc a b) (slice f)) (_ : HPath (n-1) (Icc a b) (slice g))
      (_ : ∀ t ∈ Icc a b, Torus.hnorm ↑(n-1 : ℕ) (slice (f - g) t) ≤ e),
    ∃ u, QSol n (Icc a b) Q f u ∧ ydata u t₀ = d ∧
      (∀ t ∈ Icc a b, ynorm n (ydata u t - ydata v t) ≤ C * e) ∧
      (∀ t ∈ Icc a b, ∀ x, ‖(ydata u t).jet x - (ydata v t).jet x‖ ≤ r) := /-impl-/ by
  obtain _ | m := n
  · omega
  obtain ⟨N, le, h⟩ := regime hn hr M
  have pos := h.pos
  obtain ⟨C, c, cmp⟩ := high_compare ι h
  obtain ⟨δ, hδ, go⟩ := solve ι h
  refine ⟨C, c, δ/(1+N), by positivity, ?_⟩
  intro a b t₀ ab len ht Q f g v d hv bv per tube e he hd bd hf hg bf
  have s := Nat.le_succ m
  have ref : YBound (m+2) (Icc a b) (ydata v) N := YBound.mono ⟨hv.path, bv⟩ le
  let B : Box ι m N r := ⟨⟨a, b, ab, t₀, ht⟩, len.trans le, Q, ydata v,
    ref.lower (by omega), moves_sol hv, per, enlarge tube le⟩
  have eq := from_sol B hv
  have pf : YPath (m+1) B.I.set (src f) := lift_path hf
  have err : YBound (m+1) B.I.set (src f - src g) e := by
    rw [src_sub]; exact src_bound (hf.sub hg) bf

  -- Bounds on the target data and source can be chosen after the tolerance.
  obtain ⟨F, hF⟩ := isCompact_Icc.bddAbove_image pf.ynorm
  obtain ⟨H, hH, hF', hd'⟩ : ∃ H > 0, F ≤ H ∧ ynorm (m+1) d ≤ H :=
    ⟨max (max 1 F) (ynorm (m+1) d), by positivity, by simp⟩
  have inp : B.Input H d (src f) :=
    ⟨hd, hd', ⟨pf, fun t j => (hF (mem_image_of_mem _ j)).trans hF'⟩, fun _ => rfl⟩
  obtain ⟨_, _, run⟩ := go H hH
  have small : e + B.I.len * e ≤ δ := by
    have nn := (ynorm_nonneg ..).trans bd
    apply (add_le_add le_rfl (mul_le_mul_of_nonneg_right B.len nn)).trans
    simpa [add_mul] using (le_div_iff₀' (by positivity : 0 < 1+N)).mp he
  have bc := ref.lower (Nat.le_succ _)
  obtain ⟨y, bnd, ey, hy, iy⟩ := run inp bc eq
    (((hd.sub (bc.path.has _ ht)).ynorm_lower s).trans bd) (err.lower s) small

  -- Now estimate without dependence on H.
  have est := cmp hy bnd.path ref ey eq (by rw [iy]; exact bd) err
  obtain ⟨u, hu, same⟩ := to_sol B h bnd.path hy ey hf
  refine ⟨u, hu, (same ht).trans iy, fun t j => ?_, fun t j => ?_⟩
  · rw [same j]; exact est t j
  · rw [same j]; exact (hy.inside t j).near

/-- Classical-norm variant of `cauchy_near` (stated for fixed slab).
Derivatives of the difference are controlled in the spacetime interior. -/
theorem cauchy_near_classical (n : ℕ) (hn : 10 ≤ n) {a b : ℝ} (hab : a < b)
    (r M : ℝ) (hr : 0 < r) :
    ∃ C > 0, ∃ ε > 0, ∀ {t₀ : ℝ} (_ : t₀ ∈ Icc a b)
      {Q : QEq ι} {f g v : X 4 → ι → ℝ} {d : YData (ι → ℝ)}
      (_ : ∀ x ∈ slab (Icc a b), JetBound (n+1) v x M)
      (_ : ∀ t ∈ Icc a b, Torus.Per (slice v t))
      (_ : QPer (Icc a b) Q) (_ : QTube n (Icc a b) Q (ydata v) r M)
      (_ : g = fun x => pds [0, 0] v x - Q.acc v x)
      {e : ℝ} (_ : e ≤ ε)
      (_ : ∀ x ∈ slab (Icc a b), JetBound (n-1) (f-g) x e)
      (_ : ∀ t ∈ Icc a b, Torus.Per (slice f t))
      (_ : YHas n d) (_ : ynorm n (d - ydata v t₀) ≤ e),
    ∃ u, QSol n (Icc a b) Q f u ∧ ydata u t₀ = d ∧
      (∀ t ∈ Icc a b, ynorm n (ydata u t - ydata v t) ≤ C * e) ∧
      (∀ x ∈ slab (Ioo a b), JetBound (n-3) (u-v) x (C * e)) := /-impl-/ by
  obtain _ | m := n
  · omega
  obtain ⟨D, -, getD⟩ := yHas_of_jetBound (ι → ℝ) (m+2)
  obtain ⟨E, -, getE⟩ := bd_of_jetBound (ι → ℝ) m
  obtain ⟨N, n₁, n₂, n₃⟩ : ∃ N, b-a ≤ N ∧ M ≤ N ∧ D*M ≤ N :=
    ⟨max (b-a) (max M (D*M)), by simp⟩
  obtain ⟨C, -, δ, hδ, get⟩ := cauchy_near ι _ hn r N hr
  obtain ⟨P, ppos, est⟩ := classical_diff ι hn M
  let A := max E 1
  let L := max (C*A) 1
  have a0 : 0 < A := by unfold A; positivity
  have l0 : 0 < L := by unfold L; positivity
  refine ⟨max L (P*L), by positivity, min (δ/A) (1/L), by positivity, ?_⟩
  intro t₀ ht Q f g v d jv per hp tube eq e he je fp hd bd

  -- Reference field solves classically and has bounded slice data.
  have hv : COn ↑(m+2 : ℕ) v (slab (Icc a b)) := fun x hx => (jv x hx).smooth
  have sol : QSol (m+2) (Icc a b) Q g v :=
    ⟨fun x hx => (hv x hx).lower (by norm_cast; omega),
      fun x hx => by rw [eq]; exact (add_sub_cancel ..).symm,
      yPath_ydata hab (by omega) hv per⟩
  have slice_in {t} (j : t ∈ Icc a b) (x) : X.cons t x ∈ slab (Icc a b) := by simpa [slab]
  have bv t (j : t ∈ Icc a b) : ynorm (m+2) (ydata v t) ≤ N := by
    have hy := sol.path.has t j
    exact (getD hy.1.per hy.2.per (fun x => (jv _ (slice_in j x)).slice)
      (fun x => ((jv _ (slice_in j x)).pd _ (by omega)).slice)).2.trans n₃

  -- Residual path. This gives periodicity of the difference
  -- source, hence path regularity also for the difference.
  have rg : Regime m N r := ⟨by omega, (sub_pos.mpr hab).trans_le n₁, hr⟩
  have widen := enlarge tube n₂
  let B : Box ι m N r := ⟨⟨a, b, hab, t₀, ht⟩, n₁, Q, ydata v,
    YBound.lower ⟨sol.path, bv⟩ (by omega), moves_sol sol, hp, widen⟩
  have pg : HPath m (Icc a b) (slice g) := residual_path rg B rfl sol hv
  have pe : HPath m (Icc a b) (slice (f-g)) :=
    hPath_slice (fun x hx => (je x hx).smooth)
      (fun t j => (fp t j).sub (pg.has t j).per)
  have pf : HPath m (Icc a b) (slice f) := by
    change HPath _ _ (slice f - slice g) at pe
    simpa using pe.add pg

  -- Apply the Sobolev result.
  have nn := (ynorm_nonneg ..).trans bd
  have small := le_min_iff.mp he
  obtain ⟨u, hu, init, err, near⟩ := get hab n₁ ht sol bv hp widen
    ((le_div_iff₀' a0).mp small.1) hd
    (bd.trans (le_mul_of_one_le_left nn (le_max_right ..))) pf pg
    (fun t j => (getE (pe.has t j).per (fun x => (je _ (slice_in j x)).slice)).le.trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) nn))
  have el := le_mul_of_one_le_left nn (show 1 ≤ L from le_max_right ..)
  have low t (j : t ∈ Icc a b) : ynorm (m+1) (ydata u t - ydata v t) ≤ L * e :=
    (err t j).trans (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_left ..) nn)

  -- Upgrade on the equation for the difference.
  have high := est hab hu sol jv tube near ((le_div_iff₀' l0).mp small.2)
    (fun x hx => (je x hx).mono el) low
  refine ⟨u, hu, init,
    fun t j => (low t j).trans (mul_le_mul_of_nonneg_right (le_max_left ..) nn),
    fun x hx => (high x hx).mono ?_⟩
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right ..) nn

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave
