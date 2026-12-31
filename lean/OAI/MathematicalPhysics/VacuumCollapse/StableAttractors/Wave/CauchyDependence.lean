module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyPath
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Energy.Compare -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyRegularity -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchySolve -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyCalculus -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Energy.Cone -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Energy.Quiet -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.JetBound.EnergyJet -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntLocal -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntPatch -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntMult -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntPull -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntTorusBridge -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Cauchy -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveCoeffAPI -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Differentiability of the local Cauchy solution map

Local counterpart to part of [V] A6.1 here: fixed equation on a
torus, just one derivative with respect to the data, ample slack.
No need here for sharp levels, higher derivatives, Besov results,
or passing derivatives from smooth solutions. We solve for nearby
data on a common slab (`launch`) and obtain a Lipschitz estimate
into classical norms with loss. We extend these solutions to the
spacetime torus for a convenient Banach target.

As usual differentiating the IVP determines the derivative uniquely.
Instead of constructing a linearized solver and estimating remainders
as such, we use compactness (we only need one derivative). All the
secants are a priori relatively compact after normalization, and the
differentiated equations control every possible limit. This strict
differentiability mechanism is abstracted in `strict` (testing via
linearized constraints on Banach spaces); here we test specifically
using pointwise observations and the wave equation. Vertical
variations vanish on the slab by uniqueness. Finally, trimming with
a second, narrower cutoff turns slab uniqueness into uniqueness even
for the output extension, so we get C¹ dependence into spacetime
Sobolev (`Solver.conclude`, `cauchy_contDiff`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave

set_option autoImplicit false

noncomputable section

open Torus Filter Set
open scoped Topology

-- begin internal

namespace Dependence
open scoped Accelerate FastAdditive

/-! ## Differentiating with loss

Suppose f has relatively compact normalized secants. Keep a linear
image A of the output; this allows us to project away arbitrary choices
in extending off a slab. Suppose equations satisfied by f capture A at
the linearized level: vertical variations satisfying all linearized
equations lie in ker A. Then A ∘ f is strictly differentiable.
-/
section Calculus
open Asymptotics

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Tangency constraint `u ↦ v`: obey all the testable linearized
equations of split form “nonlinear lhs on output = linear rhs on input”. -/
def Variation (f : E → F) (x u : E) (v : F) : Prop :=
  ∀ {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {P : F → Z} {L : F →L[ℝ] Z} (R : E →ₗ[ℝ] Z),
    HasStrictFDerivAt P L (f x) → (∀ᶠ y in 𝓝 x, P (f y) = R y) → L v = R u

variable {f : E → F} {x : E}

lemma sec {y z : ℋ E} {s : ℋ ℝ} {v : F}
    (hc : ContinuousAt f x) (hy : Cv y x) (hz : Cv z x)
    (hv : Cv (s • (f y - f z)) v)
    {P : F → G} {L : F →L[ℝ] G} (R : E →ₗ[ℝ] G)
    (hP : HasStrictFDerivAt P L (f x)) (he : ∀ᶠ y in 𝓝 x, P (f y) = R y) :
    Cv (R (s • (y - z))) (L v) := by
  have h := hP.isLittleO.comp_tendsto ((hy.post hc).prodMk_nhds (hz.post hc))
  have e : Cv (s • (P (f y) - P (f z) - L (f y - f z))) 0 :=
    ((isBigO_refl @s _).smul_isLittleO h).norm_right.tendsto_zero_of_tendsto hv.norm
  rw [← zero_add (L v)]
  apply Cv.congr_ev (e.add (hv.post L.continuous.continuousAt))
  evt [hy.ev he, hz.ev he] with a b
  rw [a, b, smul_sub, map_smul, sub_add_cancel, map_smul, map_sub]

lemma normalize (x : E) : ‖‖x‖⁻¹ • x‖ ≤ 1 := by
  rw [norm_smul, norm_inv, norm_norm]
  exact inv_mul_le_one

lemma unit_variations
    {K : Set F} (hk : IsCompact K)
    (hs : ∀ᶠ p : E × E in 𝓝 (x, x), ∀ s : ℝ, ‖s • (p.1 - p.2)‖ ≤ 1 → s • (f p.1 - f p.2) ∈ K) :
    ContinuousAt f x ∧ ∀ u, ‖u‖ ≤ 1 → ∃ v ∈ K, Variation f x u v := by
  obtain ⟨M, hM⟩ := hk.exists_bound_of_continuousOn (continuousOn_id)
  have hc : ContinuousAt f x := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have h : Tendsto (fun y => ‖y - x‖ * M) (𝓝 x) (𝓝 0) := by
      simpa using ((tendsto_id.sub tendsto_const_nhds).norm.mul_const M :
        Tendsto (fun y => ‖y - x‖ * M) (𝓝 x) (𝓝 (‖x - x‖ * M)))
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ h
    filter_upwards [(tendsto_id.prodMk_nhds tendsto_const_nhds).eventually hs] with y hy
    by_cases e : y = x
    · simp [e]
    · apply (inv_mul_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr e))).mp
      simpa only [id_eq, norm_smul, norm_inv, norm_norm] using hM _ (hy _ (normalize _))
  refine ⟨hc, fun u hu => ?_⟩
  -- Take ordinary slopes in the direction u.
  obtain ⟨s, hcv, he⟩ := exists_follows
    ((show ∀ᶠ s in 𝓝[≠] (0 : ℝ), s ≠ 0 from self_mem_nhdsWithin).frequently.filter_mono
      nhdsWithin_le_nhds)
  let y : ℋ E := x + s • u
  have hy : Cv y x := by simpa using (cv_const (a := x)).add (hcv.smul (cv_const (a := u)))
  have e : Ev (s⁻¹ • (y - x) = u) := by
    evt [he]; rw [show y = x + s • u from rfl, add_sub_cancel_left, inv_smul_smul₀ he]
  have h : Ev (s⁻¹ • (f y - f x) ∈ K) := by
    evt [(hy.prodMk_nhds cv_const).eventually hs, e] with k e
    exact k _ (e.symm ▸ hu)
  obtain ⟨v, hk, hv⟩ := exists_cv_mem hk h
  refine ⟨v, hk, fun R hP he => tendsto_nhds_unique (sec hc hy cv_const hv R hP he)
    (cv_const.congr_ev ?_)⟩
  evt [e]; rw [e]

/-- Vertical uniqueness makes the variations (after applying A)
the graph of a continuous linear map. -/
lemma graph (A : F →L[ℝ] G) {K : Set F} (hk : IsCompact K)
    (small : ∀ u, ‖u‖ ≤ 1 → ∃ v ∈ K, Variation f x u v)
    (hz : ∀ v, Variation f x 0 v → A v = 0) :
    ∃ D : E →L[ℝ] G, ∀ {u v}, Variation f x u v → D u = A v := by
  obtain ⟨M, hM⟩ := hk.exists_bound_of_continuousOn continuousOn_id
  have all (u : E) : ∃ v, ‖v‖ ≤ ‖u‖ * M ∧ Variation f x u v := by
    obtain ⟨v, hk, hv⟩ := small _ (normalize u)
    refine ⟨‖u‖ • v, ?_, fun R hP he => ?_⟩
    · rw [norm_smul, norm_norm]
      exact mul_le_mul_of_nonneg_left (hM v hk) (norm_nonneg _)
    rw [map_smul, hv R hP he, ← map_smul]
    by_cases h : u = 0
    · simp [h]
    rw [smul_inv_smul₀ (norm_ne_zero_iff.mpr h)]
  choose g hg heq using all
  have eq {u v} (h : Variation f x u v) : A (g u) = A v := by
    rw [← sub_eq_zero, ← map_sub]
    apply hz
    intro Z _ _ P L R hP he
    rw [map_sub, heq u R hP he, h R hP he, sub_self, map_zero]
  let D : E →ₗ[ℝ] G := {
    toFun := fun u => A (g u)
    map_add' := by
      intro u v
      rw [← map_add]
      exact eq (fun R hP he => by rw [map_add, heq _ R hP he, heq _ R hP he, map_add])
    map_smul' := by
      intro s u
      rw [RingHom.id_apply, ← map_smul]
      exact eq (fun R hP he => by rw [map_smul, heq _ R hP he, map_smul])
  }
  have hd (u : E) : ‖D u‖ ≤ ‖A‖ * M * ‖u‖ :=
    (A.le_opNorm _).trans ((mul_le_mul_of_nonneg_left (hg _) (norm_nonneg _)).trans
      (le_of_eq (by ring)))
  exact ⟨D.mkContinuous _ hd, eq⟩

theorem strict (A : F →L[ℝ] G)
    {K : Set F} (hk : IsCompact K)
    (hs : ∀ᶠ p : E × E in 𝓝 (x, x), ∀ s : ℝ, ‖s • (p.1 - p.2)‖ ≤ 1 → s • (f p.1 - f p.2) ∈ K)
    (hz : ∀ v, Variation f x 0 v → A v = 0) :
    ∃ D : E →L[ℝ] G, HasStrictFDerivAt (fun x => A (f x)) D x := by
  obtain ⟨hc, small⟩ := unit_variations hk hs
  obtain ⟨D, eq⟩ := graph A hk small hz
  refine ⟨D, ?_⟩
  rw [hasStrictFDerivAt_iff_isLittleO, isLittleO_iff]
  intro ε hε
  apply eventually_of_follows
  intro p hp
  let s : ℋ ℝ := ‖p.1 - p.2‖⁻¹
  have hs' : Ev (s • (f p.1 - f p.2) ∈ K) := (hp.ev hs).mono fun h => h _ (normalize _)
  -- Compare the true secant to a variation v over the same input
  -- increment (all normalized). Both have limits (a and b), differing
  -- only by a vertical variation, even though the input increment need
  -- not have a norm limit.
  obtain ⟨a, _, ha⟩ := exists_cv_mem hk hs'
  have h : Ev (∃ v ∈ K, Variation f x (s • (p.1 - p.2)) v) := by
    evt []
    exact small _ (normalize _)
  obtain ⟨v, hv⟩ := Ev.exists_iff.mp h
  obtain ⟨b, _, hb⟩ := exists_cv_mem hk (Ev.and_iff.mp hv).1
  have h : A (a - b) = 0 := by
    apply hz
    intro Z _ _ P L R hP he
    rw [map_zero, map_sub, sub_eq_zero]
    apply tendsto_nhds_unique (sec hc (Cv.post hp continuous_fst.continuousAt)
      (Cv.post hp continuous_snd.continuousAt) ha R hP he)
    apply (hb.post L.continuous.continuousAt).congr_ev
    evt [hv]; exact hv.2 R hP he
  have cv : Cv (A (s • (f p.1 - f p.2) - v)) 0 :=
    h ▸ Cv.post (ha.sub hb) A.continuous.continuousAt
  evt [hv, (tendsto_iff_norm_sub_tendsto_zero.mp cv).eventually (ge_mem_nhds hε)] with hv hy
  change ‖A (f p.1) - A (f p.2) - D (p.1 - p.2)‖ ≤ _
  by_cases e : p.1 = p.2
  · simp [e]
  rw [mul_comm]
  apply (inv_mul_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr e))).mp
  have d : D (s • (p.1 - p.2)) = A v := eq hv.2
  change ‖A _ - 0‖ ≤ ε at hy
  rw [sub_zero, map_sub, ← d, map_smul, map_smul, map_sub, ← smul_sub, norm_smul] at hy
  simpa only [s, norm_inv, norm_norm] using hy

lemma of_strict (h : ∀ᶠ y in 𝓝 x, ∃ D : E →L[ℝ] F, HasStrictFDerivAt f D y) :
    CAt 1 f x := by
  obtain ⟨s, hs, ho, hx⟩ := mem_nhds_iff.mp h
  have hs' (y : E) (hy : y ∈ s) : HasStrictFDerivAt f (fderiv ℝ f y) y := by
    obtain ⟨D, hD⟩ := hs hy
    rwa [hD.hasFDerivAt.fderiv]
  suffices ContDiffOn ℝ (0 + 1) f s from this.contDiffAt (ho.mem_nhds hx)
  rw [contDiffOn_succ_iff_fderiv_of_isOpen ho, contDiffOn_zero]
  refine ⟨fun y hy => (hs' y hy).hasFDerivAt.differentiableAt.differentiableWithinAt, by simp,
    fun y hy => ContinuousAt.continuousWithinAt (Metric.tendsto_nhds.mpr fun ε hε => ?_)⟩
  let L := fderiv ℝ f y
  have d : HasStrictFDerivAt (f - (⇑L)) (L - L) y := (hs' y hy).sub L.hasStrictFDerivAt
  obtain ⟨t, ht, h⟩ := d.exists_lipschitzOnWith_of_nnnorm_lt ⟨ε / 2, by positivity⟩
    (by rw [sub_self, nnnorm_zero]; exact half_pos hε)
  filter_upwards [ho.mem_nhds hy, eventually_eventually_nhds.mpr ht] with z hz htz
  rw [dist_eq_norm]
  exact lt_of_le_of_lt
    (((hs' z hz).hasFDerivAt.sub L.hasFDerivAt).le_of_lipschitzOn htz h)
    (half_lt_self hε)
end Calculus

open Energy
variable {ι : Type} [Fintype ι] {n k : ℕ}
variable {I J : Set ℝ} {a b t₀ r M : ℝ} {Q : QEq ι} {u v : X 4 → ι → ℝ}

lemma vanish {p : X 4 → WP} (ht : t₀ ∈ I) (hI : I.OrdConnected)
    (hq : Quiet p u (pd 0 u) (slab I))
    (hb : ∀ x ∈ slab I, ‖p x‖ ≤ M)
    (h : ∀ x, u (X.cons t₀ x) = 0 ∧ pd 0 u (X.cons t₀ x) = 0) :
    EqOn u 0 (slab I) := by
  intro x hx
  let c := 3 * max M 1
  let R := c * |x 0 - t₀| + 1
  have hs : closure (cone t₀ (x 0) x.tail R c) ⊆ slab I :=
    fun _ hy => hI.uIcc_subset ht hx (cone_closure_bound hy).1
  have hx' : x ∈ closure (cone t₀ (x 0) x.tail R c) :=
    subset_closure ⟨right_mem_uIcc, by simp [R]⟩
  have e := (hq.mono hs).cone_zero
    (fun y hy _ => speed_timelike (hq.good _ (hs hy)) (le_max_right ..)
      ((hb _ (hs hy)).trans (le_max_left ..))) (fun y _ => h y) hx'
  exact congrFun e none

/-! ## Local solutions, Lipschitz into weaker classical norms -/

structure Solution (n : ℕ) (Q : QEq ι) (I : Set ℝ) (t₀ r M : ℝ)
    (d : YFld n (ι → ℝ)) (u : X 4 → ι → ℝ) : Prop where
  order : 22 ≤ n
  pos : 0 < r
  sol : QSol n I Q 0 u
  initial : ydata u t₀ = d.val
  tube : QTube n I Q (ydata u) r M
  high : ∀ x ∈ slab I, JetBound (n - 3) u x M

variable {d : YFld n (ι → ℝ)}

namespace Solution

theorem bound (h : Solution n Q I t₀ r M d u) (x : X 4) (hx : x ∈ slab I) :
    QBound n Q x (jet u (pd 0 u) x) M := by
  obtain ⟨t, x, rfl⟩ : ∃ t y, X.cons t y = x := ⟨_, _, X.cons_tail x⟩
  rw [← jet_ydata ((h.sol.smooth _ hx).diff (by decide))]
  exact h.tube _ (by simpa [slab] using hx) _ _ (by simpa using h.pos.le)

theorem low (h : Solution n Q I t₀ r M d u) (x : X 4) (hx : x ∈ slab I) :
    QBound 1 Q x (jet u (pd 0 u) x) M :=
  (h.bound _ hx).lower ((by decide : 1 ≤ 22).trans h.order)

theorem per (h : Solution n Q I t₀ r M d u) : ∀ t ∈ I, Per (slice u t) :=
  fun t ht => (h.sol.path.has t ht).1.per

theorem mono (h : Solution n Q I t₀ r M d u) (hs : J ⊆ I) : Solution n Q J t₀ r M d u :=
  { h with
    sol := ⟨fun x hx => h.sol.smooth x (hs hx), fun x hx => h.sol.eqn x (hs hx), h.sol.path.mono hs⟩
    tube := fun _ ht => h.tube _ (hs ht)
    high := fun x hx => h.high x (hs hx)
  }

theorem agree (h : Solution n Q I t₀ r M d u)
    (ht : t₀ ∈ I) (hI : I.OrdConnected) {m : ℕ} (hv : QSol m I Q 0 v)
    (he : ydata v t₀ = d.val) : EqOn u v (slab I) := by
  have hi : ydata u t₀ = ydata v t₀ := h.initial.trans he.symm
  have q := quiet_sub h.sol.smooth hv.smooth
    (Q := Q) (fun _ hx => (h.low _ hx).wp.smooth)
    (fun _ hx => (h.low _ hx).good) (fun _ hx => (h.low _ hx).low.smooth)
    (by intro x hx; rw [h.sol.eqn _ hx, hv.eqn _ hx]; abel)
  intro x hx
  refine sub_eq_zero.mp (vanish ht hI q (fun _ hx => (h.low _ hx).wp.norm_le) ?_ hx)
  intro y
  have hy : X.cons t₀ y ∈ slab I := by simpa [slab]
  rw [show u - v = (fun z => u z - v z) from rfl,
    pd_sub _ ((h.sol.smooth _ hy).diff (by decide)) ((hv.smooth _ hy).diff (by decide))]
  exact ⟨sub_eq_zero.mpr (congrFun (congrArg Prod.fst hi) y),
    sub_eq_zero.mpr (congrFun (congrArg Prod.snd hi) y)⟩

end Solution

/-- Keep all jets uniformly inside the good tube; retain a smaller
good tube about each solution and uniform classical bounds. -/
theorem launch (hn : 22 ≤ n) (ht : I ∈ 𝓝 t₀)
    (hp : QPer I Q) (hr : 0 < r) (hq : QTube n I Q (fun _ => d.val) r M) :
    ∃ a b, t₀ ∈ Ioo a b ∧ QPer (Icc a b) Q ∧
    ∃ r > 0, ∃ M, ∀ᶠ e in 𝓝 d, ∃ u, Solution n Q (Icc a b) t₀ r M e u := by
  have h3 : 3 ≤ n := by omega
  let ρ := r / 3
  have hρ : 0 < ρ := by positivity
  let K := max M (‖d‖ + 1)
  have hk : ‖d‖ < K := lt_of_lt_of_le (lt_add_one _) (le_max_right ..)
  obtain ⟨C, hC, δ, hδ, h⟩ := cauchy_short ι n (by omega) ρ K hρ
  obtain ⟨R, hR, hi⟩ := Metric.nhds_basis_closedBall.mem_iff.mp ht
  let s := min R (δ / 2)
  let a := t₀ - s
  let b := t₀ + s
  have hs : 0 < s := lt_min hR (by positivity)
  have ht' : t₀ ∈ Ioo a b := ⟨by simpa [a], by simpa [b]⟩
  have ab : a < b := lt_trans ht'.1 ht'.2
  have len : b - a ≤ δ := by dsimp [a, b]; linarith only [show s ≤ δ / 2 from min_le_right ..]
  have hi' : Icc a b ⊆ I := by
    rw [← Real.closedBall_eq_Icc]
    exact (Metric.closedBall_subset_closedBall (min_le_left ..)).trans hi
  have pp := hp.mono hi'
  obtain ⟨D, up⟩ := QSol.classical ι (n := n) (by omega) (max C M)
  refine ⟨a, b, ht', pp, ρ, hρ, max D M, ?_⟩
  let E := embedCost 3 0 (n - 1 : ℕ)
  let L := ‖YFld.jet (E := ι → ℝ) h3‖
  have ev : ∀ᶠ e in 𝓝 d, E * (L * ‖e - d‖) < ρ :=
    (show ContinuousAt (fun e => E * (L * ‖e - d‖)) d from by fun_prop).eventually
      (gt_mem_nhds (by simpa))
  filter_upwards [ev, continuousAt_id.norm.eventually (ge_mem_nhds hk)] with e he hk'
  have close (x : X 3) : ‖e.val.jet x - d.val.jet x‖ ≤ ρ := by
    have h := (e.has.sub d.has).jet_bd h3
    rw [e.has.jet_sub d.has h3] at h
    have h₂ : (2 : ℝ) ≤ (n - 1 : ℕ) := by exact_mod_cast (by omega : 2 ≤ n - 1)
    exact (h.eval (by push_cast only [Nat.cast_ofNat]; linarith only [h₂]) x).trans he.le
  have tube : QTube n (Icc a b) Q (fun _ => e.val) (ρ + ρ) M := by
    intro t ht x z hz
    apply hq t (hi' ht)
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      ((add_le_add hz (close x)).trans (by dsimp [ρ]; linarith only))
  have tube' : QTube n (Icc a b) Q (fun _ => e.val) ρ K :=
    fun _ ht _ _ hz => (tube _ ht _ _ (hz.trans (le_add_of_nonneg_right hρ.le))).mono
      (le_max_left ..)
  obtain ⟨u, hu, he, bd, near⟩ := h ab len (Ioo_subset_Icc_self ht') e.has hk' pp tube' (f := 0)
    HPath.zero (fun _ _ => by
      rw [show slice (0 : X 4 → ι → ℝ) = fun _ => 0 from rfl, hnorm_zero]
      exact (norm_nonneg _).trans hk.le)
  have tube'' : QTube n (Icc a b) Q (ydata u) ρ M :=
    fun t ht x _ hz => tube _ ht _ _ ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      (add_le_add hz (near t ht x)))
  obtain ⟨v, hv, eq'h, bd⟩ := up ab hu (fun _ ht _ =>
    ((tube'' _ ht _ _ (by simpa using hρ.le)).lower (by omega)).mono (le_max_right ..))
    (fun _ ht => (bd _ ht).trans (le_max_left ..))
  exact ⟨v, hn, hρ, hv, (eq'h (Ioo_subset_Icc_self ht')).trans he,
    fun _ ht _ _ hz => (tube'' _ ht _ _ (by rwa [← eq'h ht])).mono (le_max_right ..),
    fun _ hx => (bd _ hx).mono (le_max_left ..)⟩

lemma slab_open (h : IsOpen I) : IsOpen (slab I) :=
  h.preimage (continuous_apply 0)

/-- We can reuse the classical
stability result (`cauchy_near_classical`) with loss here:
the solution returned there near v, for the data of u,
must already agree with u. -/
theorem lipschitz (hn : 22 ≤ n) (ht : t₀ ∈ Ioo a b)
    (hi : Icc a b ⊆ interior I)
    (hp : QPer I Q) (hr : 0 < r) (M : ℝ) :
    ∃ C > 0, ∃ ε > 0,
      ∀ {d e : YFld n (ι → ℝ)} {u v},
      Solution n Q I t₀ r M d u → Solution n Q I t₀ r M e v →
      ‖d - e‖ ≤ ε →
      ∀ x ∈ slab (Ioo a b), JetBound (n - 7) (u - v) x (C * ‖d - e‖) := by
  obtain ⟨C, hC, ε, hε, h⟩ := cauchy_near_classical ι (n - 4) (by omega) (lt_trans ht.1 ht.2) r M hr
  refine ⟨C, hC, ε, hε, ?_⟩
  intro d e u v hu hv hde
  have hs := hi.trans interior_subset
  have ht' := Ioo_subset_Icc_self ht
  have le : n - 4 ≤ n := by omega
  let g := fun x => pds [0, 0] v x - Q.acc v x
  have bd (x) (hx : x ∈ slab (Icc a b)) :
      JetBound (n - 4 - 1) (0 - g) x ‖d - e‖ := by
    refine ((JetBound.zero _ x).mono (norm_nonneg _)).congr ?_
    filter_upwards [(slab_open isOpen_interior).mem_nhds (show x ∈ slab (interior I) from hi hx)]
      with y hy
    simp [g, hv.sol.eqn y (show y 0 ∈ I from interior_subset hy)]
  have w := hv.mono hs
  have low : ynorm (n - 4) (d.val - ydata v t₀) ≤ ‖d - e‖ := by
    rw [hv.initial]
    exact (d.has.sub e.has).ynorm_lower le
  obtain ⟨z, hz, he, _, hj⟩ := h ht' (fun x hx => (w.high _ hx).lower (by omega)) w.per (hp.mono hs)
    (fun _ ht _ _ hz => (w.tube _ ht _ _ hz).lower le) (g := g) rfl hde bd
    (fun _ _ => (has_zero 0).per) (d.has.lower le) low
  have eq := (hu.mono hs).agree ht' ordConnected_Icc hz he
  intro x hx
  rw [show n - 7 = n - 4 - 3 from by omega]
  refine (hj _ hx).congr ?_
  filter_upwards [(slab_open isOpen_Ioo).mem_nhds hx] with y hy
  exact congrArg (· - v y) (eq (show y ∈ slab (Icc a b) from Ioo_subset_Icc_self hy))

/-! ## Extension to the spacetime torus by cutoff -/
open scoped Real
open Metric

/-- Recipe to extend by zero after bumping in time, then periodize.
Uses a strict margin, so each `roll` germ is one translate. -/
structure Cut (t₀ : ℝ) (I : Set ℝ) where
  bump : ContDiffBump t₀
  small : bump.rOut ≤ π / 4
  sub : closedBall t₀ bump.rOut ⊆ I

namespace Cut

theorem get (ht : I ∈ 𝓝 t₀) : Nonempty (Cut t₀ I) := by
  obtain ⟨r, hr, hi⟩ := nhds_basis_closedBall.mem_iff.mp ht
  let R := min r (π / 4)
  have hR : 0 < R := lt_min hr (by positivity)
  exact ⟨⟨⟨R / 2, R, half_pos hR, half_lt_self hR⟩, min_le_right ..,
    (closedBall_subset_closedBall (min_le_left ..)).trans hi⟩⟩

def stepT (k : ℤ) : X 4 := X.cons (k • (2 * π)) 0

lemma route (t₀ : ℝ) (x : X 4) : ∃ k : ℤ, (x + stepT k) 0 ∈ ball t₀ (3 * π / 2) := by
  obtain ⟨k, hk, _⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos (x 0) (t₀ - π)
  refine ⟨k, ?_⟩
  rw [Real.ball_eq_Ioo]
  rw [Pi.add_apply, stepT, X.cons_zero]
  exact ⟨lt_of_lt_of_le (by linarith only [Real.pi_pos]) hk.1,
    lt_trans hk.2 (by linarith only [Real.pi_pos])⟩

variable (c : Cut t₀ I)

lemma off {t} (ht : t ∉ closedBall t₀ c.bump.rOut) : c.bump =ᶠ[𝓝 t] (0 : ℝ → ℝ) :=
  notMem_tsupport_iff_eventuallyEq.mp (by rwa [c.bump.tsupport_eq])

lemma overlap {i j : ℤ} (h : i ≠ j) {x : X 4}
    (hi : (x + stepT i) 0 ∈ ball t₀ (3 * π / 2)) :
    c.bump ((x + stepT j) 0) = 0 := by
  apply (c.off _).self_of_nhds
  intro hj
  have lt : dist ((x + stepT i) 0) ((x + stepT j) 0) < 2 * π := by
    have hi := mem_ball.mp hi
    have hj := mem_closedBall.mp hj
    apply lt_of_le_of_lt (dist_triangle_right _ _ t₀)
    linarith only [hi, hj, c.small, Real.pi_pos]
  rw [Real.dist_eq, Pi.add_apply, Pi.add_apply, add_sub_add_left_eq_sub, stepT, stepT,
    X.cons_zero, X.cons_zero, ← sub_smul, zsmul_eq_mul, abs_mul, abs_of_pos Real.two_pi_pos] at lt
  exact lt.not_ge (le_mul_of_one_le_left Real.two_pi_pos.le
    (by exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr h)))

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : X 4 → E}

def trim (x : X 4 → E) (z : X 4) := c.bump (z 0) • x z

def roll (f : X 4 → E) (x : X 4) := c.trim f (x + stepT (route t₀ x).choose)

lemma roll_sub (f g : X 4 → E) : c.roll (f - g) = c.roll f - c.roll g :=
  funext fun _ => smul_sub _ _ _

lemma roll_eq {x : X 4} {i : ℤ} (hi : (x + stepT i) 0 ∈ ball t₀ (3 * π / 2)) :
    c.roll f x = c.trim f (x + stepT i) := by
  by_cases h : i = (route t₀ x).choose
  · rw [h]; rfl
  simp only [zero_smul, roll, trim, c.overlap h hi, c.overlap (Ne.symm h) (route t₀ x).choose_spec]

lemma germ (x : X 4) :
    ∃ p, c.roll f =ᶠ[𝓝 x] (fun y => c.trim f (y + p)) := by
  obtain ⟨i, hi⟩ := route t₀ x
  have h : ContinuousAt (fun y : X 4 => (y + stepT i) 0) x := by fun_prop
  exact ⟨_, (h.eventually (isOpen_ball.mem_nhds hi)).mono fun _ hy => c.roll_eq hy⟩

def core := ball t₀ c.bump.rIn

lemma covers : c.core ∈ 𝓝 t₀ := ball_mem_nhds _ c.bump.rIn_pos

lemma inside : c.core ⊆ I :=
  (ball_subset_closedBall.trans (closedBall_subset_closedBall c.bump.rIn_lt_rOut.le)).trans c.sub

lemma core_eq (f : X 4 → E) : EqOn (c.roll f) f (slab c.core) := by
  intro x hx
  have hi : (x + stepT 0) 0 ∈ ball t₀ (3 * π / 2) := by
    simp only [stepT, zero_smul, X.cons_zero_zero, add_zero]
    exact ball_subset_ball
      (c.bump.rIn_lt_rOut.le.trans (c.small.trans (by linarith only [Real.pi_pos]))) hx
  rw [c.roll_eq hi]
  simp [stepT, trim, c.bump.one_of_mem_closedBall (show x 0 ∈ _ from ball_subset_closedBall hx)]

lemma per (hp : ∀ t ∈ I, Per (slice f t)) : Per (c.roll f) := by
  intro x k
  obtain ⟨i, hi⟩ := route t₀ x
  let y := x + stepT i
  have e : x + step k + stepT (i - k 0) =
      X.cons (y 0) (y.tail + step (fun m => k m.succ)) := by
    apply X.ext_tail
    · simp [stepT, y, step, lat]
      ring
    · simp only [stepT, y, X.tail_add, X.tail_cons, add_zero]
      rfl
  have h : (x + step k + stepT (i - k 0)) 0 ∈ ball t₀ (3 * π / 2) := by rwa [e, X.cons_zero]
  rw [c.roll_eq h, c.roll_eq hi, e]
  change _ = c.trim f y
  rw [trim, trim, X.cons_zero]
  by_cases ht : y 0 ∈ closedBall t₀ c.bump.rOut
  · rw [show f (X.cons _ _) = f y from
      (hp _ (c.sub ht) y.tail _).trans (congrArg f (X.cons_tail y))]
  · rw [(c.off ht).self_of_nhds]
    simp

lemma point (x : X 4) :
    ∃ y ∈ slab I, ∃ s : ℝ, ∀ f : X 4 → E, c.roll f x = s • f y := by
  let y := x + stepT (route t₀ x).choose
  by_cases hy : y 0 ∈ closedBall t₀ c.bump.rOut
  · exact ⟨y, c.sub hy, _, fun _ => rfl⟩
  refine ⟨X.cons t₀ 0, ?_, 0, fun f => ?_⟩
  · simpa [slab] using c.inside (mem_of_mem_nhds c.covers)
  change c.bump (y 0) • f y = _
  rw [(c.off hy).self_of_nhds]
  simp

lemma bounds (n : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ x, JetBound n (fun y : X 4 => c.bump (y 0)) x C := by
  obtain ⟨C, h⟩ := exists_jetBound_of_isCompact (isCompact_closedBall t₀ c.bump.rOut)
    (n := n) (fun _ _ => c.bump.contDiff.contDiffAt)
  let L : X 4 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  have l : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one (fun y => by
    rw [one_mul]; exact norm_le_pi_norm y 0)
  refine ⟨max C 0, le_max_right .., fun x => JetBound.precomp (f := c.bump) ?_ l⟩
  by_cases hx : L x ∈ closedBall t₀ c.bump.rOut
  · exact (h _ hx).mono (le_max_left ..)
  · exact ((JetBound.zero n (L x)).congr (c.off hx)).mono (le_max_right ..)

lemma trim_zero {x : X 4} (hx : x ∉ slab I) : c.trim f =ᶠ[𝓝 x] 0 := by
  have h := c.off (fun hy => hx (c.sub hy))
  filter_upwards [(continuous_apply 0).continuousAt.eventually h] with y hy
  simp [trim, hy]

variable [FiniteDimensional ℝ E]

theorem cost (k : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ {f : X 4 → E},
      (∀ t ∈ I, Per (slice f t)) →
      ∀ {M : ℝ}, 0 ≤ M → (∀ x ∈ slab I, JetBound k f x M) →
      Bd k (c.roll f) (C * M) := by
  obtain ⟨C, hC, cost⟩ := torus_bd_contDiff E 4 k
  obtain ⟨D, hD, h⟩ := c.bounds k
  refine ⟨C * (2 ^ k * D), by positivity, ?_⟩
  intro f hp M hM hf
  have htrim (x) : JetBound k (c.trim f) x (2 ^ k * D * M) := by
    by_cases hx : x ∈ slab I
    · exact (h x).smul (hf x hx)
    · exact ((JetBound.zero _ x).congr (c.trim_zero hx)).mono (by positivity)
  have hr (x) : JetBound k (c.roll f) x (2 ^ k * D * M) := by
    obtain ⟨p, hp⟩ := c.germ (f := f) x
    exact (htrim _).translate.congr hp
  rw [mul_assoc]
  exact cost (c.per hp) (contDiff_iff_contDiffAt.mpr fun x => (hr x).smooth)
    (fun w hw x _ => ((hr x).pds w (m := 0) (by omega)).norm_le)

theorem regular (hp : ∀ t ∈ I, Per (slice f t)) (hf : ∀ x ∈ slab I, HAt n f x) :
    Has n (c.roll f) := by
  obtain ⟨C, _, h⟩ := c.bounds n
  have ht (x) : HAt n (c.trim f) x := by
    by_cases hx : x ∈ slab I
    · obtain ⟨s, hs, hf⟩ := hf _ hx
      exact ⟨s, hs, hf.mem.cutoff (fun x _ => (h x).smooth)
        (fun w hw x _ => ((h x).pds w (m := 0) (by omega)).norm_le),
        fun x hx => (h x).smooth.continuousAt.continuousWithinAt.smul (hf.continuousOn _ hx)⟩
    exact hAt_zero.congr (c.trim_zero hx).symm
  have high (x) : HAt n (c.roll f) x := by
    obtain ⟨p, hp⟩ := c.germ (f := f) x
    refine HAt.congr ?_ hp.symm
    obtain ⟨s, hs, h⟩ := ht (x + p)
    refine ⟨_, (continuousAt_id.add_const p) hs, ?_⟩
    have m : MapsTo (fun y => (1 : ℝ) • y + p) ((fun y => y + p) ⁻¹' s) s := by
      simpa using mapsTo_preimage (fun y => y + p) s
    simpa only [one_smul, id_eq] using h.affine one_ne_zero m
  exact has_nat_iff.mpr ⟨c.per hp, (hOn_of_hAt (isCompact_closedBall _ _) (fun x _ => high x)).mono
    ball_subset_closedBall⟩

end Cut

namespace Solution

lemma acc_congr {x : X 4} (Q : QEq ι) (he : v =ᶠ[𝓝 x] u) : Q.acc v x = Q.acc u x := by
  change (Q.wp (x, v x)).acc v x + Q.low (x, jet v (pd 0 v) x)
    = (Q.wp (x, u x)).acc u x + Q.low (x, jet u (pd 0 u) x)
  rw [he.self_of_nhds, WP.acc_congr _ he, jet_congr he (pd_congr _ he)]

lemma congr (h : Solution n Q I t₀ r M d u) (ht : t₀ ∈ I) (ho : IsOpen I)
    (he : EqOn v u (slab I)) : Solution n Q I t₀ r M d v := by
  have e (x) (hx : x ∈ slab I) : v =ᶠ[𝓝 x] u :=
    mem_of_superset ((slab_open ho).mem_nhds hx) (fun _ hy => he hy)
  have eq : EqOn (ydata v) (ydata u) I := by
    intro t ht
    have g (x : X 3) := e (X.cons t x) (by simpa [slab])
    exact Prod.ext (funext fun x => (g x).self_of_nhds) (funext fun x => pd_congr _ (g x))
  refine ⟨h.order, h.pos, ⟨fun x hx => (h.sol.smooth _ hx).congr_of_eventuallyEq (e _ hx), ?_,
      h.sol.path.congr eq⟩, (eq ht).trans h.initial,
    fun _ ht _ _ hz => h.tube _ ht _ _ (by rwa [← eq ht]),
    fun _ hx => (h.high _ hx).congr (e _ hx)⟩
  intro x hx
  rw [pds_congr _ (e _ hx), acc_congr Q (e _ hx)]
  exact h.sol.eqn _ hx

lemma shrink (ht : I ∈ 𝓝 t₀) : ∃ a b, t₀ ∈ Ioo a b ∧ Icc a b ⊆ I := by
  obtain ⟨a, b, _, ht, hi⟩ := exists_Icc_mem_subset_of_mem_nhds ht
  exact ⟨a, b, by rwa [← interior_Icc, mem_interior_iff_mem_nhds], hi⟩

lemma ambient (h : Solution n Q I t₀ r M d u) {x : X 4} (hx : I ∈ 𝓝 (x 0)) :
    HAt n u x := by
  obtain ⟨a, b, ht, hi⟩ := shrink hx
  have hh := h.mono hi
  have near := hh.sol.hNear (lt_trans ht.1 ht.2) ((by decide : 6 ≤ 22).trans h.order)
    (fun _ hy => ((hh.bound _ hy).wp.lower (by omega)).smooth)
    (fun _ hy => ((hh.bound _ hy).low.lower (by omega)).smooth) hNear_zero
  exact near.hAt ((continuous_apply 0).continuousAt (Icc_mem_nhds ht.1 ht.2))

lemma extend (h : Solution n Q I t₀ r M d u) (ho : IsOpen I) (c : Cut t₀ I) :
    Has n (c.roll u) ∧ Solution n Q c.core t₀ r M d (c.roll u) :=
  ⟨c.regular h.per (fun _ hx => h.ambient (ho.mem_nhds hx)),
    (h.mono c.inside).congr (mem_of_mem_nhds c.covers) isOpen_ball (c.core_eq _)⟩

end Solution

/-! ## The differentiated Cauchy problem -/

abbrev Hess (E : Type) := Fin 3 → Fin 4 → E
abbrev Levels (E : Type) := Option (Fin 4) → E

def contract (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    Hess E →L[ℝ] WP →L[ℝ] E := (Cauchy.principal E).flip

section
variable {E F B : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup B] [NormedSpace ℝ B]

lemma strict_fiber (J : E →L[ℝ] F) {x : X 4} {z : E} {P : X 4 × F → B}
    (h : JetBound 1 P (x, J z) M) :
    ∃ D : E →L[ℝ] B, HasStrictFDerivAt (fun y => P (x, J y)) D z ∧
      ∀ v, ‖D v‖ ≤ M * ‖J v‖ := by
  have hj := (hasStrictFDerivAt_const (x := z) x).prodMk J.hasStrictFDerivAt
  refine ⟨_, (h.smooth.hasStrictFDerivAt (by decide)).comp z hj, fun v => ?_⟩
  let L := fderiv ℝ P (x, J z)
  exact (L.le_opNorm (0, J v)).trans
    (mul_le_mul ((h.fderiv (m := 0) le_rfl).norm_le)
      (by simp [Prod.norm_def]) (norm_nonneg _) h.nonneg)

lemma Variation.principal {f : E → F} {d : E} {v : F} (hv : Variation f d 0 v)
    (T : F →L[ℝ] (ι → ℝ)) (J : F →L[ℝ] Levels (ι → ℝ)) (H : F →L[ℝ] Hess (ι → ℝ)) {x : X 4}
    (hb : QBound 1 Q x (J (f d)) M) (hh : ‖H (f d)‖ ≤ M)
    (he : ∀ᶠ e in 𝓝 d, T (f e) =
      contract (ι → ℝ) (H (f e)) (Q.wp (x, J (f e) none)) + Q.low (x, J (f e))) :
    ‖T v - contract (ι → ℝ) (H v) (Q.wp (x, J (f d) none))‖ ≤
      (‖contract (ι → ℝ)‖ * M * M + M) * ‖J v‖ := by
  let W : F →L[ℝ] (ι → ℝ) := (ContinuousLinearMap.proj none).comp J
  obtain ⟨D, hD, dD⟩ := strict_fiber W hb.wp
  obtain ⟨L, hL, dL⟩ := strict_fiber J hb.low
  let A := contract (ι → ℝ)
  let P := Q.wp (x, J (f d) none)
  have e : T v - ((A (H (f d)) (D v) + A (H v) P) + L v) = 0 :=
    hv 0 (T.hasStrictFDerivAt.sub
      ((((A.comp H).hasStrictFDerivAt).clm_apply hD).add hL))
      (he.mono fun _ he => sub_eq_zero.mpr he)
  rw [show T v - A (H v) P = A (H (f d)) (D v) + L v by rw [sub_eq_zero.mp e]; abel]
  rw [add_mul, mul_assoc (‖contract (ι → ℝ)‖ * M)]
  exact (norm_add_le ..).trans (add_le_add ((A.le_opNorm₂ _ _).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left hh (norm_nonneg A))
      ((dD _).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm (J v) none) hb.wp.nonneg))
      (norm_nonneg _) (mul_nonneg (norm_nonneg A) hb.wp.nonneg)))
    (dL v))
end

section Observations
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (hk : 6 ≤ k)

include hk in
lemma margin : (6 : ℝ) ≤ k := by exact_mod_cast hk

def read0 (hk : 6 ≤ k) (x : X 4) : Fld 4 k E →L[ℝ] E :=
  Fld.eval (by push_cast; linarith only [margin hk]) x

variable [FiniteDimensional ℝ E]

def read1 (hk : 6 ≤ k) (x : X 4) (i : Fin 4) : Fld 4 k E →L[ℝ] E :=
  (Fld.eval (s := k - 1) (by push_cast; linarith only [margin hk]) x).comp
    (Fld.partialOp (by push_cast; linarith only [margin hk]) le_rfl i)

def read2 (hk : 6 ≤ k) (x : X 4) (i j : Fin 4) : Fld 4 k E →L[ℝ] E :=
  ((Fld.eval (s := k - 1 - 1) (by push_cast; linarith only [margin hk]) x).comp
    (Fld.partialOp (s := k - 1) (by push_cast; linarith only [margin hk]) le_rfl i)).comp
    (Fld.partialOp (by push_cast; linarith only [margin hk]) le_rfl j)

def readH (hk : 6 ≤ k) (x : X 4) : Fld 4 k E →L[ℝ] Hess E :=
  .pi fun i => .pi (read2 hk x i.succ)

def readJ (hk : 6 ≤ k) (x : X 4) : Fld 4 k E →L[ℝ] Levels E := by
  let c : Fld 4 k E →L[ℝ] Levels E :=
    .pi (fun i => i.elim (read0 hk x) (read1 hk x))
  refine c.copy (fun u => jet u.val (pd 0 u.val) x) ?_
  funext u i
  cases i with
  | none => rfl
  | some i => cases i using Fin.cases <;> rfl

end Observations

lemma Variation.obs {E F G : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → F} {d : E} {v : F} (hv : Variation f d 0 v)
    (L : F →L[ℝ] G) (R : E →ₗ[ℝ] G)
    (he : ∀ᶠ e in 𝓝 d, L (f e) = R e) :
    L v = 0 := (hv R L.hasStrictFDerivAt he).trans (map_zero _)

section
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {f : YFld n (ι → ℝ) → F} {v : F}

lemma Variation.error (hv : Variation f d 0 v)
    (A : F →L[ℝ] Fld 4 k (ι → ℝ)) (hk : 6 ≤ k)
    (hs : ∀ᶠ e in 𝓝 d, Solution n Q I t₀ r M e (A (f e)).val)
    (x : X 4) (hx : x ∈ slab I) :
    ‖pds [0, 0] (A v).val x - (Q.wp (x, A (f d) x)).acc (A v).val x‖ ≤
      (‖contract (ι → ℝ)‖ * M * M + M) * ‖jet (A v).val (pd 0 (A v).val) x‖ := by
  have h := hs.self_of_nhds
  have hh := h.high x hx
  refine hv.principal ((read2 hk x 0 0).comp A) ((readJ hk x).comp A) ((readH hk x).comp A)
    (h.low x hx) ?_ ?_
  · refine (pi_norm_le_iff_of_nonneg hh.nonneg).mpr fun i =>
      (pi_norm_le_iff_of_nonneg hh.nonneg).mpr fun j =>
        (hh.pds [i.succ, j] (m := 0) ?_).norm_le
    simp
    have := h.order
    omega
  · exact hs.mono fun _ he => (he.sol.eqn x hx).trans (add_zero _)

lemma Variation.uniqueness (hv : Variation f d 0 v)
    (A : F →L[ℝ] Fld 4 k (ι → ℝ)) (hk : 6 ≤ k)
    (hs : ∀ᶠ e in 𝓝 d, Solution n Q I t₀ r M e (A (f e)).val)
    (ht : t₀ ∈ I) (hI : I.OrdConnected) :
    EqOn (A v).val 0 (slab I) := by
  have h := hs.self_of_nhds
  let u := (A (f d)).val
  have hr : Regular (fun x => Q.wp (x, u x)) (slab I) :=
    ⟨fun x hx => (h.low x hx).wp.smooth.comp (f := fun x => (x, u x)) x
      (contDiffAt_id.prodMk ((h.sol.smooth x hx).of_le (by decide))),
     fun _ hx => (h.low _ hx).good⟩
  refine vanish ht hI (Quiet.of_wave hr (fun _ _ => ?_) (fun _ _ =>
    ⟨_, Eventually.mono self_mem_nhdsWithin (hv.error A hk hs)⟩))
    (fun x hx => (h.low x hx).wp.norm_le) ?_
  · exact ((A v).contDiff (k := 2) (by push_cast; linarith only [margin hk])).contDiffAt
  · intro x
    let p : YFld n (ι → ℝ) →ₗ[ℝ] (ι → ℝ) :=
      { toFun := fun y => y.val.1 x, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    let q : YFld n (ι → ℝ) →ₗ[ℝ] (ι → ℝ) :=
      { toFun := fun y => y.val.2 x, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    exact ⟨hv.obs ((read0 hk (X.cons t₀ x)).comp A) p
        (hs.mono fun _ h => congrFun (congrArg Prod.fst h.initial) x),
      hv.obs ((read1 hk (X.cons t₀ x) 0).comp A) q
        (hs.mono fun _ h => congrFun (congrArg Prod.snd h.initial) x)⟩
end

/-! ## Assembly -/

/-- Solver on a spacetime neighborhood, with high regularity and
a spacetime-jet Lipschitz estimate. -/
structure Solver (n : ℕ) (Q : QEq ι) (I : Set ℝ) (t₀ r M : ℝ)
    (U : Set (YFld n (ι → ℝ))) (F : YFld n (ι → ℝ) → X 4 → ι → ℝ) : Prop where
  time : t₀ ∈ I
  op : IsOpen I
  dom : IsOpen U
  sol : ∀ d ∈ U, Solution n Q I t₀ r M d (F d)
  lip : ∃ C > 0, ∀ d ∈ U, ∀ e ∈ U, ∀ x ∈ slab I,
    JetBound (n - 7) (F d - F e) x (C * ‖d - e‖)

lemma solver (hn : 22 ≤ n) (ht : I ∈ 𝓝 t₀) (hp : QPer I Q)
    (hr : 0 < r) (hq : QTube n I Q (fun _ => d.val) r M) :
    ∃ J s N U F, Solver n Q J t₀ s N U F ∧ d ∈ U := by
  classical
  obtain ⟨a, b, ht, hp, s, hs, N, h⟩ := launch hn ht hp hr hq
  obtain ⟨c, e, ht', hi⟩ := Solution.shrink (I := interior (Icc a b))
    (by rw [interior_Icc]; exact isOpen_Ioo.mem_nhds ht)
  obtain ⟨C, hC, ε, hε, lip⟩ := lipschitz hn ht' hi hp hs N
  obtain ⟨U, hU, ho, hd⟩ := _root_.mem_nhds_iff.mp (h.and (ball_mem_nhds _ (half_pos hε)))
  have exists_u : ∀ y ∈ U, ∃ u, Solution n Q (Icc a b) t₀ s N y u :=
    fun _ hy => (hU hy).1
  choose! F hF using exists_u
  refine ⟨Ioo c e, s, N, U, F, ⟨ht', isOpen_Ioo, ho,
    fun _ hy => (hF _ hy).mono (Ioo_subset_Icc_self.trans (hi.trans interior_subset)),
    C, hC, ?_⟩, hd⟩
  intro y hy z hz
  apply lip (hF _ hy) (hF _ hz)
  rw [← dist_eq_norm]
  apply (dist_triangle_right y z d).trans
  exact (add_le_add ((mem_ball.mp (hU hy).2).le) ((mem_ball.mp (hU hz).2).le)).trans
    (add_halves ε).le

abbrev Target (k : ℕ) (ι : Type) [Fintype ι] := Fld 4 k (ι → ℝ)

namespace Solver

variable {U : Set (YFld n (ι → ℝ))}
variable {F : YFld n (ι → ℝ) → X 4 → ι → ℝ}

lemma restrict (h : Solver n Q I t₀ r M U F) (hi : J ⊆ I)
    (ht : t₀ ∈ J) (ho : IsOpen J) : Solver n Q J t₀ r M U F where
  time := ht
  op := ho
  dom := h.dom
  sol := fun _ hd => (h.sol _ hd).mono hi
  lip := h.lip.imp fun _ ⟨hC, lip⟩ =>
    ⟨hC, fun _ hy _ hz x hx => lip _ hy _ hz x (hi hx)⟩

lemma compact (hk : 6 ≤ k) (B : ℝ) :
    IsCompact {w : Target k ι | Bd (k + 1 : ℕ) w.val B} := by
  apply IsSeqCompact.isCompact
  intro u hu
  have h : (k : ℝ) < (k + 1 : ℕ) := by norm_cast; omega
  obtain ⟨v, φ, hv, hφ, hcv⟩ :=
    torus_compact (d := 4) (u := fun n => (u n).val)
      (by push_cast; linarith only [margin hk]) h hu
  exact ⟨⟨v, hv.has.lower h.le⟩, hv, φ, hφ, tendsto_iff_norm_sub_tendsto_zero.mpr hcv⟩

lemma extension (h : Solver n Q I t₀ r M U F) (hk : 6 ≤ k) (hn : k + 8 ≤ n) (c : Cut t₀ I) :
    ∃ g : YFld n (ι → ℝ) → Target k ι,
      (∀ d ∈ U, (g d).val = c.roll (F d) ∧ Has n (g d).val ∧
        Solution n Q c.core t₀ r M d (g d).val) ∧
      ∃ K, IsCompact K ∧ ∀ d ∈ U, ∀ e ∈ U, ∀ s : ℝ,
        ‖s • (d - e)‖ ≤ 1 → s • (g d - g e) ∈ K := by
  let g (d) := Fld.bundle k (c.roll (F d))
  have eg (d) (hd : d ∈ U) : (g d).val = c.roll (F d) :=
    Fld.val_bundle (((h.sol _ hd).extend h.op c).1.lower (by norm_cast; omega))
  obtain ⟨C, hC, lip⟩ := h.lip
  obtain ⟨D, hD, hh⟩ := c.cost (E := ι → ℝ) (k + 1)
  refine ⟨g, fun d hd => ⟨eg _ hd, ?_⟩, _, compact hk (D * C), ?_⟩
  · rw [eg d hd]
    exact (h.sol _ hd).extend h.op c
  · intro d hd e he s hs
    change Bd _ (s • ((g d).val - (g e).val)) _
    rw [eg _ hd, eg _ he, ← c.roll_sub]
    refine ((hh ?_ (mul_nonneg hC.le (norm_nonneg (d - e)))
      (fun _ hx => (lip _ hd _ he _ hx).lower (by omega))).smul s).mono ?_
    · intro t ht x k
      exact congrArg₂ (· - ·) ((h.sol _ hd).per t ht x k) ((h.sol _ he).per t ht x k)
    · calc
        _ = D * C * ‖s • (d - e)‖ := by rw [norm_smul]; ring
        _ ≤ D * C := mul_le_of_le_one_right (by positivity) hs

theorem conclude (h : Solver n Q I t₀ r M U F) (hd : d ∈ U) (hk : 6 ≤ k) (hn : k + 8 ≤ n) :
    ∃ δ > 0, ∃ g : YFld n (ι → ℝ) → Target k ι, CAt 1 g d ∧ ∀ᶠ e in 𝓝 d,
      Has n (g e).val ∧ QSol n (Icc (t₀ - δ) (t₀ + δ)) Q 0 (g e).val ∧
        ydata (g e).val t₀ = e.val := by
  -- Two cutoffs. The smaller extension is fully determined on application
  -- of the differentiated equation on the core of the larger one.
  obtain ⟨c⟩ := Cut.get (h.op.mem_nhds h.time)
  have ct := mem_of_mem_nhds c.covers
  obtain ⟨b⟩ := Cut.get c.covers
  obtain ⟨f, hf, K, hK, kf⟩ := h.extension hk hn c
  obtain ⟨g, hg, N, hN, kg⟩ := (h.restrict c.inside ct isOpen_ball).extension hk hn b
  obtain ⟨δ, hδ, hi⟩ := nhds_basis_closedBall.mem_iff.mp b.covers
  rw [Real.closedBall_eq_Icc] at hi
  refine ⟨δ, hδ, g, of_strict ?_, ?_⟩
  · let p := ContinuousLinearMap.fst ℝ (Target k ι) (Target k ι)
    let q := ContinuousLinearMap.snd ℝ (Target k ι) (Target k ι)
    filter_upwards [h.dom.mem_nhds hd] with d hd
    have hU := h.dom.mem_nhds hd
    refine strict (f := fun d => (f d, g d)) q (hK.prod hN) ?_ ?_
    · filter_upwards [prod_mem_nhds hU hU] with x hx
      exact fun s hs => ⟨kf _ hx.1 _ hx.2 s hs, kg _ hx.1 _ hx.2 s hs⟩
    · intro v hv
      have sol : ∀ᶠ e in 𝓝 d, Solution n Q c.core t₀ r M e (p (f e, g e)).val := by
        filter_upwards [hU] with e he
        exact (hf e he).2.2
      have vz := hv.uniqueness p hk sol ct (convex_ball _ _).ordConnected
      apply Fld.ext
      intro x
      obtain ⟨y, hy, s, S⟩ := b.point (E := ι → ℝ) x
      have link : (q v) x - s • (p v) y = 0 := by
        refine hv.obs ((read0 hk x).comp q - s • (read0 hk y).comp p) 0 ?_
        filter_upwards [hU] with e he
        change (g e).val x - s • (f e).val y = 0
        rw [(hg _ he).1, S, (hf _ he).1, c.core_eq _ hy, sub_self]
      rw [sub_eq_zero.mp link, vz hy]
      simp
  · filter_upwards [h.dom.mem_nhds hd] with e he
    have s := (hg e he).2.2.mono hi
    exact ⟨(hg e he).2.1, s.sol, s.initial⟩

end Solver
end Dependence

-- end internal

/-- Local homogeneous solution map, differentiable into weaker
spacetime Sobolev. Output is extended periodically also in time;
equation imposed only on the indicated slab. -/
public theorem cauchy_contDiff {ι : Type} [Fintype ι] {n : ℕ} (k : ℕ) (hk : 6 ≤ k)
    (hn : 2*k+10 ≤ n) {t₀ : ℝ} {I : Set ℝ} (ht : I ∈ 𝓝 t₀)
    {Q : QEq ι} (hp : QPer I Q) {r M : ℝ} (hr : 0 < r) {d : YFld n (ι → ℝ)}
    (hq : QTube n I Q (fun _ => d.val) r M) :
    ∃ δ > 0, ∃ Φ : YFld n (ι → ℝ) → Fld 4 k (ι → ℝ),
      CAt 1 Φ d ∧ ∀ᶠ d' in 𝓝 d,
        Torus.Has n (Φ d').val ∧
        QSol n (Icc (t₀-δ) (t₀+δ)) Q 0 (Φ d').val ∧
        ydata (Φ d').val t₀ = d'.val := /-impl-/ by
  obtain ⟨_, _, _, _, _, h, hd⟩ := Dependence.solver (d := d) (by omega) ht hp hr hq
  exact h.conclude hd hk (by omega)

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave
