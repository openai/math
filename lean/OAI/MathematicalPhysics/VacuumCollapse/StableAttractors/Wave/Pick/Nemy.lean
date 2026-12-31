module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyPath
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchySlice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntLocal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntTorusBridge
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobProductsNemy
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRDomains
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Composition estimates, slice norms

Tameness, Lipschitz bounds, and time continuity for substitution
of a field into a smooth function of spacetime and field value.
Apply integer Sobolev composition bounds to the graph over an oversized
fundamental cube. Translate time into the range `[-1, 1]` so that the
graph itself stays bounded there.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Pick

set_option autoImplicit false

open Filter Set Torus
open scoped Topology Real
open scoped Accelerate FastAdditive

variable {E G : Type}

/-- Substitution on a time slice. -/
def post (F : X 4 × E → G) (t : ℝ) (u : X 3 → E) (x : X 3) :=
  F (X.cons t x, u x)

def FPer (F : X 4 × E → G) (t : ℝ) :=
  ∀ z, Per (fun x => F (X.cons t x, z))

private lemma post_per {F : X 4 × E → G} {t u} (hf : FPer F t) (hu : Per u) :
    Per (post F t u) := by
  intro x k
  unfold post
  rw [hu x k]
  exact hf _ x k

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {n : ℕ}

private def graph (t : ℝ) (u : X 3 → E) (x : X 3) : X 4 × E := (X.cons t x, u x)
private abbrev U := Metric.ball (0 : X 3) (2*π)

/-- Transfer an estimate from the cube to the torus. -/
private lemma glue {f : X 3 → G} {C e : ℝ}
    (hp : Per f) (hm : HOn n f U) (he : 0 ≤ e) (hb : hNorm n f U ≤ C * e) :
    Bd n f (max (writeCost 3 n * C) 1 * e) := by
  have h := hm.torus hp
  have sub := (cube_subset_ball 3).trans (Metric.closedBall_subset_ball
    (show π < 2 * π by linarith only [Real.pi_pos]))
  refine ⟨h, h.hnorm_le.trans (le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left ..) he))⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ((hm.mem.norm_mono sub).trans hb) (writeCost_nonneg ..)

variable (E) in
private lemma diff_graph (n : ℕ) :
    ∃ C > 0, ∀ (t s : ℝ) {u v : X 3 → E} {m}, Bd n (u-v) m →
      HOn n (graph t u - graph s v) U ∧
      hNorm n (graph t u - graph s v) U ≤ C * (|t-s| + m) := by
  let C := Module.finrank ℝ (X 4 × E) * readCost 3 n (2*π)
  refine ⟨max C 1, by positivity, fun t s u v m h => ?_⟩
  let i := ContinuousLinearMap.inr ℝ (X 4) E
  have hb : Bd n (graph t u - graph s v) (|t-s| + m) := by
    let c : X 4 × E := (X.cons (t-s) 0, 0)
    have hc : ‖c‖ = |t-s| := by simp [c, Prod.norm_def, X.norm_cons]
    rw [show graph t u - graph s v = (fun _ => c) + fun x => i ((u-v) x) by
      funext x; simp [graph, c, i, ← X.cons_sub]]
    rw [← hc]
    have hi : ‖i‖ ≤ 1 := i.opNorm_le_bound zero_le_one (fun x => by simp [i, Prod.norm_def])
    exact (bd_const n c).add ((h.clm i).mono (mul_le_of_le_one_left h.nonneg hi))
  exact ⟨hb.has.hOn Metric.isBounded_ball, (hb.hNorm_le Metric.ball_subset_closedBall).trans
    (mul_le_mul_of_nonneg_right (le_max_left C _) hb.nonneg)⟩

variable (E) in
private lemma graph_bound (n : ℕ) :
    ∃ C > 0, ∀ {t : ℝ} {u : X 3 → E} {m}, |t| ≤ 1 → Bd n u m →
      HOn n (graph t u) U ∧ 1 + hNorm n (graph t u) U ≤ C * (1 + m) := by
  let o : X 3 → X 4 × E := graph 0 0
  have ho : HOn n o U := by
    have c : ContDiff ℝ n o :=
      ((X.consEquiv 3).contDiff.comp (contDiff_const.prodMk contDiff_id)).prodMk contDiff_const
    exact (COn.hOn (fun _ _ => c.contDiffAt) (isCompact_closedBall ..)).mono
      Metric.ball_subset_closedBall
  obtain ⟨C, hC, h⟩ := diff_graph E n
  have nn := hNorm_nonneg n o U
  refine ⟨1+C+hNorm n o U, by positivity, fun {t u m} ht hu => ?_⟩
  obtain ⟨hd, b⟩ := h t 0 (show Bd n (u-0) m by rwa [sub_zero])
  rw [sub_zero] at b
  rw [← sub_add_cancel (graph t u) o]
  refine ⟨hd.add ho, ?_⟩
  linarith only [hu.nonneg, mul_nonneg nn hu.nonneg, mul_le_mul_of_nonneg_left ht hC.le, b,
    hd.mem.norm_add_le ho.mem]

private lemma geom : ∃ L, HGeom U L :=
  (lipDomain_ball _ (show 0 < 2*π by positivity)).hGeom Metric.isBounded_ball

variable {M J : ℝ}

private def shift (s : ℝ) : X 4 × E := (X.cons s 0, 0)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma shift_graph (s t : ℝ) (u : X 3 → E) (x) :
    graph (t-s) u x + shift s = graph t u x := by simp [shift, graph, ← X.cons_add]

variable (E G) in
/-- Linear growth at the top regularity given an a priori bound in H³
and bounds on the derivatives of `F` along the graph. -/
lemma tame (hn : 3 ≤ n) (hJ : 0 ≤ J) (hM : 0 ≤ M) :
    ∃ C > 0, ∀ {F : X 4 × E → G} {t u m}, FPer F t →
      Bd n u m → Bd (3 : ℕ) u M →
      (∀ x, JetBound n F (X.cons t x, u x) J) →
      Bd n (post F t u) (C * (1 + m)) := by
  obtain ⟨L, hL⟩ := geom
  obtain ⟨N, C, hC, h⟩ := hNorm_postcomp_bdd (X 4 × E) G 3 n 3 (by decide) hn
  obtain ⟨A, hA, a⟩ := graph_bound E n
  obtain ⟨B, hB, b⟩ := graph_bound E 3
  let D := C * L^N * J * (B*(1+M))^(n-1)
  refine ⟨max (writeCost 3 n * (D * A)) 1, zero_lt_one.trans_le (le_max_right ..), ?_⟩
  intro F t u m hp hu hl j
  have ht : |t-t| ≤ 1 := by simp
  let f := fun z => F (z + shift t)
  have jb (x) : JetBound n f (graph (t-t) u x) J :=
    .translate (by rw [shift_graph]; exact j x)
  obtain ⟨mem, bd⟩ := h f hL (a ht hu).1 (fun x _ => (jb x).smooth) hJ (fun x _ => (jb x).bound)
  have eq : (fun x => f (graph (t-t) u x)) = post F t u :=
    funext fun x => by unfold f; rw [shift_graph]; rfl
  rw [eq] at mem bd
  refine glue (post_per hp hu.has.per) mem (add_nonneg zero_le_one hu.nonneg) (bd.trans ?_)
  rw [mul_assoc D]
  have base (k) := add_nonneg zero_le_one (hNorm_nonneg k (graph (t-t) u) U)
  have coeff : 0 ≤ C * L^N * J := by have := hL.one_le; positivity
  refine mul_le_mul ?_ (a ht hu).2 (base _) (mul_nonneg coeff (by positivity))
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (base 3) (b ht hl).2 _) coeff

variable (E G) in
/-- Include differences in the time argument, for path continuity below. -/
private lemma lip_aux (hn : 3 ≤ n) (hJ : 0 ≤ J) (hM : 0 ≤ M) :
    ∃ C > 0, ∀ {F : X 4 × E → G} {t s u v e}, |t-s| ≤ 1 → FPer F t → FPer F s →
      Bd n u M → Bd n v M → Bd n (u-v) e →
      (∀ x ∈ U, ∀ z ∈ segment ℝ (graph t u x) (graph s v x), JetBound (n+1) F z J) →
      Bd n (post F t u - post F s v) (C * (|t-s| + e)) := by
  obtain ⟨L, hL⟩ := geom
  obtain ⟨N, C, hC, h⟩ := hNorm_postcomp_sub (X 4 × E) G 3 n n (by omega) le_rfl
  obtain ⟨A, hA, a⟩ := graph_bound E n
  obtain ⟨B, hB, b⟩ := diff_graph E n
  let P := 2 * (A * (1+M))
  let D := C * L^N * J * P^(n-1)
  refine ⟨max (writeCost 3 n * (D * (P*B + P*B))) 1,
    zero_lt_one.trans_le (le_max_right ..), ?_⟩
  intro F t s u v e ht hp hq hu hv he j
  have hs : |s-s| ≤ 1 := by simp
  have total : 1 + hNorm n (graph (t-s) u) U + hNorm n (graph (s-s) v) U ≤ P := by
    unfold P; linarith only [(a ht hu).2, (a hs hv).2]
  let f := fun z => F (z + shift s)
  obtain ⟨mem, bd⟩ := h f hL (a ht hu).1 (a hs hv).1 total total hJ (by
    rintro x hx z ⟨l, r, hl, hr, sum, rfl⟩
    have jb : JetBound (n+1) f (l • graph (t-s) u x + r • graph (s-s) v x) J := by
      refine .translate (j x hx _ ⟨l, r, hl, hr, sum, ?_⟩)
      rw [← shift_graph s t u x, ← shift_graph s s v x, smul_add, smul_add,
        add_add_add_comm, ← add_smul, sum, one_smul]
    exact ⟨by simpa using jb.smooth, fun k _ => jb.bound k⟩)
  have eq : (fun x => f (graph (t-s) u x) - f (graph (s-s) v x)) = post F t u - post F s v :=
    funext fun x => by unfold f; rw [shift_graph, shift_graph]; rfl
  rw [eq] at mem bd
  refine glue ((post_per hp hu.has.per).sub (post_per hq hv.has.per))
    mem (add_nonneg (abs_nonneg _) he.nonneg) (bd.trans ?_)
  have l := hL.one_le
  have p : 0 < P := by unfold P; positivity
  have g := (b (t-s) (s-s) he).2
  rw [sub_sub_sub_cancel_right] at g
  rw [mul_assoc D, add_mul (P*B), mul_assoc P]
  have d : 0 ≤ D := by unfold D; positivity
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left g p.le) (mul_le_mul_of_nonneg_left g p.le)) d

variable (E G) in
/-- Lipschitz on bounded sets. Need derivative bounds on the segment. -/
lemma lip (hn : 3 ≤ n) (hJ : 0 ≤ J) (hM : 0 ≤ M) :
    ∃ C > 0, ∀ {F : X 4 × E → G} {t u v e}, FPer F t →
      Bd n u M → Bd n v M → Bd n (u-v) e →
      (∀ x, ∀ z ∈ segment ℝ (u x) (v x), JetBound (n+1) F (X.cons t x, z) J) →
      Bd n (post F t u - post F t v) (C * e) := by
  obtain ⟨C, hC, h⟩ := lip_aux E G hn hJ hM
  refine ⟨C, hC, ?_⟩
  intro F t u v e hp hu hv he j
  simpa using h (by simp) hp hp hu hv he (by
    rintro x _ _ ⟨l, r, hl, hr, sum, rfl⟩
    unfold graph
    rw [Prod.smul_mk, Prod.smul_mk, Prod.mk_add_mk, ← add_smul, sum, one_smul]
    exact j x _ ⟨l, r, hl, hr, sum, rfl⟩)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ G] in
private lemma interior_bound {f : E → G} {x} (h : JetBound n f x J) :
    x ∈ interior {z | JetBound n f z (J+1)} := by
  have b : ∀ᶠ z in 𝓝 x, ∀ k ∈ Iic n, ‖iteratedFDeriv ℝ k f z‖ ≤ J+1 :=
    (eventually_all_finite (finite_Iic _)).mpr fun k hk =>
      (h.smooth.continuousAt_iteratedFDeriv (Nat.cast_le.mpr hk)).norm.eventually
        (ge_mem_nhds ((h.bound k hk).trans_lt (lt_add_one J)))
  exact mem_interior_iff_mem_nhds.mpr
    (((h.smooth.eventually (by simp)).and b).mono (fun _ hz => ⟨hz.1, hz.2⟩))

/-- Path continuity. -/
lemma path_post (hn : 3 ≤ n) {I : Set ℝ} {F : X 4 × E → G} {u : ℝ → X 3 → E}
    (hp : ∀ t ∈ I, FPer F t)
    (hu : HPath n I u)
    (hJ : 0 ≤ J)
    (j : ∀ t ∈ I, ∀ x, JetBound (n+1) F (X.cons t x, u t x) J) :
    HPath n I (fun t => post F t (u t)) := by
  constructor
  · intro t ht
    have bd := (hu.has t ht).bd
    obtain ⟨_, _, h⟩ := tame E G hn hJ bd.nonneg
    exact (h (hp t ht) bd (bd.lower (Nat.cast_le.mpr hn))
      (fun x => (j t ht x).lower (Nat.le_succ n))).has
  intro t ht
  -- Uniform neighborhood over the spatial cube at time t.
  let g := graph t (u t)
  have cg : Continuous g := ((X.consEquiv 3).continuous.comp
    (continuous_const.prodMk continuous_id)).prodMk (hu.has t ht).cont
  obtain ⟨δ, hδ, jδ⟩ := ((isCompact_closedBall 0 (2*π)).image cg).exists_thickening_subset_open
    (isOpen_interior (s := {z | JetBound (n+1) F z (J+1)})) (by
      rintro _ ⟨x, _, rfl⟩
      exact interior_bound (j t ht x))

  -- Now use lip_aux locally. By Sobolev embedding, the segments
  -- for the comparison eventually lie in that neighborhood.
  have m := lt_add_one (hnorm n (u t))
  obtain ⟨C, _, h⟩ := lip_aux E G hn (by positivity : 0 ≤ J+1)
    ((hnorm_nonneg ..).trans m.le)
  have l : Tendsto (fun s => |s-t|) (𝓝[I] t) (𝓝 0) := by
    simpa using ((tendsto_id.mono_left (nhdsWithin_le_nhds (a := t) (s := I))).sub_const t).abs
  have small : ∀ᶠ s in 𝓝[I] t, embedCost 3 0 n * hnorm n (u s - u t) < δ :=
    ((hu.tends _ ht).const_mul _).eventually (gt_mem_nhds (by rwa [mul_zero]))
  refine squeeze_zero' (Eventually.of_forall (fun _ => hnorm_nonneg ..)) ?_
    (by simpa using (l.add (hu.tends _ ht)).const_mul C)
  filter_upwards [self_mem_nhdsWithin, l.eventually (ge_mem_nhds zero_lt_one),
    l.eventually (gt_mem_nhds hδ), small, (hu.hnorm t ht).eventually (ge_mem_nhds m)]
    with s hs h1 hd hsmall hm
  have bd := ((hu.has s hs).sub (hu.has t ht)).bd
  refine (h h1 (hp s hs) (hp t ht) ⟨hu.has s hs, hm⟩ ⟨hu.has t ht, m.le⟩ bd
    (fun x hx z hz => ?_)).le
  have near : graph s (u s) x ∈ Metric.ball (g x) δ := by
    have hh : ((3 : ℕ) : ℝ)/2 < n :=
      lt_of_lt_of_le (by norm_num : _ < ((3 : ℕ) : ℝ)) (Nat.cast_le.mpr hn)
    simpa [graph, g, dist_eq_norm, Prod.norm_def, ← X.cons_sub, X.norm_cons] using
      And.intro hd ((bd.eval hh x).trans_lt hsmall)
  exact jδ.trans interior_subset (Metric.mem_thickening_iff.mpr
    ⟨g x, ⟨x, Metric.ball_subset_closedBall hx, rfl⟩,
      (convex_ball ..).segment_subset near (Metric.mem_ball_self hδ) hz⟩)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Pick
