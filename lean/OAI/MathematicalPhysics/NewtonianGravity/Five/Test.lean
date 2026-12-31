module

public import OAI.MathematicalPhysics.NewtonianGravity.Five.Tools
public import OAI.MathematicalPhysics.NewtonianGravity.Poly.SmoothGauge
import OAI.MathematicalPhysics.NewtonianGravity.AutoDiffSpecial
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector
import OAI.MathematicalPhysics.NewtonianGravity.Est

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Five

open scoped OAI.MathematicalPhysics.NewtonianGravity.FastNormed

open Set Filter Topology

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : System E} {s : Side}

public abbrev System.Gauge (S : System E) := Poly.SmoothGauge (fun i => (S.pair i).Q)

local notation "σ" => s.time 1

namespace Exterior

structure Data (G : S.Gauge) (s : Side) where
  res : Reserve S G.c
  cl : Clock
  R : ℝ
  r0 : 0 ≤ R
  paid (r) (hr : R ≤ r) : G.K * res.fee r ≤ 1

lemma make (G : S.Gauge) (s : Side) (cl : Clock) (A : ℝ) :
    ∃ d : Data G s, d.cl = cl ∧ A ≤ d.R := by
  let K : ℝ := G.K
  obtain ⟨r⟩ := S.reserve G.c_pos
  obtain ⟨B, hB⟩ := eventually_atTop.mp ((r.tail.const_mul K).eventually (ge_mem_nhds
    (show K * 0 < 1 by simp)))
  exact ⟨⟨r, cl, max 0 (max A B), le_max_left .., fun x hx => hB x (by est [hx])⟩,
    rfl, (le_max_left A B).trans (le_max_right ..)⟩

abbrev D (G : S.Gauge) := fderiv ℝ G.g

def slope (G : S.Gauge) (s : Side) (z : ℝ × E × E) := D G z.2.1 (s.time 1 • z.2.2)

lemma gpos (G : S.Gauge) x : 0 < G.g x := one_pos.trans_le (G.one_le x)

lemma tangent (G : S.Gauge) x : Tangent S G.c (G.g x) x (D G x) := by
  intro i hx v
  refine G.tangent i x hx _ (fun a ha => ?_)
  rw [ContinuousLinearMap.adjoint_inner_right, ha, inner_zero_left]

namespace Data

variable {G : S.Gauge} (d : Data G s)

def u (z : ℝ × E × E) := (G.g z.2.1 - d.R) / d.cl.L z.1

def w (z : ℝ × E × E) := slope G s z - G.K * d.res.fee (G.g z.2.1)

lemma w_le z : d.w z ≤ slope G s z :=
  sub_le_self _ (mul_nonneg G.K_pos.le (d.res.nonneg (gpos ..)))

lemma high z (hu : 1 ≤ d.u z) : d.R + d.cl.L z.1 ≤ G.g z.2.1 := by
  unfold u at hu; est [hu, d.cl.pos z.1]

lemma le_w z (hu : 1 ≤ d.u z) : slope G s z ≤ d.w z + 1 := by
  have h := d.paid (G.g z.2.1) (by est [d.high z hu, d.cl.pos z.1])
  unfold w; est [h]

lemma smooth_D (G : S.Gauge) : ContDiff ℝ 1 (D G) :=
  G.contDiff.fderiv_right (by decide)

lemma cu : ContDiff ℝ 1 d.u := by
  unfold u; cd [G.contDiff, d.cl.smooth]
  exact (d.cl.pos _).ne'

lemma cw : ContDiff ℝ 1 d.w := by
  unfold w slope; cd [smooth_D G, G.contDiff, @d.res.smooth]
  exact gpos _ _

lemma du z (ht : d.cl.start < z.1) :
    material S s d.u z = (slope G s z - d.u z) / d.cl.L z.1 := by
  unfold material u slope D System.field
  fd lhs [G.contDiff, d.cl.rate _ ht]
  · vector [d.cl.pos z.1]
  · exact (d.cl.pos _).ne'

lemma dw z v :
    fderiv ℝ d.w z v =
      fderiv ℝ (D G) z.2.1 v.2.1 (σ • z.2.2) + D G z.2.1 (σ • v.2.2) +
      G.K * d.res.loss (G.g z.2.1) * D G z.2.1 v.2.1 := by
  unfold w slope
  fd lhs [smooth_D G, G.contDiff, d.res.pay (gpos G z.2.1)]
  unfold D
  vector

lemma dw_nonneg z (hw : 1 ≤ d.w z) : 0 ≤ material S s d.w z := by
  have hv := hw.trans (d.w_le z)
  have force := (d.res.force (gpos G z.2.1) (tangent G _)).trans
    (mul_le_mul_of_nonneg_right (G.norm_fderiv_le _) (d.res.loss_nonneg (gpos G _)))
  have e : σ • (σ • S.force z.2.1) = S.force z.2.1 := by cases s <;> simp
  rw [material, d.dw, System.field, Prod.smul_mk, e]
  dsimp only
  unfold slope D at *
  est [hv, force, G.hessian_nonneg z.2.1 (σ • z.2.2)]

lemma position z v : fderiv ℝ d.u z (0, 0, v) = 0 := by
  unfold u; fd [G.contDiff, d.cl.smooth]
  · vector
  · exact (d.cl.pos _).ne'

lemma momentum z v : fderiv ℝ d.w z (0, 0, v) = σ * D G z.2.1 v := by
  rw [d.dw]; vector

lemma gate {M sign : ℝ} (hM : 1 ≤ M)
    {g : ℝ × E × E → ℝ} (cg : ContDiff ℝ 1 g)
    (mom : ∀ z v, |fderiv ℝ g z (0, 0, v)| = |D G z.2.1 v|)
    (dir : ∀ z, d.cl.start < z.1 → 0 ≤ d.u z - M → 0 ≤ g z →
      (d.u z - M ≤ 1 → 0 ≤ sign * material S s d.u z) ∧
      (g z ≤ 1 → 0 ≤ sign * material S s g z)) :
    Gate S s d.cl.start sign (fun z => d.u z - M) g where
  cf := d.cu.sub contDiff_const
  cg := cg
  position z v := by rw [fderiv_sub_const]; exact d.position z v
  bound := by
    refine ⟨G.K, G.K_pos.le, fun z _ v => ?_⟩
    rw [mom]
    exact (D G _).le_of_opNorm_le (G.norm_fderiv_le _) v
  tangent := by
    obtain ⟨k, hk, hL⟩ := d.cl.grows
    refine ⟨G.c * k, mul_pos G.c_pos hk, fun z ht hu i hx v => ?_⟩
    have high := d.high z (by est [hM, hu])
    apply abs_eq_zero.mp
    rw [mom, tangent G z.2.1 i (by est [high, d.r0, hx, hL _ ht, G.c_pos]), abs_zero]
  direction z ht hu hg := by
    rw [material, fderiv_sub_const]
    exact dir z ht hu hg

/-- Cone gate (to be complemented): u ≥ 4, u−w ≥ 1. -/
lemma cone : Gate S s d.cl.start (-1) (fun z => d.u z - 4) (fun z => d.u z - d.w z - 1) := by
  refine d.gate (by norm_num) ((d.cu.sub d.cw).sub contDiff_const) ?_ ?_
  · intro z v; fd [d.cu, d.cw]
    rw [d.position, d.momentum]; cases s <;> simp
  intro z ht hu hg
  have du : material S s d.u z ≤ 0 := by
    rw [d.du z ht]
    est [hg, d.le_w z (by est [hu]), d.cl.pos z.1]
  refine ⟨fun _ => by est [du], fun h => ?_⟩
  have dw := d.dw_nonneg z (by est [h, hu])
  unfold material at *
  fd [d.cu, d.cw]
  est [du, dw]

/-- Exit gate: u ≥ M, w ≥ M+1. -/
lemma exit {M : ℝ} (hM : 1 ≤ M) :
    Gate S s d.cl.start 1 (fun z => d.u z - M) (fun z => d.w z - (M + 1)) := by
  refine d.gate hM (d.cw.sub contDiff_const) ?_ ?_
  · intro z v; rw [fderiv_sub_const, d.momentum]; cases s <;> simp
  intro z ht _ hg
  constructor
  · intro hu
    rw [d.du z ht]
    est [d.w_le z, hg, hu, d.cl.pos z.1]
  · intro _
    rw [one_mul, material, fderiv_sub_const]
    exact d.dw_nonneg z (by est [hM, hg])

end Data
end Exterior

section

open Exterior

/-- Cone bound starting at any checkpoint. -/
public theorem Sends.cone {z w : E × E} {τ : ℝ} (p : Checkpoint S s z τ w)
    {l} (hl : ∀ᶠ t in l, τ ≤ t) (G : S.Gauge) {a : ℝ} (ha : 0 < a) :
    ∃ R, Sends S s {z} l fun t =>
      {y | G.g y.1 ≤ R + 5 * (a + (t - τ)) ∨
        G.g y.1 ≤ R + (2 + fderiv ℝ G.g y.1 (σ • y.2)) * (a + (t - τ))} := by
  obtain ⟨C, st, hC⟩ := Clock.exists τ ha
  obtain ⟨d, rfl, hR⟩ := make G s C (G.g w.1)
  refine ⟨d.R, d.cone.send_compl p hl st ?_ ?_⟩
  · unfold Data.u
    est [hR, d.cl.pos τ]
  intro t ht y hy
  rw [mem_ofPred_eq, ← hC t ht]
  rcases hy with h|h
  · left; unfold Data.u at h; est [h, d.cl.pos t]
  · right
    have hu := d.w_le (t, y)
    unfold Exterior.slope D at hu
    unfold Data.u at h
    est [h, hu, d.cl.pos t]

lemma reaches (f d : ℝ → ℝ) {t M : ℝ} (ht : 0 ≤ t)
    (hd : ∀ u ∈ Icc 0 t, HasDerivAt f (d u) u)
    (h0 : f 0 < M) (h1 : M ≤ f t) :
    ∃ τ ∈ Icc 0 t, M ≤ f τ ∧ 0 ≤ d τ := by
  obtain ⟨τ, hτ, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht)
    (fun u hu => (hd u hu).continuousAt.continuousWithinAt)
  have high := h1.trans (hmax (right_mem_Icc.mpr ht))
  have pos : 0 < τ := hτ.1.lt_of_ne (by rintro rfl; exact h0.not_ge high)
  refine ⟨τ, hτ, high, ge_of_tendsto ((hd τ hτ).tendsto_slope.mono_left
    (nhdsWithin_mono _ (show Iio τ ⊆ {τ}ᶜ from fun x hx => (show x < τ from hx).ne))) ?_⟩
  filter_upwards [Ioo_mem_nhdsLT pos] with x hx
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr (hmax ⟨hx.1.le, hx.2.le.trans hτ.2⟩))
    (sub_nonpos.mpr hx.2.le)

/-- An exit gate: if g eventually beats every line with speed M+4 before
the observation, we can detect it at speed M (and high outward rate). -/
public theorem Sends.exit {z : E × E} {l : Filter ℝ}
    (G : S.Gauge) {M : ℝ} (hM : 1 ≤ M)
    (far : ∀ R, ∃ t, 0 ≤ t ∧ s.time t ∈ S.vf.times z ∧ (∀ᶠ t' in l, t ≤ t') ∧
      R + (M + 4) * (1 + t) ≤ G.g (S.vf.flow (s.time t) z).1) :
    Sends S s {z} l fun t => {y | M * (1 + t) ≤ G.g y.1 ∧
      M ≤ fderiv ℝ G.g y.1 (σ • y.2)} := by
  obtain ⟨C, st, hC⟩ := Clock.exists 0 one_pos
  simp only [sub_zero] at hC
  obtain ⟨d, rfl, hR⟩ := make G s C (G.g z.1)
  obtain ⟨t, ht, hv, ht', hx⟩ := far d.R
  let X := S.vf.orient s
  let path (r : ℝ) := (r, X.flow r z)
  have ord : Icc 0 t ⊆ X.times z :=
    Icc_subset_uIcc.trans (X.uIcc_subset_times (S.vf.mem_times_orient.mpr hv))
  have hd r (hr : r ∈ Icc 0 t) :
      HasDerivAt (d.u ∘ path) (material S s d.u (path r)) r := by
    have hf := X.hasDerivAt_flow (ord hr)
    rw [System.vec_orient] at hf
    exact (d.cu.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt _
      ((hasDerivAt_id r).prodMk hf)
  have h0 : d.u (path 0) < M + 4 := by
    simp only [Data.u, path, VF.flow_zero]
    est [hM, hR, d.cl.pos 0]
  have h1 : M + 4 ≤ d.u (path t) := by
    simp only [Data.u, path, X, VF.flow_orient, hC t ht]
    est [ht, hx]
  obtain ⟨τ, hτ, hu, dpos⟩ := reaches _ _ ht hd h0 h1
  change _ ≤ d.u (path τ) at hu
  have st' := st.trans_le hτ.1
  rw [d.du _ st'] at dpos
  have p : Checkpoint S s z τ (X.flow τ z) := ⟨hτ.1, .inr ⟨ord hτ, rfl⟩⟩
  refine (d.exit hM).send p (ht'.mono fun _ h => hτ.2.trans h) st' ?_ ?_ ?_
  · change 1 < d.u (path τ) - M
    est [hu]
  · change 1 < d.w (path τ) - (M + 1)
    est [d.le_w _ (show 1 ≤ d.u (path τ) by est [hu, hM]), dpos, hu, d.cl.pos (path τ).1]
  · intro t' ht' y hf hg
    constructor
    · simp only [Data.u, hC t' (hτ.1.trans ht')] at hf
      est [hf, d.r0, hτ.1.trans ht']
    · exact le_trans (show M ≤ d.w (t', y) by est [hg]) (d.w_le _)

public lemma Sends.explosion {z} (hz : z ∈ S.explosion s) {l : Filter ℝ}
    (hl : ∀ t ≥ 0, s.time t ∈ S.vf.times z → ∀ᶠ t' in l, t ≤ t')
    (G : S.Gauge) {M : ℝ} (hM : 1 ≤ M) :
    Sends S s {z} l fun t => {y | M * (1 + t) ≤ G.g y.1 ∧
      M ≤ fderiv ℝ G.g y.1 (σ • y.2)} := by
  apply Sends.exit G hM
  intro R
  obtain ⟨t, ⟨ht, hv⟩, hx⟩ := ((S.vf.eventually_time_mem_times s hz.1).and
    (hz.2.2.eventually (eventually_ge_atTop
      (R + (M + 4) * (1 + (S.vf.life s z).toReal))))).exists
  have hlt := (S.vf.time_mem_times_of_finite hz.2.1 ht.le).mp hv
  exact ⟨t, ht.le, hv, hl _ ht.le hv, le_trans (by est [hM, hlt]) (hx.trans (G.lower _))⟩

end

/-! ## Finite times -/

lemma threshold {O : Set (K E)} (ho : O ∈ 𝓝 K.star) (G : S.Gauge) (s : Side) :
    ∃ M, 1 ≤ M ∧ ∀ t ≥ 0, ∀ y : E × E, M * (1 + t) ≤ G.g y.1 →
      M ≤ fderiv ℝ G.g y.1 (s.time 1 • y.2) → K.emb y ∈ O := by
  obtain ⟨C, lg⟩ : ∃ C, LipschitzWith C G.g := ⟨_, G.lipschitz⟩
  obtain ⟨a, ha, b, hb, hab⟩ := mem_nhds_prod_iff.mp ho
  have he : ∀ᶠ x : E in coclosedCompact E, (x : OnePoint E) ∈ a ∩ b :=
    OnePoint.tendsto_coe_infty (inter_mem ha hb)
  rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact, ← comap_norm_atTop,
    eventually_comap] at he
  obtain ⟨R, hR⟩ := eventually_atTop.mp he
  have c := C.coe_nonneg
  obtain ⟨M, hM⟩ := exists_gt (max 1 (G.g 0 + C * R))
  refine ⟨M, by est [hM], fun t ht y hx hp => hab ⟨(hR _ ?_ y.1 rfl).1, (hR _ ?_ y.2 rfl).2⟩⟩
  · est [hx, ht, hM, c, lg.dist_le_mul y.1 0, dist_zero_right y.1]
  · have h : |fderiv ℝ G.g y.1 (s.time 1 • y.2)| ≤ C * ‖y.2‖ := by
      have e := (fderiv ℝ G.g y.1).le_of_opNorm_le
        (norm_fderiv_le_of_lipschitz ℝ lg) (s.time 1 • y.2)
      cases s <;> simpa only [Side.time_future, Side.time_past, neg_smul,
        one_smul, norm_neg, Real.norm_eq_abs] using e
    est [hp, h, hM, c, G.one_le 0]

/-- Supply of transport tests for finite observation times. -/
public theorem System.testSupply (S : System E) (s : Side) {t : ℝ} (ht : 0 ≤ t)
    {C : Set (E × E)} (hc : IsCompact C) {O : Set (K E)} (ho : IsOpen O)
    (h : C ⊆ S.good (s.time t) ∩ S.F (s.time t) ⁻¹' O) :
    Sends S s C (𝓝[Ici 0] t) (fun _ => K.emb ⁻¹' O) := by
  refine Glue.compact hc fun z hz => ?_
  obtain ⟨good, mem⟩ := h hz
  rw [mem_preimage] at mem
  by_cases hv : s.time t ∈ S.vf.times z
  · -- Ordinary endpoint.
    rw [S.F_of_mem hv, ← S.vf.flow_orient] at mem
    obtain ⟨b, r, d, hb, hi, hr, hd, gb, tb⟩ :=
      Tube.through ht (S.vf.mem_times_orient.mpr hv)
        ((K.continuous_emb.comp continuous_snd).continuousAt (ho.mem_nhds mem))
    refine ⟨b, hb, singleton_subset_iff.mpr hi,
      mem_nhdsWithin_of_mem_nhds ?_⟩
    exact mem_of_superset (Icc_mem_nhds hr hd) fun T hT =>
      ⟨fun u hu => gb u ⟨hu.1, hu.2.trans hT.2⟩, tb T hT.1⟩
  · -- Already exploded.
    rw [S.F_of_notMem hv] at mem
    rw [S.good_time s ht] at good
    have he := good.resolve_left hv
    obtain ⟨G⟩ : Nonempty (S.Gauge) := Poly.nonempty_smoothGauge _
    obtain ⟨M, hM, enough⟩ := threshold (ho.mem_nhds mem) G s
    let l := 𝓝[Ici 0] t
    have late τ (_ : 0 ≤ τ) (hvτ : s.time τ ∈ S.vf.times z) : ∀ᶠ T in l, τ ≤ T := by
      have hτ := S.vf.mem_times_orient.mpr hvτ
      have hlt : τ < t := lt_of_not_ge fun h => hv (S.vf.mem_times_orient.mp
        ((S.vf.orient s).uIcc_subset_times hτ (Icc_subset_uIcc ⟨ht, h⟩)))
      exact mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds hlt)
    obtain ⟨b, hb, hi, hend⟩ := Sends.explosion he late G hM
    refine ⟨b, hb, hi, ?_⟩
    filter_upwards [hend, self_mem_nhdsWithin] with T he ht
    exact ⟨he.1, fun y hy => enough _ ht y (he.2 y hy).1 (he.2 y hy).2⟩

/-- The tests also give continuity of the limiting classical reading at good launches,
including explosions right at the observation time. -/
public theorem System.continuousAt_F (S : System E)
    (t : ℝ) (z : E × E) (hz : z ∈ S.good t) : ContinuousAt (Function.uncurry S.F) (t, z) := by
  by_cases ht : t ∈ S.vf.times z
  · rw [ContinuousAt, Function.uncurry_apply_pair, S.F_of_mem ht]
    exact (K.continuous_emb.continuousAt.tendsto.comp (S.vf.continuousAt_flow ht)).congr'
      ((eventually_mem_set.mpr (S.vf.domain_mem_nhds ht)).mono fun _ h => (S.F_of_mem h).symm)
  have hne : t ≠ 0 := by
    rintro rfl
    exact ht (hz.elim id fun h => S.vf.zero_mem_times.mpr h.1)
  obtain ⟨s, hs⟩ : ∃ s : Side, 0 < s.time t := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨.past, neg_pos.mpr h⟩
    · exact ⟨.future, h⟩
  refine tendsto_nhds.mpr fun O ho hO => ?_
  change S.F t z ∈ O at hO
  obtain ⟨b, hb, hinit, hend⟩ := S.testSupply s hs.le isCompact_singleton ho (by
    rw [s.time_time, singleton_subset_iff]
    exact (show z ∈ _ from ⟨hz, hO⟩))
  have htend : Tendsto (fun p : ℝ × E × E => s.time p.1) (𝓝 (t, z)) (𝓝[Ici 0] (s.time t)) := by
    rw [nhdsWithin_eq_nhds.mpr (Ici_mem_nhds hs)]
    exact s.continuous_time.continuousAt.tendsto.comp continuous_fst.continuousAt
  filter_upwards [htend.eventually hend, htend.eventually self_mem_nhdsWithin,
    continuous_snd.continuousAt (mem_interior_iff_mem_nhds.mp (hinit (mem_singleton z)))]
    with p hend hnonneg hi
  change b (0, p.2) = 1 at hi
  change S.F p.1 p.2 ∈ O
  by_cases hp : p.1 ∈ S.vf.times p.2
  · rw [S.F_of_mem hp]
    rw [← s.time_time p.1] at hp ⊢
    exact hend.2 _ (((show 0 < b _ by rw [hi]; exact one_pos).trans_le
      (hend.1.le_terminal hb hnonneg hp)).ne')
  · rwa [S.F_of_notMem hp, ← S.F_of_notMem ht]

/-!
## Beam gates for free motion and complete dissociation

If one linear component of motion is free, we propagate small errors in
its scaled position and momentum to small errors later by free motion.
Similarly for a beam on course for complete dissociation, i.e. close to
a regular ray. Both are the same cutoff construction. We require that
as long as scaled position is controlled, near collision planes have no
effect on this component. For free motion this condition holds everywhere.
For a regular ray (and testing the entire velocity), it holds in a narrow
cone since there are no near collisions there.

The gate uses two cutoffs for errors, in velocity and scaled position.
As long as scaled position stays close enough there is a small reserve for
later forces (just as in the other gates). And at the boundary of the
position cone, the velocity cutoff ensures return into the cone.
-/

open scoped RealInnerProductSpace

namespace Beam

structure Data (S : System E) (s : Side) where
  A : E →L[ℝ] E
  norm : ‖A‖ ≤ 1
  v : E
  o : E
  e : ℝ
  pos : 0 < e
  c : ℝ
  cpos : 0 < c
  tangent {x : E} {r : ℝ} (hr : 0 < r) :
    ‖r⁻¹ • (A x - o) - v‖ ≤ 4 * e → Tangent S c r x A
  reserve : Reserve S c
  clock : Clock

namespace Data

variable (d : Data S s)

def dx (z : ℝ × E × E) := (d.clock.L z.1)⁻¹ • (d.A z.2.1 - d.o) - d.v

def dp (z : ℝ × E × E) := d.A (σ • z.2.2) - d.v

def cost (z : ℝ × E × E) := d.reserve.fee (d.clock.L z.1)

def f (z : ℝ × E × E) := 16 - (d.e ^ 2)⁻¹ * ⟪d.dx z, d.dx z⟫

def g (z : ℝ × E × E) := 4 - (d.e ^ 2)⁻¹ * (⟪d.dp z, d.dp z⟫ + 4 * d.e * d.cost z)

lemma cost_nonneg z : 0 ≤ d.cost z := d.reserve.nonneg (d.clock.pos _)

lemma xbound z (hf : 0 ≤ d.f z) : ‖d.dx z‖ ≤ 4 * d.e := by
  rw [f, real_inner_self_eq_norm_sq] at hf
  est [hf, d.pos]

lemma pbound z (hg : 0 ≤ d.g z) : ‖d.dp z‖ ≤ 2 * d.e := by
  rw [g, real_inner_self_eq_norm_sq] at hg
  est [hg, d.pos, d.cost_nonneg z]

lemma sx : ContDiff ℝ 1 d.dx := by
  unfold dx; cd [d.clock.smooth]
  exact (d.clock.pos _).ne'

lemma sp : ContDiff ℝ 1 d.dp := by unfold dp; cd

lemma sc : ContDiff ℝ 1 d.cost := by
  unfold cost; cd [@d.reserve.smooth, d.clock.smooth]
  exact d.clock.pos _

lemma dg z w : fderiv ℝ d.g z w = -(d.e ^ 2)⁻¹ *
    (2 * ⟪d.dp z, d.A (σ • w.2.2)⟫ +
      4 * d.e * (-d.reserve.loss (d.clock.L z.1)) * fderiv ℝ d.clock.L z.1 w.1) := by
  unfold g dp cost
  fd lhs [d.reserve.pay (d.clock.pos z.1), d.clock.smooth]
  vector

lemma dx_mat z (h : d.clock.start < z.1) :
    fderiv ℝ d.dx z (1, σ • S.field z.2) =
    (d.clock.L z.1)⁻¹ • (d.dp z - d.dx z) := by
  unfold dx dp System.field
  fd [d.clock.rate z.1 h]
  · vector
  · exact (d.clock.pos _).ne'

lemma df z w : fderiv ℝ d.f z w = -(d.e ^ 2)⁻¹ * (2 * ⟪d.dx z, fderiv ℝ d.dx z w⟫) := by
  unfold f; fd lhs [d.sx]; vector

lemma tan z (hf : 0 ≤ d.f z) : Tangent S d.c (d.clock.L z.1) z.2.1 d.A :=
  d.tangent (d.clock.pos _) (d.xbound z hf)

lemma gate : Gate S s d.clock.start 1 d.f d.g where
  cf := by unfold f; cd [d.sx]
  cg := by unfold g; cd [d.sp, d.sc]
  position z v := by
    rw [d.df]
    unfold dx
    fd [d.clock.smooth]
    · vector
    · exact (d.clock.pos _).ne'
  bound := by
    refine ⟨(d.e ^ 2)⁻¹ * 4 * d.e, by est [d.pos], fun z hg v => ?_⟩
    have le : ‖d.A (σ • v)‖ ≤ ‖v‖ := by
      have e : ‖σ • v‖ = ‖v‖ := by cases s <;> simp
      est [d.A.le_opNorm (σ • v), d.norm, e]
    rw [d.dg, map_zero, mul_zero, add_zero]
    est [d.pbound z hg, d.pos, le]
  tangent := by
    obtain ⟨k, hk, hL⟩ := d.clock.grows
    refine ⟨d.c * k, mul_pos d.cpos hk, fun z ht hf i hx w => ?_⟩
    rw [d.dg, map_zero, map_smul, d.tan z hf i (by est [hx, d.cpos, hL _ ht])]
    vector
  direction z ht hf hg := by
    constructor
    · intro hc
      have : 2 * d.e ≤ ‖d.dx z‖ := by
        rw [f, real_inner_self_eq_norm_sq] at hc
        est [hc, d.pos]
      rw [material, d.df, d.dx_mat z ht, real_inner_smul_right, inner_sub_right,
        real_inner_self_eq_norm_sq]
      est [d.pbound z hg, this, d.clock.pos z.1]
    · intro _
      have de : fderiv ℝ d.clock.L z.1 1 = 1 := by
        fd [d.clock.rate _ ht]; simp
      have e : σ • (σ • S.field z.2).2 = S.force z.2.1 := by
        cases s <;> simp [System.field]
      have hr := d.clock.pos z.1
      have le := (d.reserve.force hr (d.tan z hf)).trans
        (mul_le_of_le_one_left (d.reserve.loss_nonneg hr) d.norm)
      rw [material, d.dg, de, e]
      est [le, d.pbound z hg]

lemma send {z w} {τ : ℝ} (p : Checkpoint S s z τ w) (ht : d.clock.start < τ)
    (hx : ‖d.dx (τ, w)‖ ≤ d.e) (hp : ‖d.dp (τ, w)‖ ≤ d.e)
    (hc : d.cost (τ, w) ≤ d.e / 4)
    {l} (hl : ∀ᶠ t in l, τ ≤ t) {target : ℝ → Set (E × E)}
    (goal : ∀ t ≥ τ, ∀ x p,
      ‖(d.clock.L t)⁻¹ • (d.A x - d.o) - d.v‖ ≤ 4 * d.e →
      ‖d.A (σ • p) - d.v‖ ≤ 2 * d.e →
      (x, p) ∈ target t) :
    Sends S s {z} l target := by
  refine d.gate.send p hl ht ?_ ?_ ?_
  · rw [f, real_inner_self_eq_norm_sq]
    est [hx, d.pos]
  · rw [g, real_inner_self_eq_norm_sq]
    est [hp, hc, d.pos]
  · exact fun t ht _ hf hg => goal t ht _ _ (d.xbound _ hf) (d.pbound _ hg)

end Data

lemma slope {τ : ℝ} {f f' : ℝ → ℝ} {c : ℝ}
    (hd : ∀ t ≥ τ, HasDerivAt f (f' t) t)
    (hle : ∀ t ≥ τ, c ≤ f' t)
    (hlim : Tendsto (fun t => (1 + t)⁻¹ * f t) atTop (𝓝 0)) : c ≤ 0 := by
  have h := (convex_Ici τ).mul_sub_le_image_sub_of_le_deriv
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun t ht => (hle t (interior_subset ht)).trans_eq (hd t (interior_subset ht)).deriv.symm)
    τ self_mem_Ici
  have hz := hlim.add ((tendsto_inv_atTop_zero.comp
    (tendsto_atTop_add_const_left _ (1:ℝ) tendsto_id)).mul_const (c * (1 + τ) - f τ))
  rw [zero_mul, add_zero] at hz
  refine ge_of_tendsto hz ?_
  filter_upwards [eventually_ge_atTop 0, eventually_ge_atTop τ] with t ht ht'
  dsimp only [Function.comp_apply, id_eq]
  est [ht, h t ht' ht']

omit [FiniteDimensional ℝ E] in
/-- Along an orbit, small reserve controls error in projected velocity
if scaled position converges in the protected cone. -/
lemma velocity {x p F : ℝ → E} {fee loss : ℝ → ℝ} {τ : ℝ}
    (hm : ∀ t ≥ τ, HasDerivAt x (p t) t ∧ HasDerivAt p (F t) t ∧
      ‖F t‖ ≤ loss t ∧ 0 ≤ fee t ∧ HasDerivAt fee (- loss t) t)
    (hx : Tendsto (fun t => (1 + t)⁻¹ • x t) atTop (𝓝 0)) :
    ‖p τ‖ ≤ fee τ := by
  let d := p τ
  let f t := ⟪d, p t⟫ - ‖d‖ * fee t
  have hd t (ht : t ≥ τ) :
      HasDerivAt f (⟪d, F t⟫ + ‖d‖ * loss t) t := by
    obtain ⟨_, hp, _, _, hf⟩ := hm t ht
    unfold f; cd [hp, hf]; vector
  have mo := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici τ)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht => by est [(hm t (interior_subset ht)).2.2.1])
  have le : f τ ≤ 0 := by
    refine slope (τ := τ) (f := fun t => ⟪d, x t⟫) (f' := fun t => ⟪d, p t⟫) ?_ ?_ ?_
    · intro t ht
      cd [(hm t ht).1]; vector
    · intro t ht
      exact (mo self_mem_Ici ht ht).trans
        (sub_le_self _ (mul_nonneg (norm_nonneg _) (hm t ht).2.2.2.1))
    · simpa only [real_inner_smul_right, inner_zero_right] using
        tendsto_const_nhds (x := d) |>.inner (𝕜 := ℝ) hx
  unfold f d at le
  rw [real_inner_self_eq_norm_sq] at le
  est [le, (hm τ le_rfl).2.2.2.1]

end Beam

/-- Long times on a regular beam (or free component of a general beam). -/
public theorem Sends.beam {A : E →L[ℝ] E} (hA : ‖A‖ ≤ 1)
    {z : E × E} (hz : S.vf.life s z = ⊤)
    {v : E} (hv : Tendsto (fun t => A ((1 + t)⁻¹ • (S.vf.flow (s.time t) z).1)) atTop (𝓝 v))
    {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε)
    (tan : ∀ r : ℝ, 0 < r → ∀ x, ‖A (r⁻¹ • x) - v‖ ≤ ε → Tangent S c r x A) :
    Sends S s {z} atTop fun t =>
      {y | ‖A ((1 + t)⁻¹ • y.1) - v‖ ≤ ε ∧ ‖A (σ • y.2) - v‖ ≤ ε} := by
  let e := ε / 4
  have he : 0 < e := by unfold e; positivity
  have e4 : 4 * e = ε := by est +zeta
  obtain ⟨r⟩ := S.reserve hc
  obtain ⟨C, st, hC⟩ := Clock.exists 0 one_pos
  simp only [sub_zero] at hC
  let d : Beam.Data S s := ⟨A, hA, v, 0, e, he, c, hc, by
    intro x u hu hx; refine tan _ hu x ?_; simpa only [sub_zero, e4, map_smul] using hx, r, C⟩
  let X := S.vf.orient s
  let Z t := X.flow t z
  have all t ht : t ∈ X.times z :=
    S.vf.mem_times_orient.mpr (S.vf.life_top_iff.mp hz t ht)
  have hlim : Tendsto (fun t => A ((1 + t)⁻¹ • (Z t).1) - v) atTop (𝓝 0) := by
    simpa only [Z, X, VF.flow_orient, sub_self] using hv.sub_const v
  -- Choose a late checkpoint: cone guaranteed, reserve small.
  have good : ∀ᶠ t in atTop, 0 ≤ t ∧ r.fee (1 + t) ≤ e / 4 ∧ ‖A ((1 + t)⁻¹ • (Z t).1) - v‖ ≤ e :=
    (eventually_ge_atTop 0).and
      (((r.tail.comp (tendsto_atTop_add_const_left _ 1 tendsto_id)).eventually
        (ge_mem_nhds (by est [he]))).and (hlim.norm.eventually (ge_mem_nhds (by simpa using he))))
  obtain ⟨τ, hτ⟩ := eventually_atTop.mp good
  obtain ⟨tp, tc, tx⟩ := hτ τ le_rfl
  have p : Checkpoint S s z τ (Z τ) := ⟨tp, .inr ⟨all τ tp, rfl⟩⟩
  refine d.send p (st.trans_le tp) ?_ ?_ ?_ (eventually_ge_atTop τ) ?_
  · simpa only [d, Beam.Data.dx, sub_zero, hC _ tp, map_smul] using tx
  · -- Thus velocity also controlled: since the position asymptotic holds,
    -- any velocity error can be no greater than the remaining reserve.
    change ‖A (σ • (Z τ).2) - v‖ ≤ e
    refine le_trans ?_ (tc.trans (by est [he]))
    refine Beam.velocity (x := fun t => A (Z t).1 - (1 + t) • v)
      (p := fun t => A (σ • (Z t).2) - v)
      (F := fun t => A (S.force (Z t).1))
      (fee := fun t => r.fee (1 + t)) (loss := fun t => r.loss (1 + t)) ?_ ?_
    · intro t ht
      have hd := X.hasDerivAt_flow (all t (tp.trans ht))
      change HasDerivAt Z _ _ at hd
      rw [System.vec_orient] at hd
      change HasDerivAt Z (σ • ((Z t).2, S.force (Z t).1)) t at hd
      have hpos : 0 < 1 + t := by est [tp, ht]
      refine ⟨?_, ?_, ?_, r.nonneg hpos, ?_⟩
      · cd [hd]; vector
      · have : σ ^ 2 = 1 := by cases s <;> simp
        cd [hd]; vector [this]
      · exact (r.force hpos (tan _ hpos _ ((hτ t ht).2.2.trans (by est [e4, he])))).trans
          (mul_le_of_le_one_left (r.loss_nonneg hpos) hA)
      · cd [r.pay hpos]; vector
    · refine hlim.congr' ?_
      filter_upwards [eventually_ge_atTop 0] with t ht
      have : 0 < 1 + t := by est [ht]
      vector [this]
  · simpa only [d, Beam.Data.cost, hC _ tp] using tc
  · intro t ht x p hx hp
    exact ⟨by simpa only [d, sub_zero, hC t (tp.trans ht), map_smul, e4] using hx,
      hp.trans (show 2 * e ≤ ε by est [he, e4])⟩

/-- Track a free component, starting anywhere. The position error includes
a fixed offset (harmless at long times). -/
public theorem Sends.track (s : Side) {A : E →L[ℝ] E} (hA : ‖A‖ ≤ 1)
    (free : ∀ i w, A ((S.pair i).Q.adjoint w) = 0)
    (z : E × E) {l : Filter ℝ} (hl : ∀ᶠ t in l, 0 ≤ t) {ε : ℝ} (hε : 0 < ε) :
    let v := A (s.time 1 • z.2)
    ∃ R, Sends S s {z} l fun t => {y |
      ‖A y.1 - (1 + t) • v‖ ≤ ε * (1 + t) + R ∧ ‖A (s.time 1 • y.2) - v‖ ≤ ε} := by
  intro v
  obtain ⟨r⟩ := S.reserve one_pos
  let e := ε / 4
  have he : 0 < e := by unfold e; positivity
  obtain ⟨a, ha, hcost⟩ := ((eventually_gt_atTop 0).and
    (r.tail.eventually (ge_mem_nhds (show 0 < e / 4 by positivity)))).exists
  obtain ⟨C, st, hC⟩ := Clock.exists 0 ha
  let o := A z.1 - a • v
  let d : Beam.Data S s := ⟨A, hA, v, o, e, he, 1, one_pos,
    fun _ _ i _ w => free i w, r, C⟩
  refine ⟨ε * a + ‖o + (a - 1) • v‖, d.send (.zero ..) st ?_ ?_ ?_ hl ?_⟩
  · have : d.dx (0, z) = 0 := by
      simp only [Beam.Data.dx, d, hC 0 le_rfl, o]; vector [ha]
    rw [this, norm_zero]; exact he.le
  · change ‖v - v‖ ≤ e
    rw [sub_self, norm_zero]; exact he.le
  · simpa only [Beam.Data.cost, d, hC 0 le_rfl, sub_zero, add_zero] using hcost
  · intro t ht x p hx hp
    simp only [d, hC t ht, sub_zero] at hx hp
    have ee : 4 * e = ε := by unfold e; vector
    constructor
    · have pos : 0 < a + t := by positivity
      rw [show A x - (1 + t) • v =
        (a + t) • ((a + t)⁻¹ • (A x - o) - v) + (o + (a - 1) • v) by vector [pos]]
      est [hx, pos, ee, hε]
    · est [hp, ee, hε]

end OAI.MathematicalPhysics.NewtonianGravity.Five
