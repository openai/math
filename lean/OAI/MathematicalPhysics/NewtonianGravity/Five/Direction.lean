module

public import OAI.MathematicalPhysics.NewtonianGravity.Five.Test
public import OAI.MathematicalPhysics.NewtonianGravity.Five.PropagationSpec
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector
import OAI.MathematicalPhysics.NewtonianGravity.Est

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Five

open scoped OAI.MathematicalPhysics.NewtonianGravity.FastNormed

open Set Filter Topology MeasureTheory
open scoped OnePoint

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {S : System E} {s : Side}

@[expose] public section

section Edges

variable {Y : Type} [TopologicalSpace Y]

/-- Possibility of a terminal reading despite all transport tests from launch z.
Here `l` describes the limit of observation times (elapsed in direction s).
Whenever a target can be tested, it can occur with readings arbitrarily close
to y, arbitrarily often in `l`. We express this by giving a filter of
(time, phase point). -/
def Edge (S : System E) (s : Side) (l : Filter ℝ) (read : ℝ → E × E → Y)
    (z : E × E) (y : Y) : Prop :=
  ∀ {target}, Sends S s {z} l target →
    ∃ f : Filter (ℝ × E × E), f.NeBot ∧ Tendsto Prod.fst f l ∧
      Tendsto (fun p => read p.1 p.2) f (𝓝 y) ∧
      (∀ᶠ p in f, p.2 ∈ target p.1)

namespace Edge

variable {z : E × E} {y : Y} {read : E × E → Y} {t : ℝ}
  (h : Edge S s (𝓝[Ici 0] t) (fun _ => read) z y)
include h

/-- For a good launch the terminal reading agrees with the classical one. -/
lemma eq_F (ht : 0 ≤ t) (hz : z ∈ S.good (s.time t))
    {k : Y → K E} (hk : Continuous k) (he : ∀ z, k (read z) = K.emb z) :
    k y = S.F (s.time t) z := by
  by_contra hn
  obtain ⟨U, V, hu, hv, hy, hm, disj⟩ := t2_separation hn
  obtain ⟨f, hf, _, hr, hv⟩ := h (S.testSupply s ht isCompact_singleton hv
    (singleton_subset_iff.mpr ⟨hz, hm⟩))
  obtain ⟨p, hp, hq⟩ := ((hr.eventually (hk.continuousAt (hu.mem_nhds hy))).and hv).exists
  change k (read p.2) ∈ U at hp
  rw [he] at hp
  exact disjoint_left.mp disj hp hq

end Edge

end Edges

/-- At the observation time, infinite position forces infinite momentum.
Works also for scaled position, and without launch regularity. -/
theorem Edge.no_mismatch {l : Filter ℝ} {a : ℝ → ℝ}
    {z} {y : K E} (h : Edge S s l (fun t => K.scaleEmb (a t)) z y)
    (ht : ∀ᶠ t in l, 0 ≤ t)
    {c : ℝ} (hc : 0 < c) (ha : ∀ᶠ t in l, 1 + t ≤ c * a t)
    (hx : y.1 = ∞) : y.2 = ∞ := by
  obtain ⟨G⟩ : Nonempty S.Gauge := Poly.nonempty_smoothGauge _
  obtain ⟨R, hR⟩ := Sends.cone (.zero S s z) ht G one_pos
  obtain ⟨f, hf, hl, hr, he⟩ := h hR
  rw [nhds_prod_eq] at hr
  have xinf : Tendsto (fun p => ‖(a p.1)⁻¹ • p.2.1‖) f atTop := by
    apply escapes_iff.mp
    rw [← hx]
    exact hr.fst
  cases eq : y.2 with
  | infty => rfl
  | coe v =>
    exfalso
    have pv := hr.snd
    rw [eq] at pv
    have pv' : Tendsto (fun p => p.2.2) f (𝓝 v) := uncoe pv
    obtain ⟨K, hK⟩ : ∃ K, LipschitzWith K G.g := ⟨_, G.lipschitz⟩
    let B : ℝ := |R| + 5 + K * (‖v‖ + 1)
    obtain ⟨p, hp, hv, ht, ha, hu⟩ := ((xinf.eventually (eventually_gt_atTop (B * c))).and
      ((pv'.norm.eventually (ge_mem_nhds (lt_add_one _))).and
      ((hl.eventually ht).and ((hl.eventually ha).and he)))).exists
    change ‖p.2.2‖ ≤ ‖v‖ + 1 at hv
    have hd := (fderiv ℝ G.g p.2.1).le_of_opNorm_le
      (norm_fderiv_le_of_lipschitz ℝ hK) (s.time 1 • p.2.2)
    have e : ‖s.time 1 • p.2.2‖ = ‖p.2.2‖ := by cases s <;> simp
    rw [e] at hd
    have le : G.g p.2.1 ≤ B * (1 + p.1) := by
      rcases hu with hu | hu
      · est +zeta [hu, ht, K.coe_nonneg]
      · est +zeta [hu, hd, hv, ht, K.coe_nonneg]
    have hB : 0 ≤ B := by unfold B; positivity
    est [hp, le, G.lower p.2.1, ha, hc, ht, hB]

/-! ## Long times: from scaled position to momentum -/

abbrev LongEdge (S : System E) (s : Side) :=
  Edge S s atTop (fun t => K.scaleEmb (1 + t))

end

public lemma System.proj_adjoint (S : System E) (i : S.I) (w) :
    Poly.proj (Qs S) univ ((S.pair i).Q.adjoint w) = 0 := by
  refine (ext_inner_right ℝ fun y => ?_)
  rw [Poly.proj_inner, ContinuousLinearMap.adjoint_inner_left]
  have hp : (S.pair i).Q (Poly.proj (Qs S) univ y) = 0 := Poly.proj_ker (Qs S) univ y i trivial
  rw [hp, inner_zero_right, inner_zero_left]

/-- Common passage from the cone estimate with a smooth gauge to
segment inequalities for the recession gauge (also in Geometry).
In scale d, both current position and "time × momentum" are on or
beyond a support plane, up to stated error, unless current position's
own value is small enough. -/
public lemma cone_segment (G : S.Gauge) {x p v : E} {d t R a b : ℝ}
    (hd : 0 < d) (ht : 0 ≤ t) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hv : v = a • d⁻¹ • x + b • (t / d) • p)
    (cone : G.g x ≤ R + 5 * t ∨ G.g x ≤ R + (2 + fderiv ℝ G.g x p) * t) :
    (a + b) * (G.recession.g (d⁻¹ • x) - (5 * t + (|R| + G.g 0)) / d)
      ≤ G.recession.g v := by
  rw [G.recession.smul (inv_nonneg.mpr hd.le)]
  have h0 := (norm_nonneg _).trans (G.lower 0)
  rcases cone with cone | cone
  · refine le_trans (mul_nonpos_of_nonneg_of_nonpos (add_nonneg ha hb) ?_)
      (G.recession.nonneg v)
    est [hd, cone, h0, (G.prox x).1]
  refine le_trans ?_ (G.fderiv_le x v)
  rw [hv, map_add, map_smul, map_smul, map_smul, map_smul]
  simp only [smul_eq_mul]
  have h := G.fderiv_le_sub x (-x)
  rw [map_neg, add_neg_cancel] at h
  rw [add_mul]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ ha) (mul_le_mul_of_nonneg_left ?_ hb)
  · est [h, hd, (G.prox x).1, ht]
  · est [hd, cone, ht, h0, (G.prox x).1]

namespace LongEdge

variable {z : E × E} {k : K E} (h : LongEdge S s z k) {a : OnePoint E}

local notation "σ" => s.time 1
local notation "W" => ℝ × E × E
local notation "π" => Poly.proj (Qs S) univ

def d (w : W) := 1 + w.1
def x (w : W) := (d w)⁻¹ • w.2.1
def p (s : Side) (w : W) := s.time 1 • w.2.2

include h in
lemma via {target} (hs : Sends S s {z} atTop target) :
    ∃ f : Filter (W), f.NeBot ∧ Tendsto d f atTop ∧
      Tendsto (fun w => (↑(x w : E) : OnePoint E)) f (𝓝 k.1) ∧
      Tendsto (fun w => (↑(p s w : E) : OnePoint E)) f (𝓝 (signed s k.2)) ∧
      ∀ᶠ w in f, w.2 ∈ target w.1 := by
  obtain ⟨f, hf, ht, hy, he⟩ := h hs
  rw [nhds_prod_eq] at hy
  refine ⟨f, hf, tendsto_atTop_add_const_left _ 1 ht, hy.fst, ?_, he⟩
  exact ((((signed s).continuous.tendsto _).comp hy.snd).congr fun w =>
    signed_coe _ _)

variable {y v : E}

include h in
lemma projected (hy : k.1 = y) (hv : signed s k.2 = v) : π y = π v := by
  rw [← sub_eq_zero, ← norm_eq_zero]
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (norm_nonneg _)
  obtain ⟨R, hR⟩ := Sends.track s (Poly.proj_norm ..) S.proj_adjoint z
    (eventually_ge_atTop 0) (half_pos hε)
  obtain ⟨f, hf, hd, hx, hp, he⟩ := h.via hR
  rw [hy] at hx; rw [hv] at hp
  refine le_of_tendsto_of_tendsto
    ((((π).continuous.tendsto _).comp (uncoe hx)).sub
      (((π).continuous.tendsto _).comp (uncoe hp))).norm
    ((tendsto_const_nhds.div_atTop hd (a := R)).add_const ε) ?_
  filter_upwards [hd.eventually (eventually_gt_atTop 0), he] with w dw hw
  change ‖π (x w) - π (p s w)‖ ≤ R / d w + ε
  let b := π (σ • z.2)
  change ‖π w.2.1 - d w • b‖ ≤ ε / 2 * d w + R ∧
    ‖π (p s w) - b‖ ≤ ε / 2 at hw
  have : ‖π (x w) - b‖ ≤ ε / 2 + R / d w := by
    rw [show π (x w) - b = (d w)⁻¹ • (π w.2.1 - d w • b) by unfold x; vector [dw]]
    est [hw.1, dw]
  rw [← sub_sub_sub_cancel_right (π (x w)) (π (p s w)) b]
  est [this, hw.2]

include h in
/-- Pass the cone inequality to the limit: it yields a recession
inequality, even on the segment by convexity, up to an absolute
constant (hence meaningful since gauge scales are arbitrary). -/
lemma gauge (hy : k.1 = y) (hv : signed s k.2 = v) (G : S.Gauge)
    {r : ℝ} (hr : r ∈ Icc 0 1) :
    G.recession.g y ≤ G.recession.g ((1 - r) • y + r • v) + 6 := by
  obtain ⟨R, hR⟩ := Sends.cone (.zero S s z) (eventually_ge_atTop 0) G one_pos
  obtain ⟨f, hf, hd, hx, hp, he⟩ := h.via hR
  rw [hy] at hx; rw [hv] at hp
  refine le_of_tendsto_of_tendsto
    ((G.recession.continuous.tendsto _).comp (uncoe hx))
    (((G.recession.continuous.tendsto _).comp
      (((uncoe hx).const_smul _).add ((uncoe hp).const_smul _))).add_const _) ?_
  filter_upwards [he, hd.eventually (eventually_gt_atTop 0),
    hd.eventually (eventually_ge_atTop (|R| + G.g 0))] with w hw dw hR
  dsimp only [Function.comp_apply]
  rw [sub_zero] at hw
  have hseg := cone_segment G dw dw.le (sub_nonneg.mpr hr.2) hr.1
    (v := (1 - r) • x w + r • p s w) (by rw [div_self dw.ne', one_smul]; rfl) hw
  rw [sub_add_cancel, one_mul] at hseg
  exact sub_le_iff_le_add.mp (le_trans (sub_le_sub_left (by est [dw, hR]) _) hseg)

include h

/-- Even on the segment from y to signed momentum, Body tests dominate
their value at y (equivalently the one-sided derivative inequality of
Proposition long:chain, by convexity and positive homogeneity). -/
public theorem segment (hy : k.1 = y) (hv : signed s k.2 = v) {r : ℝ} (hr : r ∈ Icc 0 1) :
    Poly.AvgLE (Qs S) y ((1 - r) • y + r • v) := by
  rw [Poly.avgLE_iff]
  constructor
  · vector [h.projected hy hv]
  · intro B; apply B.le_of_gauge (K := 6)
    intro G; obtain ⟨G, rfl⟩ := G.smooth
    exact h.gauge hy hv G hr

public theorem chain : Averaged S k.1 (signed s k.2) := by
  intro v hv
  rcases eq : k.1 with _|y
  · have e := Edge.no_mismatch (a := fun t => 1 + t) h (eventually_ge_atTop _) one_pos
      (.of_forall fun t => by rw [one_mul]) eq
    rw [e, signed_infty] at hv
    cases hv
  · exact ⟨y, rfl, by simpa using h.segment eq hv (right_mem_Icc.mpr zero_le_one)⟩

/-! ## From classical asymptotic velocity to scaled position -/

variable (hy : k.1 = y) (G : S.Gauge)
include hy

lemma exit (M : ℝ)
    (he : Sends S s {z} atTop fun t => {q | M * (1 + t) ≤ G.g q.1 ∧
      M ≤ fderiv ℝ G.g q.1 (σ • q.2)}) :
    M ≤ G.recession.g y + 1 := by
  obtain ⟨f, hf, hd, hx, _, he⟩ := h.via he
  rw [hy] at hx
  refine ge_of_tendsto (((G.recession.continuous.tendsto _).comp (uncoe hx)).add_const _) ?_
  filter_upwards [he, hd.eventually (eventually_ge_atTop 6)] with w hw dw
  dsimp only [Function.comp_apply]
  have hd : 0 < d w := by est [dw]
  rw [x, G.recession.smul (inv_nonneg.mpr hd.le)]
  est [dw, show M * d w ≤ G.g w.2.1 from hw.1, (G.prox w.2.1).2]

/-- If the scaled position reading is finite, the asymptotic velocity is
finite and satisfies an upper bound. Otherwise we'd reach an exit gate
that rules out this reading. -/
lemma upper (hz : z ∈ S.omega \ S.collision s) (ha : S.asymptotic s z = a) :
    ∃ u : E, a = u ∧ G.recession.g u ≤ G.recession.g y + 7 := by
  let M := G.recession.g y + 2
  have hM : 1 ≤ M := by est +zeta [G.recession.nonneg y]
  by_contra! hn
  refine (show ¬ M ≤ G.recession.g y + 1 by intro e; est +zeta [e]) (h.exit hy G M ?_)
  by_cases hl : S.vf.life s z = ⊤
  swap
  · exact Sends.explosion ((S.dichotomy s hz.1 hl).resolve_right hz.2)
      (fun _ _ _ => eventually_ge_atTop _) G hM
  have lim := ha ▸ S.tendsto_asymptotic s hl
  refine Sends.exit G hM ?_
  let X (t) := (S.vf.flow (s.time t) z).1
  have high : ∀ᶠ t : ℝ in atTop, M + 5 ≤ G.recession.g ((1 + t)⁻¹ • X t) := by
    cases a with
    | infty =>
      exact ((escapes_iff.mp lim).eventually (eventually_ge_atTop (M + 5))).mono fun t ht =>
        ht.trans (G.recession.lower _)
    | coe u =>
      have hg : M + 5 < G.recession.g u := by est +zeta [hn u rfl]
      exact ((G.recession.continuous.tendsto _).comp (uncoe lim)).eventually (le_mem_nhds hg)
  intro R
  obtain ⟨t, ght, ht, hR⟩ := (high.and ((eventually_ge_atTop 0).and (eventually_ge_atTop R))).exists
  refine ⟨t, ht, S.vf.life_top_iff.mp hl t ht, eventually_ge_atTop _, ?_⟩
  change R + _ ≤ G.g (X t)
  rw [G.recession.smul (by positivity)] at ght
  est [ght, ht, hR, (G.prox (X t)).1]

omit hy

omit h in
lemma beam (hz : z ∈ S.omega \ S.collision s) (ha : S.asymptotic s z = (↑v))
    {A : E →L[ℝ] E} (hA : ‖A‖ ≤ 1) {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε)
    (tan : ∀ r : ℝ, 0 < r → ∀ x, ‖A (r⁻¹ • x) - A v‖ ≤ ε → Tangent S c r x A) :
    Sends S s {z} atTop fun t =>
      {q | ‖A ((1 + t)⁻¹ • q.1) - A v‖ ≤ ε ∧ ‖A (σ • q.2) - A v‖ ≤ ε} := by
  have hl := S.complete_of_finite s hz ha
  have lim := S.tendsto_asymptotic s hl
  rw [ha] at lim
  exact Sends.beam hA hl ((A.continuous.tendsto _).comp (uncoe lim)) hc hε tan

/-- Comparison of scaled position with asymptotic velocity. -/
public theorem comparison (hz : z ∈ S.omega \ S.collision s) (ha : S.asymptotic s z = a) :
    Averaged S a k.1 := by
  intro y hy
  obtain ⟨g⟩ : Nonempty S.Gauge := Poly.nonempty_smoothGauge _
  obtain ⟨v, rfl, _⟩ := h.upper hy g hz ha
  refine ⟨_, rfl, (Poly.avgLE_iff _).mpr ⟨?_, ?_⟩⟩
  · symm; rw [← sub_eq_zero, ← norm_eq_zero]
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (norm_nonneg _)
    obtain ⟨f, hf, _, hx, _, he⟩ := h.via (beam hz ha (Poly.proj_norm (Qs S) univ)
      one_pos hε (fun _ _ _ _ _ _ _ => S.proj_adjoint _ _))
    rw [hy] at hx; rw [zero_add]
    exact le_of_tendsto ((((π).continuous.tendsto _).comp (uncoe hx)).sub_const _).norm
      (he.mono fun _ hw => hw.1)
  · intro B
    refine B.le_of_gauge (K := 7) fun G => ?_
    obtain ⟨G, rfl⟩ := G.smooth
    obtain ⟨u, eq, hg⟩ := h.upper hy G hz ha
    cases eq; exact hg

/-- Regular asymptotic velocity is reproduced exactly. -/
public theorem regular (hz : z ∈ S.omega \ S.collision s) (ha : S.asymptotic s z = a)
    (hr : Regular S a) :
    k.1 = a ∧ signed s k.2 = a := by
  obtain ⟨v, hv, rfl⟩ := hr
  suffices (k.1, signed s k.2) = K.emb (v, v) from Prod.mk.inj this
  by_contra ne
  obtain ⟨U, V, hu, hV, hu', hv', disj⟩ := t2_separation ne
  obtain ⟨δ, hδ, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (K.continuous_emb.continuousAt (x := (v, v)) (hV.mem_nhds hv'))
  have near : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ i, ε < ‖(S.pair i).Q v‖ / 2 :=
    eventually_all.mpr fun i => mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (half_pos (norm_pos_iff.mpr (hv i))))
  obtain ⟨ε, near, pos, le⟩ := (near.and (Ioc_mem_nhdsGT hδ)).exists
  have tan r (hr : 0 < r) u (hx : ‖r⁻¹ • u - v‖ ≤ ε) :
      Tangent S ε r u (ContinuousLinearMap.id ℝ E) := by
    intro i hi
    have hh := (S.pair i).norm_Q_le (r⁻¹ • u - v)
    rw [map_sub, map_smul] at hh
    exfalso; est [hx, hi, near i, hr, hh]
  obtain ⟨f, hf, _, hx, hp, he⟩ := h.via (beam hz ha ContinuousLinearMap.norm_id_le pos pos tan)
  obtain ⟨w, hw, hw'⟩ := (he.and ((hx.prodMk_nhds hp) (hu.mem_nhds hu'))).exists
  have : (x w, p s w) ∈ Metric.closedBall (v, v) δ := by
    rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff, dist_eq_norm, dist_eq_norm]
    exact ⟨hw.1.trans le, hw.2.trans le⟩
  exact disjoint_left.mp disj hw' (hball this)

end LongEdge
end OAI.MathematicalPhysics.NewtonianGravity.Five
