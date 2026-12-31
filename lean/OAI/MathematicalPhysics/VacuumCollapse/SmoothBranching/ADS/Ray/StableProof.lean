module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ray.Stable
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGeoSegment
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGeoReshape
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ray.Join
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryFace
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricChart

/-!
# Stability API for the rays

cf. ADl3. We use compactness of normalized launch data, geodesic
flow stability and transversality. We also convert compactified rays
to the incoming condition in physical geometry.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ray

set_option autoImplicit false
noncomputable section

open SmoothBranching.Extensions Ultra.Extensions

open _root_.Set _root_.Filter Ultra
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise

variable [Lor.GeoAPI]

/-! ## Incoming -/

section

omit [Lor.GeoAPI] in
lemma neg_light {M : Mfd 4} {W : Wall M} {p : Tangent M} (hn : p.vec ≠ 0)
    (hc : W.g.IsCausal p) (hp : W.g.normSq p = 0) :
    Light W.reverse (-p) := by
  refine ⟨?_, ?_, neg_ne_zero.mpr hn⟩
  · change W.h.reverse.causal p.base (-p.vec)
    rwa [Lor.reverse_causal, neg_neg, ← W.g_causal]
  · let r := if 0 < W.Ω p.base then (W.Ω p.base ^ 2)⁻¹ else 1
    have hr : 0 < r := by unfold r; split <;> positivity
    change bil (r • W.h.mat p.base) p.vec p.vec = 0 at hp
    change bil (W.h.mat p.base) (-p.vec) (-p.vec) = 0
    rw [bil_neg_neg]
    rwa [smul_bil, mul_eq_zero, or_iff_right hr.ne'] at hp

/-- If a negative-time segment ends when it leaves a subregion,
its endpoint is indeed the past endpoint taken within that subregion. -/
lemma past_endpoint {M : Mfd 4} {g : Lor M} {O D : Set M}
    (hr : g.Regular 2 O) (hD : D ⊆ O) {p : Tangent M} {a : ℝ} (ha : a < 0)
    (hl : g.Lives O p a) (hx : g.pos O p a ∉ D) (hp : MapsTo (g.pos O p) (Ioc a 0) D) :
    p.base ∈ D ∧ Tendsto (g.pos D p) (lowerEnd (g.life D p)) (𝓝 (g.pos O p a)) := by
  have ht : p.base ∈ D := by simpa only [Lor.pos_zero] using hp (right_mem_Ioc.mpr ha)
  refine ⟨ht, Tendsto.congr' ?_ ((hl.continuousAt_path hr).tendsto.mono_left ?_)⟩
  · filter_upwards [lowerEnd_mem (g.life D p)] with t ht
    exact Lor.Lives.pos_mono ht hr hD
  · have e : g.life D p ∩ Iic 0 = Ioc a 0 := by
      ext t
      change (g.Lives D p t ∧ t ≤ 0) ↔ _
      rw [hr.lives_subset_iff hD]
      constructor
      · rintro ⟨⟨-, hm⟩, ht⟩
        rw [uIcc_of_ge ht] at hm
        exact ⟨lt_of_not_ge fun he => hx (hm ⟨he, ha.le⟩), ht⟩
      · rintro ⟨hat, ht⟩
        rw [uIcc_of_ge ht]
        exact ⟨⟨hl.of_mem (by rw [uIcc_of_ge ha.le]; exact ⟨hat.le, ht⟩),
          fun _ hs => hp ⟨hat.trans_le hs.1, hs.2⟩⟩, ht⟩
    have h0 : 0 ∈ g.life D p ∩ Iic 0 := e.symm ▸ right_mem_Ioc.mpr ha
    rw [← lowerEnd_inter_Iic h0.1, e, lowerEnd_Ioc ha]
    exact nhdsWithin_le_nhds

lemma past {M : Mfd 4} {W : Wall M} {U : Set M} (h : W.Basic 2 U)
    {p q} (l : Link W.reverse U (-p) q) (hf : W.Ω q.base = 0) :
    q.base ∈ W.face U ∧ p.base ∈ interior U ∧
      Tendsto (W.h.pos (interior U) p) (lowerEnd (W.h.life (interior U) p)) (𝓝 q.base) := by
  obtain ⟨O, hO, hr⟩ := h.regularNear
  obtain ⟨-, T, hT, tr, c, -, eq⟩ :=
    (link_iff_flow (W := W.reverse) hr.reverse hO).mp l
  change W.h.flow O (-p) T = c • q at eq
  obtain ⟨(ht : W.h.Lives O (-p) T), (hx : (W.h.flow O (-p) T).base ∈ U), -⟩ :=
    tr T (right_mem_Icc.mpr hT.le)
  have hl := hr.lives_neg.mp ht
  rw [eq] at hx
  have e : W.h.pos O p (-T) = q.base := by
    have := congrArg Tangent.base ((hl.flow_neg hr).symm.trans eq)
    exact this
  refine ⟨⟨hx, hf⟩, ?_⟩
  rw [← e]
  apply past_endpoint hr (interior_subset.trans hO) (neg_lt_zero.mpr hT) hl
  · rw [e]
    exact fun hm => (h.pos hm).ne' hf
  intro t ht
  have htT := neg_lt.mp ht.1
  obtain ⟨l, hx, hΩ⟩ := tr (-t) ⟨neg_nonneg.mpr ht.2, htT.le⟩
  have e' := congrArg Tangent.base ((hr.lives_neg.mp l).flow_neg hr)
  rw [neg_neg] at e'
  rw [← show _ = W.h.pos O p t from e']
  exact h.interior_iff.mpr ⟨hx, hΩ htT⟩

lemma incoming [Lor.ReshapeAPI] {X : Universe} {μ : V 3 → X.M} {k A R}
    (l : Lit X.W.reverse X.U μ World.disk A) (hw : X.W.Local k X.U)
    (hr : ∀ z, cylRev z ∈ A → z ∈ R) : Incoming X μ R := by
  intro z hz p he hn hc hp
  obtain ⟨q, link, hit⟩ := l.2 (-p) ⟨z, hz, he.symm⟩ (neg_light hn hc hp)
  have h := hw.toBasic.of_le le_rfl hw.low
  obtain ⟨hf, hx, t⟩ := past h link hit.1
  refine ⟨q.base, hf, hr _ hit.2.2, ?_⟩
  obtain ⟨s, -, sm, im, eq⟩ := h.phys.conformal_null h.regular X.Ω
    (fun _ hx => (h.cdNear.cdAt (interior_subset hx)).of_le (by decide))
    (fun _ => h.pos) (by
      intro x hx
      rw [Lor.mat, Lor.mat, Wall.g_cone (h.pos hx)]
      exact (smul_inv_smul₀ (pow_ne_zero 2 (h.pos hx).ne') _).symm) hx hp
  · rw [← im, lowerEnd_image sm.monotoneOn, tendsto_map'_iff] at t
    refine t.congr' ?_
    filter_upwards [lowerEnd_mem (X.g.life X.phys p)] with t ht
    have := congrArg Tangent.base (eq t ht).2
    exact this.symm

end

/-! ## Simple zero -/

section
omit [Lor.GeoAPI]

lemma between {T : ℝ} {a b t : Hy ℝ} (na : Near (𝓝 T) a) (nb : Near (𝓝 T) b)
    (h : Ev (t ∈ Icc a b)) : Near (𝓝 T) t :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' na.tendsto nb.tendsto
    (h.mono fun h => h.1) (h.mono fun h => h.2)

/-- A simple zero persists. The hypotheses are that `f T` is infinitesimal,
and there is a derivative bound (strictly negative) through the monad of `T`. -/
lemma crossing (f : Hy (ℝ → ℝ)) {T c : ℝ} (hc : c < 0)
    (h0 : Near (𝓝 0) (f T))
    (hd : ∀ t : Hy ℝ, Near (𝓝 T) t → Ev (deriv f t < c)) :
    ∃ z : Hy ℝ, Near (𝓝 T) z ∧ Ev (f z = 0) ∧
      ∀ t : Hy ℝ, Near (𝓝 T) t → Ev (t < z) → Ev (0 < f t) := by
  have bound {a b : Hy ℝ} (na : Near (𝓝 T) a) (nb : Near (𝓝 T) b) (hab : Ev (a ≤ b)) :
      Ev (ContinuousOn f (Icc a b) ∧ f b - f a ≤ c * (b - a)) := by
    have g : Ev (∀ t ∈ Icc a b, deriv f t < c) :=
      ev_forall.mpr fun t => ev_imp.mpr fun h => hd _ (between na nb h)
    filter_upwards [g, hab] with i g hab
    have d : DifferentiableOn ℝ f (Icc a b) := fun _ hx =>
      (differentiableAt_of_deriv_ne_zero ((g _ hx).trans hc).ne).differentiableWithinAt
    exact ⟨d.continuousOn, (convex_Icc ..).image_sub_le_mul_sub_of_deriv_le d.continuousOn
      (d.mono interior_subset) (fun _ hx => (g _ (interior_subset hx)).le)
      _ (left_mem_Icc.mpr hab) _ (right_mem_Icc.mpr hab) hab⟩
  let r : Hy ℝ := |f T| / -c
  have nr : Near (𝓝 0) r := by
    have := h0.tendsto.abs.div_const (-c)
    rwa [abs_zero, zero_div] at this
  have na := (Near.const T).sub nr
  have nb := (Near.const T).add nr
  rw [sub_zero] at na
  rw [add_zero] at nb
  have hr : Ev (0 ≤ r) := .of_forall (div_nonneg (abs_nonneg _) (neg_nonneg.mpr hc.le))
  have ha : Ev (T - r ≤ T) := hr.mono fun h => sub_le_self _ h
  have hb : Ev (T ≤ T + r) := hr.mono fun h => le_add_of_nonneg_right h
  have hab : Ev (T - r ≤ T + r) := (ha.and hb).mono fun h => h.1.trans h.2
  have ex : Ev (∃ z ∈ Icc (T - r) (T + r), f z = 0) := by
    filter_upwards [hab, (bound na nb hab).left, (bound na (.const T) ha).right,
      (bound (.const T) nb hb).right] with i h g a b
    have e : -c * r = |f T| := mul_div_cancel₀ _ (neg_ne_zero.mpr hc.ne)
    apply intermediate_value_Icc' h g
    constructor
    · linarith only [b, e, le_abs_self (f T)]
    · linarith only [a, e, neg_le_abs (f T)]
  obtain ⟨z, hz⟩ := ev_exists.mp ex
  have n := between na nb hz.left
  refine ⟨z, n, hz.right, fun t nt ht => ?_⟩
  filter_upwards [hz.right, ht, (bound nt n (ht.mono fun h => h.le)).right] with i e h b
  exact e ▸ sub_neg.mp (b.trans_lt (mul_neg_of_neg_of_pos hc (sub_pos.mpr h)))

end

/-! ## The perturbed ray -/

local notation "F" => flat 4

variable {W : Wall F} {W' : Hy (Wall F)} {O K L D : Set F} {A R : Set cyl}
  {p : Tangent F} {p' : Hy (Tangent F)}

def rate (W : Wall F) (p : Tangent F) : ℝ :=
  (jac F line W.Ω p.base *ᵥ p.vec) 0

omit [Lor.GeoAPI] in
lemma near_iff : Near (𝓝 p) p' ↔
    Near (𝓝 p.base) p'.base ∧ Near (𝓝 p.vec) p'.vec := by
  have e : Tangent.coord F ((flat 4).chart p.base) = Tangent.vec := by
    ext q : 1
    change jac F F id q.base *ᵥ q.vec = _
    rw [jac_id, Matrix.one_mulVec]
  unfold Near
  rw [Tangent.tendsto_iff _ ((flat 4).mem _), e]
  rfl

omit [Lor.GeoAPI] in
lemma near_rate (c : CdAt F line 1 W.Ω p.base) (n : Near (𝓝 p) p') :
    Near (𝓝 (rate W p)) (rate W p') := by
  have j : ContinuousAt (jac F line W.Ω) p.base := by
    simp_rw [show jac F line W.Ω =
      (linCL F line).symm ∘ fderiv ℝ W.Ω from funext fun _ => jac_eq_fderiv ..]
    exact (linCL F line).symm.continuous.continuousAt.comp
      (((cdAt_iff_contDiffAt F line).mp c).continuousAt_fderiv (by decide))
  obtain ⟨x, v⟩ := near_iff.mp n
  exact (tendsto_pi_nhds.mp ((x.map_nhds j).tendsto.matrix_mulVec v.tendsto)) 0

lemma segment (hw : W.Dirichlet 2 D) (hK : K ⊆ D)
    (hr : Ev (W'.h.Regular 2 O))
    (same : Ev (W'.Ω = W.Ω ∧ W'.mark = W.mark))
    (hL : ∀ x ∈ K, L ∈ 𝓝[D] x) (ha : A ⊆ interior R)
    {T : ℝ} (hT : 0 < T) (γ : ℝ → Tangent F)
    (g : ∀ t ∈ Icc 0 T, (γ t).base ∈ K)
    (gpos : ∀ t ∈ Ico 0 T, 0 < W.Ω (γ t).base)
    (hit : Hit W A (γ T))
    (light : Ev (Light W' p'))
    (conv : ∀ t ∈ Icc 0 T, ∀ s : Hy ℝ, Near (𝓝 t) s →
      Ev (W'.h.Lives O p' s) ∧ Near (𝓝 (γ t)) (W'.h.flow O p' s)) :
    Ev (∃ q, Link W' L p' q ∧ Hit W' R q) := by
  let δ : Hy (ℝ → Tangent F) := W'.h.flow O p'
  let f : Hy (ℝ → ℝ) := fun s => W.Ω (δ s).base
  have cd := hw.cdNear.of_le (by decide : (1:ℕ∞ω) ≤ 2)
  have ht : T ∈ Icc 0 T := right_mem_Icc.mpr hT.le
  have hx := hK (g T ht)
  have c := cd.cdAt hx
  have nf : Near (𝓝 0) (f T) := by
    rw [← hit.1]
    exact (near_iff.mp (conv _ ht _ (.const T)).2).1.map_nhds c.continuousAt
  obtain ⟨b, hb, hb'⟩ := exists_between hit.2.1
  have hd (s : Hy ℝ) (ns : Near (𝓝 T) s) : Ev (deriv f s < b) := by
    obtain ⟨l, n⟩ := conv _ ht _ ns
    filter_upwards [l, hr, (near_rate c n).ev_lt (.const b) hb,
      (near_iff.mp n).1.ev (cd.eventually hx)] with i l r d c
    have v := l.hasVelAt_pos r
    have e := (hasVelAt_line_iff.mp
      (HasJacAt.comp_hasVelAt _ (c.hasJacAt le_rfl) v)).deriv
    exact e.trans_lt d
  obtain ⟨z, nz, ez, pos⟩ := crossing f hb' nf hd
  have nz' := (conv _ ht _ nz).2
  have nzx := (near_iff.mp nz').1
  -- The wall hit stays in the desired marking window.
  have hit' : Ev (Hit W' R (δ z)) := by
    have face : Ev ((δ z).base ∈ W.face D) := by
      filter_upwards [ez, nzx.ev (hw.eventually hx)] with i e h using ⟨h.mpr e.ge, e⟩
    have n := (nzx.within face).map (hw.cd_mark.continuousOn _ ⟨hx, hit.1⟩)
    filter_upwards [same, ez, (near_rate c nz').ev_lt (.const 0) hit.2.1,
      n.mem (mem_interior_iff_mem_nhds.mp (ha hit.2.2))] with i same e d m
    rw [Hit, same.1, same.2]
    exact ⟨e, d, m⟩
  -- Through the first hit: compactness in time and relative openness.
  have pre : Ev (∀ s ∈ Icc 0 z, W'.h.Lives O p' s ∧ (δ s).base ∈ L ∧
      (s < z → 0 < f s)) := by
    refine ev_forall.mpr fun s => ev_imp.mpr fun hs => ?_
    have hs' : Ev (s ∈ Icc 0 (T+1)) := by
      filter_upwards [hs, nz.ev_lt (.const _) (lt_add_one T)] with i h h'
      exact ⟨h.1, h.2.trans h'.le⟩
    obtain ⟨t, ht', n⟩ := isCompact_Icc.exists_near hs'
    have ht : t ∈ Icc 0 T := ⟨ht'.1, n.le nz (hs.mono fun h => h.2)⟩
    have hy := g t ht
    obtain ⟨l, k⟩ := conv t ht s n
    have m := (near_iff.mp k).1
    have hpos : Ev (s < z → 0 < f s) := by
      refine ev_imp.mpr fun h => ?_
      rcases ht.2.lt_or_eq with h' | rfl
      · exact (m.map_nhds (cd.cdAt (hK hy)).continuousAt).ev_pos (gpos t ⟨ht.1, h'⟩)
      · exact pos s n h
    have mem : Ev ((δ s).base ∈ D) := by
      filter_upwards [hs, hpos, ez, m.ev (hw.eventually (hK hy))] with i h hp e u
      apply u.mpr
      change 0 ≤ f s
      rcases h.2.lt_or_eq with lt | eq
      · exact (hp lt).le
      · rw [eq, e]
    exact l.and (((m.within mem).mem (hL _ hy)).and hpos)
  filter_upwards [light, nz.ev_pos hT, hr, pre, hit', same.left] with i l hz r tr hit eq
  refine ⟨δ z, ?_, hit⟩
  exact ⟨l, z, hz, δ,
    (r.geoOn_flow p').mono (fun s h => (tr s h).1),
    fun s h => (tr s h).2.1,
    fun s h => by rw [eq]; exact (tr s ⟨h.1, h.2.le⟩).2.2 h.2,
    Lor.flow_zero .., rfl, 1, zero_lt_one, (one_smul ℝ _).symm⟩

/-! ## Compactness in launch data and assembly -/

lemma lit_of_unit {e : V 3 → F} {B} (m : MapsTo e B K)
    (h : ∀ p, p.base ∈ e '' B → Light W p → p.vec ∈ Metric.sphere 0 1 →
      ∃ q, Link W K p q ∧ Hit W A q) : Lit W K e B A := by
  refine ⟨m, fun p hp l => ?_⟩
  have pn := norm_pos_iff.mpr l.2.2
  have n : (‖p.vec‖⁻¹ • p).vec ∈ Metric.sphere 0 1 := by
    rw [Metric.mem_sphere, dist_zero_right]
    exact norm_smul_inv_norm (𝕜 := ℝ) l.2.2
  obtain ⟨q, link, hit⟩ := h (‖p.vec‖⁻¹ • p) hp (l.smul (inv_pos.mpr pn)) n
  have link' := link.scale pn
  rw [smul_inv_smul₀ pn.ne'] at link'
  exact ⟨q, link', hit⟩

public theorem makeStableAPI [Lor.GeoSegmentAPI] [Lor.ReshapeAPI] : StableAPI where
  incoming := incoming
  stable {W W' K e B A} h {D k} hw hK comp v hv fixed reg lim {R} ha {L} hL := by
    obtain ⟨O, hO, hr, hr'⟩ := reg
    have maps : MapsTo e B L := fun _ hx =>
      mem_of_mem_nhdsWithin (hK (h.1 hx)) (hL _ (h.1 hx))
    refine Ev.mono ?_ (fun hh => lit_of_unit maps hh)
    refine ev_forall.mpr fun p' => ev_imp.mpr fun hp =>
      ev_imp.mpr fun light => ev_imp.mpr fun unit => ?_
    obtain ⟨x, hx, nx⟩ := comp.exists_near hp
    obtain ⟨w, sphere, nw⟩ := (isCompact_sphere ..).exists_near unit
    let p : Tangent F := ⟨x, w⟩
    have np : Near (𝓝 p) p' := near_iff.mpr ⟨nx, nw⟩
    have l : Light W p := by
      have hxK := h.1.image_subset hx
      have g := (lim _ hxK).tendsto_apply nx.tendsto
      have eq : bil (W.h.mat x) w w = 0 :=
        Near.eq_of_const (g.bil nw.tendsto nw.tendsto) light.right.left
      refine ⟨((hw.good (hK hxK)).causal_iff (hv _ hx)).mpr ⟨eq.le, ?_⟩, eq, ?_⟩
      · apply le_of_tendsto (g.bil tendsto_const_nhds nw.tendsto)
        filter_upwards [light, fixed.right.right, hp] with i l f h using l.1.2 v (f _ h)
      · rw [Metric.mem_sphere, dist_zero_right] at sphere
        exact norm_pos_iff.mp (sphere.symm ▸ zero_lt_one)
    obtain ⟨q, link, hit⟩ := h.2 p hx l
    obtain ⟨-, T, hT, tr, c, hc, eq⟩ := (link_iff_flow hr hO).mp link
    refine segment (hw.toDirichlet.of_le le_rfl hw.low) hK hr'
      (fixed.left.and fixed.right.left) hL ha hT (W.h.flow O p)
      (fun t ht => (tr t ht).2.1)
      (fun t ht => (tr t ⟨ht.1, ht.2.le⟩).2.2 ht.2) ?_ light ?_
    · rw [eq]
      refine ⟨hit.1, ?_, hit.2.2⟩
      rw [Tangent.smul_vec, Matrix.mulVec_smul]
      exact mul_neg_of_pos_of_neg hc hit.2.1
    · intro t ht s ns
      have path : ∀ u ∈ uIcc 0 t, (W.h.flow O p u).base ∈ K := by
        rw [uIcc_of_le ht.1]
        exact fun u hu => (tr u ⟨hu.1, hu.2.trans ht.2⟩).2.1
      obtain ⟨live, tend⟩ := (tr t ht).1.flow_limit_segment hO path (k := 1) hr
        le_rfl (by decide) hr'
        (fun _ hx => tendsto_snd.eventually (hr.isOpen.mem_nhds (hO hx)))
        (fun x hx a _ => by
          simp_rw [Mfd.inChart_flat _ a]
          exact lim x hx)
      have h₁ := (np.prodMk ns).index_pair.ev live
      have h₂ := tend.tendsto_apply (np.prodMk ns).tendsto
      exact ⟨h₁, h₂⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ray.makeStableAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ray
