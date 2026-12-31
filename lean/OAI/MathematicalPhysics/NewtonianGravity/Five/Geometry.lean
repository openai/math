module

public import OAI.MathematicalPhysics.NewtonianGravity.Five.Geometry.Lift
public import OAI.MathematicalPhysics.NewtonianGravity.Five.PropagationSpec
public import OAI.MathematicalPhysics.NewtonianGravity.Five.Gravity
import OAI.MathematicalPhysics.NewtonianGravity.Five.Bridge
import OAI.MathematicalPhysics.NewtonianGravity.NBodyBasic
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter MeasureTheory Set Topology
open scoped OAI.MathematicalPhysics.NewtonianGravity.FastNormed
open scoped ENNReal RealInnerProductSpace

namespace OAI.MathematicalPhysics.NewtonianGravity.Five.Geometry

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (S : System E)

@[expose] public section

/-- Projection onto the common kernel. -/
def free := Poly.proj (fun i => (S.pair i).Q) univ

/-- The family of compact convex bodies that are invariant under the collision
projections and have 0 in their interior. -/
abbrev Bodies := Poly.Body (Qs S)

/-- Right directional derivative (maximum over the exposed face). -/
def slope {S} (B : Bodies (E := E) S) (x p : E) : ℝ :=
  sSup ((fun a => ⟪a, p⟫) '' {a ∈ B.K | ⟪a, x⟫ = B.g x})

open Classical in
/-- Rate testing expansion simultaneously with respect to the radii of all
admissible bodies. Extended arbitrarily at ω=0. -/
def v (y : Sky E) : EReal :=
  if y.w = ∞ ∨ y.ω = 0 then ⊤
  else ⨅ B : Bodies S, ((y.w.toReal * slope B y.ω y.η / B.g y.ω : ℝ) : EReal)

/-- Radial rate. -/
def vr (y : Sky E) : EReal :=
  if y.w = ∞ then ⊤ else ((y.w.toReal * ⟪y.ω, y.η⟫ : ℝ) : EReal)

/-- Expansion rate benchmark for available time t≥0, i.e. 1/t with 1/0 = ∞. -/
def speed (t : ℝ) : EReal := (↑((ENNReal.ofReal t)⁻¹))

/-- Pointwise geometric conditions from cone propagation. -/
structure Expanding (t : ℝ) (y : Sky E) : Prop where
  base : y.base = K.star
  unit_ω : ‖y.ω‖ = 1
  unit_η : ‖y.η‖ = 1
  free_ω : free S y.ω = 0
  free_η : free S y.η = 0
  dot : 0 ≤ ⟪y.ω, y.η⟫
  angles (B : Bodies S) : 0 ≤ slope B y.ω y.η
  fast : speed t < v S y
  v_le : v S y ≤ vr y
  vr_le : vr y ≤ y.w

variable [MeasurableSpace E] [BorelSpace E]

/-- All the pointwise geometric conditions. -/
structure Escaping (t : ℝ) (y : Sky E) : Prop extends Expanding S t y where
  close : y.d = 0
  angular (A : E →L[ℝ] E) (sym : Kinetic.Rotational S A) : ⟪A y.ω, y.η⟫ = 0

structure Rates (μ : Measure (E × E)) (t : ℝ) (lam : Measure (Sky E))
    (V : Sky E → EReal) : Prop where
  measurable : Measurable V
  slow (s : ℝ) (hs : s ∈ Ico 0 t) :
    lam {y | V y ≤ speed (t - s)} ≤ μ {z | S.vf.Tplus z ≤ ENNReal.ofReal s}
  fast (u : ℝ) (hu : u ∈ Icc 0 t) :
    μ {z | S.vf.Tplus z ∈ Icc (.ofReal u) (.ofReal t)} ≤
      lam {y | speed (t - u) ≤ V y}

structure Law (μ : Measure (E × E)) (t : ℝ) (lam : Measure (Sky E)) : Prop where
  ae : ∀ᵐ y ∂lam, Escaping S t y
  mass : lam univ = μ {z | S.vf.Tplus z ≤ ENNReal.ofReal t}
  speed_rates : Rates S μ t lam (fun y => y.w)
  radial_rates : Rates S μ t lam vr
  body_rates : Rates S μ t lam (v S)
  atom : μ {z | S.vf.Tplus z = ENNReal.ofReal t} ≤ lam {y | y.w = ∞}

def Theory : Prop :=
  ∀ {ι : Type} {l : Filter ι} [l.NeBot]
    {h : ι → ℝ} {ψ : ι → State E} {μ : ProbabilityMeasure (E × E)},
    Initial l h ψ μ →
    ∀ {t : ℝ}, 0 < t → (∀ᵐ z ∂μ.toMeasure, z ∈ S.good t) →
    ∀ {τ : ι → ℝ}, Tendsto τ l (𝓝 t) →
    ∀ {scale : S.I → ℝ} {Λ : ProbabilityMeasure (Sky E)},
    Tendsto (fun i => liftLaw S scale
      (husimi (h i) (S.evolve (h i) (τ i) (ψ i)))) l (𝓝 Λ) →
    (∀ᵐ y ∂Λ.toMeasure, y ∈ closure (range (lift S scale))) ∧
    Law S μ.toMeasure t (escaped Λ)

end

/-! ## Support functions and expansion rates -/

variable {S}
section

variable (B : Bodies S)

public lemma greatest_slope (x p : E) :
    IsGreatest ((fun a => ⟪a, p⟫) '' {a ∈ B.K | ⟪a, x⟫ = B.g x}) (slope B x p) := by
  have cont (v : E) : Continuous fun a => ⟪a, v⟫ := continuous_id.inner continuous_const
  exact ((B.isCompact.inter_right
    (isClosed_eq (cont x) continuous_const)).image (cont p)).isGreatest_sSup
      (Nonempty.image _ (B.support x))

lemma slope_witness (x p : E) :
    ∃ a ∈ B.K, ⟪a, x⟫ = B.g x ∧ ⟪a, p⟫ = slope B x p := by
  obtain ⟨a, ⟨ha, hs⟩, he⟩ := (greatest_slope B x p).1
  exact ⟨a, ha, hs, he⟩

lemma closed_slope {Z : Type} [TopologicalSpace Z]
    {x p : Z → E} {r c : Z → ℝ} (hx : Continuous x) (hp : Continuous p)
    (hr : Continuous r) (hc : Continuous c) (hn : ∀ z, 0 ≤ c z) :
    IsClosed {z | r z ≤ c z * slope B (x z) (p z)} := by
  have := isCompact_iff_compactSpace.mp B.isCompact
  let A := {q : Z × B.K |
    ⟪q.2.val, x q.1⟫ = B.g (x q.1) ∧ r q.1 ≤ c q.1 * ⟪q.2.val, p q.1⟫}
  have hA : IsClosed A :=
    (isClosed_eq ((continuous_subtype_val.comp continuous_snd).inner (hx.comp continuous_fst))
      (B.continuous.comp (hx.comp continuous_fst))).inter
        (isClosed_le (hr.comp continuous_fst) ((hc.comp continuous_fst).mul
          ((continuous_subtype_val.comp continuous_snd).inner (hp.comp continuous_fst))))
  convert isClosedMap_fst_of_compactSpace _ hA using 1
  ext z
  constructor
  · intro h
    obtain ⟨a, ha, hs, he⟩ := slope_witness B (x z) (p z)
    exact ⟨(z, ⟨a, ha⟩), ⟨hs, by dsimp; rwa [he]⟩, rfl⟩
  · rintro ⟨⟨u, ⟨a, ha⟩⟩, ⟨hs, h⟩, rfl⟩
    exact h.trans (mul_le_mul_of_nonneg_left
      ((greatest_slope B _ _).2 ⟨a, ⟨ha, hs⟩, rfl⟩) (hn u))

public lemma usc_slope : UpperSemicontinuous fun z : E × E => slope B z.1 z.2 := by
  refine upperSemicontinuous_iff_isClosed_preimage.mpr fun r => ?_
  simpa only [one_mul] using! closed_slope B continuous_fst continuous_snd
    (continuous_const (y := r)) continuous_const (fun _ => zero_le_one)

public lemma tendsto_slope (x p : E) :
    Tendsto (fun δ => (B.g (x + δ • p) - B.g x) / δ) (𝓝[>] (0 : ℝ))
      (𝓝 (slope B x p)) := by
  rw [tendsto_order]
  constructor
  · intro r hr
    obtain ⟨a, ha, hs, he⟩ := slope_witness B x p
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    refine hr.trans_le ((le_div_iff₀' hδ).mpr (le_sub_iff_add_le'.mpr ?_))
    simpa only [inner_add_right, real_inner_smul_right, hs, he] using B.le ha (x + δ • p)
  · intro r hr
    have dt : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have ht := (dt.smul (tendsto_const_nhds (x := p))).const_add x
    rw [zero_smul, add_zero] at ht
    filter_upwards [self_mem_nhdsWithin, (ht.prodMk_nhds tendsto_const_nhds).eventually
      (usc_slope B (x, p) r hr)] with δ hδ hr
    refine lt_of_le_of_lt ((div_le_iff₀' hδ).mpr ?_) hr
    obtain ⟨a, ha, hs, he⟩ := slope_witness B (x + δ • p) p
    rw [← hs, inner_add_right, real_inner_smul_right, he]
    exact sub_le_iff_le_add'.mpr (add_le_add_left (B.le ha x) _)

end

variable {y : Sky E}

lemma le_v {r : ℝ} (hw : y.w ≠ ∞) (hx : y.ω ≠ 0) :
    (r : EReal) ≤ v S y ↔
      ∀ B : Bodies S, r * B.g y.ω ≤ y.w.toReal * slope B y.ω y.η := by
  rw [v, ite_eq_right (not_or.mpr ⟨hw, hx⟩), le_iInf_iff]
  exact forall_congr' fun B =>
    EReal.coe_le_coe_iff.trans (le_div_iff₀ (B.pos hx))

lemma weight_calc {w : ℝ≥0∞} (hw : w ≠ ∞) :
    0 < weight w ∧ 1 - weight w = weight w * w.toReal := by
  have h : 0 < 1 + w.toReal := add_pos_of_pos_of_nonneg one_pos ENNReal.toReal_nonneg
  rw [weight_eq hw]
  exact ⟨inv_pos.mpr h, by vector [h]⟩

lemma weight_sub (w : ℝ≥0∞) : 0 ≤ 1 - weight w := by
  by_cases hw : w = ∞
  · rw [hw, weight_top, sub_zero]
    exact zero_le_one
  rw [(weight_calc hw).2]
  exact mul_nonneg (weight_calc hw).1.le ENNReal.toReal_nonneg

lemma le_v' {r : ℝ} (hw : y.w ≠ ∞) (hx : y.ω ≠ 0) :
    (r : EReal) ≤ v S y ↔
      ∀ B : Bodies S,
        weight y.w * (r * B.g y.ω) ≤ (1 - weight y.w) * slope B y.ω y.η := by
  rw [le_v hw hx, (weight_calc hw).2]
  refine forall_congr' fun B => ?_
  rw [mul_assoc _ y.w.toReal, mul_le_mul_iff_right₀ (weight_calc hw).1]

open Sky

public lemma usc_v : UpperSemicontinuous (v S) := by
  intro y b hb
  obtain ⟨r, hr, hr'⟩ := EReal.exists_between_coe_real hb
  have hf : ¬(y.w = ∞ ∨ y.ω = 0) := by
    intro hn
    rw [v, ite_eq_left hn] at hb
    exact hb.not_ge le_top
  obtain ⟨hw, hx⟩ := not_or.mp hf
  obtain ⟨B, hB⟩ := not_forall.mp (mt (le_v' hw hx).mpr hr.not_ge)
  have hc : Continuous fun y : Sky E => weight y.w := continuous_weight.comp continuous_w
  have closed := closed_slope B continuous_ω continuous_η
    (hc.mul ((B.continuous.comp continuous_ω).const_mul r))
    (continuous_const.sub hc) (fun y => weight_sub y.w)
  filter_upwards [closed.isOpen_compl.mem_nhds hB, continuous_w.continuousAt.eventually_ne hw,
    continuous_ω.continuousAt.eventually_ne hx] with z hn hw hx
  exact lt_trans (lt_of_not_ge fun h => hn ((le_v' hw hx).mp h B)) hr'

public lemma measurable_vr : Measurable (vr (E := E)) :=
  Measurable.ite (measurableSet_eq_fun continuous_w.measurable measurable_const)
    measurable_const <| Measurable.coe_real_ereal <| Measurable.mul
      continuous_w.measurable.ennreal_toReal
      (continuous_ω.inner continuous_η).measurable

lemma ball (S : System E) {x : E} (hx : ‖x‖ = 1) (p : E) :
    ∃ B : Bodies S, B.g x = 1 ∧ slope B x p = ⟪x, p⟫ := by
  let B : Bodies S := Poly.Body.ball _
  have hb : B.g x = 1 := (Poly.Body.ball_g _ x).trans hx
  obtain ⟨a, ha, hs, hp⟩ := slope_witness B x p
  refine ⟨B, hb, hp.symm.trans ?_⟩
  have hn : ‖a‖ ≤ 1 := by
    change a ∈ Metric.closedBall 0 1 at ha
    rwa [Metric.mem_closedBall, dist_zero_right] at ha
  suffices a = x by rw [this]
  by_contra hne
  have h := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  rw [norm_sub_sq_real, hs, hb, hx] at h
  linarith only [h, pow_le_pow_left₀ (norm_nonneg _) hn 2]

lemma compare (S : System E) (hx : ‖y.ω‖ = 1) (hp : ‖y.η‖ = 1) :
    v S y ≤ vr y ∧ vr y ≤ y.w := by
  by_cases hw : y.w = ∞
  · rw [vr, ite_eq_left hw, hw, EReal.coe_ennreal_top]
    exact ⟨le_top, le_rfl⟩
  obtain ⟨B, hg, hs⟩ := ball S hx y.η
  have hne := norm_ne_zero_iff.mp (hx.trans_ne one_ne_zero)
  rw [vr, ite_eq_right hw, v, ite_eq_right (not_or.mpr ⟨hw, hne⟩)]
  constructor
  · exact iInf_le_of_le B (by rw [hg, hs, div_one])
  · rw [← EReal.coe_ennreal_toReal hw, EReal.coe_le_coe_iff]
    refine mul_le_of_le_one_right ENNReal.toReal_nonneg ?_
    simpa only [hx, hp, one_mul] using real_inner_le_norm y.ω y.η

public lemma speed_zero : speed 0 = ⊤ := by
  rw [speed, ENNReal.ofReal_zero, ENNReal.inv_zero, EReal.coe_ennreal_top]

public lemma speed_pos (t : ℝ) : 0 < speed t :=
  EReal.coe_ennreal_pos.mpr (ENNReal.inv_pos.mpr ENNReal.ofReal_ne_top)

public lemma speed_eq {t : ℝ} (ht : 0 < t) : speed t = ↑(t⁻¹) := by
  rw [speed, ← ENNReal.ofReal_inv_of_pos ht, EReal.coe_ennreal_ofReal]
  exact max_eq_left (EReal.coe_nonneg.mpr (inv_pos.mpr ht).le)

lemma continuous_speed : Continuous speed :=
  continuous_coe_ennreal_ereal.comp (continuous_inv.comp ENNReal.continuous_ofReal)

lemma strict_speed : StrictAntiOn speed (Ici 0) :=
  fun {_} ha {_} _ h => EReal.coe_ennreal_strictMono
    (ENNReal.inv_lt_inv.mpr ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg ha).mpr h))

/-! ## From cone tests to directional and rate inequalities -/

/-- Secant form of the boundary slope inequality. Here `t` is an available
expansion time and `f` an asymptotic radius (homogeneous). -/
def Cone (y : Sky E) (t : ℝ) (f : E → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ →
    weight y.w * δ * f y.ω ≤
      t * (1 - weight y.w) * (f (y.ω + δ • y.η) - f y.ω)

lemma cone_rates {d : ℝ} (hd : 0 < d) (hx : y.ω ≠ 0)
    (hc : ∀ B : Bodies S, Cone y d B.g) :
    speed d ≤ v S y ∧ ∀ B : Bodies S, 0 ≤ slope B y.ω y.η := by
  have h (B : Bodies S) :
      weight y.w * (d⁻¹ * B.g y.ω) ≤ (1 - weight y.w) * slope B y.ω y.η := by
    refine ge_of_tendsto ((tendsto_slope B ..).const_mul _) ?_
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    rw [← mul_div_assoc, le_div_iff₀ hδ,
      mul_left_comm (weight _) _ (B.g _), mul_assoc (d⁻¹), inv_mul_le_iff₀ hd,
      ← mul_assoc d, mul_right_comm (weight _)]
    exact hc B δ hδ
  by_cases hw : y.w = ∞
  · refine ⟨?_, fun B => ?_⟩
    · rw [v, ite_eq_left (.inl hw)]
      exact le_top
    · simpa only [hw, weight_top, zero_mul, sub_zero, one_mul] using h B
  rw [speed_eq hd]
  refine ⟨(le_v' hw hx).mpr h, fun B => ?_⟩
  have hp := mul_pos (weight_calc hw).1
    (mul_pos (inv_pos.mpr hd) (B.pos hx))
  exact (pos_of_mul_pos_right (hp.trans_le (h B)) (weight_sub _)).le

structure Compatible (S : System E) (t : ℝ) (z : E × E) (y : Sky E) : Prop where
  iff : y.base = K.star ↔ S.vf.Tplus z ≤ ENNReal.ofReal t
  boundary : y.base = K.star → Expanding S t y ∧
    ∃ u ∈ Ioc 0 t, S.vf.Tplus z = ENNReal.ofReal u ∧ speed (t - u) ≤ v S y

variable {t : ℝ}

section Edge

variable {scale : S.I → ℝ} {z : E × E}
    (edge : Edge S .future (𝓝[Ici 0] t) (fun _ => lift S scale) z y)

lemma regular (hz : z ∈ S.good t) : z ∈ S.omega :=
  hz.elim (fun h => S.vf.mem_dom h) (fun h => h.1)

include edge

lemma edge_free (hy : y.base = K.star) :
    ‖y.ω‖ = 1 ∧ ‖y.η‖ = 1 ∧ free S y.ω = 0 ∧ free S y.η = 0 := by
  obtain ⟨R, hR⟩ := Sends.track (A := free S) .future (Poly.proj_norm ..) S.proj_adjoint z
    (l := 𝓝[Ici 0] t) self_mem_nhdsWithin one_pos
  obtain ⟨f, hf, ht, hl, hb⟩ := edge hR
  obtain ⟨hx, hp⟩ := radial (z := Prod.snd) hl hy
  let v := free S z.2
  simp only [mem_ofPred_eq, Side.time, one_smul, one_mul] at hb
  obtain ⟨C, hC⟩ := exists_gt (1 + t + R + ‖(1 + t) • v‖)
  refine ⟨hx.unit, hp.unit, hx.zero_of_bounded (C := C) ?_,
    hp.zero_of_bounded (C := 1 + ‖v‖) (hb.mono fun _ h =>
      (norm_le_norm_sub_add _ v).trans (add_le_add_left h.2 _))⟩
  have ht := (ht.mono_right nhdsWithin_le_nhds).const_add 1
  filter_upwards [hb, ((ht.add_const R).add (ht.smul_const v).norm).eventually
    (ge_mem_nhds hC)] with p h hC
  exact ((norm_le_norm_sub_add _ _).trans (add_le_add_left h.1 _)).trans hC

lemma edge_cone (hy : y.base = K.star) {s : ℝ} (hs : s ∈ Ico 0 t)
    (hz : s ∈ S.vf.times z) {a : ℝ} (ha : 0 < a)
    (B : Bodies S) : Cone y (a + (t - s)) B.g := by
  intro δ hδ
  have hp := add_pos ha (sub_pos.mpr hs.2)
  have hA := mul_nonneg hp.le (weight_sub y.w)
  have hB := mul_nonneg (show 0 ≤ weight y.w from ENNReal.toReal_nonneg) hδ.le
  rw [mul_sub, le_sub_iff_add_le', ← add_mul, ← B.smul (add_nonneg hA hB), ← B.smul hA]
  refine B.le_of_gauge (K := 0) fun G => ?_
  rw [add_zero, G.smul (add_nonneg hA hB)]
  obtain ⟨H, rfl⟩ := G.smooth
  have hl : ∀ᶠ T in 𝓝[Ici 0] t, s ≤ T := mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds hs.2)
  obtain ⟨R, hR⟩ := Sends.cone (z := z) (s := .future)
    ⟨hs.1, .inr ⟨S.vf.mem_times_orient.mpr hz, rfl⟩⟩ hl H ha
  obtain ⟨f, hf, ht, hl, gate⟩ := edge hR
  obtain ⟨hx, hv⟩ := radial (z := Prod.snd) hl hy
  have ht := ((ht.mono_right nhdsWithin_le_nhds).sub_const s).const_add a
  have hq := ((continuous_weight.comp continuous_w).tendsto _).comp hl
  have ha := ht.mul (hq.const_sub 1)
  have he := ((ht.const_mul 5).add_const (|R| + H.g 0)).div_atTop hx.radius
  have hr := (H.recession.continuous.tendsto _).comp hx.dir
  have hc := (ha.add (hq.mul_const δ)).mul (hr.sub he)
  rw [sub_zero] at hc
  refine le_of_tendsto_of_tendsto hc ((H.recession.continuous.tendsto _).comp
    (ha.smul (hx.dir.add (hv.versor.const_smul δ)))) ?_
  filter_upwards [gate, ht.eventually (le_mem_nhds hp),
    hv.norm.eventually (eventually_gt_atTop 0)] with b hb ht hk
  simp only [Side.time, one_smul] at hb
  dsimp only [Function.comp_apply]
  refine cone_segment H (br_pos _) ht (mul_nonneg ht (weight_sub _))
    (mul_nonneg ENNReal.toReal_nonneg hδ.le) ?_ hb
  simp only [lift, Sky.w, weight_ratio hk.le (br_pos _)]
  vector [br_pos b.2.1, hk, add_pos (br_pos b.2.1) hk]

lemma compatible (ht : 0 < t) (hz : z ∈ S.good t) : Compatible S t z y := by
  have iff : y.base = K.star ↔ S.vf.Tplus z ≤ ENNReal.ofReal t := by
    rw [edge.eq_F ht.le hz continuous_base (fun _ => rfl)]
    rw [← not_lt, VF.Tplus, ← S.vf.time_mem_times .future ht.le]
    refine ⟨fun h hm => K.emb_ne_star _ ((S.F_of_mem hm).symm.trans h), S.F_of_notMem⟩
  refine ⟨iff, fun hy => ?_⟩
  obtain ⟨hx, hp, fx, fp⟩ := edge_free edge hy
  have hne := norm_ne_zero_iff.mp (hx.trans_ne one_ne_zero)
  let u := (S.vf.Tplus z).toReal
  have hle := iff.mp hy
  have hfin := (hle.trans_lt ENNReal.ofReal_lt_top).ne
  have hu : 0 < u := ENNReal.toReal_pos (S.vf.life_pos _ (regular hz)).ne' hfin
  have hut := (ENNReal.le_ofReal_iff_toReal_le hfin ht.le).mp hle

  -- Restart at s = T - δ, with margin δ. Send both to their limits.
  have rates {δ : ℝ} (hδ : δ ∈ Ioc 0 u) :=
    have hlt : u - δ < u := sub_lt_self _ hδ.1
    have hs : u - δ ∈ Ico 0 t := ⟨sub_nonneg.mpr hδ.2, hlt.trans_le hut⟩
    cone_rates (add_pos hδ.1 (sub_pos.mpr hs.2)) hne (edge_cone edge hy hs
      ((S.vf.time_mem_times_of_finite hfin hs.1).mpr hlt) hδ.1)
  have dom : speed (t - u) ≤ v S y := by
    have d : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    have D := d.add ((d.const_sub u).const_sub t)
    rw [sub_zero, zero_add] at D
    refine le_of_tendsto ((continuous_speed.tendsto _).comp D) ?_
    filter_upwards [Ioc_mem_nhdsGT hu] with δ hδ using (rates hδ).1

  have angles := (rates ⟨hu, le_rfl⟩).2
  obtain ⟨B, _, hB⟩ := ball S hx y.η
  have fast : speed t < v S y :=
    (strict_speed (sub_nonneg.mpr hut) ht.le (sub_lt_self _ hu)).trans_le dom
  obtain ⟨hv, hvr⟩ := compare S hx hp
  exact ⟨⟨hy, hx, hp, fx, fp, (angles B).trans_eq hB, angles, fast, hv, hvr⟩,
    u, ⟨hu, hut⟩, (ENNReal.ofReal_toReal hfin).symm, dom⟩

end Edge

section Laws

/-! ## Comparing measures using the terminal coupling -/

/-- Inner regularity lets us transfer support and mass statements without
separate measurability checks on auxiliary conditions. -/
lemma project {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [TopologicalSpace X] [T2Space X] [BorelSpace X]
    [TopologicalSpace Y] [T2Space Y] [BorelSpace Y]
    {p : Measure X} [IsFiniteMeasure p] [p.InnerRegularCompactLTTop]
    {f : X → Y} (hf : Continuous f) (A : Set Y) :
    p.map f A = p (f ⁻¹' A) := by
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_)
    (Measure.le_map_apply hf.measurable.aemeasurable A)
  let B := toMeasurable p (f ⁻¹' A)
  have hm : MeasurableSet B := measurableSet_toMeasurable ..
  obtain ⟨K, hs, hc, h⟩ := hm.compl.exists_isCompact_sdiff_lt
    (measure_ne_top p _) (ENNReal.coe_pos.mpr hε).ne'
  calc
    _ ≤ p.map f (f '' K)ᶜ := measure_mono (by
      rintro _ ha ⟨x, hx, rfl⟩
      exact hs hx (subset_toMeasurable p (f ⁻¹' A) ha))
    _ = _ := Measure.map_apply hf.measurable (hc.image hf).isClosed.measurableSet.compl
    _ ≤ p (B ∪ (Bᶜ \ K)) := measure_mono fun x hx =>
      or_iff_not_imp_left.mpr fun hn => ⟨hn, fun h => hx ⟨x, h, rfl⟩⟩
    _ ≤ _ := (measure_union_le ..).trans (add_le_add (measure_toMeasurable _).le h.le)

variable [MeasurableSpace E] [BorelSpace E]

lemma of_coupling (ht : 0 < t) {μ : Measure (E × E)} {Λ : ProbabilityMeasure (Sky E)}
    (hT : ∀ᵐ y ∂escaped Λ, y.d = 0 ∧ ∀ A, Kinetic.Rotational S A → ⟪A y.ω, y.η⟫ = 0)
    {p : Measure ((E × E) × Sky E)} [IsFiniteMeasure p]
    (left : p.map Prod.fst = μ) (right : p.map Prod.snd = Λ.toMeasure)
    (ae : ∀ᵐ q ∂p, Compatible S t q.1 q.2) :
    Law S μ t (escaped Λ) := by
  have launches A : μ A = p (Prod.fst ⁻¹' A) := by rw [← left, project continuous_fst]
  have escapes B : escaped Λ B = p {q | q.2 ∈ B ∧ q.2.base = K.star} := by
    rw [escaped, Measure.restrict_apply', ← right, project continuous_snd]
    · rfl
    · exact (isClosed_eq continuous_base continuous_const).measurableSet

  have expands : ∀ᵐ y ∂escaped Λ, Expanding S t y := by
    rw [ae_iff, escapes]
    exact measure_eq_zero_iff_ae_notMem.mpr
      (ae.mono fun _ h hn => hn.1 (h.boundary hn.2).1)

  have rates {V : Sky E → EReal} (m : Measurable V)
      (hv : ∀ y, Expanding S t y → v S y ≤ V y) :
      Rates S μ t (escaped Λ) V := by
    refine ⟨m, ?_, ?_⟩
    · intro s hs
      rw [escapes, launches]
      refine measure_mono_ae (ae.mono fun q h hy => ?_)
      obtain ⟨he, u, hu, eq, hd⟩ := h.boundary hy.2
      refine eq.trans_le (ENNReal.ofReal_le_ofReal (le_of_not_gt fun hlt => ?_))
      exact (strict_speed (sub_nonneg.mpr hu.2) (sub_nonneg.mpr hs.2.le)
        (sub_lt_sub_left hlt t)).not_ge (hd.trans ((hv _ he).trans hy.1))
    · intro s hs
      rw [escapes, launches]
      refine measure_mono_ae (ae.mono fun q h hz => ?_)
      have hy := h.iff.mpr hz.2
      obtain ⟨he, u, hu, eq, hd⟩ := h.boundary hy
      have hsu := (ENNReal.ofReal_le_ofReal_iff hu.1.le).mp (hz.1.trans_eq eq)
      exact ⟨(strict_speed.antitoneOn (sub_nonneg.mpr hu.2) (sub_nonneg.mpr hs.2)
        (sub_le_sub_left hsu t)).trans (hd.trans (hv _ he)), hy⟩

  have speed_rates := rates (continuous_coe_ennreal_ereal.comp continuous_w).measurable
    (fun _ h => h.v_le.trans h.vr_le)
  refine ⟨(expands.and hT).mono (fun _ h => ⟨h.1, h.2.1, h.2.2⟩), ?_, speed_rates,
    rates measurable_vr (fun _ h => h.v_le), rates usc_v.measurable (fun _ _ => le_rfl), ?_⟩
  · rw [escapes, launches]
    exact measure_congr (ae.mono fun q h => propext ((and_iff_right (mem_univ _)).trans h.iff))
  · simpa only [sub_self, speed_zero, Function.comp_apply, top_le_iff,
      EReal.coe_ennreal_eq_top_iff, Icc_self, mem_singleton_iff] using
        speed_rates.fast t ⟨ht.le, le_rfl⟩

public theorem theory (S : System E) : Theory S := by
  intro ι l _ h ψ μ initial t ht good τ htend scale Λ limit
  obtain ⟨p, left, right, edges⟩ := S.finiteBridge (uc_lift S scale) continuous_base (fun _ => rfl)
    initial .future
    (tendsto_nhdsWithin_iff.mpr ⟨htend, htend.eventually (Ici_mem_nhds ht)⟩) limit
  refine ⟨carried limit, ?_⟩
  have estimates := Kinetic.geometryBounds S
    initial.small initial.init (good.mono fun _ => regular)
  refine of_coupling ht (tails estimates limit) left right ?_
  rw [← left] at good
  filter_upwards [edges, ae_of_ae_map measurable_fst.aemeasurable good] with q edge good
  exact compatible edge ht good

end Laws

/-! ## Positions as averages of velocities -/

@[expose] public def tau (S : System E) (y : Sky E) : ℝ :=
  if y.w = ∞ then 0 else (v S y).toReal / y.w.toReal

namespace Expanding

variable (h : Expanding S t y)
include h

lemma v_pos : 0 < v S y := (speed_pos t).trans h.fast

lemma w_pos (hw : y.w ≠ ∞) : 0 < y.w.toReal := ENNReal.toReal_pos
  (EReal.coe_ennreal_pos.mp (h.v_pos.trans_le (h.v_le.trans h.vr_le))).ne' hw

public lemma finite_v (hw : y.w ≠ ∞) : ↑(v S y).toReal = v S y :=
  EReal.coe_toReal
    ((h.v_le.trans h.vr_le).trans_lt (lt_top_iff_ne_top.mpr
      (mt EReal.coe_ennreal_eq_top_iff.mp hw))).ne
    (bot_le.trans_lt h.v_pos).ne'

public lemma tau_pos (hw : y.w ≠ ∞) : 0 < tau S y := by
  rw [tau, ite_eq_right hw]
  exact div_pos (EReal.coe_pos.mp (h.v_pos.trans_eq (h.finite_v hw).symm)) (h.w_pos hw)

lemma tau_bound (B : Bodies S) : tau S y * B.g y.ω ≤ slope B y.ω y.η := by
  unfold tau
  split
  · rw [zero_mul]
    exact h.angles B
  · rename_i hw
    rw [div_mul_eq_mul_div, div_le_iff₀' (h.w_pos hw)]
    have hx := norm_ne_zero_iff.mp (h.unit_ω.trans_ne one_ne_zero)
    exact (le_v hw hx).mp (h.finite_v hw).le B

lemma monotone (B : Bodies S) :
    MonotoneOn (fun u : ℝ => B.g (y.ω + u • (y.η - tau S y • y.ω))) (Ici 0) := by
  let d := y.η - tau S y • y.ω
  have base {u : ℝ} (hu : 0 ≤ u) : B.g y.ω ≤ B.g (y.ω + u • d) := by
    obtain ⟨a, ha, he, hs⟩ := slope_witness B y.ω y.η
    refine le_trans ?_ (B.le ha _)
    rw [inner_add_right, real_inner_smul_right, inner_sub_right,
      real_inner_smul_right, he, hs]
    exact le_add_of_nonneg_right (mul_nonneg hu (sub_nonneg.mpr (h.tau_bound B)))
  intro u (hu : 0 ≤ u) u' hu' huu
  dsimp only
  rcases hu.eq_or_lt with rfl | hu
  · rw [zero_smul, add_zero]
    exact base hu'
  obtain ⟨a, ha, he⟩ := B.support (y.ω + u • d)
  have hn := (B.le ha y.ω).trans ((base hu.le).trans_eq he.symm)
  refine he.symm.trans_le (le_trans ?_ (B.le ha _))
  simp only [inner_add_right, real_inner_smul_right] at hn ⊢
  exact add_le_add_right (mul_le_mul_of_nonneg_right huu
    (nonneg_of_mul_nonneg_right (nonneg_of_le_add_right hn) hu)) _

/-- Comparison along the ray of Eq. "4:averages", on the full-measure set
of geometric conditions. -/
public lemma averages {u u' : ℝ} (hu : 0 ≤ u) (hu' : u ≤ u') :
    Poly.AvgLE (fun i => (S.pair i).Q)
      (y.ω + u • (y.η - tau S y • y.ω))
      (y.ω + u' • (y.η - tau S y • y.ω)) := by
  refine (Poly.avgLE_iff _).mpr ⟨?_, fun B => h.monotone B hu (hu.trans hu') hu'⟩
  rw [← free]
  simp only [map_add, map_smul, map_sub, h.free_ω, h.free_η, smul_zero, sub_self]

/-- At finite w, normalized positions are obtained by averaging normalized
velocities, with the rate factors v and w respectively. -/
public lemma positions (hw : y.w ≠ ∞) :
    Poly.AvgLE (fun i => (S.pair i).Q)
      ((v S y).toReal • y.ω) (y.w.toReal • y.η) := by
  obtain ⟨A, hA, he⟩ := h.averages le_rfl (inv_pos.mpr (h.tau_pos hw)).le
  rw [zero_smul, add_zero] at he
  refine ⟨A, hA, ?_⟩
  have ht : tau S y * y.w.toReal = (v S y).toReal := by
    rw [tau, ite_eq_right hw, div_mul_cancel₀ _ (h.w_pos hw).ne']
  calc
    _ = (v S y).toReal • A (y.ω + (tau S y)⁻¹ • (y.η - tau S y • y.ω)) := by rw [← he]
    _ = _ := by rw [← ht]; vector [h.tau_pos hw]

end Expanding

/-! ## Interpretation in physical coordinates -/

variable {N I : Type} [Fintype N] [Fintype I]
  {m : Mass N} {d : ℕ} (F : Frame m d E) (hd : 2 ≤ d) (a : I → Interaction N)

@[expose] public def lengths (i : I) : ℝ := F.pairScale (a i).i (a i).j

@[expose] public def closest {d} (q : Config N d) : ℝ≥0∞ :=
  ⨅ i, ⨅ (_ : 0 < (a i).c), ENNReal.ofReal ‖q (a i).i - q (a i).j‖

public abbrev pairMaps (i : I) := F.pairMap (a i).i (a i).j

public lemma physical_min (x : E) :
    dPlus (powers F hd a) (lengths F a) x = closest a (F.pos x) := by
  rw [dPlus, iInf_subtype]
  refine iInf_congr fun i => ?_
  have hp := F.pairScale_pos (a i).i (a i).j
  change (⨅ _ : 0 < (a i).c * F.pairScale (a i).i (a i).j ^ (-(a i).alpha),
    ENNReal.ofReal ‖F.pairScale (a i).i (a i).j • pairMaps F a i x‖) = _
  rw [pairMaps, mul_pos_iff_of_pos_right (Real.rpow_pos_of_pos hp _), F.pairMap_apply,
    smul_inv_smul₀ hp.ne', F.diff_apply]

omit [Fintype I] [FiniteDimensional ℝ E] in
lemma zero_pair (i : I) (x : E) :
    pairMaps F a i x = 0 ↔ F.diff (a i).i (a i).j x = 0 := by
  rw [pairMaps, F.pairMap_apply, smul_eq_zero]
  exact or_iff_right (inv_ne_zero (F.pairScale_pos ..).ne')

/-- At escaped points in the Law's full-measure set (`Escaping`), with
scale choice `lengths`, the diameter tends to infinity while the minimum
absolute separation in the attractive interactions tends to zero. -/
public lemma Escaping.diameter_close [MeasurableSpace E] [BorelSpace E]
    (h : Escaping (powers F hd a) t y)
    {ι : Type} {z : ι → E × E} {l : Filter ι}
    (hz : Tendsto (lift (powers F hd a) (lengths F a) ∘ z) l (𝓝 y)) :
    Tendsto (fun i => diameter (F.pos (z i).1)) l atTop ∧
    Tendsto (fun i => closest a (F.pos (z i).1)) l (𝓝 0) := by
  constructor
  · obtain ⟨j, hj⟩ : ∃ j, pairMaps F a j y.ω ≠ 0 := by
      by_contra! hn
      have he : Poly.proj (pairMaps F a) univ y.ω = 0 := h.free_ω
      rw [Poly.proj_eq _ _ (fun i _ => hn i)] at he
      exact norm_ne_zero_iff.mp (h.unit_ω.trans_ne one_ne_zero) he
    refine tendsto_atTop_mono ?_
      ((radial hz h.base).1.diverges (mt (zero_pair F a j _).mpr hj))
    intro i
    rw [F.diff_apply]
    exact le_diameter _ _ _
  · rw [← h.close]
    exact ((continuous_d.tendsto y).comp hz).congr fun i => physical_min F hd a _

omit [Fintype I]

variable (s : Set I)

/-- Projection preserves cluster centers whenever the cluster respects
the pair partition. Test against translations on the cluster (subtracting
the mean as needed). -/
lemma center_proj (G : Finset N) (hg : ∀ j ∈ s, (a j).i ∈ G ↔ (a j).j ∈ G)
    (x : E) :
    m.center G (F.pos (Poly.proj (pairMaps F a) s x)) = m.center G (F.pos x) := by
  classical
  rw [Mass.center_apply, Mass.center_apply]
  congr 1
  refine ext_inner_left ℝ fun v => ?_
  let w : Config N d := fun i => if i ∈ G then v else 0
  have he b : ⟪v, ∑ i ∈ G, m i • F.pos b i⟫ = ⟪F.embed w, b⟫ := by
    rw [F.inner_embed_left, Mass.pairing_apply, inner_sum, ← Finset.univ_inter G,
      ← Finset.sum_ite_mem]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [w]
    split
    · rw [real_inner_smul_right]
    · rw [inner_zero_left, mul_zero]
  have fixed : Poly.proj (pairMaps F a) s (F.embed w) = F.embed w := by
    refine Poly.proj_eq _ _ fun j hj => (zero_pair ..).mpr ?_
    rw [F.diff_embed, sub_eq_zero]
    simp only [w, hg j hj]
  rw [he, he, ← Poly.proj_inner, fixed]

open Relation

public abbrev Related : N → N → Prop :=
  EqvGen (fun k l => ∃ j ∈ s, k = (a j).i ∧ l = (a j).j)

open Classical in
/-- Particle group induced by the interaction edges in s. -/
@[expose] public def group (i : N) : Finset N :=
  Finset.univ.filter (Related a s i)

/-- In physical coordinates, each generator of `Poly.averages` is
averaging within particle groups with masses as weights.
(`pairMaps F a` are precisely the normalized Q's of `powers F hd a`.) -/
public lemma projection (x : E) (i : N) :
    F.pos (Poly.proj (pairMaps F a) s x) i = m.center (group a s i) (F.pos x) := by
  classical
  let p := F.pos (Poly.proj (pairMaps F a) s x)
  have eq {k l} (h : Related a s k l) : p k = p l := by
    induction h with
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih il => exact ih.trans il
    | rel _ _ r =>
      obtain ⟨j, hj, rfl, rfl⟩ := r
      have h := (zero_pair ..).mp (Poly.proj_ker (pairMaps F a) s x j hj)
      rw [F.diff_apply, sub_eq_zero] at h
      exact h

  have mem {k} : k ∈ group a s i ↔ Related a s i k := by
    simp only [group, Finset.mem_filter, Finset.mem_univ, true_and]
  have respected j (hj : j ∈ s) : (a j).i ∈ group a s i ↔ (a j).j ∈ group a s i := by
    rw [mem, mem]
    have r : Related a s (a j).i (a j).j := .rel _ _ ⟨j, hj, rfl, rfl⟩
    exact ⟨fun h => .trans _ _ _ h r, fun h => .trans _ _ _ h (.symm _ _ r)⟩
  calc
    p i = m.center (group a s i) (fun _ => p i) :=
      (F.positive.center_const ⟨i, mem.mpr (.refl i)⟩ _).symm
    _ = m.center (group a s i) p :=
      m.center_congr fun k hk => eq (mem.mp hk)
    _ = _ := center_proj F a s _ respected x

end OAI.MathematicalPhysics.NewtonianGravity.Five.Geometry
