module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.PassagesSpec
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Wedge.Physical

/-!
# Auxiliary API for collinear escapes

Flow shifts and limiting speeds.
-/

public section
namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Euler
open Set Filter
open scoped Topology
variable {m : Wedge} {z : State} {D : Wall} {s t ρ a : ℝ}

namespace Wedge

lemma X'_scale (m : Wedge) (D : Wall) (ρ : ℝ) (z : State) (t : ℝ) :
    m.X' D ρ z t = m.X' D 1 z t / ρ := by
  simpa only [mul_one] using m.X'_mul D 1 z ρ t

lemma X'_nonneg_iff (m : Wedge) (D : Wall) (z : State) (t : ℝ) (hρ : 0 < ρ) :
    0 ≤ m.X' D ρ z t ↔ 0 ≤ m.X' D 1 z t := by
  rw [X'_scale, le_div_iff₀ hρ, zero_mul]

private lemma shift_after (s t : ℝ) (P : ℝ → Prop) :
    (∀ u, t < u → P (s + u)) ↔ ∀ v, s + t < v → P v := by
  constructor
  · intro h v hv
    obtain ⟨u, rfl⟩ : ∃ u, v = s + u := ⟨_, (add_sub_cancel s v).symm⟩
    exact h u ((add_lt_add_iff_left _).mp hv)
  · exact fun h u hu => h _ ((add_lt_add_iff_left _).mpr hu)


lemma Valid.clear_flow (hz : m.Valid z) (D : Wall) (s t : ℝ) :
    m.Clear D (m.flow z s) t ↔ m.Clear D z (s + t) := by
  simpa only [Clear, hz.flow_add] using
    shift_after s t (fun u => ¬m.Contact D.other (m.flow z u))

lemma Valid.direct_flow (hz : m.Valid z) (D : Wall) (s t : ℝ) :
    m.Direct D (m.flow z s) t ↔ m.Direct D z (s + t) := by
  have aux := shift_after s t (fun u => 0 ≤ m.X' D 1 z u)
  simp only [hz.X'_add, one_mul, m.X'_nonneg_iff _ _ _ (m.R_pos z s)] at aux
  constructor
  · exact fun h => ⟨(hz.clear_flow ..).mp h.clear, aux.mp h.nonneg⟩
  · exact fun h => ⟨(hz.clear_flow ..).mpr h.clear, aux.mpr h.nonneg⟩

lemma Valid.escape_flow (hz : m.Valid z) (D : Wall) (s : ℝ) :
    m.Escape D (m.flow z s) ↔ m.Escape D z := by
  constructor
  · rintro ⟨t, h⟩
    exact ⟨_, (hz.direct_flow ..).mp h⟩
  · rintro ⟨t, h⟩
    refine ⟨t - s, (hz.direct_flow ..).mpr ?_⟩
    rw [add_sub_cancel]
    exact h

lemma speed_of_tendsto (hρ : 0 < ρ) (h : Tendsto (m.X' D ρ z) atTop (𝓝 a)) :
    m.speed D ρ z = a := by
  have h1 : Tendsto (m.X' D 1 z) atTop (𝓝 (a * ρ)) :=
    (h.mul_const ρ).congr fun t => by rw [X'_scale, div_mul_cancel₀ _ hρ.ne']
  rw [speed, h1.limUnder_eq, mul_div_cancel_right₀ _ hρ.ne']

lemma EscapesTo.speed_flow (he : m.EscapesTo D ρ z) (hz : m.Valid z)
    (hρ : 0 < ρ) (s : ℝ) :
    m.speed D (ρ * m.R z s) (m.flow z s) = m.speed D ρ z :=
  speed_of_tendsto (mul_pos hρ (m.R_pos ..)) <|
    (he.tendsto_X'.comp (tendsto_atTop_add_const_left _ s tendsto_id)).congr
      (fun _ => hz.X'_add ..)

lemma Valid.hyper_flow_of_limits (hz : m.Valid z) (he : m.Escape D z)
    (hl : m.EscapesTo D 1 z) (s : ℝ) :
    m.Hyper D (m.flow z s) ↔ m.Hyper D z := by
  have hr := m.R_pos z s
  have hs := hl.speed_flow hz zero_lt_one s
  rw [one_mul] at hs
  have hp := m.speed_pos_iff D (m.flow z s) hr
  have hb := m.lt_speed_sq_iff D (m.flow z s) hr
  rw [hs] at hp hb
  rw [hz.q_flow, mul_div_cancel_right₀ _ (sq_pos_of_pos hr).ne', ← hz.q_flow] at hb
  exact ⟨fun h => ⟨he, hp.mpr h.pos, hb.mpr h.sq⟩,
    fun h => ⟨(hz.escape_flow ..).mpr he, hp.mp h.pos, hb.mp h.sq⟩⟩

lemma EscapesTo.speed_lt (he : m.EscapesTo D ρ z)
    (ha : StrictAntiOn (m.X' D ρ z) (Ioi t)) (hs : t < s) :
    m.speed D ρ z < m.X' D ρ z s := by
  obtain ⟨r, hr⟩ := exists_gt s
  refine lt_of_le_of_lt (le_of_tendsto he.tendsto_X' ?_) (ha hs (hs.trans hr) hr)
  exact (eventually_gt_atTop r).mono fun _ h =>
    (ha (hs.trans hr) ((hs.trans hr).trans h) h).le

/-- Continuity of outer velocities along the flow away from opposite contacts. -/
lemma Valid.tendsto_X' (hz : m.Valid z)
    (hρ : 0 < ρ) (hd : ¬ m.Contact D.other (m.flow z t))
    {ι : Type*} {l : Filter ι} {M : ι → Wedge} {Z : ι → State} {r u : ι → ℝ}
    (hM : Tendsto M l (𝓝 m)) (hZ : Tendsto Z l (𝓝 z))
    (hr : Tendsto r l (𝓝 ρ)) (hu : Tendsto u l (𝓝 t)) :
    Tendsto (fun i => (M i).X' D (r i) (Z i) (u i)) l (𝓝 (m.X' D ρ z t)) := by
  have ht := ((hz.flow t).analyticAt_x' (D := D) (mul_pos hρ (m.R_pos z t)) hd).continuousAt
  have hj := hM.prodMk_nhds ((hr.mul (hz.tendsto_R hM hZ hu)).prodMk_nhds
      (hz.tendsto_flow hM hZ hu))
  have hc := ht.tendsto.comp hj
  exact hc

end Wedge

namespace TailSpec
variable (tail : TailSpec)
include tail

lemma speed_flow (hz : m.Valid z) (he : m.Escape D z) (hρ : 0 < ρ) (s : ℝ) :
    m.speed D (ρ * m.R z s) (m.flow z s) = m.speed D ρ z :=
  (tail.limits hz he hρ).speed_flow hz hρ s

lemma hyper_flow (hz : m.Valid z) (D : Wall) (s : ℝ) :
    m.Hyper D (m.flow z s) ↔ m.Hyper D z := by
  by_cases he : m.Escape D z
  · exact hz.hyper_flow_of_limits he (tail.limits hz he zero_lt_one) s
  · exact iff_of_false (fun h => he ((hz.escape_flow ..).mp h.escape)) (fun h => he h.escape)

lemma direct (hz : m.Valid z) (he : m.Escape D z) (hc : m.Clear D z t) :
    m.Direct D z t :=
  tail.of_unbounded hz hc zero_lt_one fun C =>
    ((tail.limits hz he zero_lt_one).tendsto_X.eventually (eventually_gt_atTop C)).frequently

lemma speed_lt (hz : m.Valid z) (hd : m.Direct D z t) (hρ : 0 < ρ) (hs : t < s) :
    m.speed D ρ z < m.X' D ρ z s :=
  (tail.limits hz hd.escape hρ).speed_lt (tail.strictAnti hz hd.clear hρ) hs

lemma le_speed_iff (hz : m.Valid z) (hd : m.Direct D z t) (hρ : 0 < ρ) :
    a ≤ m.speed D ρ z ↔ ∀ s, t < s → a ≤ m.X' D ρ z s :=
  ⟨fun h _ hs => h.trans (tail.speed_lt hz hd hρ hs).le,
   fun h => ge_of_tendsto (tail.limits hz hd.escape hρ).tendsto_X'
     ((eventually_gt_atTop t).mono h)⟩

lemma speed_zero (hz : m.Valid z) (he : m.Escape D z) (hn : ¬ m.Hyper D z)
    (hq : z.q ≤ 0) (ρ : ℝ) : m.speed D ρ z = 0 := by
  rcases (tail.limits hz he zero_lt_one).nonneg.eq_or_lt with heq | hp
  · rw [m.speed_eq, ← heq, zero_div]
  · exact False.elim (hn ⟨he, hp, lt_of_le_of_lt
      (mul_nonpos_of_nonneg_of_nonpos zero_le_two hq) (sq_pos_of_pos hp)⟩)

lemma negative_binary (hz : m.Valid z) (he : m.Escape D z) (hq : z.q < 0) (hρ : 0 < ρ) :
    m.BoundBinary D ρ z :=
  tail.binary hz he
    (lt_of_lt_of_le (mul_neg_of_pos_of_neg zero_lt_two hq) (sq_nonneg _)) hρ

lemma not_hyper_other (hz : m.Valid z) (he : m.Escape D z) : ¬ m.Hyper D.other z := by
  intro h
  obtain ⟨t, hd⟩ := he
  obtain ⟨s, hc, hs⟩ := ((tail.binary hz h.escape h.sq zero_lt_one).contacts.and_eventually
    (eventually_gt_atTop t)).exists
  exact hd.clear s hs hc

lemma direct_of_frequent (hz : m.Valid z) (hc : m.Clear D z t) (hρ : 0 < ρ)
    (h : ∃ᶠ s in atTop, 0 ≤ m.X' D ρ z s) : m.Direct D z t := by
  refine ⟨hc, fun s hs => ?_⟩
  obtain ⟨u, hu, hsu⟩ := (h.and_eventually (eventually_gt_atTop s)).exists
  exact (m.X'_nonneg_iff D z s hρ).mp
    (hu.trans (tail.strictAnti hz hc hρ hs (hs.trans hsu) hsu).le)

/-- Preserving a lower bound for the limiting speed under passage to limits,
if direct escape starts by a fixed time. -/
lemma limit_direct_ge {ι : Type*} {l : Filter ι} [l.NeBot]
    {Z : ι → State} {r : ι → ℝ}
    (hZ : Tendsto Z l (𝓝 z)) (hρ : 0 < ρ) (hr : Tendsto r l (𝓝 ρ))
    (h : ∀ᶠ i in l, m.Valid (Z i) ∧ m.Direct D (Z i) t ∧ a ≤ m.speed D (r i) (Z i)) :
    m.Valid z ∧ m.Direct D z t ∧ a ≤ m.speed D ρ z := by
  have hm : (z, t) ∈ {p : State × ℝ | m.Valid p.1 ∧ m.Direct D p.1 p.2} :=
    (tail.isClosed_direct m D).mem_of_tendsto (hZ.prodMk_nhds tendsto_const_nhds)
      (h.mono fun _ hi => ⟨hi.1, hi.2.1⟩)
  obtain ⟨hz, hd⟩ : m.Valid z ∧ m.Direct D z t := hm
  refine ⟨hz, hd, (tail.le_speed_iff hz hd hρ).mpr ?_⟩
  intro s hs
  have ht := hz.tendsto_X' (D := D) hρ (hd.clear s hs) tendsto_const_nhds hZ hr tendsto_const_nhds
  refine ge_of_tendsto ht ?_
  filter_upwards [h, hr.eventually (lt_mem_nhds hρ)] with i hi hp
  exact (tail.le_speed_iff hi.1 hi.2.1 hp).mp hi.2.2 s hs

end TailSpec
end OAI.MathematicalPhysics.NewtonianGravity.Two.Euler
