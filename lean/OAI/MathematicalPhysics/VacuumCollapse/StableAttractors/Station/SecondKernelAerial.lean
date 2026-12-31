module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondKernelSpeaker
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMeasures
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCore
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.Jump
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorNaturality
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Bridge
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoGeodesicCoordCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinFieldAPI

/-!
# Eulerian reading

[V] I1.1. At retarded probes away from the moving alignment one can read the
metric variation keeping the aligning chart fixed. This avoids carrying
slot contributions explicitly on long arcs. The missing term is Lie (plus
a conformal term invisible at the ray); its rate is a potential derivative.

`Aerial.eulerian` justifies this. We also get leakage bounds for the gauge
argument in [V] J: when the retarded field itself is Lie up to a compact
error, `Aerial.late` approximates the late potential by the reading from
the unstable state alone.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station

set_option autoImplicit false
open scoped Accelerate FastAdditive

noncomputable section

open Cyl Kernel Set Filter Topology ER Veil Aug MeasureTheory Mat

namespace Door

variable {c : Source.Config} {s : Station c}
variable {p : Port} {t : ℝ}

public lemma pastRoute [c.Ready] {R} (h : s.Query R p) (ht : t ≤ p.time) :
    Route s p t :=
  ⟨h.inlet.ne, h.pilot.before h.good (ht.trans_lt (h.pilot.time_gt h.good))⟩

end Door

/-! ## Potentials along null rays -/

namespace Aerial
open scoped Source.Config

/- Ignore conformal part; chart change. -/

lemma raw {g : TenF} {x} (hg : CAt 1 g x) (V : VecF) (e : ScalF) :
    ∃ r : ℝ, ER.tensor (JPhys e g V) x =
      lie V (tensor g) x + r • tensor g x := by
  have h := JPhys_eq_lie (ell := 0) hg contDiffAt_const V
  rw [physical_zero, physical_zero] at h
  refine ⟨∑ i, V x i * (2 * grad4 e x i), ?_⟩
  rw [← h, tensor, tensor, tensor, ← unpack_smul, ← unpack_add]
  have j (q : ScalF) : JPhys q g V x =
      ER.Raw.J (g x) (grad4 g x) (grad4 q x) (V x) (grad4 V x) := rfl
  rw [j, j]
  have grad4_zero : grad4 (0 : ScalF) x = 0 := by funext i; simp [grad4, pd]
  simp only [ER.Raw.J, ER.Raw.physD, grad4_zero, Pi.zero_apply, mul_zero, zero_smul, add_zero,
    smul_add, smul_smul, Finset.sum_add_distrib, ← Finset.sum_smul]
  rw [add_right_comm]

open Door

variable {c : Source.Config} [c.Ready] {s : Station c} {R : ℝ} {p : Port}

local notation "y" => (p.hit s.glass)
local notation "φ" => (s.orbit.phi)

variable (h : s.Query R p)
include h

public lemma lab {t} (ht : t ≤ p.time) :
    φ (y t) ∈ s.orbit.lab univ := ⟨_, h.slab ht, rfl⟩

lemma low_g {t} (ht : t ≤ p.time) : CAt 1 s.orbit.g (φ (y t)) := by
  have := h.good.host.solves.reg.g _ (lab h ht)
  exact this.lower (by budget c [])

lemma strainAt {V} {t} (ht : t ≤ p.time) (hv : CAt 1 V (φ (y t))) (e : ScalF) :
    ∃ r : ℝ, tensor (pullTen φ (JPhys e s.orbit.g V)) (y t) =
      lie (pullVector φ V) s.glass (y t) + r • s.glass (y t) := by
  obtain ⟨r, hr⟩ := raw (low_g h ht) V e
  have hc := h.good.chart_full
  refine ⟨r, ?_⟩
  rw [tensor_pullTen, hr, add_pull, smul_pull,
    ← lie_pull hv (low_g h ht).tensor ((hc.phi_reg _).lower le_top)
      (hc.phi_det le_top _).ne']
  rw [s.glass_align]
  rfl

lemma potential_deriv {V} {t} (ht : t ≤ p.time)
    (hv : CAt 1 V (φ (y t))) (e : ScalF) :
    let F := fun u => p.q s.glass u ⬝ᵥ pullVector φ V (y u)
    CAt 1 F t ∧ HasDerivAt F (rate s.glass (pullTen φ (JPhys e s.orbit.g V)) p t) t := by
  intro F
  have hr := pastRoute h ht
  have hl := hr.leg.flows
  have ht' := hl.good.metric
  have ht'' := ht'.temporal
  have hg := (ht'.of_le (j := 1) (by decide)).metricAt
  have hn := (Ray.lightlike_vel ht'' hl.good.snd_ne).1
  have hc := h.good.chart_full

  have hh := (hl.along (I := univ)).nullAt.toHamAt
  rw [one_mul, id_eq, Ray.tick, Ray.clock_eq ht''] at hh
  have hp := pullVector_reg ((hc.phi_reg _).lower le_top) (hc.phi_det le_top _).ne' hv
  constructor
  · have m : CAt 1 (fun u => (p, u)) t := contDiffAt_const.prodMk contDiffAt_id
    have hy : CAt 1 y t := (hr.hitQ.1.lower le_top).comp t m
    exact CAt.Rules.dot ((hr.hitQ.2.lower le_top).comp t m) (hp.comp t hy)
  -- Hamilton momentum paired with the vector field differentiates
  -- to a multiple of the Lie strain on (v,v); port covector q
  -- is the negative of this momentum.
  have hd := (hh.pair hg hp.diff1).fun_neg
  simp only [← neg_dotProduct] at hd
  obtain ⟨r, he⟩ := strainAt h ht hv e
  let v := Ray.velocity s.glass 0 t (wing s p t)
  change (s.glass (y t)).bil v v = 0 at hn
  rw [rate, Route.vel, he, add_bil, smul_bil, hn, smul_zero, add_zero,
    show ∀ u v : ℝ, -u / (2*v) = -(v⁻¹ * u / 2) by
      intros; simp only [div_eq_mul_inv, mul_inv_rev]; ring]
  exact hasDerivWithinAt_univ.mp hd

/-! ## Integrate from the past end -/

omit [c.Ready] h in
lemma ftc {F r : ℝ → ℝ} {t : ℝ} (hd : ∀ u ≤ t, CAt 1 F u ∧ HasDerivAt F (r u) u)
    (hz : F =ᶠ[atBot] 0) :
    IntegrableOn r (Iic t) ∧ (∫ u in Iic t, r u) = F t := by
  have hc : ContinuousOn r (Iic t) := by
    have hf : ContinuousOn (deriv F) (Iic t) := fun u hu =>
      ((hd u hu).1.derivWithin (m := 0) (by simp)).continuousAt.continuousWithinAt
    exact hf.congr (fun u hu => (hd u hu).2.deriv.symm)
  have hi : IntegrableOn r (Iic t) := by
    apply integrableOn_Iic_iff_integrableAtFilter_atBot.mpr
    refine ⟨?_, hc.locallyIntegrableOn measurableSet_Iic⟩
    obtain ⟨a, ha⟩ := eventually_atBot.1 (hz.and (eventually_le_atBot t))
    refine ⟨Iio a, Iio_mem_atBot a, integrableOn_zero.congr_fun ?_ measurableSet_Iio⟩
    intro u hu
    have e : F =ᶠ[𝓝 u] 0 :=
      (gt_mem_nhds (mem_Iio.mp hu)).mono fun _ h => (ha _ h.le).1
    rw [← (hd _ (ha _ (mem_Iio.mp hu).le).2).2.deriv, e.deriv_eq, deriv_zero]
    rfl
  have hl : Tendsto F atBot (𝓝 0) := tendsto_const_nhds.congr' hz.symm
  exact ⟨hi, by rw [integral_Iic_of_hasDerivAt_of_tendsto' (fun u hu => (hd u hu).2) hi hl,
    sub_zero]⟩

lemma potential {V : VecF} (hv : ∀ t ≤ p.time, CAt 1 V (φ (y t)))
    (hz : ∀ᶠ t in atBot, V (φ (y t)) = 0) :
    Heard s.glass (pullTen φ (JPhys (fun x => -x 0) s.orbit.g V)) p (p.q s.glass p.time ⬝ᵥ V p.1) := by
  have hz' : (fun u => p.q s.glass u ⬝ᵥ pullVector φ V (y u)) =ᶠ[atBot] 0 := by
    filter_upwards [hz] with u hu
    simp [pullVector, hu]
  obtain ⟨hi, he⟩ := ftc (fun t ht => potential_deriv h ht (hv t ht) (fun x => -x 0)) hz'
  refine ⟨hi, ?_⟩
  have hp := h.lobby.phi_germ h.good h.tube_mem
  rw [reading, he, hit_self, pullVector, jac_congr hp, jac_id, Mat.inv_one, one_mv, hp.self_of_nhds]
  rfl

omit [c.Ready] in
lemma far : 0.04 ≤ ‖p.1.tail - focus‖ := by
  rw [norm_sub_rev]
  have ht : ‖p.1.tail‖ ≤ 0.01 :=
    (norm_le_len _).trans (h.inlet.rad.trans h.lobby.small).le
  have hf : ‖focus‖ = 0.25 := by norm_num [focus, X.norm_cons]
  exact le_trans (by linarith only [ht, hf]) (norm_sub_norm_le focus p.1.tail)

/-- The retarded reading agrees with reading the Eulerian variation
(still transported into the aligned coordinates, by the fixed chart). -/
public lemma eulerian {f : TenF} (hf : Retarded c f) :
    Heard s.glass (pullTen φ (s.orbit.ret f).g) p (s.orbit.retReading f p) := by
  let x := s.orbit.ret f
  let V := s.orbit.linPhi x ∘ s.orbit.psi
  have hc := h.good.chart_full
  have hs := h.good.host.solves
  have hx := h.ret hf
  have hv (t) (_ : t ≤ p.time) : CAt 1 V (φ (y t)) := by
    have le : (1 : ℕ∞) ≤ c.W := by budget c []
    exact ((hs.linPhi_reg hx.reg _ (mem_univ _)).lower le).comp _
      ((hc.psi_reg _).lower le_top)
  have hz : ∀ᶠ t in atBot, V (φ (y t)) = 0 := by
    obtain ⟨a, ha⟩ := hf.start
    filter_upwards [eventually_lt_atBot a] with t ht
    have hz0 := (h.dyn.ret_start hf ha).slots (show t ∈ Iic a from ht.le)
    change x.slots (y t 0) = 0 at hz0
    unfold V
    rw [Function.comp_apply, hc.psi_phi, Play.linPhi_eq x (hc.pose_valid _),
      Play.displace, hz0]
    change X.cons 0 (fderiv ℝ (Function.uncurry Source.Pose.fwd) _ 0) = 0
    rw [map_zero, X.cons_zero_zero]

  have hlie := potential h hv hz
  have hpsi : s.orbit.psi p.1 = p.1 := by
    have hp := hc.psi_phi p.1
    rwa [(h.lobby.phi_germ h.good h.tube_mem).self_of_nhds] at hp
  have h0 : V p.1 = 0 := by
    unfold V
    rw [Function.comp_apply, hpsi, hs.linPhi_support x (far h)]
  rw [h0, dotProduct_zero] at hlie
  have hh := hx.heard.sub hlie
  rw [sub_zero] at hh
  apply hh.congr
  intro t ht
  rw [Pi.sub_apply, hs.linPull_eq hx.reg (h.slab ht), pullTen_add, Pi.add_apply]
  exact add_sub_cancel_right _ _

/-! ## Late echoes -/

public lemma grows {n : ℋ ℤ} (hn : Follows n atTop) : Follows (n*s.L) atTop :=
  (tendsto_intCast_atTop_atTop.comp hn).atTop_mul_const h.good.host.stage.pos

public lemma recedes {n : ℋ ℤ} (hn : Follows n atTop)
    {t : ℋ ℝ} {u} (ht : Cv t u) : Follows (t-n*s.L) atBot := by
  simp only [sub_eq_add_neg]
  exact ht.add_atBot (tendsto_neg_atTop_atBot.comp (grows h hn))

/-- The late query rays recede towards the axis on bounded time sets,
so avoid any given compact in the smooth domain. -/
public lemma miss {A : Set Pt} (hA : IsCompact A) (hcl : A ⊆ s.clear) :
    ∀ᶠ z : Port × ℤ in 𝓝 p ×ˢ atTop, ∀ t,
      (z.1.shift (z.2*s.L)).hit s.glass t ∉ A := by
  refine eventually_of_follows fun z hz => Ev.forall_iff.mpr fun t => Ev.not_iff.mpr fun ht => ?_
  obtain ⟨x, hx, hcv⟩ := exists_cv_mem hA ht
  have hc : Cv t (x 0) := hcv.post (continuous_apply 0).continuousAt
  have hz' : Cv (z.1.time, s.aim z.1) (p.time, s.aim p) :=
    Cv.post hz.fst (ContinuousAt.prodMk (by unfold Port.time; fun_prop)
      (pastRoute h le_rfl).aim.continuousAt)
  have hv : Cv (X.tail (z.1.hit s.glass (t-z.2*s.L))) focus :=
    (h.pilot.frost_cv h.good h.fair hz' (recedes h hz.snd hc)).2
  apply clear_nonfocus (hcl hx)
  refine tendsto_nhds_unique (hcv.post X.continuous_tail.continuousAt) (hv.congr_ev ?_)
  evt []
  have e := Port.hit_shift (h.good.glass_periodic.int_mul z.2) z.1 (t-z.2*s.L)
  rw [sub_add_cancel] at e
  rw [e, X.tail_add, X.tail_cons, add_zero]

lemma lie_read {f : TenF} {V : VecF} {A : Set Pt}
    (hf : Retarded c f) (hv : COn 3 V (tube 1))
    (hz : ∃ t, ∀ x ∈ tube 1, x 0 < t → V x = 0)
    (hl : ∀ x ∈ tube 1 \ φ '' A, (s.orbit.ret f).g x = JPhys (fun x => -x 0) s.orbit.g V x)
    (hm : ∀ t, y t ∉ A) :
    s.orbit.retReading f p = p.q s.glass p.time ⬝ᵥ V p.1 := by
  have ht (t) (ht : t ≤ p.time) : φ (y t) ∈ tube 1 :=
    (h.good.chart_full.phi_tube (by norm_num)).mpr (h.slab ht).1
  have hv' (t) (ht' : t ≤ p.time) := (hv _ (ht t ht')).lower (by decide : (1 : ℕ∞) ≤ 3)
  obtain ⟨b, hb⟩ := hz
  have hg := potential h hv' (by
    filter_upwards [eventually_lt_atBot b, eventually_le_atBot p.time] with t hb' ht'
    exact hb _ (ht _ ht') (by rw [Play.phi_time]; exact hb'))
  rw [← (eulerian h hf).eq]
  refine (hg.congr fun t ht' => pull_eval (hl _ ⟨ht _ ht', ?_⟩).symm).eq
  rintro ⟨x, hx, he⟩
  have hx' : x = y t := h.good.chart_full.homeo.injective he
  exact hm t (hx' ▸ hx)

lemma shade_vanish {f : TenF} (hf : Transient c f) :
    Tendsto (fun n => s.shade n p f) atTop (𝓝 0) := by
  refine tendsto_of_follows fun n hn => ?_
  obtain ⟨_, hd, -⟩ := h.good.exists_deck
  obtain ⟨η, he, hη⟩ := hd.fading h.lobby
  obtain ⟨M, hM⟩ := hf.bounded
  obtain ⟨a, b, hs⟩ := hf.during
  have hp : Payable c ordinary false f := ⟨.all hf.toRetarded, M, .const _, .all hM⟩
  exact (hη.low hp a b (.all hs) h n p cv_const).cv_zero
    (Real.tendsto_exp_atBot.comp ((grows h hn).const_mul_atTop_of_neg
      (neg_lt_zero.mpr he)))

/-- For an essentially gauge transient response the unstable readings
match the potential at late ends, up to vanishing error. Proof:
`miss` and the potential formula identify the direct reads with the
potential, and stable decay makes this identification asymptotically
valid after unstable projection as well. -/
public theorem late {f : TenF} {V : VecF} {A : Set Pt}
    (hf : Transient c f) (hv : COn 3 V (tube 1))
    (hz : ∃ t, ∀ x ∈ tube 1, x 0 < t → V x = 0)
    (hA : IsCompact A) (hcl : A ⊆ s.clear)
    (hl : ∀ x ∈ tube 1 \ φ '' A, (s.orbit.ret f).g x = JPhys (fun x => -x 0) s.orbit.g V x) :
    Tendsto (fun n : ℕ =>
      s.C p ((s.orbit.act ^ n) (s.orbit.retU f)) -
        (p.q s.glass p.time ⬝ᵥ V (p.shift (n*s.L)).1)) atTop (𝓝 0) := by
  have ht := (shade_vanish h hf).neg
  rw [neg_zero] at ht
  apply (ht.comp tendsto_natCast_atTop_atTop).congr'
  have hz' : Tendsto (fun n : ℕ => (p, (n : ℤ))) atTop (𝓝 p ×ˢ atTop) :=
    tendsto_const_nhds.prodMk tendsto_natCast_atTop_atTop
  filter_upwards [hz'.eventually (miss h hA hcl)] with n hn
  simp only [Function.comp_apply, shade, neg_sub, h.C_echo,
    lie_read (h.echo n) hf.toRetarded hv hz hl hn, Port.shift_time,
    Port.q_shift (h.good.glass_periodic.int_mul n), zpow_natCast]
  simp only [Int.cast_natCast]

end Aerial

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station
