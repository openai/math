module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.IntrinsicEjection
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalRInfinityLands
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.IntrinsicRigidity
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoGeodesicBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoHomothetyST
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoSTRegular
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalDiamond

/-!
# Intrinsic recovery for Paper V, Theorem A

We recover the null emitter through sharp minimization of the diamond growth exponent,
then the curvature profile by periodicity; this works in any sufficiently regular
Ricci-flat representative (see `Rigidity`).

The geometric key to sharpness here is the lower clock bound with strict rate gap away
from the terminal null emitter (see `Ejection`). For this we use a model with a redshift
gap (see `Gap`) and use the original deployment argument.

Thus the assembly:
* `sharp`: identify the exponent and the terminal ray in the actual spacetime.
* `Sharp.intrinsic`: recover in any such representative. Sharpness and signal (reading the
  profile) both transport under homothety, and together give the required certificate.
* `Global.Result` deploys to get the basins.

Compare Paper V's theorem “Intrinsic curvature profile”. Here we don't need a numerical
gap size or a lower-limit version.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST

set_option autoImplicit false
noncomputable section

open Set Filter Topology

open Global

variable {S T : ST} {b : ℝ} {x : ℝ → S}

/-! ## The sharp minimum -/

/-- Diamond recognition of the exponent and terminal ray. -/
@[expose] public def Sharp (S : ST) (ν b : ℝ) (x : ℝ → S) : Prop :=
  S.W = ν ∧ S.Minimizer b x ∧ ∀ b' y, S.Minimizer b' y → S.SameEnd b x b' y

theorem DiamondBound.mono {d d' : ℝ} (h : S.DiamondBound b x d) (hl : d ≤ d') :
    S.DiamondBound b x d' := by
  intro p hp
  obtain ⟨C, hC⟩ := h p hp
  refine ⟨max C 0, ?_⟩
  filter_upwards [Ioo_mem_nhdsLT (sub_lt_self b zero_lt_one), hC] with t ht h
  intro z hz hpz hzx
  have pos := sub_pos.mpr ht.2
  have pow := Real.rpow_le_rpow_of_exponent_ge pos (sub_lt_comm.mp ht.1).le (neg_le_neg hl)
  exact (h z hz hpz hzx).trans
    (mul_le_mul (le_max_left ..) pow (Real.rpow_nonneg pos.le _) (le_max_right ..))

/-- Lower bounds on all rays, upper bound on the emitter, rigidity of sharp powers. -/
public theorem sharp {J : ℕ} {base : Set S} {P : CollapsePatch S} {es : Emitters S}
    {c lo κ : ℝ} (stage : S.Stage base 0 J) (hc : 0 < c) (hk : κ < 2)
    (roots : P.Rooted base) (echoes : P.Echoes base es c lo κ)
    (eject : P.Ejection es c κ)
    (toTip : ∀ a b x v, S.SingularRay a b x v → P.ToTip x (Ioo a b)) :
    S.Sharp (exponent κ) es.ray.life es.ray.x := by
  obtain ⟨ray, power⟩ := emitter_bound (stage.regular.of_le (by decide))
    stage.open_ stage.sc stage.cauchy hc.le hk roots echoes
  -- No smaller power can work on any singular ray.
  have least : IsLeast S.diamondPowers (exponent κ) := by
    refine ⟨⟨(exponent_pos hk).le, _, _, _, _, ray, power⟩, ?_⟩
    rintro d ⟨-, _, _, _, _, h, bound⟩
    obtain ⟨r, hr, -, clock⟩ := eject h (toTip _ _ _ _ h)
    exact (exponent_mono hr.2 hr.1).trans (clock_bound roots echoes bound hr.2 clock)
  have hw : S.W = exponent κ := least.csInf_eq
  refine ⟨hw, ⟨⟨_, _, ray⟩, fun d hd => power.mono (hw ▸ hd.le)⟩, ?_⟩
  -- On a minimizing ray, the rate r in the clock lower bound can thus be no greater than κ:
  -- test against its power bounds at all exponents strictly larger than W.
  rintro b y ⟨⟨_, _, h⟩, bounds⟩
  obtain ⟨r, hr, same, clock⟩ := eject h (toTip _ _ _ _ h)
  rw [hw] at bounds
  have le : exponent r ≤ exponent κ := le_of_forall_gt_imp_ge_of_dense fun d hd =>
    clock_bound roots echoes (bounds d hd) hr.2 clock
  exact same (le_antisymm (le_of_not_gt fun h => le.not_gt (exponent_strictMono hr.2 h)) hr.1)

theorem Minimizer.late (m : S.Minimizer b x) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), x (b - ρ) ∈ S.pts := by
  obtain ⟨_, _, ray⟩ := m.ray
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr ray.order)] with ρ hρ
  exact ray.geodesic.maps ⟨lt_sub_comm.mp hρ.2, sub_lt_self b hρ.1⟩

variable {f : S → T} {r : ℝ}

theorem Minimizer.map (m : S.Minimizer b x)
    (hf : S.Homothety T r f) (hs : S.Regular 2) (ht : T.Regular 2) :
    T.Minimizer b (f ∘ x) := by
  obtain ⟨_, _, ray⟩ := m.ray
  obtain ⟨ray', bound⟩ := hf.map_ray hs ht ray
  exact ⟨⟨_, ray'⟩, fun d hd => bound d (m.bound d ((hf.W_eq hs ht).symm ▸ hd))⟩

theorem Sharp.map {ν : ℝ} (h : S.Sharp ν b x)
    (hf : S.Homothety T r f) (hs : S.Regular 2) (ht : T.Regular 2) :
    T.Sharp ν b (f ∘ x) := by
  obtain ⟨hw, m, unique⟩ := h
  refine ⟨(hf.W_eq hs ht).symm.trans hw, m.map hf hs ht, ?_⟩
  -- Uniqueness: map any minimizing ray back to S.
  intro b' y m'
  have : Nonempty (S.scale r) := ⟨x 0⟩
  have inv := hf.inverse (hs.of_le (by decide)) (ht.of_le (by decide))
    hf.emb.emb.inj.leftInvOn_invFunOn
  obtain ⟨c, hc, e⟩ := unique _ _ (m'.map inv ht hs)
  refine ⟨c, hc, ?_⟩
  filter_upwards [e, eventually_nhdsGT_zero_mul_left hc m'.late] with ρ e hy
  exact (congrArg f e).trans (hf.onto.rightInvOn_invFunOn hy)

/-! ## Reading the profile -/

theorem period_zero {F : ℝ → ℝ} {p : ℝ} (hp : 0 < p) (hF : Function.Periodic F p)
    (hl : Tendsto F atBot (𝓝 0)) (t : ℝ) : F t = 0 := by
  by_contra h
  obtain ⟨b, hb⟩ := eventually_atBot.mp (hl.eventually_ne (Ne.symm h))
  obtain ⟨y, hy, eq⟩ := hF.exists_mem_Ico hp t (b - p)
  rw [sub_add_cancel] at hy
  exact hb y hy.2.le eq.symm

/-- Uniqueness of periodic profile functions, even without prescribing a period. -/
theorem Reads.unique {F G : ℝ → ℝ} (u : S.Reads b x F) (v : S.Reads b x G) : F = G := by
  have h : Tendsto (fun t => F t - G t) atBot (𝓝 0) := by
    simpa only [Function.comp_def, sub_sub_sub_cancel_left, Real.log_exp, sub_self] using
      (v.limit.sub u.limit).comp Real.tendsto_exp_atBot_nhdsGT
  obtain ⟨p, hp, hF⟩ := u.periodic
  obtain ⟨q, hq, hG⟩ := v.periodic
  -- Compare with a translate by G's period; F must share this period.
  have hdiff : Tendsto (fun t => F (t + q) - F t) atBot (𝓝 0) := by
    simpa only [Function.comp_def, id_eq, hG _, sub_sub_sub_cancel_right, sub_self] using
      (h.comp (tendsto_atBot_add_const_right _ q tendsto_id)).sub h
  have hfq : Function.Periodic F q :=
    fun t => sub_eq_zero.mp (period_zero hp ((hF.add_const q).sub hF) hdiff t)
  exact funext fun t => sub_eq_zero.mp (period_zero hq (hfq.sub hG) h t)

/-- The observed scaled curvature matches the record, up to the ambiguity. -/
def Signal (S : ST) (R : Record) (b : ℝ) (x : ℝ → S) : Prop :=
  ∃ A > (0 : ℝ), ∃ B : ℝ,
    Tendsto (fun ρ => ρ ^ R.ν * S.kretsch (x (b - ρ)) - A * R.F (Real.log ρ + B))
      (𝓝[>] 0) (𝓝 0)

variable {R : Record}

theorem Signal.of_fits {es : Emitters S} (h : R.Fits es) :
    S.Signal R es.ray.life es.ray.x := by
  obtain ⟨A, hA, B, ε, hε, C, bound⟩ := h _ (mem_insert _ _)
  refine ⟨A, hA, B, squeeze_zero_norm' bound ?_⟩
  have ht := Real.continuousAt_rpow_const 0 ε (.inr hε.le)
  simpa only [Real.zero_rpow hε.ne', mul_zero] using
    (ht.continuousWithinAt (s := Ioi 0)).tendsto.const_mul C

theorem Signal.map (h : S.Signal R b x) (m : S.Minimizer b x)
    (hf : S.Homothety T r f) (hs : S.Regular 2) (ht : T.Regular 2) :
    T.Signal R b (f ∘ x) := by
  obtain ⟨A, hA, B, hl⟩ := h
  refine ⟨r⁻¹ ^ 4 * A, mul_pos (pow_pos (inv_pos.mpr hf.pos) _) hA, B, ?_⟩
  have lt := hl.const_mul (r⁻¹ ^ 4)
  rw [mul_zero] at lt
  apply lt.congr'
  filter_upwards [m.late] with ρ hρ
  rw [Function.comp_apply, hf.kretsch_eq hs ht hρ, mul_sub, mul_left_comm, mul_assoc]

theorem Signal.same {b' : ℝ} {y : ℝ → S} (h : S.Signal R b x)
    (he : S.SameEnd b x b' y) : S.Signal R b' y := by
  obtain ⟨A, hA, B, hl⟩ := h
  obtain ⟨c, hc, eq⟩ := he
  refine ⟨c ^ R.ν * A, mul_pos (Real.rpow_pos_of_pos hc _) hA, B - Real.log c, ?_⟩
  -- Test in the variable c * ρ.
  have hm := map_comap_of_surjective (mul_left_surjective₀ hc.ne') (𝓝[>] 0)
  rw [comap_mulLeft_nhdsGT_zero hc] at hm
  rw [← hm, tendsto_map'_iff]
  have lt := hl.const_mul (c ^ R.ν)
  rw [mul_zero] at lt
  apply lt.congr'
  filter_upwards [self_mem_nhdsWithin, eq] with ρ (hρ : 0 < ρ) e
  rw [e, Function.comp_apply, Real.mul_rpow hc.le hρ.le, Real.log_mul hc.ne' hρ.ne',
    add_comm (Real.log c), add_assoc, add_sub_cancel, mul_sub, mul_assoc, mul_assoc]

theorem Sharp.certificate (h : S.Sharp R.ν b x)
    (signal : S.Signal R b x) (good : R.Good) : S.Certificate R b x := by
  obtain ⟨hw, m, unique⟩ := h
  refine ⟨hw, m, unique, ?_⟩
  intro b' y m'
  obtain ⟨A, hA, B, hl⟩ := signal.same (unique _ _ m')
  have read : S.Reads b' y (fun t => A * R.F (t + B)) := by
    obtain ⟨p, hp, hF⟩ := good.periodic
    refine ⟨continuous_const.mul (good.smooth.continuous.comp
      (continuous_id.add continuous_const)), ⟨p, hp, (hF.add_const B).comp (A * ·)⟩, ?_⟩
    rwa [hw]
  exact ⟨⟨_, read⟩, fun H h => ⟨A, hA, B, congrFun (h.unique read)⟩⟩

public theorem Minimizer.nonzero (m : S.Minimizer b x) : ∃ p ∈ S.pts, S.kretsch p ≠ 0 := by
  obtain ⟨_, _, ray⟩ := m.ray
  obtain ⟨_, hk, h⟩ := ((ray.curvature 0).and_eventually
    (eventually_mem_set.mpr (Ioo_mem_nhdsLT ray.order))).exists
  exact ⟨_, ray.geodesic.maps h, abs_pos.mp hk⟩

/-- Sharp diamond recognition plus a profile on the emitter gives intrinsic recovery. -/
public theorem Sharp.intrinsic {es : Emitters S} {J : ℕ} {base : Set S}
    (h : S.Sharp R.ν es.ray.life es.ray.x)
    (stage : S.Stage base 0 J) (good : R.Good) (fit : R.Fits es) :
    S.Intrinsic R es.ray := by
  have signal := Signal.of_fits fit
  refine ⟨h.certificate signal good, ?_⟩
  intro T reg ho vac f conf
  have hs : S.Regular 2 := stage.regular.of_le (by decide)
  have ht : T.Regular 2 := reg.of_le (by decide)
  obtain ⟨_, hf⟩ := conf.homothety hs stage.open_ stage.vac ht ho vac
    stage.connected.isPreconnected h.2.1.nonzero
  exact ⟨⟨_, hf⟩, (h.map hf hs ht).certificate (signal.map h.2.1 hf hs ht) good⟩

public theorem Minimizer.nonempty (m : S.Minimizer b x) : S.diamondPowers.Nonempty := by
  obtain ⟨d, hd⟩ := exists_gt (max S.W 0)
  obtain ⟨hw, hp⟩ := max_lt_iff.mp hd
  obtain ⟨_, _, ray⟩ := m.ray
  exact ⟨d, hp.le, _, _, _, _, ray, m.bound d hw⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST
