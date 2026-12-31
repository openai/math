module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabPBBarrier
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Therm
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabAlmanacBenchLAS
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gear.Zephyr
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha

open scoped Names

open_stabilization_methods

/-!
# Stability and inversion for the auxiliary equations

With transport rates from damping and frequency control, and the
no-past-wave condition, we can use the linear stability theory
for robust stability. We get smooth inversion by high-norm
stability and a time bootstrap. All this via the machines,
hence the importance (as in `Barrier`) of
passing between machine and raw equations in the chamber.

In E the inversion here uses a slightly larger homogeneous-inflow
region than in the definition of stability; the auxiliary estimates
work just as well there.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix SmoothBranching.FilterAll SmoothBranching.Ultra.UPar
open SmoothBranching SmoothBranching.Ha

open Set Branching.EAlg SmoothBranching.EAlg Branching.Micro SmoothBranching.Micro Branching.Ground SmoothBranching.Ground Branching.Ultra SmoothBranching.Ultra
open scoped ContDiff

open scoped Matrix Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "G" => Ten ℝ
local notation "X" => Vec ℝ

namespace PB
open SmoothBranching.Extensions

variable {s : Scene} {u : Ground G} {γ : ℕ}
  {K Z : Set (V 3)} {c : Shop} {P r : ℝ}
  {θ : Turf} {k : ℕ∞} {n : ℕ}

structure Mild (θ : Turf) (s : Scene) (u : Ground G) (P : ℝ) (K : Set (V 3)) : Prop where
  valid : θ.Valid
  damped : s.Damped P u K
  zephyr : ∃ ν < (1.1 : ℝ) / θ.S, Gear.Zephyr P ν (met u) K

theorem Mild.one (h : Mild θ s u P K) : 1 ≤ P :=
  let ⟨_, _, hz⟩ := h.zephyr
  hz.one

/-! ## At one level -/

variable {I : Type} [Fintype I]

structure Powerful [DecidableEq I] (l : Machine I) (c : Shop)
    (P r s α : ℝ) : Prop where
  est : l.Established P r
  post : l.Post c P r
  low : 22 ≤ s
  high : s ≤ r + 1
  cold : l.Cold c P s α
  zero : l.Zero c P s α

namespace Powerful

variable [DecidableEq I] {l : Machine I} {m α : ℝ}
  [StabilityAPI] (h : Powerful l c P r m α)
include h

theorem grid [He.RenewalAPI] : ∃ β < α, ∃ C, l.Grid c P m univ β C :=
  h.post.grid h.low h.high h.cold h.zero

theorem near [LabelAPI] [BenchLAS] {l' : Hy (Machine I)}
    (hl : l.Similar r l') (hf : Ev (l'.Fit c)) :
    Machine.Brisk l' c P m univ α :=
  StabilityAPI.high h.post h.low h.high h.cold h.zero
    (hl.upper h.est (hf.mono Machine.Fit.erase) h.high)
    (h.post.ready.shop.halo h.post.periodic_shop)
    (hl.ready h.est hf)

end Powerful

/-! ## High-norm inversion

First solve in bounded waves of high phase norm, by grid stability.
Then boot temporal regularity (for this we work with machines
whose LC and senders have the appropriate number of time derivatives).
-/

structure Heat (l : Machine I) (n : ℕ) : Prop where
  lc : (Tri (n - 2) (n - 50) univ).mem l.lc
  sender (i : ℕ) : i < l.delay.count → (Tri (n - 2) (n - 50) univ).mem (l.delay.sender i)

theorem Powerful.invert [StabilityAPI] [He.RenewalAPI] [GridAPI] [RegAPI] [ThermAPI]
    [DecidableEq I] {l : Machine I} (h : Powerful l c P r n (-4))
    (hh : Heat l n) (hn : 500 ≤ n)
    {f : Ground (I → ℝ)} (hf : Cloak n f) (hs : ∀ t, c.Safe t (f t)) :
    ∃ w, l.Sol c n univ f w ∧ Cloak (n-200) w ∧
      ∀ T, (∀ t ≤ T, f t = 0) → ∀ t ≤ T, w t = 0 := by
  obtain ⟨_, hβ, _, hg⟩ := h.grid
  have hlo : (20 : ℝ) ≤ n := by exact_mod_cast show 20 ≤ n by omega
  have hneg := hβ.trans (by norm_num : (-4 : ℝ) < 0)
  obtain ⟨_, ht⟩ := (hf.of_le (by omega)).tri (n := n-1)
  rw [Nat.cast_sub (by omega), Nat.cast_one] at ht
  have force : (c.force n univ).mem f :=
    ⟨_, fun t _ => hs t,
      continuousOn_pi.mpr fun x t _ =>
        (hf.cls.time (mem_univ t) x).continuousAt.continuousWithinAt, Tri_ws_zero ht⟩
  obtain ⟨w, hw⟩ := hg.exists_sol hneg hlo force
  refine ⟨w, hw, Cloak.of_tri
    (ThermAPI.boot .univ h.post.ready.window_univ ?_ ?_
      h.post.ready h.post.bare.1 h.post.bare.2 hw hh.lc hh.sender
      ⟨_, Tri_of_le ht (by linarith) (by omega)⟩) ?_ ?_, ?_⟩
  all_goals try exact_mod_cast (by omega)
  intro T he t ht
  refine hg.zero_past hneg ?_ (mem_Iic.mpr ht)
  rw [max_eq_left hlo]
  exact (hw.mono (subset_univ _)).congr_force fun τ hτ x _ => congrFun (he τ hτ) x

namespace Boreas

private theorem aux_tri [RegAPI] {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {u : Ground E} {k : ℕ} (h : Track P k u u) (hk : n+1 ≤ k) :
    (Tri (n-2) (n-50) univ).mem u :=
  let ⟨_, hi⟩ := h.iso
  let ⟨_, _, e⟩ := Iso_tri (E := E) n
  ⟨_, Tri_of_le (e (Iso_of_le hi hk) h.per) (by linarith) (by omega)⟩

variable [ClipAPI] [RegAPI] [LabelAPI]

theorem heat (h : Boreas s γ u K c P r) (a : Aux)
    (hn : (n : ℝ) ≤ r) : Heat (s.auxMach γ a u) n := by
  obtain ⟨k, hl, hk⟩ := h.label
  have hn' : n+1 ≤ k := by exact_mod_cast show (n : ℝ) + 1 ≤ k by linarith
  have f := Forecast.refl hl
  exact ⟨aux_tri ((f.weather γ).lc a) hn', fun i _ => aux_tri ((f.weather γ).sender a i) hn'⟩

variable [RunAPI] [StabilityAPI] [Gear.TurnAPI] [ThermostatAPI] [Gear.ThermalLaw]

theorem powerful (h : Boreas s γ u K c P r) (a : Aux)
    (hm : Mild θ s u P K) (ha : s.Armored u K c)
    {m : ℝ} (hl : 32 ≤ m) (hu : m ≤ θ.S) (hn : m ≤ r + 1) :
    Powerful (s.auxMach γ a u) c P r m (-4) := by
  obtain ⟨_, hν, hz⟩ := hm.zephyr
  exact ⟨h.est a, h.post a, by linarith, hn,
    h.cold a hm.valid hm.damped hν hz ⟨by linarith, by linarith⟩,
    ((h.post a).zero_iff (by linarith) hn).mpr ((h.armored_iff.mp ha a).of_le hl)⟩

theorem powerful32 (h : Boreas s γ u K c P r) (a : Aux)
    (hm : Mild θ s u P K) (ha : s.Armored u K c) :
    Powerful (s.auxMach γ a u) c P r 32 (-4) :=
  h.powerful a hm ha le_rfl (by upar at hm.valid.tower)
    (le_trans (show (32 : ℝ) ≤ Machine.threshold by norm_num [Machine.threshold])
      (h.level.trans (le_add_of_nonneg_right zero_le_one)))

end Boreas

private theorem exists_level (hk : 1000000 ≤ k) (hn : (n : ℕ∞) + 3000 ≤ k) :
    ∃ r : ℝ, n ≤ r ∧ Gap k r := by
  by_cases h : n ≤ 250000
  · exact ⟨_, by exact_mod_cast h, gap_250 hk⟩
  refine ⟨n, le_rfl, le_trans (by norm_num [Machine.threshold])
    (show (250000 : ℝ) ≤ n by exact_mod_cast (not_le.mp h).le),
    max 300000 (n+1), le_max_left .., by exact_mod_cast le_max_right 300000 (n+1), ?_⟩
  rcases max_choice 300000 (n+1) with hg|hg <;> rw [hg]
  · exact le_trans (by norm_num) hk
  · exact le_trans (by push_cast; rw [add_assoc]; gcongr; norm_num) hn

section Lease
variable [ClipAPI] [RegAPI] [LabelAPI] [RunAPI]
  [StabilityAPI] [Gear.TurnAPI] [ThermostatAPI] [Gear.ThermalLaw]
  [He.RenewalAPI] [GridAPI] [ThermAPI] [ParaPhysAPI]

theorem Station.lease (h : Station s u k P)
    (hk : 1000000 ≤ k) (hm : Mild θ s u P K) (hh : Harbor s γ u K c)
    (hx : Mask c K Z) (hz : Z ⊆ closure (c.inner 0))
    (ha : s.Armored u K c) :
    s.Lease θ u K Z k where
  zero a w hw hi hz he :=
    (h.boreas hm.one hh (gap_250 hk)).zero_on hx ha a
      (fun _ _ => hw.cd.contDiffAt.of_le (by decide)) ⟨w, ⟨hw, hi⟩, fun _ _ => rfl⟩ hz he
  solve a n hl hn hu f hf hi hv := by
    obtain ⟨_, hr, hg⟩ := exists_level hk hn
    have b := h.boreas hm.one hh hg
    have p := b.powerful a hm ha (m := n)
      (by exact_mod_cast show 32 ≤ n by omega)
      (by exact_mod_cast hu) (hr.trans (le_add_of_nonneg_right zero_le_one))
    obtain ⟨g, hg, hs, he, hret⟩ := hx.apply (n := n) ⟨hf, hi⟩ hv
    obtain ⟨w, hw, hd, hret'⟩ := p.invert (b.heat a hr) hl hg hs
    refine ⟨w, hd.profile, hd.iso, ?_, ?_, fun ⟨T, hT⟩ =>
      ⟨T, hret' T (fun t ht => hret t (hT t ht))⟩⟩
    · intro t x hx
      have hj := hh.toStatic.jets_zero .univ hw.smooth
        (fun t ht => (hw.fits t ht).1.2) (mem_univ t) (hz hx)
      exact congrArg (fun v => v.1.1) hj
    · intro t x hx
      rw [← hh.ready.windRaw hh.sensors a w t hx]
      rw [(b.service a).eq_closure p.post.ready.window_univ hw.smooth hw.eqn (mem_univ t)
        (hg.cls.space (mem_univ t)).continuous (hh.subset hx)]
      rw [← uncurry_tx g, ← he (by simpa [tube]), uncurry_tx]

end Lease

variable {i e : Setup} {ξ : Slots ℝ}

theorem mildI (ha : ArmorI θ i u P) (hθ : θ.Valid) : Mild θ i.shrink u P ki :=
  ⟨hθ, ha.damped, ha.zephyr⟩

theorem mildE (ha : ArmorE θ e ξ r u P) (hθ : θ.Valid) :
    Mild θ (e.expand ξ) u P (ke r) :=
  let ⟨_, hν, hz⟩ := ha.guard.zephyr
  ⟨hθ, ha.guard.damped, _, hν.trans_le
    (div_le_div_of_nonneg_right (by norm_num) (by positivity)), hz⟩

private theorem armorE_full (ha : ArmorE θ e ξ r u P) :
    (e.expand ξ).Armored u (ke r) (inlet 0.133) := by
  intro a w hw hf
  refine ha.stable a w hw (fun t ht => ?_)
  obtain ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩ := hf t ht
  have hm := ballE_mono (show (0.130 : ℝ) ≤ 0.133 by norm_num)
  exact ⟨⟨h₁, fun x hx => h₂ x (hm hx)⟩, h₃, fun x hx => h₄ x (hm hx)⟩

/-! ## Isotropic perturbations -/

open _root_.Filter Topology

theorem Track.tends {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {u : Ground E} {v : Hy (Ground E)} (h : Track P (n+1) u v) (z : V 4) :
    TendsCAt n uf (fun j => (@v j).uncurry) u.uncurry z := by
  obtain ⟨_, hi⟩ := h.iso
  have hc := (Iso_class hi isOpen_univ).at (mem_univ (z 0))
  obtain ⟨d, hd, hr⟩ := h.close
  have hn : Near (𝓝 0) d :=
    near_zero_iff.mpr (little_one_iff.mp (Budget.little_base.mp hr))
  have hs : TendsCAt n uf (fun j x => (@v j).uncurry x - u.uncurry x) (fun _ => 0) z := by
    refine ⟨contDiffAt_const, fun he _ => (tendsto_fst.eventually hd).mono fun y hy =>
      ((Iso_class hy isOpen_univ).at (mem_univ (y.2 0))).of_le he, fun m hm => ?_⟩
    rw [iteratedFDeriv_fun_zero]
    exact squeeze_zero_norm' ((tendsto_fst.eventually hd).mono fun y hy =>
      (iteratedFDeriv_le_jnorm (by exact_mod_cast hm)).trans
        (Iso_jnorm hy isOpen_univ (mem_univ (y.2 0)))) (hn.tendsto.comp tendsto_fst)
  simpa using hs.add hc.tendsCAt

private theorem bich_regular {z : V 4} (h : ContDiffAt ℝ 2 u.uncurry z)
    (hg : Reduced.Good (u.uncurry z)) : Bichar.Regular (met u) z :=
  ⟨Reduced.decode_cd h,
    (h.continuousAt.eventually (Reduced.isOpen_good.mem_nhds hg)).mono fun _ g =>
      (Reduced.sliced_decode _).mpr g⟩

theorem met_periodic_pb (hp : Function.Periodic u P) :
    Function.Periodic (met u) (tx P 0) := by
  intro z
  simp [met, uncurry, sp_add, hp _]

variable {v : Hy (Ground G)}

theorem Track.zephyr [Gear.ZephyrAPI] (h : Track P 4 u v)
    (hg : ∀ z ∈ tube K, Reduced.Good (u.uncurry z)) (hp : Ev (Function.Periodic v P))
    {ν ν' : ℝ} (hz : Gear.Zephyr P ν (met u) K) (hn : 0 < ν') (hlt : ν < ν') :
    Ev (Gear.Zephyr P ν' (met v) K) := by
  have ht (z : V 4) : TendsCAt 2 uf (fun j => (@v j).uncurry) u.uncurry z :=
    (h.of_le (by decide)).tends (n := 2) z
  have hm (z : V 4) : TendsCAt 2 uf (fun j => met (@v j)) (met u) z :=
    (h.comp (f := Reduced.decode)
      (contDiff_iff_contDiffAt.mpr fun _ => Reduced.decode_cd contDiffAt_id)).tends (n := 2) z
  have hc : Continuous u.uncurry :=
    continuous_iff_continuousAt.mpr fun z => (ht z).contDiffAt.continuousAt
  refine hz.persists (U := {z | Reduced.Good (u.uncurry z)})
    (fun _ h => hg _ h) ?_ (fun z _ => (hm z).of_le (by decide))
    (hp.mono met_periodic_pb) hn hlt
  refine ⟨Reduced.isOpen_good.preimage hc,
    fun z g => bich_regular (ht z).contDiffAt g, fun z g => ?_,
    fun z _ => (hm z).of_le (by decide)⟩
  filter_upwards [(ht z).eventually_contDiffAt le_rfl (by decide),
    (ht z).tendsto.eventually (Reduced.isOpen_good.mem_nhds g)]
    with y hy gy using bich_regular hy gy

theorem feeling_iso {E : Type} [NormedAddCommGroup E]
    {u : Ground E} {v : Hy (Ground E)}
    (h : v - u ≺₀g[Iso n univ] 1) :
    Feeling u v K :=
  fun t x _ => Budget.little_base.mp (gbound_ofNorm_iff.mp
    (h.map (.of_forall fun _ g => Iso_eval g (mem_univ t) x)))

theorem Station.ready_ev [ThermostatAPI] (h : Station s u k P)
    (hc : IsCompact K) (hr : Ready γ K u)
    (hv : v - u ≺₀g[Iso n univ] 1) :
    Ev (Ready γ K v) :=
  ThermostatAPI.ready hc h.profile.cd.continuous h.period.setup.pos h.periodic hr
    (feeling_iso hv)

variable {s' : Hy Scene}

set_option synthInstance.maxSize 2048 in
private theorem resemble
    (hs : Ev (Shape n s'))
    (hp : Ev (s'.paint = s.paint))
    (ha : s.setup.Approx n s'.setup)
    (hx : s'.xi - s.xi ≺₀g[slotsGauge] 1) :
    s.Resemble n s' := by
  have hb := Gauge.pi_valid (fun _ : ℤ => Gauge.ofNorm_valid (E := ℝ))
  refine ⟨hs, ha.keys,
    (EvValid.prod_iff Wiring.iso_ev
      (Ev.of_forall (Iso_valid.prod (hb.prod slotsGauge_valid)))).mpr
      ⟨ha.wires, (EvValid.prod_iff Iso_evValid (Ev.of_forall (hb.prod slotsGauge_valid))).mpr
        ⟨?_, (EvValid.prod_iff (Ev.of_forall hb) Wiring.slots_ev).mpr ⟨?_, hx⟩⟩⟩⟩
  · refine Iso_evValid.zero.congr (hp.mono fun h => ?_)
    change 0 = s'.paint.wires - s.paint.wires
    rw [h, sub_self]
  · refine hb.evValid.zero.congr (hp.mono fun h => ?_)
    change 0 = s'.paint.bias - s.paint.bias
    rw [h, sub_self]

/-! ## Persistence -/

theorem Harbor.ev_fit {a : Aux} {l : Machine Ix}
    (he : l.Established P r)
    (h : Ev (Harbor s' γ v K c))
    (hs : l.Similar r (s'.auxMach γ a v)) :
    Ev ((s'.auxMach γ a v).Fit c) := by
  have hp : Ev (∀ i ∈ Iio l.delay.count, ((s'.auxMach γ a v).delay.sender i).Per univ) :=
    (finite_Iio _).eventually_all.mpr
      fun i hi => (hs.sender_bound he i hi).mem.mono Cake_mem_per
  exact filter_all _i => (¡h).fit a ((¡(hs.count)).symm ▸ ¡hp)

variable [ClipAPI] [RegAPI] [LabelAPI] [RunAPI] [StabilityAPI] [BenchLAS]
  [Gear.TurnAPI] [ThermostatAPI] [Gear.ThermalLaw]

theorem Boreas.robust (h : Boreas s γ u K c P r)
    (hm : Mild θ s u P K) (ha : s.Armored u K c)
    (hh : Ev (Harbor s' γ v K c))
    {a : Aux} (hs : (s.auxMach γ a u).Similar r (s'.auxMach γ a v)) :
    Ev (Service (s'.auxMach γ a v) c r) ∧
      Machine.Brisk (s'.auxMach γ a v) c P 32 univ (-4) :=
  have hf := Harbor.ev_fit (h.est a) hh hs
  ⟨Service.of_similar (h.est a) hs hf, (h.powerful32 a hm ha).near hs hf⟩

variable [GridAPI]

theorem Boreas.persist (h : Boreas s γ u K c P r)
    (hm : Mild θ s u P K) (ha : s.Armored u K c)
    (hh : Ev (Harbor s' γ v K c))
    (hs : ∀ a, (s.auxMach γ a u).Similar r (s'.auxMach γ a v)) :
    Ev (s'.Armored v K c) := by
  have hr (a) := h.robust hm ha hh (hs a)
  have hz (a) := (hr a).2.noTrail (by norm_num : (20:ℝ) ≤ 32) le_rfl
  filter_upwards [hh, (hr .c).1, (hr .x).1, hz .c, hz .x] with _ hh hc hx hz hz'
  exact (hh.armored_iff (by rintro (_|_) <;> assumption) (r := r)).mpr
    (by rintro (_|_) <;> assumption)

theorem Station.persist (h : Station s u 1000000 P)
    (hm : Mild θ s u P K) (hh : Harbor s γ u K c) (ha : s.Armored u K c)
    (he : Ev (Station s' v 1000000 P))
    (hg : Ev (Harbor s' γ v K c))
    (hv : v - u ≺₀g[Iso 1000000 univ] 1)
    (hp : Ev (s'.paint = s.paint))
    (hc : s.setup.Approx 1000000 s'.setup)
    (hx : s'.xi - s.xi ≺₀g[slotsGauge] 1) :
    Ev (s'.Armored v K c) ∧ Ev (s'.Damped P v K) := by
  have b := h.boreas hm.one hh (gap_250 le_rfl)
  have f : Forecast P 999998 s u s' v :=
    ⟨h.label hm.one (by norm_num) le_rfl,
      resemble (he.mono fun g => g.shape) hp hc hx,
      hv, he.mono fun g _ _ => g.profile.per _⟩
  have hp' := f.track_pair γ
  refine ⟨b.persist hm ha hg (fun a => (f.weather γ).similar a (by norm_num)),
    (b.season hh.compact).damped hm.damped ?_ (feeling_iso hv)
      (Or.inl (feeling_iso hp'.snd.close))⟩
  exact feeling_iso (hp'.fst.close.congr (hg.mono fun g =>
    congrArg₂ (· - ·) (ClipAPI.match_ready g.ready g.sensors).env
      (ClipAPI.match_ready hh.ready hh.sensors).env))

end PB
open PB

variable [ClipAPI] [RegAPI] [LabelAPI] [RunAPI] [StabilityAPI] [BenchLAS]
  [Gear.TurnAPI] [ThermostatAPI] [Gear.ThermalLaw] [GridAPI]
  [Gear.ZephyrAPI] [PanelAPI] [He.RenewalAPI] [ThermAPI] [ParaPhysAPI]

theorem leaseApi : LeaseAPI where
  leaseI h hk ha hθ := by
    obtain ⟨_, hr⟩ := readyI h
    exact (stationI h).lease hk (mildI ha hθ)
      (harborI h.setup h.out (fun _ _ => h.profile.per _) hr)
      maskI (empty_subset _) ha.stable
  leaseE h hk ha hθ := by
    obtain ⟨_, hr⟩ := readyE h
    exact (stationE h).lease hk (mildE ha hθ)
      (harborE h.studio (fun _ _ => h.profile.per _)
        (b := 0.133) ⟨by norm_num, le_rfl⟩ hr)
      (maskE le_rfl (le_trans (by norm_num) h.studio.radius.1))
      (fun _ hx => (mem_closure_ballE (r := 0.133) (by norm_num) (by norm_num)).mpr
        ((torRadF_eq (ke_cube hx)).le.trans hx.2))
      (armorE_full ha)
  persistE ha h hθ _ _ _ he hv hc hx hg := by
    obtain ⟨_, hr⟩ := readyE h
    have hr' := (stationE h).ready_ev (isCompact_ke _) hr hv
    have hb : (0.130 : ℝ) ∈ Icc 0.123 0.133 := ⟨by norm_num, by norm_num⟩
    have hz := ((stationE h).persist (mildE ha hθ)
      (harborE h.studio (fun _ _ => h.profile.per _) hb hr) ha.stable
      (he.mono stationE)
      (filter_all _i => harborE (¡he).studio (fun _ _ => (¡he).profile.per _) hb ¡hr')
      hv (.of_forall rfl) hc hx).1
    exact filter_all _i => ⟨¡hg, ¡hz⟩
  persistI {θ i u P} ha h hθ i' v he hv hc := by
    obtain ⟨_, hr⟩ := readyI h
    have hr' := (stationI h).ready_ev isCompact_ki hr hv
    obtain ⟨ha', hd'⟩ := (stationI h).persist (mildI ha hθ)
      (harborI h.setup h.out (fun _ _ => h.profile.per _) hr) ha.stable
      (he.mono stationI)
      (filter_all _i => harborI (¡he).setup (¡he).out (fun _ _ => (¡he).profile.per _) ¡hr')
      hv (.of_forall rfl) hc
      (Wiring.slots_ev.zero.congr (.of_forall (sub_self _).symm))
    obtain ⟨ν, hν, hz⟩ := ha.zephyr
    obtain ⟨ν', hl, hb⟩ := exists_between (max_lt_iff.mpr
      ⟨show (0 : ℝ) < _ by upar at hθ.tower, hν⟩)
    have hp := h.setup.periodic.pos
    have t : Track P 1000000 u v :=
      ⟨hp, h.periodic, fun _ _ => h.profile.per _,
        h.profile.iso h.periodic hp, he.mono (fun g _ _ => g.profile.per _), hv⟩
    have hz' := (t.of_le (by norm_num)).zephyr (K := ki) (fun _ g => h.good _ _ g)
      (he.mono HallI.periodic) hz (max_lt_iff.mp hl).1 (max_lt_iff.mp hl).2
    exact filter_all _i => ⟨¡hd', ⟨ν', hb, ¡hz'⟩, ¡ha'⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Ha.leaseApi

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha
