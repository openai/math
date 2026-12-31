module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Packet.Stencil
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Packet.Launch
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Micro.PhysicalAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Packet.API
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabWorkshopStateAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.AlmanacLoader
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Param.CalTurfArith
import Mathlib.Data.Set.Finite.List
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Packet

open scoped Names

open_stabilization_methods

/-!
# Packet upgrade by chime

After echo (transmission) compare the seam signal on actual sparks.
Physical flux limit gives darkness and hence improved model regularity;
the receiver returns us to wave Sobolev dual data. This file also
proves the mixed estimate in chamber variables (`Preset.big`,
`packetAPI`).
-/

set_option autoImplicit false
@[expose] public section
noncomputable section
open scoped Extensions.Matrix SmoothBranching.FilterAll SmoothBranching.RealArith
  SmoothBranching.Ultra.UPar
section
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Packet

open Branching.Micro SmoothBranching.Micro SmoothBranching.Ultra Filter Set
open scoped Matrix Matrix.Norms.Elementwise Topology ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

variable {I : Type} [Fintype I]

namespace Paper
open SmoothBranching.Stab.Packet.Paper
variable {f : V 3 → I → ℂ}

lemma analyze_pd (h : Paper f) (i) : vanalyze (pd i f) = vdiffOp i (vanalyze f) :=
  vanalyze_pd h.per (h.cd.of_le (by decide)) i

lemma fits (h : Paper f) (s) : Fits (vsob s) (vanalyze f) :=
  fits_vanalyze_smooth h.per h.cd s

lemma analyze_pound (h : Paper f) (n : ℕ) :
    vanalyze (Packet.pound n f) = weightOp (vsob (n*2)) (vanalyze f) := by
  induction n with
  | zero => simp [Packet.pound]
  | succ n ih =>
    rw [show Packet.pound (n+1) f = Packet.pound n f - ∑ i, pd i (pd i (Packet.pound n f))
      from funext fun x => by simp [Packet.pound], map_sub,map_sum,
      show ((n+1:ℕ):ℝ)*2 = 2+n*2 by push_cast; ring,vsob_add,weightOp_mul,
      LinearMap.comp_apply,← ih]
    simp_rw [((h.pound n).step _).analyze_pd,(h.pound n).analyze_pd]
    funext k
    simp only [Pi.sub_apply,Finset.sum_apply,vdiffOp_apply,weightOp_apply,vsob_apply]
    rw [sob_apply,Real.rpow_two,brk_sq]
    push_cast
    rw [add_mul,one_mul,Finset.sum_mul, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    linear_combination
      - (freq k.1 i : ℂ)^2 * vanalyze (Packet.pound n f) k * Complex.I_sq

end Paper

private lemma pound_tends {l : Filter ℕ} {f : ℕ → V 3 → I → ℂ}
    (hp : ∀ i, Paper (f i)) (k : ℕ)
    (ht : ∀ ds : List (Fin 3), ds.length ≤ k → ∀ ε > 0,
      ∀ᶠ n in l, ∀ x, ‖pds ds (f n) x‖ ≤ ε)
    {a : FSeq 3 I} {m : ℕ} {s : ℝ} (ha : Fits (vsob s) a)
    (he : -s+m*2 = k) :
    Tendsto (fun n => pair a (vanalyze (pound m (f n)))) l (𝓝 0) := by
  obtain ⟨r,hr⟩ := ha
  rw [show vsob s = (vsob (-s) : Wt (Λ 3 × I))⁻¹ by simp [vsob_neg]] at hr
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨c,hc,le⟩ := exists_pos_mul_lt hε (r * (Fintype.card I * (2 * (((3:ℕ):ℝ)+1)^k)))
  have hfin : {ds : List (Fin 3) | ds.length ≤ k}.Finite := List.finite_length_le ..
  have ht : ∀ᶠ n in l, ∀ ds : List (Fin 3), ds.length ≤ k →
      ∀ x, ‖pds ds (f n) x‖ ≤ c :=
    (eventually_all_finite hfin).mpr fun ds hd => ht ds hd c hc
  filter_upwards [ht] with n hn
  rw [dist_zero_right,(hp n).analyze_pound]
  simp only [mul_assoc] at le
  refine lt_of_le_of_lt (hr.pair_le ?_) le
  rw [ball_weightOp_iff, ← vsob_add,he]
  exact (torBall_of_pds (hp n).per ((hp n).cd.of_le (WithTop.coe_le_coe.mpr le_top)) hn).vanalyze_sob

def Spark.chirp (p : Spark (I → ℂ)) (n : ℕ) : Data I :=
  joinWave (vanalyze (p.x n)) (vanalyze (p.y n))

lemma Paper.seam {f : V 3 → I → ℂ} (h : Paper f) {x : Data I} {j} (hx : Fits (D j) x)
    {S : ℝ} {r : ℕ} (hr : r*2+1 = S) (b) :
    pair x (binj b (vanalyze f)) =
      pair (out S b x) (vanalyze (Packet.pound r f)) := by
  rw [← conj_pair, pair_binj (maps_launch b j) (h.fits _) hx, conj_pair,
    out,h.analyze_pound,show (r:ℝ)*2 = -(1-S) by linear_combination hr,vsob_neg,pair_weightOp_cancel]

variable [DecidableEq I]

lemma multiply_vanalyze {a : V 3 → ℂ} (ha : Continuous a)
    {f : V 3 → I → ℂ} (hf : Continuous f) :
    multiply a (vanalyze f) = vanalyze (fun x => a x • f x) := by
  rw [multiply, vmulOp_vanalyze _ (memLp_tvol hf _)]
  · simp [Matrix.smul_mulVec]
  · exact matLp (ha.smul continuous_const) _

lemma pair_field {X : V 3 → V 3} (hX : Continuous X) {a : FSeq 3 I} (ha : Fits (vsob 0) a)
    {f : V 3 → I → ℂ} (hf : Paper f) :
    pair (divField X a) (vanalyze f) =
      -pair a (vanalyze (∑ i, fun x => X x i • pd i f x)) := by
  rw [divField,LinearMap.sum_apply,pair_sum_left,map_sum,pair_sum_right, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  let r (x) := (X x i : ℂ)
  have hc : Continuous r := Complex.continuous_ofReal.comp (continuous_pi_iff.mp hX i)
  let m (x) : Matrix I I ℂ := r x • 1
  have hm : Continuous m := hc.smul continuous_const
  have he := (maps_vmulOp hm).pair_vmulOp (by simpa using ha) (x := vanalyze (pd i f))
    (by simpa using (hf.step i).fits 0)
  have hs : (fun x => (m x)ᴴ) = m := by funext x; simp [m,r]
  rw [hs] at he
  change pair a (multiply r _) = pair (multiply r a) _ at he
  rw [LinearMap.comp_apply,pair_vdiffOp,← hf.analyze_pd, ← he,
    multiply_vanalyze hc (hf.step _).cd.continuous]
  simp [r]

lemma Spark.Sent.echo {u : Scope} (hu : u.OK) (hu' : 2 ≤ u.S)
    {p : Spark (I → ℂ)} {l} (hp : p.Sent u l) (hl : l ≤ atTop)
    {α X} {x : Data I} {w} (hb : Broadcast u.S α X x w)
    {j} (hx : Fits (D j) x) (hw : Fits (vsob 0) w)
    (ht : Tendsto (fun n => pair x (p.chirp n)) l (𝓝 0)) :
    Tendsto (fun n => pair (multiply α w) (vanalyze (p.run (u.S/2) X n))) l (𝓝 0) := by
  have h₀ : u.S/2*2+1 = u.S := by obtain ⟨_,e⟩ := hu.odd; omega
  have hS : ((u.S/2:ℕ):ℝ)*2+1 = u.S := by exact_mod_cast h₀
  have lo := pound_tends (m := u.S/2) hp.pos (u.S-1)
    (fun ds hd _ => hp.tiny_x hu hl ds (by omega)) hb.low
    (by rw [Nat.cast_sub (by omega)]; push_cast; linear_combination hS)
  have hi := pound_tends (m := u.S/2) hp.vel (u.S-2)
    (fun ds hd _ => hp.tiny_y hu hl ds (by omega)) hb.high
    (by rw [Nat.cast_sub hu']; push_cast; linear_combination hS)
  have he := (ht.sub lo).sub hi
  rw [sub_zero, sub_zero] at he
  refine he.congr fun n => ?_
  have ha := (maps_multiply (k := 100) hb.per hb.cd).ap hw
  rw [chirp, joinWave,pair_add_right,(hp.pos n).seam hx hS,(hp.vel n).seam hx hS,
    pair_sub_left,pair_sub_left,pair_field hb.cd_X.continuous ha ((hp.pos n).pound _)]
  have e (r) : p.run r X n =
      pound r (p.y n) - ∑ i, fun x => X x i • pd i (pound r (p.x n)) x :=
    funext fun x => by simp [Spark.run]
  rw [e,map_sub,pair_sub_right]
  abel

/-! ## Upgrade -/

variable [Gear.Climate] [Cusp.Engine] {θ : Turf}

abbrev PacketData := Data (Fin 10)

structure Hosting (c : Capsule θ) (v : Venue) (cfg : ParaCfg 3) : Prop where
  heat : v.ReadyHeat
  studio : Studio v.P v.w cfg
  seat : c.Seat v.a
  level : v.S = θ.S
  state : c.i.u = v.u

def Quiet (c : Capsule θ) (x : PacketData) : Prop :=
  ∀ p ∈ c.pool, (∀ n, Paper (p.x n)) → (∀ n, Paper (p.y n)) →
    Tendsto (fun n => pair x (p.chirp n)) atTop (𝓝 0)

variable [SignChoice] [SignStaticAPI] [SignAPI] [QuantAPI] [EgAPI]
  [ParaAPI] [ParaPDOAPI]
  [Gear.TurnAPI] [Gear.CoolingAPI] [He.ExtraAPI]
  [Geometry.Sheet.PoleAPI] [Geometry.Sheet.RayAPI] [Geometry.Sheet.ZoomGentleAPI]
  [Frame.ReadingAPI] [Frame.InstantAPI]
  [Cusp.EmitAPI] [Cusp.FlashAPI] [Cusp.TransportAPI]
  [GeneratorAPI] [TubeAPI] [TraceAPI]

variable {c : Capsule θ} {v : Venue} {cfg : ParaCfg 3}

lemma Hosting.upgrade (h : Hosting c v cfg) {j : ℝ} (hlo : 1/2 ≤ j) (hhi : j ≤ θ.S - 8)
    {z : ℂ} (hz : ‖z‖ = 1)
    {x : PacketData} (hs : Sealed x)
    (hd : Fits (D j) (defect (lap v.P v.w cfg) z x))
    (hx : Fits (D (θ.S - 12/100)) x)
    (hq : Quiet c x) :
    Fits (D j) x := by
  have hs' : 2 ≤ θ.S := by
    have : 2 ≤ (θ.S:ℝ) := by rarith [hlo,hhi]
    exact_mod_cast this
  rw [← h.level] at hhi hx
  let : Nonempty (Stencil 3) := ⟨cfg.stencil⟩
  have hv := h.heat.toValid
  refine hv.restore h.studio ⟨hlo,by rarith [hhi]⟩ hz hs hd ?_
  obtain ⟨p,hp⟩ := GeneratorAPI.generators hv.good
  obtain ⟨u,hu⟩ := TubeAPI.tube hv.good
  obtain ⟨y,hy,hf⟩ := h.studio.orbit _ _ hx
  have ht (σ) := (h.studio.one hy hf hz hhi hd hs.covered σ).transmission h.heat h.studio hp hz
  obtain ⟨α,X,hr⟩ := hv.receiver hu
  obtain ⟨s,hm,he⟩ := hv.model hu hz hp ht
  have hb : Broadcast v.S (α v.P) (X v.P) x (s.y s.P) := by
    rw [he,hm.P]
    exact hr.broadcast h.studio hp hy (hf.fits (right_mem_Icc.mpr hv.positive.le)) ht
  have hy' : Fits (vsob 0) (s.y s.P) :=
    (Reg.fits hm.good.path (right_mem_Icc.mpr hm.good.pos.le)).vmono (by norm_num)
  obtain ⟨hn,ne⟩ := hv.clear hu hr
  refine hb.recover (h.seat.flux hm ?_ ?_ ?_ (hb.cd.of_le (by decide))
    (hb.cd_X.of_le (by decide)) hb.per hb.per_X hn ne ?_)
  · intro x hx
    rw [← h.level, neg_mul, mul_comm v.a.P, ← neg_mul]
    exact hv.roof_sharp hu hz hx
  · change v.projector (v.post v.a.N) 0 = _
    rw [hv.post_N,h.state]
    rfl
  · change v.projector (v.post v.a.N) 1 = _
    rw [hv.post_N,h.state]
    rfl
  · intro l hl p hp hsent
    rw [h.level] at hb
    exact hsent.echo h.seat.ready.scope hs' hl hb hx hy' ((hq p hp hsent.pos hsent.vel).mono_left hl)

def Staged (c : Capsule θ) (P : ℝ) (w : Medium (Fin 10)) (cfg : ParaCfg 3) : Prop :=
  ∃ v, Hosting c v cfg ∧ v.P = P ∧ v.w = w

theorem estimate {c₀ : Capsule θ} {P w₀} (h₀ : Staged c₀ P w₀ cfg)
    {c : Hy (Capsule θ)} {w : Hy (Medium (Fin 10))}
    (h : Ev (Staged c P w cfg)) (hw : Nearby w₀ w)
    {j : ℝ} (hlo : 1/2 ≤ j) (hhi : j ≤ θ.S - 8)
    {z : Hy ℂ} (hz : Ev (‖z‖ = 1))
    {x : Hy PacketData} (hs : Ev (Sealed x))
    (hd : Big (D j) (defect (lap P w cfg) z x))
    (hx : Big (D (θ.S - 12/100)) x)
    (hq : Ev (Quiet c x)) :
    Big (D j) x := by
  obtain ⟨v,hv,rfl,rfl⟩ := h₀
  have hj : j ∈ v.rough := ⟨hlo,by rarith [hv.level,hhi]⟩
  refine hv.heat.toValid.price hw ?_ hj hz hs hd (by rarith [hhi]) hx ?_
  · exact h.mono fun ⟨u,h,e,g⟩ => by rw [← e,← g]; exact h.studio
  · exact filter_all _ => by
      obtain ⟨u,hu,e,g⟩ := ¡h
      exact hu.upgrade hlo hhi (¡hz) (¡hs) (by rw [e,g]; exact ¡hd.fits)
        (¡hx.fits) (¡hq)

end

/-! ## Trial-to-estimate interface -/

section
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Packet

open Branching.Gear SmoothBranching.Gear Branching.Micro SmoothBranching.Micro SmoothBranching.Ultra SmoothBranching.He Filter Set
open scoped Matrix Matrix.Norms.Elementwise Topology ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

variable {θ : Turf} {p : Props} {r : Rack} {τ : Take θ}

def cassette (τ : Take θ) : Capsule θ := ⟨τ.P,τ.cut,τ.tip⟩

def field (p : Props) (τ : Take θ) : Packet.Medium (Fin 10) := (τ.mach p).w

def post (p : Props) (r : Rack) (τ : Take θ) (e : Enclosure) : Venue where
  θ := θ
  P := τ.P
  κ := τ.rates.κ
  e := e
  r := r
  u := τ.u
  w := field p τ

variable [Climate] [Cusp.Engine]

namespace Plugged

variable (h : Plugged p r τ)
include h

lemma smooth {k : ℕ} (z) (hk : k ≤ θ.xt / 10) : ContDiffAt ℝ k τ.u.uncurry z := by
  rw [show z = tx (z 0) (sp z) by simp]
  exact h.live.smooth.of_le hk _ (mem_univ _) _

lemma metric {k : ℕ} (z) (hk : k ≤ θ.xt / 10) : ContDiffAt ℝ k τ.I z :=
  EAlg.Reduced.decode_cd (h.smooth z hk)

lemma ready_cassette : (cassette τ).Ready :=
  Capsule.ready_of_reg h.live.valid h.live.pos h.live.reg.toWell
    (h.live.reg.base.of_le (by unfold Cusp.buffer Cusp.N; upar at h.live.valid.tower))
    (h.live.slots.of_le (by unfold Turf.xt; upar at h.live.valid.tower))

variable {e : Enclosure}

lemma matched (he : e.OK θ τ.P τ.rates.κ τ.red τ.I r) :
    e.sheet.Matched τ.I τ.P e.north e.south τ.rates τ.frame where
  labeling := ⟨_,he.dag.setting.labeling he.gentle⟩
  facing := he.dag.setting.facing
  ns := he.pole.ns
  per_src := he.periodic_north
  per_sink := he.periodic_south
  aligned := h.live.aligned
  red := he.src_eq
  cd _ := h.metric _ (by unfold Turf.xt; upar at h.live.valid.tower)

variable [ClimateAPI]

lemma range : Range θ.S τ.rates.κ := by
  have hw := h.mellow.warm.laws
  have hk : 1000 ≤ (θ.S:ℝ) := by upar at hw.turf.tower
  have hi : (θ.S:ℝ)⁻¹ ≤ 1/1000 := by
    simpa using one_div_le_one_div_of_le (by norm_num) hk
  have hb := hw.planned.le.trans hi
  rw [Turf.Splan, show (0.2:ℝ) = 1/5 by norm_num] at hb
  refine ⟨hw.positive, ?_, hb⟩
  have : (1:ℝ) ≤ τ.rates.κ⁻¹ := by rarith [(abs_le.mp hb).1,hk]
  simpa using one_div_le_one_div_of_le zero_lt_one this

variable [FamiliarAPI] [Ha.ThermostatAPI] [ThermalLaw]

lemma rot : Rotates τ.P disk τ.I (field p τ) :=
  (h.live.realizes h.ready).rotates (h.mellow.rated h.live)

lemma axis [TurnAPI] [EnclosureAPI] (he : e.OK θ τ.P τ.rates.κ τ.red τ.I r) :
    (post p r τ e).a.Good where
  pole := he.pole
  common := by
    change Frame.common θ.a ≤ _
    unfold Frame.common
    upar at h.live.valid.tower
  small := h.range.small
  facing t x _ := he.dag.setting.facing t x
  inside t x _ := (he.dag.setting.inside t x).2
  metric _ _ _ := h.metric (k := 130000) _ (by unfold Turf.xt; upar at h.live.valid.tower)
  reg _ _ hr := (he.reg _ hr).of_le (by decide)
  ham := (h.rot.region.hamilton (k := 199999) (by decide) false).of_le (by decide) (by decide)
  period s := by
    change He.ham (field p τ) (s+τ.P) = He.ham (field p τ) s
    rw [He.ham,h.rot.period,He.ham]
  agree s x t _ := by
    have hv := he.pole.valid
    have hg : Bichar.Through τ.I (SmoothBranching.sp ⁻¹' interior disk) s (e.sheet.phase s x) t := by
      refine ⟨hv.lives s x t, fun u _ => ?_⟩
      rw [mem_preimage,sp_tx]
      apply interior_disk
      change rad (Bichar.pRay ..).1 < _
      rw [hv.invariant,hv.rad_phase]
      exact (he.dag.setting.inside ..).2
    exact ((tendsto_const_nhds.prodMk_nhds (tendsto_id.prodMk_nhds tendsto_const_nhds)).eventually
      (hg.eventually (isOpen_interior.preimage SmoothBranching.continuous_sp))).mono fun z hz =>
        h.rot.ray_eq h.mellow.warm.zephyr (hz.mono (preimage_mono interior_subset))
  finite := r.nodes.finite_toSet.image _
  bridge := by
    rintro _ hz
    have ht := (he.laws.bridge_loop _ hz).through τ.P
    obtain ⟨n,hn,rfl⟩ := hz
    have hd : n ∈ e.circuit.nodes := he.nodes.symm ▸ hn
    have hl := he.dag.bridge n hd
    have hg : e.sheet.gap (tx 0 (r.bridge τ.I n).1) < 0 := by
      simpa [Bichar.pRay_self] using he.dag.inside n hd 0
    refine ⟨?_,hl.unit,(h.rot.ray_eq h.mellow.warm.zephyr
      (ht.mono (preimage_mono interior_subset))).trans hl.fixed, ?_⟩
    · exact (sub_neg.mp hg).trans (he.dag.setting.inside ..).2
    · intro x _ eqn
      change r.bridge τ.I n = e.sheet.phase 0 x at eqn
      rw [eqn] at hg
      exact hg.ne (he.pole.valid.gap_pt 0 x)

omit [ThermalLaw] in
lemma band [BandedLaw] : ∃ C, 0 ≤ C ∧ Banded disk τ.u (field p τ) 1 C := by
  have hp := h.live.season.primed (v := 1) h.mellow.dry (congrArg Ha.Scene.paint h.live.shrink)
  have hw := h.live.realizes h.ready
  rw [← Ground.curry_uncurry (τ.scene.lc τ.u)] at hw
  have hr := BandedLaw.sharp (w := field p τ) hp h.mellow.warm.zephyr
    (by upar at h.live.valid.tower) (by norm_num) le_rfl
  rw [← Ground.uncurry_j2] at hr
  obtain ⟨C,hc,hb⟩ := hr hw
  exact ⟨C,zero_le_one.trans hc,hb⟩

lemma heat [TurnAPI] [EnclosureAPI] [BandedLaw]
    (he : e.OK θ τ.P τ.rates.κ τ.red τ.I r) :
    (post p r τ e).ReadyHeat := by
  have eq : τ.red = (post p r τ e).a.source := he.src_eq
  exact {
    good := h.axis he
    range := h.range
    zephyr := h.mellow.warm.zephyr
    rotates := h.rot
    laws := by rw [← eq]; exact he.laws
    banded := h.band
    periodic := h.live.period
    smooth := fun z _ => h.smooth (k := 2) z (by unfold Turf.xt; upar at h.live.valid.tower)
    warm := by rw [← eq]; exact h.mellow.warm
    ok := by rw [← eq]; exact he
  }

end Plugged

namespace Plugged

variable (h : Plugged p r τ)
include h

lemma machineWave_eq : machineWave (τ.mach p) = instant (Packet.wave (field p τ) p.cfg) := by
  rw [machineWave, He.wave, show (τ.mach p).k = 0 from h.mellow.off]
  congr 1
  funext t
  rw [generator,Damp.gen]
  simp
  rfl

variable [FamiliarAPI]

lemma regular : ∃ C, (τ.mach p).Regular Ha.shopI 200000 (Slab τ.P) C := by
  obtain ⟨C, -, hc⟩ := h.live.home.regular_machines (.of_forall h.ready)
  obtain ⟨_, hc⟩ := hc.exists
  exact ⟨C,hc.mono (subset_univ _)⟩

lemma region : WC.Region univ 200000 (field p τ) :=
  (h.live.realizes h.ready).region

variable [WaveWPAPI] [WaveGenAPI]

lemma studio : Studio τ.P (field p τ) p.cfg where
  pos := h.live.pos
  region := h.region
  period := (h.live.realizes h.ready).period
  cont := (machine_waveReg h.regular.choose_spec).gen_cont (by decide) p.choice
  wp l := by
    rw [← h.machineWave_eq]
    exact machine_wp h.regular.choose_spec h.live.pos.le (WaveChoice.para_allows (c := p.cfg) (p := p.cfg))

lemma staged [Ha.ThermostatAPI] [ThermalLaw] [BandedLaw]
    [ClimateAPI] [EnclosureAPI] [TurnAPI] :
    Staged (cassette τ) τ.P (field p τ) p.cfg := by
  obtain ⟨e,he⟩ := h.mellow.warm.enclosure
  have heat := h.heat he
  exact ⟨_, ⟨heat,h.studio,
    ⟨h.ready_cassette, heat.good, rfl,rfl,rfl,rfl,h.matched he⟩, rfl,rfl⟩, rfl,rfl⟩

end Plugged

namespace Preset

variable {σ : Hy (Take θ)} (h : Preset p r τ σ)
include h

lemma home : τ.Home σ :=
  ⟨⟨h.period,h.damp,h.keys,h.wires,h.fields⟩,h.ref.live,h.actual.mono (·.live)⟩

lemma nearby [FamiliarAPI] : Nearby (field p τ) (field p σ) :=
  ⟨h.ref.region,h.actual.mono (·.region), h.home.tends_machine p⟩

variable [SignChoice] [SignStaticAPI] [SignAPI] [QuantAPI] [EgAPI]
  [ParaAPI] [ParaPDOAPI]
  [Gear.TurnAPI] [Gear.CoolingAPI] [He.ExtraAPI]
  [Geometry.Sheet.PoleAPI] [Geometry.Sheet.RayAPI] [Geometry.Sheet.ZoomGentleAPI]
  [Frame.ReadingAPI] [Frame.InstantAPI]
  [Cusp.EmitAPI] [Cusp.FlashAPI] [Cusp.TransportAPI]
  [GeneratorAPI] [TubeAPI] [TraceAPI]

variable [FamiliarAPI] [Ha.ThermostatAPI] [ThermalLaw] [BandedLaw]
  [ClimateAPI] [EnclosureAPI] [WaveWPAPI] [WaveGenAPI]

theorem big {j : ℝ} (hlo : 0.6 * θ.S ≤ j) (hhi : j ≤ 0.71 * θ.S)
    {z : Hy ℂ} (hz : Ev (‖z‖ = 1))
    {x : Hy PacketData} (hs : Ev (Sealed x))
    (hd : Big (D j) (defect (lap σ.P (field p σ) p.cfg) z x))
    (hx : Big (D (high θ)) x)
    (hq : Ev (Quiet (cassette σ) x)) :
    Big (D j) x := by
  have hS : 100 ≤ (θ.S:ℝ) := by upar at h.ref.live.valid.tower
  rw [high,show (0.12:ℝ) = 12/100 by norm_num] at hx
  refine estimate h.ref.staged ?_ h.nearby (by linarith only [hlo,hS]) (by linarith only [hhi,hS])
    hz hs ?_ hx hq
  · filter_upwards [h.period,h.actual] with _ hp ha
    rw [← hp]
    exact ha.staged
  · obtain ⟨c,hc,hh⟩ := hd
    exact ⟨c, filter_all _ => by rw [← ¡h.period]; exact ¡hc, hh⟩

end Preset
end

/-! ## Passing between displays and Fourier data -/

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Packet

open Branching.Micro SmoothBranching.Micro SmoothBranching.Ultra Filter Set Branching.Ha SmoothBranching.Ha
open SmoothBranching.Ground hiding pair
open Branching.Ground hiding pair
open scoped Matrix Matrix.Norms.Elementwise Topology ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

/-- Display complex Fourier data in the chamber. -/
def screen : PacketData →ₗ[ℂ] Space where
  toFun y := Cx.ofLinear
    ((shopI.cutPair.comp (synthPhase ℝ)).comp
      ({ toFun := fun z => z • y
         map_add' := fun _ _ => add_smul ..
         map_smul' := fun _ _ => smul_assoc .. } : ℂ →ₗ[ℝ] PacketData))
  map_add' x y := Cx.ext fun z => by
    change shopI.cutPair (synthPhase ℝ (z • _)) = _
    rw [smul_add,map_add,map_add]
    rfl
  map_smul' x y := Cx.ext fun z => by
    change shopI.cutPair (synthPhase ℝ (z • _)) = _
    rw [smul_smul]
    rfl

abbrev Plot := Phase (Fin 10 → ℝ)

lemma screen_apply (y) (z) : screen y z = shopI.cutPair (synthPhase ℝ (z • y)) := rfl

section
variable [PhaseAPI]

lemma screen_single {x : Plot} (hx : (Phase.gauge 20).mem x) :
    screen (analyzePhase x) = Cx.single (shopI.cutPair x) := by
  refine Cx.ext_pair ?_ ?_
  · rw [Cx.single_re,Cx.re,screen_apply,one_smul,PhaseAPI.synth_analyze hx]
  · rw [Cx.single_im,Cx.im,screen_apply]
    have hy := (fits_analyzePhase hx).smul (-Complex.I)
    have he := PhaseAPI.analyze_synth_R hy
    rw [vflipConj_smul,PhaseAPI.analyze_real (phaseCP_of_mem hx)] at he
    rw [map_neg, Complex.conj_I,neg_neg, ← add_smul, neg_add_cancel,zero_smul,smul_zero] at he
    rw [← PhaseAPI.synth_analyze (mem_synthPhase (K := ℝ) hy hy),he,map_zero,map_zero]

lemma screen_state {s : ℝ} (hs : 20 ≤ s) {x : Plot}
    (hx : (shopI.state s 0).mem x) :
    screen (analyzePhase x) = Cx.single x := by
  obtain ⟨r,hr⟩ := hx
  rw [screen_single ⟨_,Phase.gauge_of_le hr.2 hs⟩,Shop.cutPair_of_state ⟨_,hr⟩]

def bands (x : Space) : PacketData := analyzePhase x.re + Complex.I • analyzePhase x.im

lemma bands_bound :
    ∃ C > 0, ∀ {s} {x : Space} {r}, state s x r → Ball (waveWt s) (bands x) (C*r) := by
  obtain ⟨C,h⟩ := PhaseAPI.props (Fin 10) ℝ
  refine ⟨C+C,add_pos h.pos h.pos,fun {_ x _} hx => ?_⟩
  simpa only [Complex.norm_I, one_mul,add_mul] using!
    (h.analyze (Shop.state_valid.cx_re hx).2).add
      ((h.analyze (Shop.state_valid.cx_im hx).2).smul Complex.I)

lemma screen_bands {s : ℝ} (hs : 20 ≤ s) {x : Space} (hx : (state s).mem x) :
    screen (bands x) = x := by
  obtain ⟨_,hx⟩ := hx
  rw [bands,map_add,map_smul,screen_state hs ⟨_,Shop.state_valid.cx_re hx⟩,
    screen_state hs ⟨_,Shop.state_valid.cx_im hx⟩, ← Cx.pair_eq,Cx.pair_self]

def Dials (s C : ℝ) : Prop :=
  ∀ {y : PacketData} {r}, Ball (waveWt s) y r → state s (screen y) (C*r)

lemma screen_bound [StateAPI] (hc : shopI.Good) {s : ℝ} (hs : 20 ≤ s) :
    ∃ C > 0, Dials s C := by
  obtain ⟨C,h⟩ := PhaseAPI.props (Fin 10) ℝ
  obtain ⟨B,hB,cut⟩ := StateAPI.cut_bound (Fin 10) shopI.st s
  refine ⟨B*C,mul_pos hB h.pos,fun {y r} hy =>
    Shop.state_valid.cx_unit_iff.mpr fun z hz => ?_⟩
  rw [screen_apply,mul_assoc]
  have hv := (hy.smul z).mono (mul_le_of_le_one_left hy.nonneg hz)
  have ha := h.synth (hv.wmono (waveWt_mono hs)).fits hv
  exact ⟨(Shop.state_mem.mp (hc.cutPair_mem hs ⟨_,ha⟩ 0)).1,
    cut hc rfl ⟨_,Phase.gauge_of_le ha hs⟩ ha⟩

end

variable {θ : Turf}

def echo (v : Space →ₗ[ℝ] ℝ) : PacketData :=
  fun i => ⟨v (screen (unit i)), v (Complex.I • screen (unit i))⟩

lemma echo_finite (v : Space →ₗ[ℝ] ℝ) {y} (hy : FinSupp y) :
    (Micro.pair (echo v) y).re = v (screen y) := by
  suffices ∀ z : ℂ, (Micro.pair (echo v) (z • y)).re = v (screen (z • y)) by simpa using this 1
  refine FinSupp.induction (fun y => ∀ z : ℂ, (Micro.pair (echo v) (z • y)).re = v (screen (z • y)))
    (by simp) ?_ ?_ ?_ hy
  · intro i z
    rw [pair_smul_right,pair_unit_right,map_smul,Complex.mul_re]
    have he (r : ℝ) (x : Space) : (r:ℂ) • x = r • x := algebraMap_smul ℂ r x
    conv_rhs => rw [← Complex.re_add_im z,add_smul,mul_smul,
      he,he,map_add,map_smul,map_smul]
    simp [echo]
  · intro c x h z; rw [smul_smul,h]
  · intro x y hx hy z; rw [smul_add,pair_add_right,Complex.add_re,hx,hy,map_add,map_add]

/-- Spectrum for a (real-linear) observation. -/
structure Spectrum (θ : Turf) (v : Space →ₗ[ℝ] ℝ) (x : PacketData) (C : ℝ) : Prop where
  bound : Ball (D (high θ)) x C
  pair_eq {y} : Fits (waveWt (high θ)) y → (Micro.pair x y).re = v (screen y)

lemma spectrum {v : Space →ₗ[ℝ] ℝ} {C A} (hv : Bounds θ (high θ) v C)
    (hd : Dials (high θ) A) :
    Spectrum θ v (echo v) (C*A) := by
  have hi {y r} (hy : Ball (waveWt (high θ)) y r) : |v (screen y)| ≤ C*A*r := by
    rw [mul_assoc]
    exact hv _ ⟨_,hd hy⟩ _ (hd hy)
  have hb : Ball (waveWt (high θ))⁻¹ (echo v) (C*A) := by
    refine Ball.of_dual_re ?_
    rw [inv_inv]
    intro y hy hf
    rw [← conj_pair,Complex.conj_re,echo_finite _ hy]
    simpa using le_trans (le_abs_self _) (hi hf)
  refine ⟨hb, ?_⟩
  intro y hy
  rw [← sub_eq_zero,← abs_eq_zero]
  refine le_antisymm (le_of_forall_pos_le_add fun ε he => ?_) (abs_nonneg _)
  obtain ⟨c,hc,h⟩ := exists_pos_mul_lt he (C*A+C*A)
  obtain ⟨s,hs⟩ := hy.tail hc
  rw [← projOp_add_compl s y,pair_add_right,Complex.add_re,
    echo_finite _ (FinSupp.proj_finset ..),map_add,map_add,add_sub_add_left_eq_sub,
    zero_add]
  exact (abs_sub ..).trans ((add_le_add
    ((Complex.abs_re_le_norm _).trans (hb.pair_le hs)) (hi hs)).trans
      ((add_mul ..).symm.le.trans h.le))

namespace Spectrum

variable {x : PacketData} {v : Space →ₗ[ℝ] ℝ} {C} (h : Spectrum θ v x C)
include h

variable [SignSymbolAPI] [QuantAPI] [PhaseAPI] [StateAPI]

omit h in
lemma wall (hc : shopI.Good) {χ} (hb : Blank χ) {y} (hy : Fits (waveWt 20) y) :
    screen (twice (He.wall χ) y) = 0 := by
  let T : DataOp (Fin 10) := twice (He.wall χ)
  have hm : Maps (waveWt 20) (waveWt 20) T := maps_twice hb.toDye.paint.stable _
  refine Cx.ext fun z => ?_
  rw [screen_apply,← map_smul,Cx.zero_apply]
  have hz := hy.smul z
  have hf := hm.ap hz
  have he (b) (x) (hx : x ∈ shopI.out) :
      synthField (K := ℝ) (bpr b (T (z • y))) x = 0 := by
    obtain ⟨k,hk⟩ := hx
    have ha : χ x = 0 := (hb.per x k).symm.trans (hb.clear _ (show rad _ ≤ _ from le_of_lt hk))
    have hs : 3/2 < signLevel 20 b ∧ signLevel 20 b ≤ 20 := by cases b <;> norm_num [signLevel]
    unfold T
    rw [synthField_R,twice,bpr_bdiag,wall_eq,
      ((maps_extract b _).ap hz).vsynth_vmulOp (k := 20) hs.1 _
        (hb.toDye.pen_cd.of_le (by decide)) hs.2]
    · funext i; simp [ha]
    · intro x k; simp only [hb.per x k]
  exact ((StateAPI.cut_congr hc (mem_synthPhase hf hf) Phase.gauge_valid.zero_mem).mpr
    ⟨he false,he true⟩).trans (map_zero _)

lemma sealed (hc : shopI.Good) : Sealed x := by
  intro χ hb
  let T : DataOp (Fin 10) := twice (He.wall χ)
  have hm : Maps (waveWt (high θ)) (waveWt (high θ)) T := maps_twice hb.toDye.paint.stable _
  have hz (i) (z : ℂ) : (Micro.pair (z • unit i) (adj T x)).re = 0 := by
    have hu (w) := ((FinSupp.unit i).fits w).smul z
    rw [hm.pair_adj (hu _) h.bound.fits, ← conj_pair, Complex.conj_re,
      h.pair_eq (hm.ap (hu _)),wall hc hb (hu _),map_zero]
  change adj T x = 0
  funext i
  apply Complex.ext
  · simpa using hz i 1
  · simpa [pair_smul_left] using hz i Complex.I

end Spectrum

variable [Gear.Climate] [Cusp.Engine] {p : Props} {τ : Take θ} {r : Gear.Rack}

def record (p : Props) (τ : Take θ) := Cx.map ((τ.mach p).cycle shopI 0 τ.P)

namespace Plugged

variable (h : Plugged p r τ)
include h

lemma cycle [FamiliarAPI] [WaveWPAPI] [WaveGenAPI] [RunAPI] [WavePhysicalAPI]
    {y} (hy : Fits (waveWt 20) y) :
    screen (lap τ.P (field p τ) p.cfg y) = record p τ (screen y) := by
  obtain ⟨_,hr⟩ := h.regular
  have hd : (τ.mach p).NoDelay := by rfl
  refine Cx.ext fun z => ?_
  obtain ⟨a,ha,he⟩ := h.studio.solution (hy.smul z)
  obtain ⟨u,hu,he'⟩ := WavePhysicalAPI.noDelay_lift (x := z • y) (y := a)
    hr hd h.live.pos (by rw [h.machineWave_eq]; exact ha)
  rw [screen_apply,← map_smul, ← he, ← he' _ (right_mem_Icc.mpr h.live.pos.le)]
  exact hr.ready.eq_cycle h.live.pos hd.aligned hu (by
    rw [he' _ (left_mem_Icc.mpr h.live.pos.le),ha.init]; rfl)

lemma trace [Cusp.EmitAPI] (b n) :
    probe τ b n = Cx.single (shopI.cutPair (((cassette τ).page b n).pair 0)) := by
  rw [probe,(Cusp.EmitAPI.class_play h.live.valid h.live.pos _
    h.live.reg.toWell (h.live.smooth.of_le (by unfold Turf.xt; upar at h.live.valid.tower))
    (h.live.slots.of_le (by unfold Turf.xt; upar at h.live.valid.tower))).1.trace_eq (mem_univ _)]
  · rfl
  · exact .inl ⟨by norm_num,le_rfl, by upar at h.live.valid.tower⟩

end Plugged

omit [Gear.Climate] [Cusp.Engine] in
lemma Paper.of_wash {x : V 3 → Fin 10 → ℝ} (h : Paper (wash ∘ x)) : Paper x :=
  let f (y : Fin 10 → ℂ) (i) := (y i).re
  have hc : ContDiff ℝ ∞ f := contDiff_pi.mpr fun _ =>
    Complex.reCLM.contDiff.comp (contDiff_apply ..)
  ⟨fun z k => congrArg f (h.per z k),hc.comp h.cd⟩

namespace Spectrum

variable {x : PacketData} {v : Space →ₗ[ℝ] ℝ} {C} (h : Spectrum θ v x C)
include h

lemma quiet [PhaseAPI] [Cusp.EmitAPI] (ht : Plugged p r τ)
    (hp : ∀ b : Page, Page.Built θ b → ∀ z : ℂ,
      Tendsto (fun n => v (z • probe τ b n)) atTop (𝓝 0)) :
    Quiet (cassette τ) x := by
  intro s hs hx hy
  obtain ⟨b,hb,a,d⟩ := hs
  have he (n) : screen (s.chirp n) = probe τ b n := by
    have ha := hx n
    have hd := hy n
    rw [ht.trace,Spark.chirp,funext (a n),funext (d n)]
    rw [funext (a n)] at ha
    rw [funext (d n)] at hd
    have ha := Paper.of_wash ha
    have hd := Paper.of_wash hd
    change screen (analyzePhase (((cassette τ).page b n).pair 0)) = _
    exact screen_single (PhaseAPI.mem_cd (k := 20) ha.per hd.per (ha.cd.of_le (by decide))
      (hd.cd.of_le (by decide)))
  let y n := Micro.pair x (s.chirp n)
  have hz (z : ℂ) : Tendsto (fun n => (z * y n).re) atTop (𝓝 0) := by
    refine (hp b hb z).congr fun n => ?_
    have hf : Fits (waveWt (high θ)) (s.chirp n) :=
      ((maps_launch false _).ap ((hx n).fits _)).add ((maps_launch true _).ap ((hy n).fits _))
    rw [← he, ← map_smul, ← h.pair_eq (hf.smul z),pair_smul_right]
  have hr : Tendsto (fun n => (y n).re) atTop (𝓝 0) := by simpa using hz 1
  have hi : Tendsto (fun n => (y n).im) atTop (𝓝 0) := by simpa using hz (-Complex.I)
  simpa using (hr.ofReal.add (hi.ofReal.mul_const Complex.I))

lemma defect_bound [FamiliarAPI] [WaveWPAPI] [WaveGenAPI] [WavePhysicalAPI] [RunAPI]
    (ht : Plugged p r τ) {j B M A z}
    (hd : Dials j A) (hd' : Dials (high θ) M)
    (hh : Bounds θ j (fun q => v (z • q - record p τ q)) B) :
    Ball (D j) (defect (lap τ.P (field p τ) p.cfg) z x) (B*A) := by
  refine Ball.of_dual_re ?_
  rw [D,inv_inv]
  intro y hy hf
  have hw := hy.fits (waveWt (high θ))
  have hw' : (state (high θ)).mem (screen y) := by
    obtain ⟨_,hr⟩ := hw
    exact ⟨_,hd' hr⟩
  have hm := ht.studio.lap_maps (high θ)
  rw [← conj_pair,Complex.conj_re,defect,LinearMap.sub_apply,LinearMap.smul_apply,
    LinearMap.id_apply,pair_sub_left,pair_smul_left,
    starRingEnd_self_apply,hm.pair_adj_left hw h.bound.fits, ← pair_smul_right,
    ← pair_sub_right,h.pair_eq ((hw.smul z).sub (hm.ap hw)),map_sub,map_smul,
    ht.cycle (hy.fits _)]
  simpa using le_trans (le_abs_self _) (hh _ hw' _ (hd hf))

omit [Gear.Climate] [Cusp.Engine] in
lemma bounds [PhaseAPI] {B j L} (hb : Ball (D j) x B)
    (hs : 20 ≤ high θ)
    (hl : ∀ {s : ℝ} {q : Space} {a}, state s q a → Ball (waveWt s) (bands q) (L*a)) :
    Bounds θ j v (B*L) := by
  intro q hq a hr
  have hf : Fits (waveWt (high θ)) (bands q) := by
    obtain ⟨_,hh⟩ := hq
    exact (hl hh).fits
  rw [← screen_bands hs hq, ← h.pair_eq hf,mul_assoc]
  exact (Complex.abs_re_le_norm _).trans (hb.pair_le (hl hr))

end Spectrum

/-! ## Main packet estimate -/

open Branching.Gear SmoothBranching.Gear in
theorem packetAPI
    [SignChoice] [SignStaticAPI] [SignAPI] [QuantAPI] [EgAPI]
    [ParaAPI] [ParaPDOAPI]
    [Gear.TurnAPI] [Gear.CoolingAPI] [He.ExtraAPI]
    [Geometry.Sheet.PoleAPI] [Geometry.Sheet.RayAPI] [Geometry.Sheet.ZoomGentleAPI]
    [Frame.ReadingAPI] [Frame.InstantAPI]
    [Cusp.EmitAPI] [Cusp.FlashAPI] [Cusp.TransportAPI]
    [GeneratorAPI] [TubeAPI] [TraceAPI]
    [FamiliarAPI] [ThermostatAPI] [ThermalLaw] [BandedLaw]
    [ClimateAPI] [EnclosureAPI] [WaveWPAPI] [WaveGenAPI]
    [PhaseAPI] [WavePhysicalAPI] [StateAPI] [RunAPI] :
    PacketAPI where
  mixed {θ p r τ σ} h {j} hlo hhi {z} hz {v C} hC hv hd hp := by
    have hc := h.ref.regular.choose_spec.shop
    have hs : 20 ≤ high θ := by unfold high; upar at h.ref.live.valid.tower
    have hj : 20 ≤ j := le_trans (by upar at h.ref.live.valid.tower) hlo
    obtain ⟨M,-,hm⟩ := screen_bound hc hs
    obtain ⟨A,-,ha⟩ := screen_bound hc hj
    have hx : Ev (Spectrum θ v (echo v) (C*M)) :=
      hv.mono fun h => spectrum h hm
    have hg : Big (D j) (echo v) := h.big hlo hhi hz
      (hx.mono fun h => h.sealed hc)
      ⟨C*A, filter_all _ => (¡hx).defect_bound (¡h.actual) ha hm (¡hd),
        Budget.bound_base.mpr (by simpa using hC.mul (Bound.const A))⟩
      ⟨C*M,hx.mono (·.bound), Budget.bound_base.mpr (by simpa using hC.mul (Bound.const M))⟩
      (filter_all _ => (¡hx).quiet (¡h.actual) (¡hp))
    obtain ⟨B,hb,hB⟩ := hg
    obtain ⟨L,-,hl⟩ := bands_bound
    exact ⟨B*L, by simpa using (Budget.bound_base.mp hB).mul (Bound.const L),
      filter_all _ => (¡hx).bounds (¡hb) hs hl⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Packet.packetAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Packet
