module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.EastBase
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Archway.EntryProof
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabPBLeaseProof
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabAlmanacGreenhouse
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.ExtensionWeather
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization

open scoped Names

open_stabilization_methods

open Stabilization

/-!
# Free station background properties: verification in both chambers
-/

set_option autoImplicit false
noncomputable section
section
open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix SmoothBranching.RealLinear SmoothBranching.Ultra.UPar
open Stabilization.Branching

open Set SmoothBranching.Ultra Stabilization.Branching.Ultra SmoothBranching.Ha Stabilization.Branching.Ha SmoothBranching.EAlg Stabilization.Branching.EAlg SmoothBranching.Ground Stabilization.Branching.Ground Stabilization.Branching.Ha.Reactor SmoothBranching.Ha.Reactor
open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

local notation "U" => Ground (Ten ℝ)

namespace Backdrop

/-!
## Common ingredients for station persistence

Regularity, variation and return hypotheses for either chamber. Given
frequency control, damping, and a clipped equation valid on the chamber,
the spectral assumptions are reduced to the gap (for the auxiliary returns,
even shrinking of all data follows from the armor condition). We use the
cooling law and the stability and continuity results for periodic chambers
(the reactor, labels and corresponding auxiliary theory).
-/

structure Stage (θ : Turf) (γ : ℕ) (P : ℝ) (k : ℕ)
    (K : Set (V 3)) (c : Shop) (v : ℝ) (s : Scene) (u : U) : Prop where
  mild : PB.Mild θ s u P K
  low : 600000 ≤ k
  hub : Hub γ P ⟨c,s,u⟩ k
  harbor : PB.Harbor s γ u K c
  stencil : ∃ st, c.Accepts st
  rate : v ∈ Icc (-1 : ℝ) 1
  paint : s.paint = Paint.basic (-v)

def metric (γ : ℕ) (P : ℝ) (c : Shop) (s : Scene) (u : U) (β : ℝ) : Return SymIx :=
  ⟨machine γ ⟨c,s,u⟩, c, P, β⟩

def aux (γ : ℕ) (P : ℝ) (c : Shop) (s : Scene) (u : U) (a : Aux) : Return Ix :=
  ⟨s.auxMach γ a u, c, P, -4⟩

variable {θ : Turf} {γ k : ℕ} {P v : ℝ} {K : Set (V 3)} {c : Shop} {s : Scene} {u : U}
  {r β : ℝ}

structure Window (k : ℕ) (r : ℝ) : Prop where
  lo : Machine.threshold ≤ r
  hi : r + 20 ≤ k

theorem Window.level (w : Window k r) : 1 ≤ r := le_trans (by norm_num [Machine.threshold]) w.lo

namespace Stage

variable (h : Stage θ γ P k K c v s u)
include h

theorem top : Reactor.Top k := le_trans (by decide) h.low

theorem label : Label s P k u := h.hub.label h.top.label

theorem boreas (w : Window k r) : PB.Boreas s γ u K c P r :=
  have hk := h.low
  have eq : k - 2 + 2 = k := by omega
  ⟨h.harbor, ⟨k-2, by rw [eq]; exact h.label,
    by rw [Nat.cast_sub (by omega),Nat.cast_ofNat]; rlinear [w.hi]⟩, w.lo, v,h.rate,h.paint⟩

theorem defaultWindow : Window k 250000 :=
  ⟨by norm_num [Machine.threshold],
    by exact_mod_cast le_trans (by decide) h.low⟩

variable [ClipAPI] [LabelAPI]

omit [ClipAPI] in
theorem metricBase (w : Window k r) : (metric γ P c s u β).Base r :=
  ⟨h.label.established γ w.lo w.hi, h.hub.fit h.top, h.hub.period.shop, h.stencil⟩

theorem auxBase [RegAPI] (a : Aux) (w : Window k r) : (aux γ P c s u a).Base r :=
  have e := (h.boreas w).est a
  ⟨e, h.harbor.fit a e.sender_per, h.hub.period.shop, h.stencil⟩

theorem armored_iff [RegAPI] [RunAPI] [StabilityAPI] :
    s.Armored u K c ↔ ∀ a, (aux γ P c s u a).past = ⊥ :=
  have b := h.boreas h.defaultWindow
  b.armored_iff.trans (forall_congr' fun a => ((b.post a).zero_iff (by norm_num) (by norm_num)).symm)

variable [ThermostatAPI] [Gear.ThermalLaw] [Gear.TurnAPI]

theorem metricCold {j : ℝ} (hj : 1 ≤ j) (le : v + (1.1/θ.S)*j ≤ β) :
    (machine γ ⟨c,s,u⟩).Cold c P j β := by
  have hc := h.harbor
  have f : Archway.Cooling γ P ⟨c,s,u⟩ K (1.1/θ.S) :=
    ⟨hc.covers, hc.compact, hc.ready, ClipAPI.match_ready hc.ready hc.sensors,
      h.mild.damped,h.mild.zephyr⟩
  exact f.machine_cold h.hub h.low ⟨by positivity, by upar at h.mild.valid.tower⟩ h.rate h.paint hj le

theorem metricFrozen (w : Window k r) (le : v + (1.1/θ.S)*(r+1) ≤ β) :
    (metric γ P c s u β).Frozen r :=
  have t : (1.1 : ℝ)/θ.S * 1 ≤ (1.1/θ.S)*(r+1) :=
    mul_le_mul_of_nonneg_left (by rlinear [w.level]) (by positivity)
  ⟨h.metricBase w, h.metricCold le_rfl ((add_le_add le_rfl t).trans le),
    h.metricCold (by rlinear [w.level]) le⟩

theorem auxFrozen [RegAPI] (a : Aux) (w : Window k r) (le : r+1 ≤ 2*θ.S) :
    (aux γ P c s u a).Frozen r := by
  obtain ⟨ν,hn,hz⟩ := h.mild.zephyr
  have q : ∀ {j}, j ∈ Icc (1 : ℝ) (2 * θ.S) → (s.auxMach γ a u).Cold c P j (-4) :=
    (h.boreas w).cold a h.mild.valid h.mild.damped hn hz
  exact ⟨h.auxBase a w, q (by rlinear [w.level,le]), q ⟨by rlinear [w.level],le⟩⟩

end Stage

structure Shift (θ : Turf) (γ : ℕ) (P : ℝ) (k : ℕ) (K : Set (V 3))
    (c : Shop) (v : ℝ) (s : Scene) (u : U) (s' : Hy Scene) (u' : Hy U) : Prop where
  home : Stage θ γ P k K c v s u
  stage : Ev (Stage θ γ P k K c v s' u')
  xi : Ev (s'.xi = s.xi)
  keys : Ev (s.setup.Keys s'.setup)
  wires : s'.setup.wires - s.setup.wires ≺₀g[Setup.iso k] 1
  field : u' - u ≺₀g[Iso k univ] 1

namespace Shift

variable {s' : Hy Scene} {u' : Hy U} (g : Shift θ γ P k K c v s u s' u')
include g

set_option synthInstance.maxSize 1024 in
theorem near : HubNear γ P ⟨c,s,u⟩ k ⟨c,s',u'⟩ := by
  have h := g.home.hub
  refine ⟨g.home.top,h, ⟨⟨bend_self h.equipped.good h.period.shop,
    g.stage.mono fun h => h.hub.shape, g.keys, g.stage.mono fun h => h.hub.per, ?_,g.field⟩,
    g.stage.mono fun h => h.hub.equipped⟩, .of_forall rfl, g.stage.mono fun h => h.hub.period⟩
  apply g.wires.map
  filter_upwards [g.stage, g.xi] with _ h' e
  intro a hw
  refine ⟨hw, ?_⟩
  have hz : (s'.sheet - s.sheet).2 = 0 := by
    change (s'.paint.wires,s'.paint.bias,s'.xi) - (s.paint.wires,s.paint.bias,s.xi) = 0
    rw [e,h'.paint,g.home.paint,sub_self]
  change ((Iso k univ).prod ((Gauge.pi fun _ => Gauge.ofNorm).prod slotsGauge))
    (s'.sheet - s.sheet).2 a
  rw [hz]
  exact ((Score_valid (k := k)).mono Score_valid.zero hw.1).2

variable [ClipAPI] [LabelAPI]

omit [ClipAPI] in
theorem metricLimit (w : Window k r) (β : ℝ) :
    (metric γ P c s u β).Limit r (metric γ P c s' u' β) :=
  have q := g.near.lit.calm
  ⟨.of_forall rfl,.of_forall rfl,.of_forall rfl,
    g.stage.mono fun h => (h.metricBase (β := β) w).est.period,
    g.stage.mono fun h => (h.metricBase (β := β) w).fit,
    g.home.label.similar γ w.lo w.hi q.resemble g.field q.per⟩

variable [RegAPI]

theorem auxLimit (w : Window k r) (a : Aux) :
    (aux γ P c s u a).Limit r (aux γ P c s' u' a) := by
  have hk := g.home.low
  have eq : k - 2 + 2 = k := by omega
  have f : PB.Forecast P (k-2) s u s' u' :=
    have q := g.near.lit.calm
    ⟨by rw [eq]; exact g.home.label, by rw [eq]; exact q.resemble,
     by rw [eq]; exact g.field, q.per⟩
  exact ⟨.of_forall rfl,.of_forall rfl,.of_forall rfl,
    g.stage.mono fun h => (h.auxBase a w).est.period,
    g.stage.mono fun h => (h.auxBase a w).fit,
    (f.weather γ).similar a (by rw [Nat.cast_sub (by omega),Nat.cast_ofNat]; rlinear [w.hi])⟩

theorem armored [RunAPI] [StabilityAPI] [BenchLAS] [GridAPI] [Gear.TurnAPI]
    [ThermostatAPI] [Gear.ThermalLaw] (ha : s.Armored u K c) :
    Ev (s'.Armored u' K c) :=
  have w := g.home.defaultWindow
  (g.home.boreas w).persist g.home.mild ha (g.stage.mono fun h => h.harbor)
    (fun a => (g.auxLimit w a).similar)

end Shift
end Backdrop

namespace Backdrop

/-!
## Low perturbations of a background

Control the metric proxy (`u`) through one derivative; no such control
on the settings is necessary. Use damping persistence ignoring all but
two slots of the actuated environment (see `Greenhouse`; here `dell`
doesn't change either). Thus it suffices to control the non-target settings.
-/

set_option synthInstance.maxSize 2048

theorem tail {s : Setup} {s' : Hy Setup} {k : ℕ}
    (h : s'.wires - s.wires ≺₀g[Setup.iso k] 1) :
    ((fun t x => (s'.localS t x).2) - fun t x => (s.localS t x).2) ≺₀g[Iso 0 univ] 1 := by
  have h0 : s'.wires 0 - s.wires 0 ≺₀g[Iso k univ] 1 :=
    h.map (.of_forall fun _ g => g.2 0)
  exact (((h0.iso_clm (ContinuousLinearMap.fst ..)).iso_clm
    (ContinuousLinearMap.snd ..)).iso_of_le k.zero_le)

variable {P v : ℝ} {s : Scene} {u : U} {s' : Hy Scene} {u' : Hy U}

private theorem dell (hp : s.paint = Paint.basic v) (t x) :
    (s.env u t x).2.1.1 = Pi.single 0 (2*v) := by
  rw [Scene.env, Doctrine.env_dell, Scene.actDell, poke]
  simp [hp, Paint.basic]

private theorem env_tail (t x) :
    (s.env u t x).1.1.2 = (s.setup.localS t x).2 := by
  simp [Scene.env, Doctrine.env_S, Scene.actS, PDE.Ein.target]

theorem sprout [Gear.ZephyrAPI] {θ : Turf} {K : Set (V 3)}
    (m : PB.Mild θ s u P K) (hK : IsCompact K)
    (a : PB.Station s u 2 P) (paint : s.paint = Paint.basic v)
    (prof : Ev (Profile 2 u')) (per : Ev (Function.Periodic u' P))
    (paint' : Ev (s'.paint = Paint.basic v))
    (hw : ((fun t x => (s'.setup.localS t x).2) - fun t x => (s.setup.localS t x).2) ≺₀g[Iso 0 univ] 1)
    (hf : u' - u ≺₀g[Iso 1 univ] 1) :
    Ev (PB.Mild θ s' u' P K) := by
  have hd := Season.mk a.shape a.period a.profile.class a.periodic hK
  have jetClose : u'.j1 - u.j1 ≺₀g[Iso 0 univ] 1 := by
    have hc : u.Class 1 univ := (a.profile.of_le (by decide)).class
    have he : Ev (u'.Class 1 univ) := prof.mono fun g => (g.of_le (by decide)).class
    exact (hf.iso_j1 (he.mono fun g => g.sub hc) (.of_forall .univ)).congr
      (he.mono fun g => funext fun _ => funext fun _ =>
        (g.onSpace (X := univ)).j1_sub hc.onSpace trivial trivial)
  obtain ⟨ν,lt,hz⟩ := m.zephyr
  obtain ⟨b,lb,ub⟩ := exists_between (max_lt lt (show (0:ℝ) < _ by upar at m.valid.tower))
  obtain ⟨lt,pos⟩ := max_lt_iff.mp lb
  have wind := Archway.feel_zephyr hz a.profile.class (prof.mono (·.class)) per
    (PB.feeling_iso jetClose) pos lt
  suffices Ha.Bench.DampingClose s u s' u' K by
    filter_upwards [Ha.Bench.persist_damped hd m.damped (PB.feeling_iso hf) this,
      wind] with _ hd hz using ⟨m.valid,hd,_,ub,hz⟩
  refine .inr ⟨?_,?_,PB.feeling_iso jetClose⟩
  · simp_rw [env_tail]
    exact PB.feeling_iso hw
  · intro t x _ ε he
    exact paint'.mono fun p => by
      dsimp only
      rw [dell paint,dell p, sub_self, norm_zero, abs_zero]
      exact mul_nonneg he.le (abs_nonneg _)

end Backdrop

/-! ## Chambers -/

variable {θ : Turf} {γ k : ℕ} {P : ℝ} {s : Setup} {u : U}
  {s' : Hy Setup} {u' : Hy U}

private theorem againMild {t : Scene} {K} (h : PB.Mild θ t u P K)
    {n : ℕ} (hn : 0 < n) : PB.Mild θ t u (n * P) K := by
  obtain ⟨ν,a,z⟩ := h.zephyr
  have e : tx (n * P) (0 : V 3) = n • tx P 0 := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, ← tx_smul, smul_zero]
  refine ⟨h.valid, ?_, ν,a, {z with one := ?_, period := e.symm ▸ z.period.nsmul n}⟩
  · obtain ⟨w,p,c,d⟩ := h.damped
    exact ⟨w,e.symm ▸ p.nsmul n,c,d⟩
  · exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast hn) h.one

private theorem lowerStation {t : Scene} (h : PB.Station t u k P)
    (hk : 600000 ≤ k) : PB.Station t u 2 P :=
  have le : (2 : ENat) ≤ k := by exact_mod_cast show 2 ≤ k by omega
  { h with shape := h.shape.of_le le, profile := h.profile.of_le le }

namespace East

section

private theorem weak (h : Base θ γ P k s u) (hc : Close P k s u s' u') :
    Weak P k s u s' u' :=
  ⟨hc.keys.mono fun g => g.na.symm.trans h.no_alloc, hc.setup, Backdrop.tail hc.wires,
    hc.profile, hc.periodic, hc.field.iso_of_le (le_trans (by decide) h.low)⟩

variable (h : Base θ γ P k s u)
include h

private theorem mild : PB.Mild θ (s.expand 0) u P core :=
  ⟨h.valid,h.damped,h.zephyr⟩

private theorem arch : Archway.East γ 0.196 P s 0 u k :=
  ⟨h.hall.studio, fun _ _ _ => h.ready _ _ trivial, le_trans (by decide) h.low,
    h.hall.profile.iso h.hall.periodic (zero_lt_one.trans_le h.one),
    fun _ _ => h.hall.profile.per _, h.hall.periodic⟩

private theorem slow {j : ℝ} (hj : j ≤ k) :
    -1 + (1.1 / θ.S)*j ≤ -0.1 := by
  have e : 0 < (θ.S : ℝ) := by upar at h.valid.tower
  have hi : 10*(k : ℝ) ≤ 8*θ.S := by exact_mod_cast h.high
  rw [div_mul_eq_mul_div, ← le_sub_iff_add_le', div_le_iff₀ e]
  rlinear [hj,hi,e]

variable [PanelAPI] [ClipAPI]

private theorem stage : Backdrop.Stage θ γ P k core shop (-1) (s.expand 0) u where
  mild := mild h
  low := h.low
  hub := (arch h).hub h.one ⟨by norm_num,le_rfl⟩
  harbor := PB.harborE h.hall.studio (arch h).per ⟨by norm_num,by norm_num⟩ (arch h).ready
  stencil := ⟨_,PanelAPI.acceptsE ⟨by norm_num,by norm_num⟩⟩
  rate := ⟨le_rfl,by norm_num⟩
  paint := by rw [neg_neg]; rfl

private theorem strong : Strong γ P (cell s u) k where
  level := (stage h).top
  hub := (stage h).hub
  torus := ⟨rfl,fun _ => rfl⟩
  ready := h.ready
  robust := (arch h).core.robustInner h.hall.studio.rim ⟨by norm_num,le_rfl⟩
    h.hall.profile.cd.continuous (arch h).pos h.hall.periodic

variable [Gear.ZephyrAPI] [ThermostatAPI]

omit [PanelAPI] [ClipAPI] in
private theorem persists (hc : Weak P k s u s' u') :
    Ev (Base θ γ P k s' u') := by
  have st := h.hall.studio.persistE h.hall.profile.cd.continuous h.hall.periodic
    (PB.feeling_iso hc.field) hc.setup (.of_forall Setup.valid_zero)
  have a : Ev (HallE s' 0 0.196 u' k P) := by
    filter_upwards [st,hc.profile,hc.periodic] with _ g i j using ⟨g,i,j⟩
  have d := lowerStation (PB.stationE h.hall) h.low
  filter_upwards [a,Backdrop.sprout (s' := s'.expand 0) (mild h) (isCompact_ke _) d rfl
      (a.mono fun g => (lowerStation (PB.stationE g) h.low).profile)
      hc.periodic (.of_forall rfl) hc.tail hc.field,
    d.ready_ev isCompact_cube (fun _ _ _ => h.ready _ _ trivial) hc.field,
    hc.no_alloc] with _ g m r e
  refine ⟨h.valid,h.low,h.high,h.one,e,g,?_,m.damped,m.zephyr⟩
  intro t x _
  obtain ⟨i,hi⟩ := cube_shift x
  rw [← g.profile.per t x i]
  exact r t _ hi

omit [PanelAPI] [ClipAPI] in
private theorem lives (hc : Close P k s u s' u') :
    Ev (Base θ γ P k s' u') :=
  persists h (weak h hc)

private theorem shift (hc : Close P k s u s' u') :
    Backdrop.Shift θ γ P k core shop (-1) (s.expand 0) u (s'.expand 0) u' :=
  ⟨stage h,(lives h hc).mono fun g => stage g, .of_forall rfl,hc.keys,hc.wires,hc.field⟩

end

set_option synthInstance.maxSize 1024 in
public theorem baseAPI [LabelAPI] [Gear.ZephyrAPI] [ClipAPI] [RegAPI] [PanelAPI]
    [RunAPI] [StabilityAPI] [BenchLAS] [GridAPI] [Gear.TurnAPI]
    [ThermostatAPI] [Gear.ThermalLaw] : BaseAPI where
  mono h _ lo hi :=
    have le := ENat.natCast_le_natCast.mpr hi
    h.level lo ((Nat.mul_le_mul_left _ hi).trans h.high)
      (h.hall.studio.setup.of_le le) (h.hall.profile.of_le le)
  «repeat» h _ hn :=
    have m := againMild (mild h) hn
    { h with one := m.one, damped := m.damped, zephyr := m.zephyr
             hall := ⟨{h.hall.studio with setup := h.hall.studio.setup.repeat hn, valid := Setup.valid_zero},
               h.hall.profile,h.hall.periodic.nat_mul _⟩ }
  strong h := strong h
  cold h _ lo hi := (stage h).metricCold (by exact_mod_cast lo)
    ((slow h (by exact_mod_cast hi)).trans (by norm_num))
  frozen h _ hb _ lo hi :=
    (stage h).metricFrozen ⟨lo,hi⟩ ((slow h (by rlinear [hi])).trans hb)
  auxFrozen {θ _ _ _ _ _} h a _ lo hi := (stage h).auxFrozen a ⟨lo,hi⟩ (by
    have := (Nat.cast_le (α := ℝ)).mpr h.high
    push_cast at this
    rlinear [this,hi,Nat.cast_nonneg (α := ℝ) θ.S])
  weak h _ _ hc := weak h hc
  lower hc _ hj :=
    have le := ENat.natCast_le_natCast.mpr hj
    ⟨hc.keys,hc.setup.mono fun g => g.of_le le,
      hc.wires.map (.of_forall fun _ g => Setup.iso_of_le g hj),
      hc.profile.mono fun g => g.of_le le,hc.periodic,hc.field.iso_of_le hj⟩
  close_self h :=
    ⟨.of_forall ⟨rfl,rfl,rfl,rfl⟩,.of_forall h.hall.studio.setup,
      Setup.iso_valid.evValid.zero.congr (.of_forall (sub_self _).symm),
      .of_forall h.hall.profile,.of_forall h.hall.periodic,
      Iso_valid.evValid.zero.congr (.of_forall (sub_self _).symm)⟩
  weak_persist h _ _ hc := persists h hc
  hubNear h _ _ hc := (shift h hc).near
  limit h _ _ hc β _ lo hi := (shift h hc).metricLimit ⟨lo,hi⟩ β
  armored_iff h := (stage h).armored_iff
  persist h _ _ hc := by
    filter_upwards [lives h.toBase hc,(shift h.toBase hc).armored h.armored] with _ b a using ⟨b,a⟩

end East

namespace West

section

variable (h : Base θ γ P k s u)
include h

private theorem mild : PB.Mild θ s.shrink u P core :=
  ⟨h.valid,h.damped,h.zephyr⟩

variable [PanelAPI] [ClipAPI]

private theorem openStation :
    ∃ ε > 0, ∀ v : U, (∀ t x, ‖v t x - u t x‖ < ε) →
      Ready γ ki v ∧ Outflow (met v) (Icc 0.112 0.133) := by
  have c := h.hall.profile.cd.continuous
  have p := zero_lt_one.trans_le h.one
  obtain ⟨ε,he,r⟩ := ClipAPI.ready_open isCompact_ki c p h.hall.periodic h.ready
  obtain ⟨δ,hd,f⟩ := PanelAPI.outflow_open isCompact_Icc
    (fun _ hx => lt_of_lt_of_le (by norm_num) hx.1) c p h.hall.periodic
    (fun _ _ hx => h.hall.good _ _ hx.2) h.hall.out
  exact ⟨_, lt_min he hd, fun v b =>
    ⟨r v (fun _ _ _ => (lt_min_iff.mp (b _ _)).1),
      f v (fun _ _ _ => (lt_min_iff.mp (b _ _)).2)⟩⟩

private theorem hub : Hub γ P (cell s u) k where
  one := h.one
  period := ⟨fun _ => rfl, h.hall.setup.periodic.shrink, h.hall.periodic⟩
  shape := h.hall.setup.shape
  iso := h.hall.profile.iso h.hall.periodic (zero_lt_one.trans_le h.one)
  per _ _ := h.hall.profile.per _
  equipped := ⟨PanelAPI.goodI, Shop.past_empty, fun _ _ => notMem_empty _⟩
  robust :=
    let ⟨_,a,f⟩ := openStation h
    ⟨_,a,fun v hv b => PanelAPI.pastI (f v b).2 (f v b).1 hv⟩

private theorem stage : Backdrop.Stage θ γ P k core shop 1 s.shrink u where
  mild := mild h
  low := h.low
  hub := hub h
  harbor := PB.harborI h.hall.setup h.hall.out (hub h).per h.ready
  stencil := ⟨_,PanelAPI.acceptsI⟩
  rate := ⟨by norm_num,le_rfl⟩
  paint := rfl

variable [Gear.ZephyrAPI]

private theorem lives (hc : Close P k s u s' u') :
    Ev (Base θ γ P k s' u') := by
  obtain ⟨ε,he,f⟩ := openStation h
  have hf := hc.field.iso_of_le (show 1 ≤ k from le_trans (by decide) h.low)
  have a : Ev (HallI s' u' k P ∧ Ready γ ki u') := by
    filter_upwards [hc.setup,hc.profile,hc.periodic,iso_close hf he] with _ g i j b
    obtain ⟨r,o⟩ := f _ b
    exact ⟨⟨g,i,j,fun _ _ hx => ClipAPI.safe_good (r _ _ hx),o⟩,r⟩
  have d := lowerStation (PB.stationI h.hall) h.low
  filter_upwards [a,Backdrop.sprout (s' := s'.shrink) (mild h) isCompact_ki d rfl
      (a.mono fun g => (lowerStation (PB.stationI g.1) h.low).profile)
      hc.periodic (.of_forall rfl) (Backdrop.tail hc.wires) hf] with _ g m using
    ⟨h.valid,h.low,h.one,g.1,g.2,m.damped,m.zephyr⟩

private theorem shift (hc : Close P k s u s' u') :
    Backdrop.Shift θ γ P k core shop 1 s.shrink u s'.shrink u' :=
  ⟨stage h,(lives h hc).mono fun g => stage g, .of_forall rfl,hc.keys,hc.wires,hc.field⟩

end

set_option synthInstance.maxSize 1024 in
public theorem baseAPI [LabelAPI] [Gear.ZephyrAPI] [ClipAPI] [RegAPI] [PanelAPI]
    [RunAPI] [StabilityAPI] [BenchLAS] [GridAPI] [Gear.TurnAPI]
    [ThermostatAPI] [Gear.ThermalLaw] : BaseAPI where
  mono h _ lo hi :=
    have le := ENat.natCast_le_natCast.mpr hi
    { h with low := lo
             hall := { h.hall with setup := h.hall.setup.of_le le
                                   profile := h.hall.profile.of_le le } }
  frozen h _ _ lo hi := (stage h).metricFrozen ⟨lo,hi⟩
  auxFrozen h a _ lo hi := (stage h).auxFrozen a ⟨lo,hi⟩
  lower hc _ hj :=
    have le := ENat.natCast_le_natCast.mpr hj
    ⟨hc.keys,hc.setup.mono fun g => g.of_le le,
      hc.wires.map (.of_forall fun _ g => Setup.iso_of_le g hj),
      hc.profile.mono fun g => g.of_le le,hc.periodic,hc.field.iso_of_le hj⟩
  close_self h :=
    ⟨.of_forall ⟨rfl,rfl,rfl,rfl⟩,.of_forall h.hall.setup,
      Setup.iso_valid.evValid.zero.congr (.of_forall (sub_self _).symm),
      .of_forall h.hall.profile,.of_forall h.hall.periodic,
      Iso_valid.evValid.zero.congr (.of_forall (sub_self _).symm)⟩
  limit h _ _ hc β _ lo hi := (shift h hc).metricLimit ⟨lo,hi⟩ β
  auxPast h a := (stage h.toBase).armored_iff.mp h.armored a
  persist h _ _ hc := by
    filter_upwards [lives h.toBase hc,(shift h.toBase hc).armored h.armored] with _ b a using ⟨b,a⟩

end West

end

public section

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.East.baseAPI
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.West.baseAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization
