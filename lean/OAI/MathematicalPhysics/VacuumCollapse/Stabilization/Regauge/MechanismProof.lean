module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Regauge.Mechanism
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabWorkshopGridAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.ReactorCircuit
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabAlmanacLabel
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabPBLeaseProof
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.StabPhiCross
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Regauge

open scoped Names

open_stabilization_methods

open Stabilization

/-!
# Verifying the stability input

Proof-provider for `Mechanism`, via robust decay of the auxiliary machine.
-/

set_option autoImplicit false

noncomputable section

section
open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix
open Stabilization.Branching

open Set Filter SmoothBranching.Ha Stabilization.Branching.Ha SmoothBranching.EAlg Stabilization.Branching.EAlg SmoothBranching.Ground Stabilization.Branching.Ground
open scoped Topology Matrix Matrix.Norms.Elementwise
  SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "U" => Ground (Ten ℝ)
local notation "D" => Ground (V 4)

/-!
## Linear periodic inversion from grid stability
-/

section Retard

open SmoothBranching.Ultra Stabilization.Branching.Ultra
open scoped SmoothBranching.FastInstances.Normed Stabilization.Branching.FastGround

open Stabilization.Branching.Ha.Machine

variable {r P s : ℝ} {j : ℕ}

private lemma force [RegAPI] {f : D} {A : ℝ} (hf : f ∈ space P)
    (hs : 30 ≤ s) (h : Tri (s-1) (j+1) univ f A) :
    (shopE r).force s univ f A := by
  refine ⟨fun t _ => hf.2 t, ?_, Tri_ws_zero h⟩
  obtain ⟨v, he, hc⟩ := Tri_class_rep (k := 0) h (by push_cast; linarith)
    (by omega) .univ
  rw [← show v = f from funext fun _ => he trivial]
  exact fun _ ht => (continuousAt_pi.mpr fun x => (hc.time ht x).continuousAt).continuousWithinAt

private lemma solve [RunAPI] [GridAPI]
    {l : Machine (Fin 4)} {α C R : ℝ}
    (hr : l.Ready (shopE r) R univ) (hw : l.Window univ) (hp : l.Periodic P)
    (hg : l.Grid (shopE r) P s univ α C) (ha : α < 0) (hs : 20 ≤ s)
    {f u : D} (hf : Function.Periodic f P)
    (hu : l.Sol (shopE r) s univ f u)
    (ht : (Tri s j univ).mem u) :
    u ∈ space P ∧ l.op u = f := by
  have hu' := hu.advance_period hr hp (fun _ => rfl) (fun _ _ => trivial) hw
  rw [show Ground.advance P f = f from funext hf] at hu'
  have he : Ground.advance P u = u :=
    hg.unique ha (by rwa [max_eq_left hs]) (by rwa [max_eq_left hs])
  obtain ⟨_, ht⟩ := ht
  refine ⟨⟨Echo.mk (Tri_per ht) (fun t => congrFun he t),
    fun _ => (hu.fits _ trivial).1.2⟩, ?_⟩
  funext t x
  exact hu.eqn t trivial (show x ∈ (shopE r).out from trivial)

theorem invertible [RunAPI] [GridAPI] [RegAPI]
    [Micro.ParaPhysAPI] [Micro.TorBoxAPI] [BoxAPI]
    {l : Hy (Machine (Fin 4))}
    (hp : Ev (l.Periodic P)) (hw : Reactor.Warm l (shopE r) s j univ)
    (hb : Brisk l (shopE r) P s univ 0) :
    Invertible P s j (fun x => l.op x) := by
  let H : Hy (D →ₗ[ℝ] D) := l.retard (shopE r) s
  refine ⟨H, fun δ f hf hd => ?_⟩
  obtain ⟨k, -, hk, hd⟩ := hd.step
  have hg : f ≲g[(shopE r).force s univ] (k * δ) :=
    hd.map (hf.mono fun hf _ => force hf hw.high)
  have hs : 20 ≤ s := (by norm_num : (20 : ℝ) ≤ 30).trans hw.high
  have hu := hb.retard hs hg.mem
  have ht := hw.boot hu (hb.retard_wave hs hg)
    (hd.tri_of_le (by linarith) (by omega))
  have he : Ev (H f ∈ space P ∧ l.op (H f) = f) := by
    obtain ⟨_, _, hr⟩ := hw.regular
    obtain ⟨_, ha, _, hb⟩ := hb
    filter_upwards [hr, hw.window, hp, hb, hf, hu, ht.mem]
      with i hr hw hp hb hf hu ht using
        solve ⟨_, hr⟩ hw hp hb ha hs hf.1.periodic hu ht
  exact ⟨he.mono (fun h => h.1), ht.trans_rel (Budget.little_base.mpr
    (by simpa using hk.strict.little.mul_bound (Bound.refl δ))),
    he.mono fun h => h.2⟩

end Retard

/-!
## Changing the principal symbol

Our nonlinear equation for the displacement has a principal
coefficient coming from the competing metric, *not* the reference
one. We replace just the principal coefficient of the stable
machine. This is convenient: the contraction argument can then
subtract an exactly frozen linear term, even including the nonlocal
part.
-/

section Hybrid

open SmoothBranching.Ultra Stabilization.Branching.Ultra
open scoped SmoothBranching.FastInstances.Normed Stabilization.Branching.FastGround

open Stabilization.Branching.Ha.Machine

local notation "Speed" => Ground (Mat 4 4)

variable {r P s : ℝ} {j : ℕ} {l : Machine (Fin 4)}

structure Robust (P r s : ℝ) (j : ℕ) (l : Machine (Fin 4)) : Prop where
  est : l.Established P s
  fit : l.Fit (shopE r)
  lc : (Tri (s-2) j univ).mem l.lc
  sender (i : ℕ) : i < l.delay.count → (Tri (s-2) j univ).mem (l.delay.sender i)
  nearby (m : Hy (Machine (Fin 4))) :
    l.Similar s m → Ev (m.Fit (shopE r)) →
    Brisk m (shopE r) P s univ 0

def speed (l : Machine (Fin 4)) : Speed :=
  fun t x => (l.lc t x).a

lemma valid_speed (he : l.Established P s) (hf : l.Fit (shopE r)) :
    Valid P (speed l) where
  periodic := fun t => funext fun x => congrArg Prod.fst (congrFun (he.period.lc t) x)
  good := he.layout.good
  past := hf.inner

namespace Robust

private def hybrid (l : Machine (Fin 4)) (a : Speed) : Machine (Fin 4) :=
  { l with lc := fun t x => (a t x, (l.lc t x).2) }

private lemma delay_hybrid (l : Machine (Fin 4)) (a : Speed) :
    (hybrid l a).delay = l.delay := rfl

private def lower (l : Machine (Fin 4)) : D →ₗ[ℝ] D :=
  (hybrid l 0).op

variable (h : Robust P r s j l)

include h

private lemma op_eq [LabelAPI] [RunAPI] (a : Speed) {v : D} (hv : v.Class 2 univ) :
    (hybrid l a).op v = (hybrid l a).raw v := by
  obtain ⟨C, hr⟩ := h.est.regular h.fit
  exact funext fun _ => RunAPI.op_eq (l := hybrid l a) hr.delay
    hr.delay.window_univ hv trivial

private lemma wave_eq [LabelAPI] [RunAPI] (a : Speed) {v : D} (hv : v.Class 2 univ) :
    wave a (lower l) v = (hybrid l a).raw v := by
  rw [wave, lower, h.op_eq _ hv]
  funext t x
  have hz : WJ.boxJet (0 : Mat 4 4) (v.j2 t x).2 = 0 := by simp [WJ.boxJet]
  simp only [principal, raw, hybrid, h.est.layout.choice, Pi.add_apply,
    Micro.WaveChoice.op_actual, WJ.LC.resid, WJ.LC.a, Pi.zero_apply, hz,
    WJ.LC.lower, WJ.LC.b, WJ.LC.c]
  abel

private lemma fit_hybrid {a : Speed} (ha : Valid P a) :
    (hybrid l a).Fit (shopE r) :=
  ⟨h.fit.shop, Shop.past_univ, ha.past, h.fit.sender⟩

private lemma period_hybrid {a : Speed} (ha : Valid P a) :
    (hybrid l a).Periodic P where
  lc t := by
    funext x
    simp only [hybrid, ha.periodic t, h.est.period.lc t]
  pulse := h.est.period.pulse
  delay := h.est.period.delay

variable {a : Hy Speed}

omit h in
private lemma lc_hybrid (ha : a - speed l ≺₀g[Tri s (j+2) univ] 1) :
    (hybrid l a).lc - l.lc ≺₀g[Tri s (j+2) univ] 1 := by
  refine (ha.tri_prod (Tri_valid.evValid.zero)).congr (.of_forall ?_)
  intro i
  funext t x
  exact Prod.ext rfl (sub_self _).symm

variable [RegAPI]

private lemma similar (hj : 200010 ≤ j) (hs : 200012 ≤ s)
    (ha : a - speed l ≺₀g[Tri s (j+2) univ] 1)
    (hv : Ev (Valid P a)) :
    l.Similar s (hybrid l a) where
  layout := hv.mono fun ha =>
    ⟨h.est.layout.choice, h.est.layout.damp, h.est.layout.k,
      ha.good, h.est.layout.schedule⟩
  count := .of_forall rfl
  span := .of_forall rfl
  lc := (lc_hybrid ha).tri_cake (by omega) hs le_rfl
  sensor _ _ := Cake_valid.evValid.zero.congr (.of_forall (sub_self _).symm)
  sender _ _ := Cake_valid.evValid.zero.congr (.of_forall (sub_self _).symm)

variable [RunAPI] [GridAPI] [LabelAPI] [Micro.ParaPhysAPI] [Micro.TorBoxAPI] [BoxAPI]

theorem stable (hj : 200010 ≤ j) (gap : j + 10 ≤ s) :
    ∃ B, Stable P s j (speed l) B ∧
      ∀ v : D, v.Class 2 univ → wave (speed l) B v = l.raw v := by
  refine ⟨lower l, fun a ha hv => ?_, fun v hc => h.wave_eq (speed l) hc⟩
  have hj' : (200010 : ℝ) ≤ j := by exact_mod_cast hj
  have si := h.similar hj (by linarith) ha hv
  have fit := hv.mono fun hv => h.fit_hybrid hv
  obtain ⟨C, hr⟩ := LabelAPI.regular si h.est fit
  have hw : Reactor.Warm (hybrid l a) (shopE r) s j univ :=
    { high := by linarith
      gap := gap
      span := .of_forall .univ
      st := ⟨_, .of_forall rfl⟩
      regular := ⟨_, C, hr⟩
      actual := .of_forall h.est.layout.choice
      k := .of_forall h.est.layout.k
      window := hr.mono fun hr => hr.delay.window_univ
      fixed := ⟨l.delay.span, .of_forall fun _ => rfl⟩
      lc := (Tri_valid.evValid.add
        ((lc_hybrid ha).bound.tri_of_le (by linarith) (by omega))
        (Tri_valid.bound_const h.lc)).congr (.of_forall (sub_add_cancel _ _))
      sender := fun i hi => by
        simp only [delay_hybrid]
        exact Tri_valid.bound_const (h.sender i (by exact hi.exists.choose_spec)) }
  obtain ⟨H, hH⟩ := invertible (hv.mono fun hv => h.period_hybrid hv)
    hw (h.nearby _ si fit)
  refine ⟨H, fun δ f hf hd => ?_⟩
  obtain ⟨hm, hb, he⟩ := hH δ f hf hd
  refine ⟨hm, hb, ?_⟩
  filter_upwards [he, hb.mem] with i he hb
  obtain ⟨_, hb⟩ := hb
  obtain ⟨z, hz, hc⟩ := Tri_class_rep (k := 2) hb (by push_cast; linarith)
    (by omega) .univ
  rw [show z = H f from funext fun _ => hz trivial] at hc
  exact ((h.wave_eq a hc).trans (h.op_eq a hc).symm).trans he

end Robust

end Hybrid

/-!
## Base-wave input from the IV stability mechanism
-/

section MechanismProof

variable {m γ k j : ℕ} {P r : ℝ} {e : Setup} {u : U}

private lemma gap (n : Counts m k j) : PB.Gap m k := by
  unfold Counts at n
  refine ⟨?_, k+1, by omega, by simp, ?_⟩
  · norm_num [Machine.threshold]
    exact_mod_cast (show _ by omega)
  · exact_mod_cast (show k+1+2 ≤ m by omega)

variable [ClipAPI]

private lemma speed_eq (h : Station m γ P r e u) :
    speed ((e.expand 0).auxMach γ .x u) = coeff u := by
  funext t x
  rw [speed, h.ready.windLC (fun _ _ => trivial) .x t (mem_univ x)]
  rfl

variable [PanelAPI]

private lemma boreas (n : Counts m k j) (hP : 1 ≤ P)
    (h : Station m γ P r e u) :
    PB.Boreas (e.expand 0) γ u (ke r) (shopE r) P k :=
  PB.boreasE h.hall hP (fun t x _ => h.ready t x trivial) (gap n)

variable [RegAPI] [LabelAPI]

private lemma valid (n : Counts m k j) (hP : 1 ≤ P)
    (h : Station m γ P r e u) :
    Valid P (coeff u) := by
  rw [← speed_eq h]
  have hb := boreas n hP h
  exact valid_speed (hb.est .x) (hb.fit .x (hb.est .x).sender_per)

variable [RunAPI] [StabilityAPI] [BenchLAS] [Gear.TurnAPI]
  [ThermostatAPI] [Gear.ThermalLaw] [GridAPI]
  [Micro.ParaPhysAPI] [Micro.TorBoxAPI] [BoxAPI]

public theorem makeMechanism : Mechanism where
  valid := valid
  stable {m γ k j P r e u θ} n hi h ha := by
    have hm : PB.Mild θ (e.expand 0) u P (ke r) :=
      ⟨ha.valid, ha.damped, ha.zephyr⟩
    refine ⟨hm.one, ?_⟩
    have hb := boreas n hm.one h
    unfold Counts at n
    have hk : (32 : ℝ) ≤ k := by exact_mod_cast (show 32 ≤ k by omega)
    have hp := hb.powerful .x hm ha.stable hk
      (by exact_mod_cast (show k ≤ θ.S by omega)) (by linarith)
    have ht := hb.heat .x (n := k) le_rfl
    have hr : Robust P r k j ((e.expand 0).auxMach γ .x u) :=
      { est := hp.est
        fit := hb.fit .x hp.est.sender_per
        lc := by
          obtain ⟨_, h⟩ := ht.lc
          exact ⟨_, Tri_of_le h le_rfl (by omega)⟩
        sender := fun i hi => by
          obtain ⟨_, h⟩ := ht.sender i hi
          exact ⟨_, Tri_of_le h le_rfl (by omega)⟩
        nearby := fun _ hs hf => (hp.near hs hf).rate (by norm_num) }
    rw [← speed_eq h]
    obtain ⟨B, hs, he⟩ := hr.stable (by omega)
      (by exact_mod_cast (show j + 10 ≤ k by omega))
    refine ⟨B, hs, fun v hv => (he v hv).trans ?_⟩
    exact funext fun t => funext fun _ => h.ready.windRaw (fun _ _ => trivial) .x v t trivial

end MechanismProof

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Regauge.makeMechanism

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Regauge
