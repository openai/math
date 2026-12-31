module

public import OAI.MathematicalPhysics.VacuumCollapse.IVEastRebaseAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gear.Zephyr
public import OAI.MathematicalPhysics.VacuumCollapse.IVTaylorAPI
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Taylor.Proof
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.IVMcRepairCyclic
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.WiringGauge
import all OAI.MathematicalPhysics.VacuumCollapse.Stabilization.East.Germ
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Cuff
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.East

open scoped Names

open_stabilization_methods

open Stabilization

/-! Rebasing inherits gauge smoothness from the Taylor estimates. -/

set_option autoImplicit false
noncomputable section
section
open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix
open Stabilization.Branching

open Set Filter SmoothBranching.Ultra Stabilization.Branching.Ultra SmoothBranching.Ha Stabilization.Branching.Ha SmoothBranching.EAlg Stabilization.Branching.EAlg SmoothBranching.Ground Stabilization.Branching.Ground SmoothBranching.Micro Stabilization.Branching.Micro
open scoped Topology ContDiff ENat Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "U" => Ground (Ten ℝ)

section

variable {θ : Turf} {γ k : ℕ} {P : ℝ} {s : Setup} {u : U}

private theorem two (low : 600000 ≤ k) : (2 : ℕ∞) ≤ k := by
  exact_mod_cast (le_trans (by decide : 2 ≤ 600000) low)

private theorem locusWest (h : West.Stable θ γ P k s u) : s.locus ⊆ sp ⁻¹' ki :=
  fun z hz => le_trans (show rad (sp z) ≤ 0.120 from le_of_lt (h.hall.setup.supp hz)) (by norm_num)

private theorem change_extension [Gear.ZephyrAPI] (h : West.Stable θ γ P k s u)
    {v : U} (hv : Profile k v) (hp : Function.Periodic v P)
    (he : ∀ t, ∀ x ∈ ki, u t x = v t x) :
    West.Stable θ γ P k s v ∧
      ∀ t, ∀ x ∈ ki, s.shrink.C u t x = s.shrink.C v t x := by
  have hv2 := hv.of_le (two h.low)
  have g : Germ (sp ⁻¹' ki) s u s v :=
    ⟨locusWest h, ⟨_,rfl⟩,
      jets_core (fun _ hz => closure_sp_ki hz) (h.hall.profile.of_le (two h.low)) hv2 he,
      fun _ _ _ => rfl⟩
  have hm (z) (hz : sp z ∈ ki) : met v z = met u z :=
    congrArg _ (he _ _ hz).symm
  have good (t x) (hx : x ∈ ki) : Reduced.Good (v t x) :=
    he t x hx ▸ h.hall.good t x hx
  refine ⟨⟨⟨h.valid, h.low, h.one, ⟨h.hall.setup,hv,hp,good,?_⟩, ?_,
    g.damped (-1) (fun _ hx => hx) h.damped, ?_⟩,
    g.armored (-1) (fun _ hx => hx) h.armored⟩,
    fun t x hx => g.C (-1) (by simpa using hx)⟩
  · intro z hz
    rw [hm _ hz.2]
    exact h.hall.out z hz
  · intro t x hx
    rw [← he _ _ hx]
    exact h.ready t x hx
  · obtain ⟨ν, hn, hz⟩ := h.zephyr
    refine ⟨ν, hn, hz.eqOn ?_ ?_ hm⟩
    · intro z
      simp [met, uncurry, sp_add, hp _]
    · intro z hz
      have hg : Reduced.Good (v.uncurry z) := good _ _ hz
      refine ⟨Reduced.decode_cd hv2.cd.contDiffAt, ?_⟩
      exact (hv2.cd.continuous.continuousAt.eventually
        (Reduced.isOpen_good.mem_nhds hg)).mono fun _ g => (Reduced.sliced_decode _).mpr g

section
variable [ClipAPI]

private theorem westRight (hs : s.RightI ↑(k+1 : ℕ) P) (hr : Ready γ univ u)
    (hu : Profile ↑(k+1 : ℕ) u) (hp : Function.Periodic u P) :
    (s.recenter (-1) u).RightI k P := by
  push_cast at hs hu
  exact hs.recenter hr hu hp

private theorem eastRight (hs : s.RightE ↑(k+1 : ℕ) P) (hr : Ready γ univ u)
    (hu : Profile ↑(k+1 : ℕ) u) (hp : Function.Periodic u P) :
    (s.rebase u).RightE k P := by
  push_cast at hs hu
  exact hs.rebase hr hu hp

private theorem westZero [West.BaseAPI] (h : West.Stable θ γ P (k+1) s u)
    (hr : Ready γ univ u) (low : 600000 ≤ k)
    (hc : ∀ t, ∀ x ∈ ki, s.shrink.C u t x = 0) :
    West.Stable θ γ P k (s.recenter (-1) u) u :=
  have hs := westRight h.hall.setup hr h.hall.profile h.hall.periodic
  have g := Germ.of_recenter (-1) (fun _ hz => closure_sp_ki hz) (locusWest h)
    (h.hall.setup.smooth.localS.of_le (two h.low)) (hs.smooth.localS.of_le (two low))
    hc (fun _ _ _ => rfl)
  have h := h.mono low k.le_succ
  { h with
    hall := { h.hall with setup := hs }
    damped := g.damped (-1) (fun _ hx => hx) h.damped
    armored := g.armored (-1) (fun _ hx => hx) h.armored }

private theorem eastZero [BaseAPI] (h : Stable θ γ P (k+1) s u)
    (low : 600000 ≤ k)
    (hc : ∀ t, ∀ x ∈ core, (s.expand 0).C u t x = 0) :
    Stable θ γ P k (s.rebase u) u :=
  have hs := h.hall.studio.setup
  have hs' := eastRight hs h.ready h.hall.profile h.hall.periodic
  have hl : s.locus ⊆ sp ⁻¹' core := fun _ hz =>
    ⟨le_trans (by norm_num) (hs.supp hz).1.le, (hs.supp hz).2.le.trans (by norm_num)⟩
  have g := Germ.of_recenter 1 (fun _ hz => closure_sp_ke (by norm_num) hz) hl
    (hs.smooth.localS.of_le (two h.low)) (hs'.smooth.localS.of_le (two low))
    hc (fun _ _ _ => rfl)
  have h := h.mono low k.le_succ
  { h with
    hall := { h.hall with studio := { h.hall.studio with setup := hs', valid := Setup.valid_zero } }
    damped := g.damped 1 (fun _ hx => hx) h.damped
    armored := g.armored 1 (fun _ hx => hx) h.armored }

end

variable {u' : Hy U}

private theorem keys (a : ℝ) {t : Setup} {v : U} (h : s.Keys t) :
    (s.recenter a u).Keys (t.recenter a v) :=
  ⟨h.span,h.nx,h.nc,h.na⟩

variable [ClipAPI]

private theorem ready_near (hr : Ready γ univ u) (hk : 1 ≤ k)
    (hu : Profile k u) (hp : Function.Periodic u P) (pos : 0 < P)
    (hu' : Ev (Profile k u')) (hp' : Ev (Function.Periodic u' P))
    (he : u'-u ≺₀g[Iso k univ] 1) : Ev (Ready γ univ u') := by
  have aux {v : U} (hv : Profile k v) (hp : Function.Periodic v P) :=
    cyclic_mem.mpr ⟨fun _ _ => hv.per _, hp, hv.iso hp pos⟩
  refine cyclic_valid.around_uf_iff.mp (hr.around_cyclic (aux hu hp) pos hk)
    u' (he.map ((hu'.and hp').mono fun h _ hx => ?_))
  obtain ⟨_,h⟩ := cyclic_valid.sub_mem (aux h.1 h.2) (aux hu hp)
  exact ⟨h.1,hx⟩

end

/-! ## Continuity through one order loss -/

section

open Stabilization.Taylor

variable {k γ : ℕ} {a P : ℝ} {s : Setup} {u : U}

private def targetW : Vec ℝ →L[ℝ] Setup.Wire :=
  (ContinuousLinearMap.inl ℝ _ _).comp Scene.targetL

private def liftW : Ground (Vec ℝ) →ₗ[ℝ] (ℕ → Ground Setup.Wire) where
  toFun y _ t x := targetW (y t x)
  map_add' a b := funext fun _ => funext fun t => funext fun x =>
    map_add targetW (a t x) (b t x)
  map_smul' a b := funext fun _ => funext fun t => funext fun x =>
    map_smul targetW a (b t x)

private theorem liftW_bound :
    ((Iso k univ).op (Setup.iso k)).mem liftW :=
  ⟨_, norm_nonneg targetW, fun _ _ h =>
    ⟨mul_nonneg (norm_nonneg _) (Iso_valid.nonneg h), fun _ => Iso_clm h targetW⟩⟩

private theorem wires (s : Setup) (a : ℝ) (u : U) :
    (s.recenter a u).wires = s.wires + liftW (-(s.plain a).C u) := by
  rw [Setup.recenter_def]
  funext i t x
  exact Prod.ext rfl (add_zero (s.wires i t x).2).symm

variable [ClipAPI]

private theorem offset [Taylor.API] (hk : 1 ≤ k) (hs : Shape (k+1 : ℕ∞) (s.plain a))
    (hp : s.Periodic P) (hr : Ready γ univ u) (hu : (Cyclic P (k+2)).mem u) (n : ℕ) :
    (Cyclic P (k+2)).SmoothNear (Cyclic P k) n (fun v => -(s.plain a).C v) u :=
  (((Taylor.API.smooth_cyclic γ hs (hp.plain _) hk).gauge n hu).congr
    ((hr.around_cyclic hu hp.pos (by omega)).mono fun _ h => h.Cfull _)).neg

variable [Wiring.API]
set_option synthInstance.maxSize 2048

private theorem wires_small
    (hs : Shape (k+1 : ℕ∞) (s.plain a))
    (hp : s.Periodic P) (hr : Ready γ univ u)
    (hu : Profile (k+1 : ℕ∞) u) (hup : Function.Periodic u P)
    {s' : Hy Setup} {u' : Hy U}
    (hs' : Ev (Shape (k+1 : ℕ∞) (s'.plain a)))
    (keys : Ev (s.Keys s')) (hr' : Ev (Ready γ univ u'))
    (hu' : Ev (Profile 1 u'))
    (hw : s'.wires - s.wires ≺₀g[Setup.iso (k+1)] 1)
    (he : u'-u ≺₀g[Iso (k+1) univ] 1) :
    (s'.recenter a u').wires - (s.recenter a u).wires ≺₀g[Setup.iso k] 1 := by
  have st : NearStage k univ (s.plain a) (s'.plain a) := by
    refine ⟨Stage.fixed (.of_forall Wiring.Time.univ) hs (hp.plain _),hs',keys,
      hw.map (.of_forall fun r h => ⟨h, ?_⟩)⟩
    simp only [Gauge.pull]
    rw [Prod.snd_sub, show (s'.plain a).sheet.2 = (s.plain a).sheet.2 from rfl,
        sub_self]
    exact ((Score_valid (k := k+1)).mono Score_valid.zero
      (Setup.iso_valid.nonneg h)).2
  have hh : Profile ((k+1 : ℕ) : ℕ∞) u := by simpa using hu
  have e := Taylor.gauge_est_low st
    (.of_forall ((hu.of_le (by simp : ((1 : ℕ) : ℕ∞) ≤ k+1)).class))
    (hu'.mono fun h => Profile.class (by simpa using h))
    (Iso_valid.bound_const (hh.iso hup hp.pos)) he γ
  obtain ⟨C,_,hC⟩ := liftW_bound (k := k)
  have w : liftW (-(s'.plain a).C u') - liftW (-(s.plain a).C u) ≺₀g[Setup.iso k] 1 :=
    (Iso_evValid.neg e).map_constant C (hr'.mono fun h _ he => by
      rw [h.Cfull, hr.Cfull] at he
      rw [← map_sub, ← neg_sub']
      exact hC he)
  have hw0 : s'.wires - s.wires ≺₀g[Setup.iso k] 1 :=
    hw.map (.of_forall fun _ h => Setup.iso_of_le h le_self_add)
  exact (Setup.iso_valid.evValid.add hw0 w).congr
    (.of_forall (by intro; rw [wires, wires, add_sub_add_comm]))

end

open Stabilization.Taylor

variable [ClipAPI] [Taylor.API] [Wiring.API] [BaseAPI] [West.BaseAPI] [Gear.ZephyrAPI]

set_option synthInstance.maxSize 2048 in
public theorem makeRebaseAPI : RebaseAPI where
  smooth_local {k γ a P s u} hk hs hp hr hu n := by
    have h0 : Profile k s.localS :=
      (hs.of_le (j := k) le_self_add).smooth.setup.localS
    have h1 : (Cyclic P k).mem s.localS :=
      cyclic_mem.mpr ⟨fun _ _ => h0.per _, hp.localS, h0.iso hp.localS hp.pos⟩
    have h := offset hk hs hp hr hu (n+1)
    have g := ((smoothNear_cyclic Scene.targetL.contDiff h.apply_mem).comp
      (f := fun v => -(s.plain a).C v) h (by omega)).of_le (Nat.le_succ n)
    exact ((Gauge.SmoothNear.const cyclic_valid cyclic_valid hu h1).add g).congr
      (Eventually.of_forall fun v => (s.recenter_localS a v).symm)
  smooth_wires {k γ a P s u} hk hs hp hr hu n := by
    obtain ⟨_,_,ht⟩ := hs.timed
    have h0 : (Setup.iso k).mem s.wires :=
      (hs.of_le (j := k) le_self_add).smooth.setup.iso hp ht.setup
    have h := ((offset hk hs hp hr hu n).change_tgt Iso_valid op_cyclic_iso).map
      Setup.iso_valid liftW liftW_bound
    exact ((Gauge.SmoothNear.const cyclic_valid Setup.iso_valid hu h0).add h).congr
      (Eventually.of_forall fun v => (wires s a v).symm)

  change_extension := change_extension
  dF {θ γ P k s u} h {s' v} h' hc he hs w t x hx := by
    have hk : sp ⁻¹' ki ⊆ closure (interior (sp ⁻¹' ki)) := fun _ hz => closure_sp_ki hz
    have l := two h.low
    have g : Germ _ s u s' v :=
      ⟨locusWest h, hc,
        jets_core hk (h.hall.profile.of_le l) (h'.hall.profile.of_le l) he,
        fun _ _ hx => congrArg Prod.fst (jets_core hk
          (h.hall.setup.smooth.localS.of_le l)
          (h'.hall.setup.smooth.localS.of_le l) hs hx)⟩
    exact g.deval (-1) orthodox w (by simpa using hx)
  recenter := westZero
  recenter_close {θ γ P k s u} h hr {s' u'} hc := by
    have hs := h.hall.setup
    have hr' := ready_near hr (Nat.succ_pos _) h.hall.profile h.hall.periodic hs.periodic.pos
      hc.profile hc.periodic hc.field
    have hd := hc.lower k.le_succ
    refine ⟨hc.keys.mono (keys _), ?_, ?_, hd.profile, hd.periodic, hd.field⟩
    · exact (((hc.setup.and hr').and hc.profile).and hc.periodic).mono fun f =>
        westRight f.1.1.1 f.1.1.2 f.1.2 f.2
    · exact wires_small (by simpa using! hs.shape) hs.periodic hr
        (by simpa using h.hall.profile) h.hall.periodic
        (hc.setup.mono fun t => by simpa using! t.shape) hc.keys hr'
        (hc.profile.mono fun h => h.of_le (by simp)) hc.wires hc.field

  rebase := eastZero
  rebase_close {θ γ P k s u} h {s' u'} hc := by
    have hs := h.hall.studio.setup
    have hr := h.ready
    have hr' := ready_near hr (Nat.succ_pos _) h.hall.profile h.hall.periodic hs.periodic.pos
      hc.profile hc.periodic hc.field
    have hd := hc.lower k.le_succ
    refine ⟨hc.keys.mono (keys _), ?_, ?_, hd.profile, hd.periodic, hd.field⟩
    · exact (((hc.setup.and hr').and hc.profile).and hc.periodic).mono fun f =>
        eastRight f.1.1.1 f.1.1.2 f.1.2 f.2
    · exact wires_small (by simpa using! hs.shape 0) hs.periodic hr
        (by simpa using h.hall.profile) h.hall.periodic
        (hc.setup.mono fun t => by simpa using! t.shape 0) hc.keys hr'
        (hc.profile.mono fun h => h.of_le (by simp)) hc.wires hc.field

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.East.makeRebaseAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.East
