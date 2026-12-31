module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabAlmanacThermostat
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabPhiCloth
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabWorkshopRunAPI
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Sensor
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Param.CalTurfArith
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab

/-!
# Estimates near ordinary profiles

For chamber I. We separate two mostly independent checks:

* At reference and nearby trials (`Familiar`), the finite-slab
  estimates have uniform costs at the levels used in `Report`.
  Hence we obtain a `Report` as soon as we have a fixed-constant
  `CheckB`. This part doesn't need the renewal geometry.
* With that geometry we get uniform `CheckB`s. Here the rack must
  admit the detuning; also to operate at nonzero detuning we need
  the baffle assumption.

Finally, in the zero-detuning case, we can also recover actual
`Mellow` geometry (with stronger nearness hypotheses).
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix SmoothBranching.Ultra.UPar
open SmoothBranching

open Set Filter Branching.Ha SmoothBranching.Ha Branching.Gear SmoothBranching.Gear Branching.EAlg SmoothBranching.EAlg Branching.Micro SmoothBranching.Micro Branching.Ground SmoothBranching.Ground SmoothBranching.Ultra
open scoped Topology Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

variable {θ : Turf}

structure Take.Familiar (τ : Take θ) (σ : Hy (Take θ)) : Prop where
  period : Ev (σ.P = τ.P)
  damp : Ev (σ.damp = τ.damp)
  keys : Ev (τ.setup.Keys σ.setup)
  wires : σ.setup.wires - τ.setup.wires ≺₀g[Setup.iso 500000] 1
  field : σ.u - τ.u ≺₀g[Iso 500000 univ] 1

set_option synthInstance.maxSize 1024 in
theorem Take.Familiar.refl (τ : Take θ) : τ.Familiar τ where
  period := .of_forall rfl
  damp := .of_forall rfl
  keys := .of_forall (Setup.Keys.refl _)
  wires :=
    have h : (Setup.iso 500000).Valid := Gauge.pi_valid fun _ => Iso_valid
    h.evValid.zero.congr (.of_forall (sub_self _).symm)
  field := Iso_valid.evValid.zero.congr (.of_forall (sub_self _).symm)

variable [Cusp.Engine]

structure Take.Home (τ : Take θ) (σ : Hy (Take θ)) : Prop extends Take.Familiar τ σ where
  ref : τ.Live 500000
  actual : Ev (σ.Live 500000)

theorem Take.Live.home {τ : Take θ} (h : τ.Live 500000) : τ.Home τ :=
  ⟨Take.Familiar.refl τ, h, .of_forall h⟩

class FamiliarAPI [Cusp.Engine] : Prop where
  familiar {θ : Turf} {τ : Take θ} {σ : Hy (Take θ)} (h : τ.Near σ)
      (hv : θ.Valid) : τ.Familiar σ

  season {θ : Turf} {τ : Take θ} (h : τ.Live 500000) :
    Season τ.scene τ.P τ.u ki
  realizes {θ : Turf} {τ : Take θ} (h : τ.Live 500000)
      {p : Props} (hr : Ready p.γ ki τ.u) :
    Realizes τ.P ki (τ.scene.lc τ.u) (τ.mach p).w

  regular_machines {θ : Turf} {τ : Take θ} {σ : Hy (Take θ)} (h : τ.Home σ)
      {p : Props} (hr : Ev (Ready p.γ ki σ.u)) :
    ∃ C : ℝ, Ev ((σ.real p).Regular shopI 200000 univ C) ∧
      Ev ((σ.mach p).Regular shopI 200000 univ C)

  tends_machine {θ : Turf} {τ : Take θ} {σ : Hy (Take θ)} (h : τ.Home σ) (p : Props) :
    ∀ z, TendsCAt 200000 uf (fun i => Ground.uncurry ((@σ i).mach p).w)
      (Ground.uncurry (τ.mach p).w) z

  tends_metric {θ : Turf} {τ : Take θ} {σ : Hy (Take θ)} (h : τ.Home σ) :
    TendsCOn 200000 uf (fun i => (@σ i).I) τ.I univ

  ready_actual {θ : Turf} {τ : Take θ} {σ : Hy (Take θ)} (h : τ.Home σ)
      {γ : ℕ} (hr : Ready γ ki τ.u) :
    Ev (Ready γ ki σ.u)

  dry_actual {θ : Turf} {τ : Take θ} {σ : Hy (Take θ)} (h : τ.Home σ)
      (hd : τ.Dry) : Ev σ.Dry

namespace Take.Near

export FamiliarAPI (familiar)
end Take.Near

namespace Take.Live

export FamiliarAPI (season realizes)
end Take.Live

namespace Take.Home

export FamiliarAPI (regular_machines tends_machine tends_metric ready_actual dry_actual)

/-! ### Prices -/

variable [RunAPI] {τ : Take θ} {σ : Hy (Take θ)} {p : Props}
  {a z : Hy ℝ}

theorem plan_para [FamiliarAPI] (h : τ.Home σ)
    (hr : Ev (Ready p.γ ki σ.u)) (haz : Ev (a < z)) (hw : z - a ≲ 1) :
    Machine.Plan .base (σ.mach p) shopI 200000 a z := by
  obtain ⟨C, -, hC⟩ := h.regular_machines hr
  exact Machine.plan_basic _ (hC.mono fun g => g.mono (subset_univ _)) haz
    (.of_forall (fun h => (h rfl).elim)) hw ⟨_, .of_forall rfl⟩
    ⟨_, .of_forall rfl⟩ ⟨_, h.damp⟩ ⟨1, one_pos, .of_forall (fun h => (h rfl).elim)⟩

theorem priced_both (h : τ.Home σ)
    {j r : ℝ} (hj : 1 ≤ j) (hjr : j ≤ r + 1)
    {C : Hy ℝ} (hc : C ≲ 1)
    (hr : Ev ((σ.real p).Regular shopI r univ C)) :
    priced .base (σ.real p) j ∧ priced .base (σ.real p).free j := by
  obtain ⟨D, -, hc⟩ := hc
  have hr' : Ev ((σ.real p).Regular shopI r univ D) := by
    filter_upwards [hr, hc] with _ g hc
    exact g.weaken g.reg le_rfl ((le_abs_self _).trans (by simpa using hc))
  constructor
  · intro a z haz ha hw
    have ht : Machine.Plan .base (σ.real p) shopI r a z :=
      Machine.plan_basic _ (hr'.mono fun g => g.mono (subset_univ _)) haz ha hw
        ⟨_, .of_forall rfl⟩ ⟨_, .of_forall rfl⟩ ⟨_, h.damp⟩
        ⟨_, h.ref.studio.periodic.setup.span_pos, h.keys.mono fun hk _ => hk.span.le⟩
    exact ht.bid j hj (.of_forall (.inl hjr))
  · intro a z haz ha hw
    have ht : Machine.Plan .base (σ.real p).free shopI r a z :=
      Machine.plan_basic _ (hr'.mono fun g => g.free.mono (subset_univ _)) haz ha hw
        ⟨_, .of_forall rfl⟩ ⟨_, .of_forall rfl⟩ ⟨_, h.damp⟩
        ⟨1, one_pos, .of_forall (fun h => (h rfl).elim)⟩
    exact ht.bid j hj (.of_forall (.inl hjr))

theorem report [FamiliarAPI] (h : τ.Home σ) {C : ℝ} (hc : Ev (CheckB p σ C)) :
    Report .base p σ where
  slow := ⟨⟨_, .of_forall rfl⟩, ⟨_, .of_forall rfl⟩,
    Budget.base.of_bound (.const _), Budget.base.of_bound (.const _)⟩
  check := ⟨C, Budget.base.of_bound (.const _), hc⟩
  para j hj _ _ haz _ hw :=
    (h.plan_para (hc.mono CheckB.ready) haz hw).bid j hj
      (.of_forall (.inr ⟨by simp [mach, Scene.mach, Props.choice], rfl⟩))
  real _ _ hj hjr _ hc hr := h.priced_both hj hjr (Budget.bound_base.mp hc) hr

end Take.Home

theorem Check.report [RunAPI] [FamiliarAPI] {p : Props} {τ : Take θ}
    (h : Check p τ) (hl : τ.Live 500000) :
    Report .base p τ :=
  let ⟨_, h⟩ := h
  hl.home.report (.of_forall h)

/-! ### Uniform check for admitted trials -/

/-- Renewal checks uniform near the reference. We use detuning when a baffle is
available; otherwise only frequency zero. -/
structure Take.Loaded (τ : Take θ) (r : Rack) (p : Props) (C : ℝ) : Prop where
  base : CheckB p τ C
  check {σ : Hy (Take θ)} (h : τ.Home σ)
      (ha : Ev (r.Admit θ σ.P σ.k σ.I))
      (hb : Ev (σ.k = 0) ∨ r.Baffled θ τ.P τ.I τ.damp) :
    Ev (CheckB p σ C)

class LoaderAPI [Cusp.Engine] [Climate] : Prop where
  eventually_loaded {θ : Turf} {τ : Take θ} {r : Rack}
      (hm : τ.Mellow r) (hl : τ.Live 500000) :
    ∀ᶠ γ in atTop, ∃ p : Props, p.γ = γ ∧ ∃ C, τ.Loaded r p C

  mellow_actual {θ : Turf} {τ : Take θ} {σ : Hy (Take θ)} (h : τ.Home σ)
      {r : Rack} (hm : τ.Mellow r)
      (hi : σ.u - τ.u ≺₀g[Iso 20000000 univ] 1)
      (hs : ‖σ.frame 0 - τ.frame 0‖ ≺₀ 1)
      (hk : Ev (σ.k = 0)) (hz : Ev (∀ n ∈ r.nodes, r.detune σ.I n = 0)) :
    Ev (σ.Mellow r)

namespace Take.Mellow

export LoaderAPI (eventually_loaded)
end Take.Mellow

namespace Take.Home

export LoaderAPI (mellow_actual)
end Take.Home

theorem Take.Mellow.exists_loaded [Climate] [LoaderAPI] {τ : Take θ} {r : Rack}
    (hm : τ.Mellow r) (hl : τ.Live 500000) :
    ∃ p C, τ.Loaded r p C :=
  let ⟨_, p, _, h⟩ := (hm.eventually_loaded hl).exists
  ⟨p, h⟩

theorem Take.Mellow.rated [Climate] [ClimateAPI] [ThermostatAPI] [ThermalLaw] [FamiliarAPI]
    {τ : Take θ} {r : Rack} (hm : τ.Mellow r) (hl : τ.Live 500000) :
    Rated τ.P ki τ.I (τ.scene.lc τ.u) 1 :=
  (hl.season.rates hm.dry (congrArg Scene.paint hl.shrink)
    hm.warm.zephyr (by upar at hl.valid.tower) (by norm_num) le_rfl).1

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab
