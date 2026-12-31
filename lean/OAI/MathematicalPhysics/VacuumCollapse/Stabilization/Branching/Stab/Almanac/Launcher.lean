module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabAlmanacGreenhouse
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabWorkshopRenewalAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabWorkshopDelayAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Param.CalTurfArith
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Rings
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Almanac

/-!
# Launching the renewal estimate

For chamber I near a mellow reference. Mechanism shared in the base
and laser settings; actual renewal estimates may use auxiliary
potentials off chamber.

* Select stencil length using the slack in the rates.
* When the high pass scale (dyad) is huge even compared with budget,
  obtain power estimates by He, and hence chamber decay at budgeted
  cost by transfer.
* In the base setting finish by internalizing these conclusions:
  return to a fixed scale, uniform also in the nearby trials.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix SmoothBranching.FilterAll SmoothBranching.Ultra.Grow
open SmoothBranching

open Set Branching.Ha SmoothBranching.Ha Ha.Bench Branching.Gear SmoothBranching.Gear Branching.EAlg SmoothBranching.EAlg Branching.Micro SmoothBranching.Micro Branching.Ground SmoothBranching.Ground Branching.Ultra SmoothBranching.Ultra Filter
open scoped ENat ContDiff Matrix.Norms.Elementwise Topology
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

set_option synthInstance.maxSize 2048

open scoped FastGround AlmanacFast

variable {θ : Turf} {τ : Take θ} {r : Rack}

def slack (θ : Turf) : ℝ := 0.001 / θ.S

section
open scoped SmoothBranching.Ultra.UPar

variable [Cusp.Engine] [Climate]

structure Dawn (τ : Take θ) (r : Rack) (γ : ℕ) : Prop where
  live : τ.Live 500000
  mellow : τ.Mellow r
  ready : Ready γ ki τ.u

namespace Dawn

variable {γ : ℕ} (h : Dawn τ r γ)

structure Length (θ : Turf) (P : ℝ) (len : ℕ) : Prop where
  pos : 0 < len
  design : He.Design ballStencil len (Real.exp (slack θ * P))

include h

theorem big : 1000 ≤ (θ.S : ℝ) := by upar at h.live.valid.tower

theorem range : slack θ ∈ Icc 0 0.1 := by
  have := h.big
  unfold slack
  constructor
  · positivity
  · rw [div_le_iff₀ (by linarith only [h.big])]
    linarith only [h.big]

theorem lower : -2 ≤ checkRate θ := by
  rw [checkRate, le_neg, div_le_iff₀ (by linarith only [h.big])]
  linarith only [h.big]

theorem length [He.RenewalAPI] : ∃ len, Length θ τ.P len := by
  have hs : 0 < slack θ := div_pos (by norm_num) (by linarith only [h.big])
  exact ((eventually_gt_atTop 0).and
    (He.RenewalAPI.design ballStencil (Real.one_lt_exp_iff.mpr
      (mul_pos hs (zero_lt_one.trans_le h.live.one))))).exists.imp
        fun _ h => ⟨h.1, h.2⟩

theorem rate [ClimateAPI] {j : ℝ} (hj : θ.S - 0.12 ≤ j) :
    1 - τ.rates.κ * (j - 1/2) < checkRate θ - slack θ := by
  have hi : (θ.S : ℝ)⁻¹ ≤ 0.001 :=
    (inv_anti₀ (by norm_num) h.big).trans (by norm_num)
  have hk := h.mellow.warm.laws.positive
  have hu := (abs_lt.mp h.mellow.warm.laws.planned).2.trans_le hi
  unfold Turf.Splan at hu
  have hks : (θ.S : ℝ)⁻¹ ≤ τ.rates.κ := by
    simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hk)
      (show τ.rates.κ⁻¹ ≤ θ.S by linarith only [hu])

  have hl : τ.rates.κ⁻¹ + 0.051 < j - 1/2 := by linarith only [hu, hj]
  unfold checkRate slack
  rw [div_eq_mul_inv (0.05 : ℝ), div_eq_mul_inv (0.001 : ℝ)]
  linarith only [hks, mul_lt_mul_of_pos_left hl hk, mul_inv_cancel₀ hk.ne']

end Dawn

variable {γ : ℕ}

abbrev Coeff := Ground (WJ.LC SymIx ℝ)

def swap (s : Take θ) (p : Props) (z : Coeff) : Machine SymIx :=
  {s.mach p with lc := z}

def back (s : Take θ) (γ : ℕ) :=
  (s.mach ⟨γ, 0, 0, 0⟩).w

/-- Setup for renewal. `z` can modify the potential outside the chamber.
Its machine has to be prepared in the He sense. -/
structure Pad (b : Budget) (τ : Take θ) (r : Rack) (γ : ℕ)
    (s : Hy (Take θ)) (p : Hy Props) (z : Hy Coeff) : Prop where
  dawn : Dawn τ r γ
  period : Ev (s.P = τ.P)
  damp : Ev (s.damp = τ.damp)
  roomy : Ev (Roomy s p)
  whole : Ev ((s.mach p).Ready shopI 200000 univ)
  aux : Ev ((swap s p z).Ready shopI 200000 univ)
  agree : Ev (∀ t, EqOn (z t) ((s.mach p).lc t) shopI.out)
  rotates : Ev (Rotates s.P ki s.I (swap s p z).w)
  prep : He.Prepared b τ.P (back τ γ) (swap s p z).w τ.damp s.k p.choice
  weather : Weather θ τ.P τ.rates.κ τ.red τ.I r s.k s.I
  baffle : Ev (s.k = 0) ∨ r.Baffled θ τ.P τ.I τ.damp

variable {b : Budget} {s : Hy (Take θ)} {p : Hy Props} {z : Hy Coeff}

namespace Pad

variable (h : Pad b τ r γ s p z)

include h

theorem match_ok : Ev (He.Match τ.P (swap s p z).w (swap s p z).w) := by
  filter_upwards [h.rotates, h.period] with _ hr hp
  rw [He.Match, ←hp, hr.period.eq]

theorem freq :
    Ev (s.k = 0) ∨ Ev (1 ≤ s.k) ∧ r.Baffled θ τ.P τ.I τ.damp := by
  rcases h.baffle with h | hb
  · exact .inl h
  · exact (ev_or.mp (show Ev (s.k = 0 ∨ 1 ≤ s.k) from
      h.roomy.mono fun g => g.studio.freq)).imp_right fun h => ⟨h, hb⟩

variable [FamiliarAPI]

theorem realizes : Realizes τ.P ki (τ.scene.lc τ.u) (back τ γ) :=
  FamiliarAPI.realizes h.dawn.live (p := ⟨γ, 0, 0, 0⟩) h.dawn.ready

variable [ClimateAPI] [CoolingAPI] [ThermostatAPI] [ThermalLaw]

theorem renew {j v : ℝ} (hj : 4 ≤ j)
    (hv : 1 - τ.rates.κ * (j - 1/2) < v - slack θ) :
    He.Law τ.P (back τ γ) τ.damp s.k ∧
    He.Renew τ.P (back τ γ) j (He.inflate ki) (v - slack θ)
      τ.damp s.k (swap s p z).w :=
  h.weather.renew (h.dawn.mellow.rated h.dawn.live) le_rfl h.realizes
    (h.rotates.mono fun g => g.region)
    (h.rotates.mono fun g _ hz => g.principal _ (interior_subset
      (h.dawn.mellow.warm.laws.keep hz)))
    (by linarith only [hj]) hv h.dawn.live.studio.damp h.freq

end Pad

structure Fling (b : Budget) (τ : Take θ) (p : Hy Props) : Prop where
  length : ∃ len, Ev (p.len = len) ∧ Dawn.Length θ τ.P len
  high : 1 ≺[b] dyad p.n

omit [Cusp.Engine] [Climate] in
theorem Fling.pass (f : Fling b τ p) {I : Type} :
    He.Pass (I := I) b (Real.exp (slack θ * τ.P)) (He.HP ballStencil p.n p.len) :=
  let ⟨_, he, h⟩ := f.length
  .inl ⟨_, _, p.n, h.design, f.high, he.mono fun g => congrArg (He.HP ballStencil p.n) g⟩

omit [Cusp.Engine] [Climate] in
theorem swap_para {s : Take θ} {p : Props} {z : Coeff} : (swap s p z).Para :=
  ⟨(s.mach_para p).1, rfl⟩

variable {C : Hy ℝ}
  [FamiliarAPI] [ClimateAPI] [CoolingAPI] [ThermostatAPI] [ThermalLaw]
  [He.RenewalAPI] [PanelAPI] [TransferAPI] [DelayAPI] [RunAPI] [StateAPI]

namespace Pad

variable (h : Pad b τ r γ s p z) (f : Fling b τ p) (hc : Huge b C)
include h f hc

theorem decay {j v : ℝ} (hj4 : 4 ≤ j)
    (hlo : -2 ≤ v) (hv : 1 - τ.rates.κ * (j - 1/2) < v - slack θ) :
    Ev ((p.drum s).Decay (s.mach p) shopI j (j - 0.01) v C) := by
  obtain ⟨hl, hw⟩ := h.renew hj4 hv
  obtain ⟨U, ho, he, hr⟩ := He.RenewalAPI.renew
    h.dawn.live.one h.realizes.toReel.regular hlo h.dawn.range hl hw
  obtain ⟨χ, hf, hx⟩ := He.exists_fence_inflate
    (He.compact_inflate isCompact_ki).isClosed ho he

  have hone : EqOn χ 1 (copies ki) := copies_eqOn hf.per (fun _ _ => rfl)
    (fun _ hx' => subset_of_mem_nhdsSet hx hx')
  have hm : EqOn χ 1 (shopI.out \ shopI.inner 0) :=
    hone.mono fun _ hx => closure_ballI ▸ subset_closure hx.1
  obtain ⟨A, hA, hg⟩ := hr (.inr hj4) h.prep h.match_ok hf f.pass
  obtain ⟨K, -, ht⟩ := TransferAPI.decay SymIx shopI.st
    (show 1 ≤ j - 0.01 by linarith only [hj4]) (show j - 0.01 ≤ j by linarith only)
  have hc' := hc.upper (s := K * A) (.mul_left (.const K) hA)
  filter_upwards [hg, hc', h.period, h.damp, h.roomy, h.aux, h.whole, h.agree]
    with i hg hc hp hd hs hx hw he
  have ha : (swap s p z).Agree (s.mach p) shopI (p.drum s).slab :=
    ⟨fun t _ => he t, rfl, rfl, fun _ => rfl, rfl⟩
  have hdru := hs.hall.drum_good (p := p)
  refine ha.decay (hx.mono (subset_univ _)) (hw.mono (subset_univ _)) hdru ?_
  rw [← hp, ← hd] at hg
  exact (ht (l := swap s p z) hdru rfl rfl rfl ((hx.mono (subset_univ _)).can (.inr swap_para))
    hf.smooth hf.per hm hg).mono hc

theorem checkB : Ev (CheckB p s C) := by
  have he : Ev (∀ j, checkLevel θ j →
      (p.drum s).Decay (s.mach p) shopI j (j - 0.01) (checkRate θ) C) := by
    have hf : {j | checkLevel θ j}.Finite :=
      (((finite_Icc θ.S (θ.S + 1000000 * θ.B)).image (fun i : ℕ => (i : ℝ))).insert
        (θ.S - 0.12 : ℝ)).subset (t := {j | checkLevel θ j}) <| by
          rintro _ (rfl | ⟨i, hi, rfl⟩)
          · exact .inl rfl
          · exact .inr ⟨i, hi, rfl⟩
    refine hf.eventually_all.mpr fun j hj => ?_
    have hj' : θ.S - 0.12 ≤ j := by
      rcases hj with rfl | ⟨m, hm, rfl⟩
      · exact le_rfl
      · exact (sub_le_self _ (by norm_num)).trans (by exact_mod_cast hm.1)
    exact h.decay f hc (by linarith only [hj', h.dawn.big]) h.dawn.lower (h.dawn.rate hj')
  let j : ℝ := (θ.S * 98 / 100 : ℕ)
  have hj : 4 ≤ j := by unfold j; upar at h.dawn.live.valid.tower
  have hk := h.dawn.mellow.warm.laws.positive
  have hv : 1 - τ.rates.κ * (j - 1/2) < 1.2 - slack θ := by
    linarith only [mul_nonneg hk.le (show 0 ≤ j - 1/2 by linarith only [hj]), h.dawn.range.2]
  have ht := h.decay f hc hj (by norm_num) hv
  obtain ⟨_, hl, hL⟩ := f.length
  exact filter_all _i => ⟨(¡(hc.pos)).le, (¡hl).symm ▸ hL.pos, (¡(h.roomy)).ready, ¡he, ¡ht⟩

end Pad

end

/-! ## Choosing a dyad uniform over an internal family -/

/-- Prove the internal conclusion uniformly for a family `A` at
negligible tolerance. To select a dyad within budget it suffices
to know it at every huge dyad. -/
theorem tune_dyad {α : Type} (b : Budget) (A : Hy (ℝ → Set α))
    (Q : Hy (ℕ → α → Prop))
    (h : ∀ n : Hy ℕ, Huge b (dyad n) →
      ∀ (δ : Hy ℝ) (x : Hy α), δ ≺₀[b] 1 → Ev (x ∈ A δ) → Ev (Q n x)) :
    ∃ n : Hy ℕ, dyad n ≲[b] 1 ∧
      ∀ (δ : Hy ℝ) (x : Hy α), δ ≺₀[b] 1 → Ev (x ∈ A δ) → Ev (Q n x) := by
  obtain ⟨n, hn, he⟩ := He.pick_dyad b
    (fun n _ => ∀ δ x, |δ * dyad n| ≤ 1 → x ∈ A δ → Q n x) (by
      intro n hn
      refine ⟨1, .rfl, ev_forall.mpr fun δ => ev_forall.mpr fun x =>
        ev_imp.mpr fun hδ => ev_imp.mpr fun hx => ?_⟩
      exact h n ⟨.of_forall (dyad_pos _), hn⟩ δ x (by ugrow [hδ, hn]) hx)
  refine ⟨n, hn, fun δ x hδ hx => ?_⟩
  have hg : δ * dyad n ≺ 1 := by ugrow [hδ, hn]
  filter_upwards [he, hx, hg.lt] with _ he hx he'
  obtain ⟨_, _, g⟩ := he n le_rfl
  exact g δ x (by simpa using he'.le) hx

variable [Cusp.Engine] [Climate]
  {γ len : ℕ} {b : Budget}
  [FamiliarAPI] [ClimateAPI] [CoolingAPI] [ThermostatAPI] [ThermalLaw]
  [He.RenewalAPI] [PanelAPI] [TransferAPI] [DelayAPI] [RunAPI] [StateAPI]

theorem tune_high (A : Hy (ℝ → Set (Take θ))) (n₀ : Hy ℕ)
    (hl : Dawn.Length θ τ.P len)
    (h : ∀ (δ : Hy ℝ) (s : Hy (Take θ)), δ ≺₀[b] 1 → Ev (s ∈ A δ) →
      ∀ n : Hy ℕ, ∃ z : Hy Coeff, Pad b τ r γ s ⟨γ, n₀, len, n⟩ z) :
    ∃ n : Hy ℕ, dyad n ≲[b] 1 ∧
      ∀ (δ : Hy ℝ) (s : Hy (Take θ)), δ ≺₀[b] 1 → Ev (s ∈ A δ) →
        Ev (CheckB ⟨γ, n₀, len, n⟩ s (dyad n)) :=
  tune_dyad b A (fun n s => CheckB ⟨γ, n₀, len, n⟩ s (dyad n)) fun n hn δ s hδ hs =>
    let ⟨_, hp⟩ := h δ s hδ hs n
    hp.checkB ⟨⟨_, .of_forall rfl, hl⟩, hn.big⟩ hn

/-! ## Ordinary setting -/

private structure Variant (τ : Take θ) (r : Rack) (δ : ℝ) (s : Take θ) : Prop where
  period : s.P = τ.P
  damp : s.damp = τ.damp
  keys : τ.setup.Keys s.setup
  wires : Setup.iso 500000 (s.setup.wires - τ.setup.wires) δ
  field : Iso 500000 univ (s.u - τ.u) δ
  live : s.Live 500000
  admit : r.Admit θ τ.P s.k s.I
  frequency : s.k = 0 ∨ r.Baffled θ τ.P τ.I τ.damp

variable [HomeAPI]

theorem Dawn.loaded (h : Dawn τ r γ) :
    ∃ p : Props, p.γ = γ ∧ ∃ C, τ.Loaded r p C := by
  obtain ⟨len, hl⟩ := h.length
  let p : Props := ⟨γ, 0, len, 0⟩
  obtain ⟨n, hn, he⟩ := tune_high (b := .base) (r := r) (γ := γ)
    (fun δ => {s | Variant τ r δ s}) 0 hl (by
      intro δ s hδ hv n
      change Ev (Variant τ r δ s) at hv
      have hs : τ.Home s :=
        ⟨⟨hv.mono Variant.period, hv.mono Variant.damp, hv.mono Variant.keys,
          ⟨δ, hv.mono Variant.wires, hδ⟩, δ, hv.mono Variant.field, hδ⟩,
          h.live, hv.mono Variant.live⟩
      have hr := hs.ready_actual h.ready
      obtain ⟨_, -, hg⟩ := hs.regular_machines (p := p) hr
      have hw := hg.mono Machine.Regular.ready
      refine ⟨(s.mach p).lc, ⟨h, hs.period, hs.damp, ?_, hw, hw, .of_forall (fun _ _ _ => rfl), ?_,
          ⟨HomeAPI.medium hs p, He.Allowed.para_const p.cfg p.cfg rfl, .inl rfl⟩,
          HomeAPI.weather hs h.mellow (hv.mono Variant.admit), ?_⟩⟩
      · exact filter_all _i => live_roomy ¡(hs.actual) ¡hr
      · exact filter_all _i => HomeAPI.rotates ¡(hs.actual) (p := p) ¡hr
      · exact (ev_or.mp (hv.mono Variant.frequency)).imp_right ev_const.mp)
  obtain ⟨m, hm⟩ := He.fixed_of_dyad_le hn

  have check {s : Hy (Take θ)} (hs : τ.Home s)
      (ha : Ev (r.Admit θ s.P s.k s.I))
      (hb : Ev (s.k = 0) ∨ r.Baffled θ τ.P τ.I τ.damp) :
      Ev (CheckB ⟨γ, 0, len, m⟩ s (dyad m)) := by
    have hw : (Setup.iso 500000).Valid := Gauge.pi_valid fun _ => Iso_valid
    have hx : (s.setup.wires - τ.setup.wires, s.u - τ.u) ≺₀g[
        (Setup.iso 500000).prod (Iso 500000 univ)] 1 :=
      (hw.evValid.prod_iff Iso_valid.evValid).mpr ⟨hs.wires, hs.field⟩
    obtain ⟨δ, hg, hδ⟩ := hx
    have hv : Ev (Variant τ r δ s) := by
      have hb' : Ev (s.k = 0 ∨ r.Baffled θ τ.P τ.I τ.damp) :=
        ev_or.mpr (hb.imp_right ev_const.mpr)
      filter_upwards [hs.period, hs.damp, hs.keys, hg, hs.actual, ha, hb'] with _ hp hd hk hg hl ha hb
      exact ⟨hp, hd, hk, hg.1, hg.2, hl, hp ▸ ha, hb⟩
    filter_upwards [hm, he δ s hδ hv] with _ e h
    exact e ▸ h
  exact ⟨⟨γ, 0, len, m⟩, rfl, dyad m, ev_const.mp (check h.live.home
    (.of_forall (h.mellow.warm.admissible _)) (.inl (.of_forall h.mellow.off))), check⟩

theorem makeLoaderAPI [CabinetAPI] : LoaderAPI where
  eventually_loaded hm hl :=
    hl.ready_eventually.mono fun _ hr => Dawn.loaded ⟨hl, hm, hr⟩
  mellow_actual := mellow_actual

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Almanac.makeLoaderAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Almanac
