module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Boiler.Floe
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Boiler.Spark
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Boiler.Snow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Storm.Dock
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Boiler.Pipe
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Sensor

/-!
# Cooling the chamber machines through focus

Applying the perturbative geometry from Floe and coefficient estimates
from Spark.

* `Rink` and `Jacket`: geometry for the machine theory. A Rink is the
  rim condition ranging over an interval (for extending the cooling
  rate without loss). A Jacket carries the identification of the
  metric up to scale.
* `Foundry`: frozen reference machine with damping certificates.
  The frequency-growth test is included to allow cooling at *any*
  ordinary order. `Foundry.propagate`: push through steep perturbations
  (conclusion `Solid`).
* `Forge`: raw desk data and stock of estimates; in particular supply
  the Foundry for each of the chambers and wave systems. `Charge`
  adds regularity and the low weather estimates for the actual field.
  Here we prove strong ray conditions also at the actual field, going
  via the Foundry even for the paired comparison machines (which also
  require going backwards). We conclude with:
* `pipeProvider`: paired comparison result (`PipeAPI`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Boiler

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open scoped VacuumCollapse.Extensions.Matrix FilterAll Ultra.Grow

open Cyl EAlg WJ Set Filter House Ultra Storm
open EAlg.Reduced hiding shift
open Render (VField)
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

local notation "X4" => V 4

/-! ## Chamber geometry -/

def rims := Icc (0.115 : ℝ) 0.138

lemma usual_rim : Icc (0.115 : ℝ) 0.13 ⊆ rims :=
  Icc_subset_Icc le_rfl (by norm_num)

lemma in_rims : Icc (0.12 : ℝ) 0.13 ⊆ rims :=
  Icc_subset_Icc (by norm_num) (by norm_num)

lemma rims_pos : rims ⊆ Ioi 0 := fun _ h => lt_of_lt_of_le (by norm_num) h.1

lemma rim12 : (0.12 : ℝ) ∈ rims := by norm_num [rims]
lemma rim13 : (0.13 : ℝ) ∈ rims := by norm_num [rims]

lemma period_ge {p : ℕ} (hp : 2 ≤ p) : 1 ≤ shift p := by
  unfold shift
  have hp' : (2 : ℝ) ≤ (p : ℤ) := by exact_mod_cast hp
  have hl := Real.one_sub_inv_le_log_of_pos (x := 2) (by norm_num)
  nlinarith

lemma flux_subset {g : Bichar.Met} {J K : Set ℝ} {σ : ℝ}
    (h : Ha.Efflux g σ J) (s : K ⊆ J) : Ha.Efflux g σ K :=
  ⟨fun z hz => h.sliced z (s hz), fun z hz => h.temporal z (s hz)⟩

variable {I : Type} [Fintype I]
open Frost (Medium)

structure Rink (back : Bool) (P : ℝ) (L : Medium I) : Prop extends Sea P L where
  flux : Ha.Efflux (met L) (if back then 1 else -1) rims

structure Jacket (b : Bool) (g : Fabric) (P : ℝ) (L : Medium I) : Prop
    extends Sea P L where
  principal (z : X4) : (L.uncurry z).a = aof b g z
  slice : outSlice g
  cd : ContDiff ℝ 2 (torU b g)

def coreOpen := {z : X4 | rad (sp z) < 0.1385}

lemma open_core : IsOpen coreOpen :=
  isOpen_lt (continuous_rad.comp (spCLM _).continuous) continuous_const

lemma core_sub : sp ⁻¹' Damping.coreI ⊆ coreOpen :=
  fun _ h => lt_of_le_of_lt (show _ ≤ (0.138 : ℝ) from h) (by norm_num)

section

variable {b back : Bool} {g : Fabric} {P : ℝ} {L : Medium I}

lemma Rink.coast (h : Rink back P L) {r : ℝ} (hr : r ∈ rims) :
    Coast back r P L :=
  ⟨h.toSea, Icc_subset_Icc (by norm_num) (by norm_num) hr,
    flux_subset h.flux (singleton_subset_iff.mpr hr)⟩

namespace Jacket

variable (h : Jacket b g P L)
include h

lemma sliced (z : X4) (hz : z ∈ coreOpen) : Sliced (gout b g z) :=
  h.slice b z (le_trans (le_of_lt hz) (by norm_num))

lemma decoded (z : X4) (hz : z ∈ coreOpen) :
    decode (torU b g z) = gout b g z := by
  rw [(torU_near b g (le_of_lt hz)).self_of_nhds]
  exact decode_encode_sliced (h.sliced z hz)

lemma conformal (z : X4) (hz : z ∈ coreOpen) :
    ∃ r : ℝ, 0 < r ∧ met L z = r • gout b g z := by
  have hs := h.sliced z hz
  refine ⟨_, neg_pos.mpr hs.inv_neg, ?_⟩
  rw [met, LC.met, h.principal, aof, psym_decode, h.decoded z hz, mat_inv_real_smul, inv_inv,
    mat_inv_inv hs.det_ne]

lemma freq_iff (ν : ℝ) :
    Damping.Freq ν (met L) Damping.coreI ↔
    Damping.Freq ν (gout b g) Damping.coreI := by
  refine freq_change_iff open_core core_sub (fun z _ => regular h.toSea z) ?_ h.conformal
  intro z hz
  have hmem := open_core.mem_nhds hz
  refine ⟨(decode_cd h.cd.contDiffAt).congr_of_eventuallyEq ?_, ?_⟩
  · filter_upwards [hmem] with z hz using (h.decoded z hz).symm
  · filter_upwards [hmem] with z hz using h.sliced z hz

lemma rink {k p} (hg : BaseHyp k p g) : Rink false P L := by
  refine ⟨h.toSea, fun z _ => slice_at h.toSea z, ?_⟩
  intro z hz
  obtain ⟨r, hr, he⟩ := h.conformal z (core_sub hz.2)
  have hp := rims_pos hz
  have hd : tx 0 (dir (sp z)) = (rad (sp z))⁻¹ • tx 0 (sp z) := by
    rw [← tx_smul, mul_zero, dir]
  rw [he, Cone.ofSlice_smul hr, Cone.scale_temporal _ hr, grad_on_rim (rad_pos_iff.mp hp),
    hd, ite_eq_right Bool.false_ne_true, neg_one_smul, ← smul_neg]
  exact (hg.inward b z hz).smul (inv_pos.mpr hp)

lemma hot [DecidableEq I] {k p} (hg : BaseHyp k p g)
    (hh : ∃ C, Heat L.uncurry (-1) C) : Frost.Hot L (step k) :=
  ⟨hh, (h.freq_iff _).mpr (hg.freq b)⟩

end Jacket
end

def coat := base + 1

section
variable {p : ℕ}

lemma Clear.sea {L : X4 → LC I ℝ} (h : Clear coat p L) (hp : 2 ≤ p)
    (hg : ∀ z, GoodA (L z).a) :
    Sea (shift p) (Ground.curry L) where
  period := period_ge hp
  smooth := h.class_curry.of_le (by decide)
  per := h.per
  time := h.time
  high := by
    change (Ground.curry (fun z => (L z).a)).Class coat _
    intro t _ x
    rw [Ground.uncurry_curry]
    exact h.cd.contDiffAt.fst
  good t x := hg _

namespace Pan
variable {g : Fabric} {d : VField} {b : Bool}
  (h : Pan coat p b g d) (hg : Surface p g)
include h hg

lemma jacket {L : X4 → LC I ℝ} (hc : Clear coat p L) (ha : ∀ z, (L z).a = aof b g z) :
    Jacket b g (shift p) (Ground.curry L) where
  toSea := hc.sea hg.ticks fun z => ha z ▸ h.good z
  principal z := by rw [Ground.uncurry_curry, ha]
  slice := hg.slice
  cd := h.u.cd.of_le (by decide)

lemma jacket_p : Jacket b g (shift p) (Ground.curry (Pof b g d)) :=
  h.jacket hg h.pde (fun _ => rfl)

lemma jacket_c : Jacket b g (shift p) (Ground.curry (Cof b g d)) :=
  h.jacket hg h.c (fun _ => rfl)

lemma jacket_x : Jacket b g (shift p) (Ground.curry (Xof b g d)) :=
  h.jacket hg h.x (fun _ => rfl)

end Pan
end

/-! ## Cooling -/

section
variable [DecidableEq I] {P : ℝ} {L : Medium I} {ν : ℝ}

lemma cool (h : Frost.Hot L ν) : ∃ C ≥ 1, Frost.Cool L ν C := by
  obtain ⟨⟨C, hh⟩, hf⟩ := h
  refine ⟨max C 1, le_max_right .., fun s t e he ht => (hh s t e he ht).trans ?_, hf⟩
  refine mul_le_mul (le_max_left ..) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
    (le_trans zero_le_one (le_max_right ..))
  linarith

lemma step_exists (j : ℝ) : ∃ k, step k * |j - 1/2| < 0.99 := by
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * |j - 1/2|)
  refine ⟨k, ?_⟩
  rw [step, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  linarith

lemma step40 {k : ℕ} (hk : 100 ≤ k) {j : ℝ} (hj : j ∈ Icc (1 : ℝ) 40) :
    step k * |j - 1/2| < 0.99 := by
  rw [step, abs_of_pos (by linarith [hj.1]), div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  have : (100 : ℝ) ≤ k := by exact_mod_cast hk
  linarith [hj.2]

variable [BoltAPI] [Gear.TurnAPI] {back : Bool} {r j α : ℝ}

lemma Rink.ice (h : Rink back P L) {C : ℝ} (hc : Frost.Cool L ν C) (hr : r ∈ rims)
    (hj : ν * |j - 1/2| < 0.99) (ha : 0 ≤ α) :
    Icicle back r P L j α :=
  ice_of_heat (h.coast hr) h.region hr.2 hc.2 hc.1 (by linarith)

lemma Rink.ice40 (h : Rink back P L) {k : ℕ} (hk : 100 ≤ k)
    (hh : Frost.Hot L (step k)) (hr : r ∈ rims) (hj : j ∈ Icc (1 : ℝ) 40) (ha : 0 ≤ α) :
    Icicle back r P L j α := by
  obtain ⟨_, -, hc⟩ := cool hh
  exact h.ice hc hr (step40 hk hj) ha

lemma Rink.prepared (h : Rink false P L) {k : ℕ} (hk : 100 ≤ k) (hh : Frost.Hot L (step k)) :
    Prepared P L :=
  ⟨h.coast rim13, flux_subset h.flux usual_rim,
    fun _ hj => h.ice40 hk hh rim13 hj le_rfl⟩

end

/-! ## Testing low modes without feedback -/

section

open Ha Ha.Machine

lemma cycle_congr {l l' : Machine I} (he : l.op = l'.op) (c : Shop) (a b : ℝ) :
    l.cycle c a b = l'.cycle c a b := by
  have eqn : l.Eqn = l'.Eqn := by unfold Eqn; rw [he]
  have sol : l.Sol = l'.Sol := by
    funext c s T f u
    exact propext ⟨fun h => ⟨h.wave, h.fits, h.smooth, eqn ▸ h.eqn⟩,
      fun h => ⟨h.wave, h.fits, h.smooth, eqn ▸ h.eqn⟩⟩
  rw [cycle, solve, solveAux_def, sol, cycle, solve, solveAux_def]

def unwired : FIR I := ⟨0, fun _ => 0, fun _ => 0⟩

variable {P r : ℝ}

lemma unwired_firm : (unwired (I := I)).Firm r P := by
  have e : footprint (0 : Ground (I → ℝ)) ⊆ actRegion r ∅ := by
    rw [footprint_zero]
    exact empty_subset _
  exact ⟨⟨fun _ => .zero, fun _ => .zero, fun _ _ => rfl, fun _ _ => rfl,
    fun _ => ⟨1, one_pos, .zero⟩, fun _ => ⟨1, one_pos, .zero⟩,
    fun _ _ => ⟨rfl, rfl⟩⟩, fun _ => e, fun _ => e⟩

abbrev LowG (P : ℝ) (L : Medium I) (β : ℝ) :=
  (mach L .off).Zero (fshop 0.12) P 32 β

variable {L : Medium I} {β : ℝ}

lemma freeze_unwired : freeze false 0.12 P L unwired β ↔ LowG P L β := by
  have he : (mach L (unwired.toDelay P)).op = (mach L .off).op :=
    by rw [NoDelay.op_eq_now, NoDelay.op_eq_now] <;> rfl
  rw [freeze, Machine.Zero, monoMap, cycle_congr he]; rfl

lemma low_above (hp : 1 ≤ P) (h : LowG P L β) (β' : ℝ) (hb : β ≤ β') :
    LowG P L β' :=
  le_bot_iff.mp ((Green.past_anti Shop.state_valid
    (mul_le_mul_of_nonneg_right hb (by linarith))).trans h.le)

lemma low_safe [ShelterAPI] [DecidableEq I] (hs : Coast false 0.12 P L)
    (hi : Icicle false 0.12 P L 1 β) (hj : Icicle false 0.12 P L 32 β)
    (hl : LowG P L β) :
    ∃ ε > 0, ∀ {L' : Medium I}, Coast false 0.12 P L' →
      (∀ t x, ‖L'.j1 t x - L.j1 t x‖ ≤ ε) → LowG P L' β := by
  obtain ⟨ε, he, h⟩ := ShelterAPI.safe hs unwired_firm hi hj (freeze_unwired.mpr hl)
  refine ⟨ε, he, fun hs' hj' => freeze_unwired.mp (h hs' unwired_firm hj' ?_)⟩
  exact ⟨rfl, fun _ _ _ => by simpa using he.le, fun _ _ _ => by simpa using he.le⟩

end

/-! ## Propagation through steep perturbations -/

variable [DecidableEq I]

structure Foundry (D : Desk) (back : Bool) (L : Hy (Medium I)) : Prop where
  rawOK : D.RawOK
  std : Std 1 L
  rink : Ev (Rink back D.P L)
  hot (k : ℕ) : Ev (Frost.Hot L (step k))

structure Solid (D : Desk) (back : Bool) (L : Hy (Medium I)) : Prop where
  rink : Ev (Rink back D.P L)
  cool (k : ℕ) : ∃ C : Hy ℝ, Std 1 C ∧ Ev (1 ≤ C ∧ Frost.Cool L (step k) C)

variable {D : Desk} {back : Bool} {L₀ L : Hy (Medium I)}

lemma std_period (h : D.RawOK) : Std 1 D.P := by
  unfold Desk.P
  ustd [h.p_std]

namespace Foundry

lemma solid (h : Foundry D back L) : Solid D back L where
  rink := h.rink
  cool k := (Std.ev_exists (by ustd [h.std])).mp ((h.hot k).mono cool)

lemma sea (h : Foundry D back L) : Ev (Sea D.P L) :=
  h.rink.mono Rink.toSea

variable {R : Hy (X4 → ℝ)}

lemma harbor (h : Foundry D back L₀) (hl : Ev (Sea D.P L))
    (hac : Across 1 D.K R L₀ L) (hw : Ev (Weight D.P R))
    {r : Hy ℝ} (hs : Std 1 r) (hr : Ev (r ∈ rims)) :
    Harbor 1 D.K back r D.P L₀ L R :=
  ⟨h.rawOK.huge, hs, std_period h.rawOK, h.std,
    (filter_all _ => (¡(h.rink)).coast ¡hr), hl, hw, hac⟩

lemma propagate [Storm.GeometryAPI] (h : Foundry D back L₀)
    (hl : Ev (Sea D.P L)) (hr : Rifting 1 D.K R L₀ L) :
    Solid D back L where
  rink := by
    have e := h.rink.mono fun h => GeometryAPI.flux_open h.toSea
      isCompact_Icc rims_pos h.flux
    obtain ⟨ε, hε, he⟩ := (Std.ev_exists (k := 1)
      (by ustd [h.std, std_period h.rawOK])).mp e
    obtain ⟨hp, he⟩ := ev_and.mp he
    have close : Ev (∀ z, ‖canyonA L z - canyonA L₀ z‖ ≤ ε) := by
      refine ev_forall.mpr fun z => ?_
      ugrow [hr.a.close z, hp, (show Std 1 ε⁻¹ by ustd [hε]).level_bound]
    filter_upwards [hl, he, close] with _ hl he hc
    refine ⟨hl, he hl fun t x _ => ?_⟩
    simpa only [canyonA, Ground.uncurry_tx] using hc (tx t x)
  cool k := Frost.storm h.rawOK.huge (std_period h.rawOK) h.std h.sea hl hr (h.hot k)

end Foundry

namespace Solid

lemma ice [Gear.TurnAPI] [BoltAPI] (h : Solid D back L)
    {r : Hy ℝ} (hr : Ev (r ∈ rims)) (j : ℝ)
    {α : Hy ℝ} (ha : Ev (0 ≤ α)) :
    Ev (Icicle back r D.P L j α) := by
  obtain ⟨k, hk⟩ := step_exists j
  obtain ⟨_, -, hc⟩ := h.cool k
  exact filter_all _ => (¡(h.rink)).ice (¡hc).2 ¡hr hk ¡ha

lemma ice0 [Gear.TurnAPI] [BoltAPI] (h : Solid D back L)
    {r : Hy ℝ} (hr : Ev (r ∈ rims)) (j : ℝ) :
    Ev (Icicle back r D.P L j 0) :=
  h.ice hr j (.of_forall le_rfl)

lemma snow [Gear.TurnAPI] [BoltAPI] (h : Solid D false L) :
    Snow D.P L where
  coast hr := h.rink.mono fun h => h.coast (usual_rim hr)
  flux := h.rink.mono fun h => flux_subset h.flux usual_rim
  ice hr := h.ice0 (.of_forall (usual_rim hr))

lemma heat {l : Hy (X4 → LC I ℝ)} (h : Solid D back (Ground.curry l)) :
    ∃ C : Hy ℝ, Std 1 C ∧ Ev (1 ≤ C ∧ Heat l (-0.99) C) := by
  obtain ⟨C, hc, he⟩ := h.cool 0
  exact ⟨C, hc, he.mono fun h => ⟨h.1, by simpa only [Ground.uncurry_curry] using h.2.1⟩⟩

lemma freq (h : Solid D back L) {G : Hy Fabric} {b : Bool}
    (hj : Ev (Jacket b G D.P L)) (k : ℕ) :
    Ev (Damping.Freq (step k) (gout b G) Damping.coreI) := by
  obtain ⟨_, -, hc⟩ := h.cool k
  exact filter_all _ => ((¡hj).freq_iff _).mp (¡hc).2.2

end Solid

lemma Foundry.low [Gear.TurnAPI] [BoltAPI] [ShelterAPI] (h : Foundry D false L₀)
    (hl : Ev (Sea D.P L))
    (href : Ev (LowG D.P L₀ D.toll))
    {R : Hy (X4 → ℝ)} (hac : Across 1 D.K R L₀ L) (hw : Ev (Weight D.P R)) :
    Ev (∀ β ≥ D.toll, LowG D.P L β) := by
  have hr : Ev ((0.12 : ℝ) ∈ rims) := .of_forall rim12
  have wire : Wire 1 0.12 D.P (unwired (I := I)) unwired :=
    Wire.refl (.const _) (.of_forall unwired_firm)
  have ha := h.rawOK.one_le_toll.mono fun h => zero_le_one.trans h
  have est := ((h.harbor hl hac hw (.const _) hr).shelter.grid wire h.rawOK.toll_std
    (h.solid.ice hr 1 ha) (h.solid.ice hr 32 ha) (href.mono freeze_unwired.mpr)).1
  exact filter_all _ => low_above (¡hl).period (freeze_unwired.mp ¡est)

/-! ## Change of potential or direction -/

section

variable {l l' : Medium I}
  (ha : ∀ z, (l.uncurry z).a = (l'.uncurry z).a)
  (hb : ∀ z, (l.uncurry z).b = (l'.uncurry z).b)
include ha

omit [Fintype I] [DecidableEq I] in
lemma met_congr : met l = met l' := by
  funext z
  rw [met, met, LC.met, LC.met, ha]

include hb

lemma transport_congr (s : ℝ) (e : Bichar.Phase) (t : ℝ) :
    LC.transportHalf l.uncurry s e t = LC.transportHalf l'.uncurry s e t := by
  have he : LC.met l.uncurry = LC.met l'.uncurry := met_congr ha
  have hd : LC.divA l.uncurry = LC.divA l'.uncurry := by
    unfold LC.divA
    simp only [ha]
  simp only [LC.transportHalf, LC.fiberRate, ha, hb, hd, he]

lemma hot_congr {ν : ℝ} (hh : Frost.Hot l ν) : Frost.Hot l' ν := by
  obtain ⟨⟨C, hC⟩, hf⟩ := hh
  refine ⟨⟨C, fun s t e he ht => ?_⟩, met_congr ha ▸ hf⟩
  rw [← transport_congr ha hb]
  exact hC s t e he (by rwa [show LC.met l.uncurry = met l' from met_congr ha])

end

lemma Foundry.repot (h : Foundry D back L₀) (hs : Std 1 L)
    (hl : Ev (Sea D.P L))
    (ha : Ev (∀ z, (L₀.uncurry z).a = (L.uncurry z).a))
    (hb : Ev (∀ z, (L₀.uncurry z).b = (L.uncurry z).b)) : Foundry D back L where
  rawOK := h.rawOK
  std := hs
  rink := filter_all _ => ⟨¡hl, met_congr ¡ha ▸ (¡(h.rink)).flux⟩
  hot k := filter_all _ => hot_congr ¡ha ¡hb ¡(h.hot k)

lemma Foundry.reverse {q : Hy (DivLC I)}
    (h : Foundry D false q.lc) (hs : Std 1 q) (hl : Ev (Sea D.P q.back.lc)) :
    Foundry D true q.back.lc where
  rawOK := h.rawOK
  std := by ustd [hs]
  rink := filter_all _ =>
    ⟨¡hl, Reversal.flux ¡(h.sea) ¡hl rims_pos (¡(h.rink)).flux⟩
  hot k := by
    filter_upwards [h.sea, hl, h.hot k] with _ hf hb hh
    obtain ⟨⟨C, hc⟩, hr⟩ := hh
    exact ⟨⟨C, Reversal.heat hf hb hc⟩, Reversal.freq hf hb hr⟩

/-! ## Loading from stock -/

structure Forge (D : Desk) : Prop where
  report : D.Report
  pantry : Pantry D
  stock : D.Stock

namespace Forge

lemma make [WeatherAPI] [PlateAPI] (h : D.RawOK) (hs : D.Stock) : Forge D :=
  ⟨h.report, PlateAPI.pantry h, hs⟩

variable (h : Forge D)
include h

lemma rawOK : D.RawOK := h.report.rawOK

lemma surface : Ev (Surface D.p D.raw) :=
  (h.stock 0).mono fun h => h.toSurface

lemma jacket_p (b : Bool) :
    Ev (Jacket b D.raw D.P (Ground.curry (Pof b D.raw D.dRaw))) :=
  filter_all _ => (¡(h.pantry.raw.pan b coat)).jacket_p ¡(h.surface)

lemma foundry {b : Bool} {l : Hy (X4 → LC I ℝ)}
    (hs : Std 1 l)
    (hj : Ev (Jacket b D.raw D.P (Ground.curry l)))
    (hh : Ev (∃ C, Heat l (-1) C)) :
    Foundry D false (Ground.curry l) where
  rawOK := h.rawOK
  std := by ustd [hs]
  rink := filter_all _ => (¡hj).rink (¡(h.stock 0)).toBaseHyp
  hot k := by
    filter_upwards [hj, hh, h.stock k] with _ hj hh hs
    exact hj.hot hs.toBaseHyp (by rwa [Ground.uncurry_curry])

lemma foundry_p (b : Bool) :
    Foundry D false (Ground.curry (Pof b D.raw D.dRaw)) :=
  h.foundry (by ustd [h.rawOK.raw_std, h.rawOK.dRaw_std]) (h.jacket_p b)
    ((h.stock 0).mono fun h => h.heatP b)

lemma foundry_c (b : Bool) :
    Foundry D false (Ground.curry (Cof b D.raw D.dRaw)) :=
  h.foundry (by ustd [h.rawOK.raw_std, h.rawOK.dRaw_std])
    (filter_all _ => (¡(h.pantry.raw.pan b coat)).jacket_c ¡(h.surface))
    ((h.stock 0).mono fun h => h.heatC b)

lemma low_c (b : Bool) :
    Ev (Low D.P (Cof b D.raw D.dRaw) D.toll) :=
  (h.stock 0).mono fun h => h.lowC b

lemma foundry_x (b : Bool) :
    Foundry D false (Ground.curry (Xof b D.raw D.dRaw)) :=
  h.foundry (by ustd [h.rawOK.raw_std, h.rawOK.dRaw_std])
    (filter_all _ => (¡(h.pantry.raw.pan b coat)).jacket_x ¡(h.surface))
    ((h.stock 0).mono fun h => h.heatX b)

lemma low_x (b : Bool) :
    Ev (Low D.P (Xof b D.raw D.dRaw) D.toll) :=
  (h.stock 0).mono fun h => h.lowX b

lemma raw [Gear.TurnAPI] [BoltAPI] : Freeze D.P D.raw D.dRaw D.toll where
  freq b := (h.foundry_p b).solid.freq (h.jacket_p b)
  heat b := (h.foundry_p b).solid.heat
  pde b := (h.foundry_p b).solid.snow
  c b := (h.foundry_c b).solid.snow
  x b := (h.foundry_x b).solid.snow
  lowC b := filter_all _ => low_above (period_ge ¡(h.rawOK.two_le_p)) ¡(h.low_c b)
  lowX b := filter_all _ => low_above (period_ge ¡(h.rawOK.two_le_p)) ¡(h.low_x b)

end Forge

/-! ## Preparing the actual station -/

structure Charge (D : Desk) (R : Bool → Hy (X4 → ℝ)) (G : Hy Fabric) : Prop
    extends Shell D R G, Forge D where
  pan (b : Bool) : Ev (Pan coat D.p b G D.d)

variable {R : Bool → Hy (X4 → ℝ)} {G : Hy Fabric}

lemma Forge.charge (h : Forge D) (hr : D.WeightOK R) (hg : D.Gust G R) :
    Charge D R G where
  report := h.report
  pantry := h.pantry
  stock := h.stock
  weight := hr
  low := hg.toGustLow
  eye b := by
    refine ev_forall.mpr fun y => ev_imp.mpr fun hy => ?_
    have hf := h.report.gust hg
    refine ev_and.mpr ⟨(hf.outU b hy 1).cd.mono fun h => h.differentiableAt (by simp), ?_⟩
    have hs := diff_outS h.report.toFrameReport hf.level hf.d
      (a := -gau D.d G) (fun k => (Tiny.cdn k).neg (hf.gau hf.d k)) b
    exact filter_all _ => (¡hs) y ¡hy
  pan b := (h.pantry.gust hr hg).pan b coat

namespace Charge

variable (h : Charge D R G)
include h

lemma surface : Ev (Surface D.p G) :=
  surfaceOf h.toForge.rawOK h.warm h.low.echo

lemma jacket_p (b : Bool) :
    Ev (Jacket b G D.P (Ground.curry (Pof b G D.d))) :=
  filter_all _ => (¡(h.pan b)).jacket_p ¡(h.surface)

lemma sea_c (b : Bool) : Ev (Sea D.P (Ground.curry (Cof b G D.d))) :=
  filter_all _ => ((¡(h.pan b)).jacket_c ¡(h.surface)).toSea

lemma sea_x (b : Bool) : Ev (Sea D.P (Ground.curry (Xof b G D.d))) :=
  filter_all _ => ((¡(h.pan b)).jacket_x ¡(h.surface)).toSea

variable [Storm.GeometryAPI] [ReducedAPI]

lemma p (b : Bool) : Solid D false (Ground.curry (Pof b G D.d)) :=
  (h.foundry_p b).propagate ((h.jacket_p b).mono Jacket.toSea) (h.p_rift b)

lemma c (b : Bool) : Solid D false (Ground.curry (Cof b G D.d)) :=
  (h.foundry_c b).propagate (h.sea_c b) (h.c_cross b).toRifting

lemma x (hd : D.Dew G) (b : Bool) : Solid D false (Ground.curry (Xof b G D.d)) :=
  (h.foundry_x b).propagate (h.sea_x b) (h.x_cross b hd).toRifting

variable [Gear.TurnAPI] [BoltAPI]

lemma sealed : Sealed D R G := ⟨fun b => (h.c b).snow, fun b => h.c_cross b⟩

lemma freeze [ShelterAPI] (hd : D.Dew G) : Freeze D.P G D.d D.toll where
  freq b := (h.p b).freq (h.jacket_p b)
  heat b := (h.p b).heat
  pde b := (h.p b).snow
  c b := (h.c b).snow
  x b := (h.x hd b).snow
  lowC b := (h.foundry_c b).low (h.sea_c b) (h.low_c b) (h.c_cross b) (h.weight.weight b)
  lowX b := (h.foundry_x b).low (h.sea_x b) (h.low_x b) (h.x_cross b hd) (h.weight.weight b)

end Charge

/-! ## Paired divergence-form machines -/

lemma weight_rev {P : ℝ} {r : X4 → ℝ} (h : Weight P r) :
    Weight P (r ∘ revT 0) := by
  have e : Ground.curry (r ∘ revT 0) = fun t => Ground.curry r (-t) := by
    funext t x
    simp [Ground.curry, revT]
  exact ⟨h.cont.comp ((contDiff_revT (n := 0) 0).continuous), fun _ => h.pos _,
    by rw [e]; exact fun _ _ => h.per _ trivial,
    by rw [e]; exact periodic_reverse h.time⟩

lemma outside (hr : D.WeightOK R) (b : Bool) {r : Hy ℝ} (hs : Ev (r ∈ Icc 0.12 0.13))
    (x : Hy X4) (hx : Ev (sp x ∉ Ha.ball r)) :
    1 ≲[Budget.subpow 1 D.K] R b x := by
  let y : Hy X4 := tx (x 0) (PDE.reduce (sp x))
  have e : Ev (R b y = R b x) := by
    filter_upwards [hr.weight b] with _ h
    obtain ⟨n, hn⟩ := PDE.exists_reduce (sp x)
    simpa only [Ground.curry, tx_sp, y, hn] using! h.per (x 0) trivial (sp x) n
  have hf := hr.floor b y (by
    filter_upwards [hs, hx] with _ hs hx
    simp only [y, sp_tx]
    refine ⟨le_trans (by norm_num) (hs.1.trans (le_of_not_gt fun hh => hx ?_)),
      PDE.norm_reduce_le _⟩
    obtain ⟨n, hn⟩ := PDE.exists_reduce (sp x)
    exact ⟨n, hn ▸ hh⟩)
  have hl : Budget.level 1 ≤ Budget.subpow 1 D.K := by
    rintro x ⟨c, hc, hx⟩
    ugrow [hx, hc.subpow_ok D.K]
  ugrow [hl, hf, e]

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : ℕ}

lemma Clear.profile {k : ℕ} {u : Ground E} (h : Clear k p u.uncurry) :
    Ha.Profile k u := by
  have hp := h.per
  rw [Ground.curry_uncurry] at hp
  exact ⟨by simpa using h.cd, fun t => hp t trivial⟩

lemma Clear.timer {k : ℕ∞ω} {u : Ground E} (h : Clear k p u.uncurry) :
    Function.Periodic u (shift p) := by simpa using h.time

lemma Clear.of_profile {k : ℕ} {u : Ground E} (h : Ha.Profile k u)
    (ht : Function.Periodic u (shift p)) : Clear k p u.uncurry where
  cd := by simpa using h.cd
  per := by rw [Ground.curry_uncurry]; exact fun t _ => h.per t
  time := by rwa [Ground.curry_uncurry]

lemma Bill.ballast [FiniteDimensional ℝ E] {K P : Hy ℝ} {p : Hy ℕ} {u : Hy (Ground E)}
    (h : Bill (Budget.poly 0 K) p u.uncurry) :
    Ballast K P u := by
  intro j
  have hi := h.iso j
  simp only [Ground.curry_uncurry] at hi
  exact hi.map (.of_forall fun _ h => Ground.Iso_mono h (subset_univ _))

end

structure TwoWay (D : Desk) (w : Hy (DivLC I)) : Prop where
  nice : Ev (w.Nice D.P 2)
  fwd : Ev (Sea D.P w.lc)
  bwd : Ev (Sea D.P w.back.lc)

lemma sea_div {p : ℕ} (hp : 2 ≤ p) {w : DivLC I}
    (h : w.Nice (shift p) (coat + 1))
    (ha : ∀ t x, GoodA (w.a t x)) :
    Sea (shift p) w.lc := by
  have hc := Clear.of_profile h.profile_lc h.periodic_lc
  simpa only [Ground.curry_uncurry] using hc.sea hp (fun _ => ha _ _)

lemma twoWay (hp : Ev (2 ≤ D.p)) {w : Hy (DivLC I)}
    (h : ∀ k : ℕ, Ev (w.Nice D.P k)) (ha : Ev (∀ t x, GoodA (w.a t x))) :
    TwoWay D w where
  nice := by simpa using h 2
  fwd := by
    filter_upwards [hp, h (coat + 1), ha] with _ hp hw ha
    exact sea_div hp (by simpa using! hw) ha
  bwd := by
    filter_upwards [hp, h (coat + 1 + 1), ha] with _ hp hw ha
    push_cast at hw
    exact sea_div hp hw.back fun _ _ => good_flipA (ha _ _)

lemma TwoWay.active [Gear.TurnAPI] [BoltAPI] {w : Hy (DivLC I)} (h : TwoWay D w)
    (hf : Solid D false w.lc) (hb : Solid D true w.back.lc)
    {r : Hy ℝ} (hr : Ev (r ∈ rims)) : Active r D.P w :=
  ⟨h.nice, fun j _ => hf.ice0 hr j, fun j _ _ => hb.ice0 hr j⟩

lemma TwoWay.upright [Gear.TurnAPI] [BoltAPI] [Storm.GeometryAPI]
    {w₀ w : Hy (DivLC I)} (h : TwoWay D w)
    (hf : Foundry D false w₀.lc) (hb : Foundry D true w₀.back.lc)
    {W : Hy (X4 → ℝ)} (hw : Ev (Weight D.P W))
    (hac : Across 1 D.K W w₀.lc w.lc)
    (had : Across 1 D.K (W ∘ revT 0) w₀.back.lc w.back.lc)
    (hc : Bill (cost D) D.p w.lc.uncurry)
    {r : Hy ℝ} (hs : Std 1 r) (hr : Ev (r ∈ rims)) :
    Upright 1 D.K r D.P W w₀ w where
  toActive := h.active (hf.propagate h.fwd hac.toRifting)
    (hb.propagate h.bwd had.toRifting) hr
  forward := hf.harbor h.fwd hac hw hs hr
  backward := hb.harbor h.bwd had (hw.mono weight_rev) hs hr
  smooth j := by simpa using hc.class' j
  poly := hc.ballast

lemma nice_q {p k : ℕ} {b : Bool} {g : Fabric} {d : VField} {A : X4 → Mat 4 4}
    (hb : Clear k p (drift b g d).uncurry) (ha : Clear k p A) :
    (q b g d A).Nice (shift p) k := by
  have hc : Clear k p (Ground.curry A).uncurry := by rwa [Ground.uncurry_curry]
  exact ⟨hc.profile, hb.profile, .zero, hc.timer, hb.timer, fun _ => rfl⟩

local notation "MF" => (X4 → Mat 4 4)

lemma two_q {B : Budget} (hp : Ev (2 ≤ D.p)) {b : Bool}
    {g : Hy Fabric} {d : Hy VField} {A : Hy MF}
    (hb : Bill B D.p (drift b g d).uncurry) (ha : Bill B D.p A)
    (hg : Ev (∀ y, GoodA (A y))) : TwoWay D (q b g d A) :=
  twoWay hp (fun k => filter_all _ => nice_q ¡(hb.clear k) ¡(ha.clear k))
    (hg.mono fun h _ _ => h _)

namespace Forge

variable (h : Forge D) (b : Bool)
include h

lemma ref_std : Std 1 (qRef b D.raw D.dRaw) := by
  ustd [h.rawOK.raw_std, h.rawOK.dRaw_std]

lemma ref_two : TwoWay D (qRef b D.raw D.dRaw) :=
  let raw := h.pantry.raw
  two_q h.rawOK.two_le_p (raw.drift_bill b) (raw.a b)
    ((raw.pan b 0).mono Pan.good)

lemma ref_foundry : Foundry D false (qRef b D.raw D.dRaw).lc := by
  refine (h.foundry_p b).repot (by ustd [h.ref_std b]) (h.ref_two b).fwd ?_ ?_
  · simp only [Ground.uncurry_curry]
    exact .of_forall fun z => (congrFun (ref_a ..) z).symm
  · simp only [Ground.uncurry_curry]
    exact .of_forall fun z => (congrFun (ref_b ..) z).symm

lemma back_foundry : Foundry D true (qRef b D.raw D.dRaw).back.lc :=
  (h.ref_foundry b).reverse (h.ref_std b) (h.ref_two b).bwd

end Forge

namespace Charge

variable (h : Charge D R G) {b : Bool} {A : Hy MF}
include h

lemma drift_bill (b : Bool) : Bill (cost D) D.p (drift b D.base D.d).uncurry :=
  (h.pantry.drift_bill b).mono h.grow

lemma q_bill (ha : Elm D b (R b) A) : Bill (cost D) D.p (q b D.base D.d A).lc.uncurry :=
  bill_q (h.drift_bill b) ha.bill

variable [Gear.TurnAPI] [BoltAPI] [Storm.GeometryAPI] [ReducedAPI]

lemma upright (ha : Elm D b (R b) A)
    {r : Hy ℝ} (hs : Std 1 r) (hr : Ev (r ∈ rims)) :
    Upright 1 D.K r D.P (R b) (qRef b D.raw D.dRaw) (q b D.base D.d A) :=
  (two_q h.toForge.rawOK.two_le_p (h.drift_bill b) ha.bill ha.good).upright
    (h.ref_foundry b) (h.back_foundry b)
    (h.weight.weight b) (h.q_cross b ha.tips) (h.q_back b ha.tips) (h.q_bill ha) hs hr

lemma pipes [GaleAPI] {A₀ : Hy MF}
    (ha : Elm D b (R b) A) (ha₀ : Elm D b (R b) A₀) (hc : Ev (Clear ∞ D.p A₀)) :
    Pipe D.K D.p (R b) A₀ (q b D.base D.d A).lc (q b D.base D.d A₀).lc where
  actual := h.q_bill ha
  project := h.q_bill ha₀
  smooth := filter_all _ => smooth_q ¡(h.pantry.drift_clear b) ¡hc
  patch := ⟨ha₀.bill, hc⟩
  ballast := ⟨(h.q_bill ha).ballast, (h.q_bill ha₀).ballast⟩
  gale hs hr := by
    rw [show (0.120 : ℝ) = 0.12 by norm_num, show (0.130 : ℝ) = 0.13 by norm_num] at hr
    have hm := hr.mono fun hr => in_rims hr
    have act := (h.ref_two b).active (h.ref_foundry b).solid (h.back_foundry b).solid hm
    exact GaleAPI.gale act (h.upright ha hs hm) (h.upright ha₀ hs hm) (outside h.weight b hr)
      (.of_forall rfl) (.of_forall rfl)

end Charge

theorem pipeProvider [WeatherAPI] [PlateAPI] [ReducedAPI] [Gear.TurnAPI] [BoltAPI]
    [Storm.GeometryAPI] [GaleAPI] : PipeAPI where
  gale h hs hr hg b _ ha :=
    let ch := (Forge.make h hs).charge hr hg
    ch.pipes (ch.actual hg b) (ch.expanded ha) (ch.expand_clear ha)

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Boiler.pipeProvider

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Boiler
