module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Trial.MixedSignal
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.East.MarkerAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Slots.API
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Scan.API
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.McRepair.Proof
public import OAI.MathematicalPhysics.VacuumCollapse.IVEastAuxShiny
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.IVSquareThermal
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabS2API
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabWorkshopGridAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.IVPairTemporal
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabPBWardProof
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.CrossBounds
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Sensor
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.IVSquareSafety
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization

open scoped Names

open_stabilization_methods

open Stabilization

/-!
# Testing a response by four-wave interaction

Final steps toward `Trial.API`, the input
to the partition-rank argument. Here is a guide to the
assembly (details in the indicated imports).

Think of asking for one of the diagonal tests. So `Challenge` packages
everything chosen down to the tolerance, and `s` (stencil), `m`
(replication count) and `quad` (linear or quadratic test) are fixed.
By `threshold` (Mixed.Signal), we let the available supply of
regularity tend to infinity, and fix it and the challenge macroscopically.
Wavelength is infinitesimal even compared to all that. We will use the
stencil furnished by `Scan.API`.

* By the supply assumptions and ordinary station background facts,
  we have the necessary station results at every finite order.
  In particular this yields arbitrarily many controlled derivatives
  of the optical coefficients. The constraint and feedback stress
  vanish, and the parameters are exactly those of an expanding
  background. Ray damping on a compact set follows from the station's
  auxiliary energy inequalities.
* We provide this base information to `Scan.API`, yielding wave
  families testing the challenge. `Slots.API` makes these into a
  **shot**. This means an actual chamber trial family with small
  residual jets; it extends also to probe *shifts*, where a
  calculation of bordering coefficients applies.
* `McRepair.Probe.repair` transfers the trial to physical space with
  matching and small errors. So we have a `Patch`, including
  that the physical trial doesn't touch the scalar mark before
  retraction.
* `Patch.wins` (Mixed.Signal) handles getting the coefficients through
  these errors, giving the requested diagonal test of the actual defects
  on retracted trials. Its essential calculation is deterministic:
  fourth derivatives of raw defects from shifted bordering coefficients
  (`Turn.commute` in Mixed.Commute).
-/

set_option autoImplicit false

noncomputable section
open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix

section
namespace McRepair
open Stabilization.Branching

open Set Filter SmoothBranching.Cyl SmoothBranching.Render SmoothBranching.Ha Stabilization.Branching.Ha SmoothBranching.EAlg Stabilization.Branching.EAlg SmoothBranching.Ultra Stabilization.Branching.Ultra SmoothBranching.Rig Stabilization.Branching.Rig SmoothBranching.Rig.Zoom Stabilization.Trial
open scoped Topology ContDiff Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

open SmoothBranching.Ground Stabilization.Branching.Ground Stabilization.Beam
open scoped Stabilization.Fixed

local notation "U" => Ground (Ten ℝ)

/-!
## An isotropic estimate for stable chamber machines

Used here for propagation of the gauge constraint in the Mc variations.
Uses exactly the global wave grid bound followed by the time regularity
bootstrap from the underlying stabilization theory.
-/

open SmoothBranching.Micro Stabilization.Branching.Micro in
open scoped Stabilization.Branching.FastGround in
theorem protect [East.BaseAPI] [ClipAPI] [WardAPI] [LabelAPI] [RegAPI] [Machine.ThermalAPI]
    [Return.API] [RunAPI] [StabilityAPI] [He.RenewalAPI] [GridAPI] [ParaPhysAPI]
    {θ : Turf} {γ k : ℕ} {P : ℝ} {s : Ha.Setup} {u : U} (h : East.Stable θ γ P (k+600000) s u) :
    Protected γ P k s u := by
  have room : Room γ P k s u := by
    have ha := h.hall.studio
    have pos := zero_lt_one.trans_le h.one
    have hi := show k+4 ≤ k+600000 by omega
    have t := h.hall.periodic
    have p := h.hall.profile.of_le (by exact_mod_cast hi : ((k+4 : ℕ):ℕ∞) ≤ _)
    exact ⟨pos, ha.setup.of_le (by exact_mod_cast hi), ha.setup.periodic.expand ha.valid,
      h.no_alloc, cyclic_mem.mpr ⟨fun t _ => p.per t, t, p.iso t pos⟩, h.ready⟩
  refine ⟨room, ?_⟩
  let a := Aux.c
  -- At wave level n we have both grid decay and thermal bootstrap.
  let n := (k : ℝ) + 100
  let r := (k : ℝ) + 200050
  let y := East.aux γ P s u a
  have x : y.Frozen r := h.toBase.auxFrozen a
    (le_trans (show Machine.threshold ≤ 200050 by norm_num [Machine.threshold])
      (le_add_of_nonneg_left (Nat.cast_nonneg _)))
    (by unfold r; push_cast; linarith)
  have low : 32 ≤ n := by unfold n; linarith
  have hi : n ≤ r + 1 := by unfold n r; linarith
  have gap := x.spectral.atGap (h.auxGap a)
  have post := x.toBase.post
  have grid : Machine.Brisk y.m East.shop P n univ 0 := by
    obtain ⟨β, neg, C, g⟩ := post.grid ((by norm_num : (22:ℝ) ≤ 32).trans low)
      hi (x.spectral.cold (by linarith) hi)
      ((gap.past_high low hi).trans (h.auxPast a))
    exact ⟨β, neg.trans (show (-4:ℝ) < 0 by norm_num), C, .of_forall g⟩
  have boot := (h.toBase.auxShiny a).near_self.near_boot (by unfold Machine.Hot; omega)
    (.of_forall x.fit) (.of_forall .univ) (.of_forall post.ready.window_univ)
  -- Each supported input solves a machine problem.
  let L := (s.expand 0).aux a u
  have twenty : 20 ≤ n := by linarith
  have hi' : n + 1 ≤ ↑(k+101 : ℕ) := by unfold n; push_cast; linarith
  have solves (z) (t : East.shop.Tube P (k+101) z) :
      y.m.Sol East.shop n univ (L z) z := by
    have cd : z.Class 2 univ := t.cd (by omega)
    have torus : East.shop.Torus := ⟨rfl, fun _ => rfl⟩
    refine ⟨t.wave (by omega) hi',
      torus.fits .univ (t.wave (by omega) (by linarith)) (fun x _ => t.safe x), cd, ?_⟩
    intro t ht v _
    rw [post.ready.op_eq post.ready.window_univ cd ht]
    exact h.ready.windRaw (fun _ _ => trivial) a z t trivial
  -- Estimate the cost, testing on hyper-inputs.
  have estimate (z : Hy (Ground (Vec ℝ))) (d : Hy ℝ)
      (hz : Ev (East.shop.Tube P (k+101) z ∧ Cyclic P (k+101) (L z) d)) :
      z ≲g[Iso k univ] d := by
    have sol := hz.mono fun h => solves _ h.1
    have per := hz.mono fun h => h.2.1.1
    have f : L z ≲g[Iso (k+101) univ] d :=
      ⟨_, hz.mono fun h => h.2.2, .refl _⟩
    have force := (f.iso_wave_univ per (by omega) hi').wave_force (c := East.shop.erase)
      (.of_forall fun _ _ _ hx => hx.elim) (sub_le_self n zero_le_one)
    have w := grid.wave (by rwa [max_eq_left twenty]) (by rw [max_eq_left twenty]; exact force.mem)
      (force.map (.of_forall fun _ h => h.3))
    exact boot.iso (by omega) (sol.mono fun h => h.of_le twenty)
      (w.map (.of_forall fun _ h => Wave_of_le h (by unfold n; linarith)))
      per (f.map (.of_forall fun _ h => Iso_of_le h (by omega)))
  -- Return to the deterministic statement.
  obtain ⟨C, _, _, bd⟩ := Iso_valid.evValid.uniform
    (fun i : Ground (Vec ℝ) × ℝ => East.shop.Tube P (k+101) i.1 ∧
      Cyclic P (k+101) (L i.1) i.2)
    Prod.fst Prod.snd (fun i => estimate i.1 i.2)
  obtain ⟨_, b⟩ := bd.exists
  refine ⟨C, ?_⟩
  intro z hz hs d hf
  rw [prop_eq room.desk (cyclic_class hz (by omega))] at hf
  obtain ⟨per, pe, cl⟩ := cyclic_mem.mp hz
  rw [← abs_of_nonneg (cyclic_valid.nonneg hf)]
  exact ⟨⟨per, pe⟩, b (z, d) ⟨⟨per, hs, pe, cl⟩, hf⟩⟩

/-!
## Launching outbound packets

An immediate bridge except for converting two notations for constraint
linearization in the actuator-free region.
-/

private theorem match_constraint [ClipAPI] {s : Ha.Setup} {u : U} {P : ℝ} {γ : ℕ}
    (hs : s.RightE 4 P) (hu : Ready γ univ u) (v : U)
    {y : V 4} (hy : depth y < 0.138) :
    ((clip γ).dlocalC (scene s) u v).uncurry y =
      Reduced.dConstraint ((scene s).env u).uncurry u.uncurry 0 v.uncurry y := by
  have he := env_low hs orthodox u hy
  unfold Reduced.dConstraint
  rw [show ((scene s).env u).uncurry y = _ from he, ← uncurry_j1, ← uncurry_j1]
  let b := ((scene s).envBase.uncurry y, u.j1.uncurry y)
  have hz : Safe γ b.2.1 := hu _ _ trivial
  rw [← (ClipAPI.C_eq hz).fderiv_eq]
  rfl

theorem Stage.launches [Zoom] [Early] [ClipAPI]
    {m : ℕ} {p γ : Hy ℕ} {P : Hy ℝ} {g : Hy Tensor} {s : Hy Ha.Setup} {u : Hy U}
    {B : Hy BackgroundE} {avoid : Hy (Set (V 4))} {σ : Hy (Sweep.Stage m)}
    {k : Hy (BeamList m (Ten ℂ))} {φ : Hy (BeamList m (V 4 → ℂ))}
    {w : Hy (BeamList m U)} {h : Hy (BeamList m Tensor)}
    (hs : Stage p γ P g s u)
    (hu : Ev (B.u = u.uncurry))
    (hp : Ev (B.p = ((s.expand 0).env u).uncurry))
    (outgoing : Sweep.Outbound p P g B avoid σ k φ w h) :
    Launches p γ g (s.expand 0) u w h where
  bound := outgoing.bound
  disjoint_h := outgoing.disjoint_h
  gravity := outgoing.gravity
  matching i j := by
    filter_upwards [outgoing.matching i j, hu] with _ e he
    have h : (fun t x => B.u (tx t x)) = u :=
      funext fun t => funext fun x => by rw [he, uncurry_tx]
    rwa [h] at e
  disjoint_c {i i'} hi j j' := by
    filter_upwards [outgoing.active.arranged, (outgoing.prepared i j).hard,
      (outgoing.prepared i' j').hard] with _ ha h₁ h₂ y hy
    by_cases hx : y ∈ σ.hard i j
    · exact .inr (h₂ y fun hz =>
        (ha.clash hi hx hz).2.not_ge (le_of_lt (lt_trans hy (by norm_num))))
    · exact .inl (h₁ y hx)
  constraint i j n y hy := by
    right
    apply Fixed.all_powers.mpr
    intro N
    refine (((outgoing.prepared i j).constraint
      (x := y) (hy.mono fun h => h.1.le) N n).congr ?_).bound
    filter_upwards [hy, hu, hp, hs.protected_stage 0] with _ hy hu hp hs
    rw [hu, hp]
    have hy' : depth y < 0.138 := lt_trans hy.2 (by norm_num)
    filter_upwards [depth_lt hy'] with z hz
    exact match_constraint hs.toRoom.right hs.ready _ hz

end McRepair
end

section
namespace Trial
open Stabilization.Branching

open Set Filter Stabilization.Branching.Cal SmoothBranching.Cyl SmoothBranching.Ha Stabilization.Branching.Ha Stabilization.Branching.Ha.Reactor SmoothBranching.Ha.Reactor SmoothBranching.Ground Stabilization.Branching.Ground SmoothBranching.EAlg Stabilization.Branching.EAlg Stabilization.East
open SmoothBranching.Ultra Stabilization.Branching.Ultra SmoothBranching.Rig Stabilization.Branching.Rig SmoothBranching.Rig.Zoom SmoothBranching.Stab.Pigment
open scoped Topology ContDiff Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "U" => Ground (Ten ℝ)

/-! ## Supply and station hypotheses -/

lemma phys : McRepair.Phys = fun p k => Cyc.gauge p k :=
  funext fun _ => funext fun _ => Gauge.ext fun x _ =>
    and_congr (Render.loops_field x) Iff.rfl

section
open SmoothBranching.Extensions
variable {d n m k : ℕ} {s : Stencil}

open Stabilization.McRepair

lemma privacy [SiteCore] [HeaderFace] {a : Shell} {φ : Farm} {r : ℝ}
    {v : BeamList m Fabric} {f : Space m → Fabric} (header : Header φ r a)
    (vanish : ∀ i j, ∀ x ∈ Scan.avoid a, v i j =ᶠ[𝓝 x] 0)
    (ext : ∀ p x, x ∈ outside 0.1275 → f p x = (a.g + incident v p) x)
    (p) (z) (hz : a.sheet.gap z ≤ 0) :
    f p =ᶠ[𝓝 (ofI z)] a.g := by
  have lo : rad (sp z) < 0.104 :=
    (sub_nonpos.mp hz).trans_lt (header.front.band _ _).2
  have lo' : rad (sp (toI (ofI z))) < 0.1275 := by
    rw [toI_ofI]; exact lo.trans (by norm_num)
  have lt := ((continuous_rad.comp continuous_sp).continuousAt.comp
    (contDiffAt_toI (ofI_mem z)).continuousAt).eventually_lt continuousAt_const lo'
  have zero : ∀ᶠ x in 𝓝 (ofI z), ∀ i j, v i j x = 0 :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      vanish i j _ ⟨z, hz, rfl⟩
  filter_upwards [lt, zero, isOpen_domI.eventually_mem (ofI_mem z)] with x hx hv hi
  rw [ext _ _ ⟨domI_subset_X hi, fun hd => (F_other_lt (by norm_num)).mp
        (by rw [ofF_toF hd]; exact ⟨hi, hx⟩)⟩]
  simp [incident, hv]

lemma clears [Bank.LoadAPI] {c : Spec} {p : ℕ} {g : Fabric}
    (clear : c.Clear (shift p) (geP g)) (echo : Echo p g) :
    EqOn (Ha.met (c.u (shift p) (geP g))) (geP g) (sp ⁻¹' East.core) :=
  fun _ hx => clear.agrees (echo.back .f) (fun _ _ => back_symm ..)
    (mem_eastWindow.mpr hx)

namespace Range
open scoped SmoothBranching.FilterAll

variable [SiteCore] [Zoom] {q : Hy (Challenge d)} (h : Range s n q)
include h

lemma matched [Bank.LoadAPI] : Ev (Ex.Matched q.φ q.a q.base.u) :=
  h.legal.mono fun h => ⟨h.bed.header, clears h.bed.clear h.solve.reg.echo⟩

variable [Zoom.Early]

lemma enough (k : ℕ) : Ev (k ≤ 7 * q.φ.θ.S / 10) := by
  filter_upwards [h.legal, not_std_iff.mp Slim (10*k) (.const _)] with _ h big
  rw [h.level]
  omega

lemma cd (k : ℕ) : Ev (IsCd k q.a.g) :=
  filter_all _i => (¡h.legal).bed.cd.of_le (by exact_mod_cast ¡(h.enough k))

lemma mem (k : ℕ) : Ev ((Cyc.gauge q.a.p k).mem q.a.g) := by
  filter_upwards [h.legal, h.cd k]
  exact fun _ h => Cyc.mem_of_echo h.solve.reg.hp h.solve.reg.echo

lemma backed (lo : 600000 ≤ k) :
    Ev (q.t.Backed q.c.γ q.a.P q.base k q.o) :=
  filter_all _i => (¡h.legal).bed.backed lo ¡(h.enough k)

variable [MarkerAPI]

lemma stable (lo : 600000 ≤ k) :
    Ev (Stable q.φ.θ q.c.γ q.a.P k q.settings q.base.u) := by
  filter_upwards [h.legal, h.enough k, h.cd (k+1)] with _ h hi cd
  have reg := h.bed.sound.regular (k := k) (g := geP q.a.g) (fun _ _ =>
    contDiffAt_back (WithTop.coe_le_coe.mpr le_top) (cd.contDiffAt (place_ne _ _)))
  exact h.bed.stable.level lo (by omega) reg.right reg.profile

variable [Bank.LoadAPI]

omit [MarkerAPI] in
lemma stage (hp : ∀ k, Ev (Protected q.c.γ q.a.P k q.settings q.base.u)) :
    McRepair.Stage q.a.p q.c.γ q.a.P q.a.g q.settings q.base.u where
  std_p := by ustd [h.std]
  std_γ := by ustd [h.std]
  std_g := by ustd [h.std]
  std_s := by ustd [h.std]
  std_u := by ustd [h.std]
  shift := .of_forall rfl
  pos := h.legal.mono fun h => h.solve.reg.hp
  mem k := by rw [phys]; exact h.mem k
  good := h.legal.mono fun h => h.solve.reg.good
  vac := h.legal.mono fun h => h.solve.reg.vac
  protected_stage := hp
  matching := h.matched.mono fun t _ hx => t.met (mem_core.mpr hx)
  gauge := .of_forall (q.c.C ..)

lemma listens [BaseAPI] : Ev (q.Listens 600000 n) := by
  have low := h.low
  filter_upwards [h.legal, h.mem n, h.stable le_rfl, h.backed (k := 600002) (by decide)]
    with _ h mem st p
  refine ⟨p.toPrimed, st.toBase.strong,
    h.bed.sound.dial (by decide) (le_trans (by decide) low) mem 5, ?_⟩
  filter_upwards [(Cyc.valid ..).around_mem mem,
    h.bed.sound.clear_around (le_trans (by decide) low) mem h.bed.clear]
  exact fun _ ⟨_, hx⟩ hc _ hy => clears hc hx.1 (mem_core.mpr hy)

end Range

/-! ## Optical background -/

open Stabilization.Beam Stabilization.Branching.Cal.Beam

/-- Compactness from a strip. -/
lemma compact
    (b : BackgroundE) {P : ℝ} (pos : 0 < P)
    (cd : Continuous b.data)
    (per : Function.Periodic b.data (tx P 0))
    (damp : ∀ z, sp z ∈ East.core → Reduced.rayDamped (b.data z).1 (b.data z).2) :
    ∃ K, Reduced.RayCompact K ∧ ∀ z, sp z ∈ East.core → b.data z ∈ K := by
  let send (q : ℝ × V 3) := b.data (tx q.1 q.2)
  have hc : IsCompact East.core :=
    (show East.core = _ from Set.ext fun _ => mem_core) ▸ isCompact_le_radF
      (by norm_num) (by norm_num)
  refine ⟨send '' (Icc 0 (0+P) ×ˢ East.core),
    ⟨(isCompact_Icc.prod hc).image (cd.comp (continuous_fst.tx continuous_snd)), ?_⟩, ?_⟩
  · rintro _ _ ⟨⟨t, x⟩, hx, e⟩
    have a := damp (tx t x) (by rw [sp_tx]; exact hx.2)
    rwa [show b.data (tx t x) = _ from e] at a
  intro z hz
  have time : Function.Periodic (fun t => b.data (tx t (sp z))) P :=
    fun t => by simpa [← tx_add] using per (tx t (sp z))
  obtain ⟨t, ht, e⟩ := (time.image_Icc pos 0).symm.subset (mem_range_self (z 0))
  exact ⟨(t, sp z), ⟨ht, hz⟩, by simpa [send] using e⟩

lemma jet {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : V 4 → E} {a : V 4} (cd : ContDiff ℝ 1 f) (p : Function.Periodic f a) :
    Continuous (WJ.j1 f) ∧ Function.Periodic (WJ.j1 f) a := by
  constructor
  · exact continuous_iff_continuousAt.mpr fun _ =>
      (WJ.j1_cd (m := 0) cd.contDiffAt (by decide)).continuousAt
  intro z
  unfold WJ.j1 grad pd
  rw [← fderiv_comp_add_right, funext p, p]

lemma hall_core {z} (hz : z ∈ Sweep.hall) : sp z ∈ East.core :=
  mem_core.mpr ((by norm_num : (0.123:ℝ) ≤ 0.126).trans (le_of_lt hz))

lemma params {r : Scene} {u : U}
    (hs : Shape 4 r) (na : r.setup.na = 0) (hp : r.paint = Paint.basic 1)
    (hC : r.C u = 0) :
    (r.env u).uncurry =
      Reduced.params (fun x => ((r.env u).uncurry x).1.1) scaleE 0 0 := by
  have zero : (r.actStress (r.signals u)).uncurry = 0 := by
    funext x
    rw [hs.pair_signals, Scene.alloc_eq_zero na,
      r.returnC_zero (by rw [hC]; exact fun _ _ => rfl)]
    exact Prod.ext rfl neg_zero
  have seam : seam .e = scaleE := by
    funext x
    simp [seam, scaleLog, scaleE]
  rw [Scene.params_basic (c := .e) hs hp, zero, seam]
  rfl

/-- Regularity on a single period. -/
structure Loop {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : ℝ) (k : ℕ) (u : Ground E) : Prop where
  pos : 0 < P
  profile : Ha.Profile k u
  time : Function.Periodic u P

lemma Loop.per {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w : Ground E} {P : ℝ} (h : Loop P k w) :
    Function.Periodic w.uncurry (tx P 0) :=
  Mantle.uncurry_shift h.time

variable [BaseAPI]

section
variable {θ : Turf} {γ : ℕ} {P : ℝ} {r : Setup} {w : U}

lemma loops {j} (hb : East.Base θ γ P k r w)
    (hi : j+1 ≤ k) :
    Loop P j w ∧ Loop P j ((r.expand 0).env w) :=
  have pos := lt_of_lt_of_le zero_lt_one hb.one
  have per := hb.hall.periodic
  have shape := hb.hub.shape.of_le (show (j:ℕ∞) + 1 ≤ k by exact_mod_cast hi)
  ⟨⟨pos, hb.hall.profile.of_le (by exact_mod_cast Nat.le_of_succ_le hi), per⟩,
   ⟨pos, shape.env .., hb.hub.period.scene.env orthodox per⟩⟩

variable (r w)
def optical (e : V 4 → Reduced.Energies) : BackgroundE :=
  ⟨w.uncurry, ((r.expand 0).env w).uncurry, e⟩

structure Beams (b : BackgroundE) : Prop where
  cd : ContDiff ℝ 1 b.energies
  point : ∀ z ∈ Sweep.hall, b.Point z
  data : ∃ K, Reduced.RayCompact K ∧ ∀ z ∈ Sweep.hall, b.data z ∈ K

def background : BackgroundE :=
  optical r w (Classical.epsilon fun e => Beams (optical r w e))

variable {r w}
lemma beams (hb : East.Base θ γ P 600000 r w) (zero : (r.expand 0).C w = 0) :
    Beams (background r w) := by
  obtain ⟨e, per, cd, damp⟩ := hb.damped
  let b := optical r w e
  have gauge (x) : Reduced.C (b.jet x) = ((r.expand 0).C w).uncurry x := by
    rw [Scene.C_point_pb]
    rfl
  unfold background
  apply Classical.epsilon_spec (p := fun e => Beams (optical r w e))
  have good (x) (hx : x ∈ Sweep.hall) : Reduced.Good (b.u x) :=
    hb.hall.studio.good (x 0) _ (hall_core hx)
  have param : b.p = Reduced.params b.settings scaleE 0 0 :=
    params (hb.hub.shape.of_le (by decide)) hb.no_alloc rfl zero
  refine ⟨e, cd, fun x hx => ⟨good x hx, congrFun param x,
    (gauge x).trans (by rw [zero]; rfl)⟩, ?_⟩
  obtain ⟨u, p⟩ := loops (j := 1) hb (by decide)
  obtain ⟨c₁, t₁⟩ := jet u.profile.cd u.per
  obtain ⟨c₂, t₂⟩ := jet cd per
  have c : Continuous b.data :=
    (p.profile.cd.continuous.prodMk c₁).prodMk c₂
  have pt : Function.Periodic b.p (tx P 0) := p.per
  have t : Function.Periodic b.data (tx P 0) :=
    fun x => congrArg₂ Prod.mk (congrArg₂ Prod.mk (pt x) (t₁ x)) (t₂ x)
  obtain ⟨K, k, d⟩ := compact b u.pos c t (fun z hz => by
    change Reduced.rayDamped (b.jet z) (WJ.j1 e z)
    rw [Reduced.rayDamped, gauge]
    exact damp z hz)
  exact ⟨K, k, fun z hz => d z (hall_core hz)⟩

end

abbrev Challenge.paramsField (q : Challenge d) := (q.settings.expand 0).env q.base.u
abbrev Challenge.background (q : Challenge d) := Trial.background q.settings q.base.u

variable [Zoom] [Zoom.Early]

omit [BaseAPI] in
lemma mild {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {P : Hy ℝ} {u : Hy (Ground E)} (hu : Std 2 u)
    (loop : ∀ k, Ev (Loop P k u)) :
    Mild P u := by
  refine Cycle.of_iso ((loop 0).mono fun h => h.time)
    ((loop 0).mono fun h t _ => h.profile.per t) fun k => ?_
  have v : EvValid (Iso (E := E) k univ) := .of_forall Iso_valid
  exact v.iff.mpr ⟨(loop k).mono fun h => h.profile.iso h.time h.pos,
    (hu.map (Iso k univ).norm).level_bound.mono mac_subp⟩

omit [Zoom] [Zoom.Early] [BaseAPI] in
lemma tube_cont {u : U} {c : Shop} {P : ℝ} (hk : 1 ≤ k) (t : c.Tube P k u) :
    Continuous u.uncurry := by
  obtain ⟨_, hi⟩ := t.iso
  have cd := Iso_class (k := 0) (Iso_of_le hi hk) isOpen_univ
  exact continuous_iff_continuousAt.mpr fun x => by
    simpa using (cd (x 0) trivial (sp x)).continuousAt

variable [SiteCore] {q : Hy (Challenge d)}

lemma Range.input [Bank.LoadAPI] [MarkerAPI] [Trim.API] (h : Range s n q) :
    Scan.Input q.φ q.a q.background q.base.u q.modes q.dual := by
  have beams : Ev (Beams q.background) :=
    h.legal.mono fun a => beams a.bed.stable.toBase (q.c.C ..)
  have loops (k : ℕ) : Ev (Loop q.a.P k q.base.u ∧ Loop q.a.P k q.paramsField) :=
    (h.stable (le_max_left _ (k+1))).mono fun a => loops a.toBase (le_max_right ..)
  exact {
    farm := h.std.map Challenge.φ
    shell := h.std.map Challenge.a
    background := h.std.map Challenge.background
    cell := by ustd [h.std]
    rate := h.legal.mono fun a => a.level
    vacuum := h.legal.mono fun a => a.solve.reg.vac.eq_zero_two (by simp [Render.grav])
    cd := h.cd
    matched := h.matched
    body := .of_forall rfl
    point := beams.mono fun a => a.point
    compact := beams.mono fun a => a.data
    mild := mild (by ustd [h.std]) (fun k => (loops k).mono And.left)
    params := by
      change Mild _ (SmoothBranching.Ground.curry q.paramsField.uncurry)
      simp only [curry_uncurry]
      exact mild (by ustd [h.std]) (fun k => (loops k).mono And.right)
    energies := beams.mono fun a => a.cd
    lin := h.std.map Challenge.modes
    dual := h.std.map Challenge.dual
    lin_cont := (h.backed le_rfl).mono fun a _ =>
      tube_cont (by decide) (a.toPrimed.uses.one _).tube
    dual_cont := (h.backed le_rfl).mono fun a _ =>
      tube_cont (by decide) (a.tests.tube _)
    dual_period := (h.backed le_rfl).mono fun a _ => (a.tests.tube _).periodic
  }

/-! ## Bringing out the signal -/

omit [BaseAPI] [Zoom.Early] in
lemma patch [HeaderFace]
    {F : Hy (Space m → U)} {v : Hy (BeamList m Fabric)}
    {f : Hy (Space m → Fabric)} {J : Hy (Space m → Ground (Vec ℝ))}
    (hm : 0 < m) (h : Range s n q)
    (r : Repaired q.a.p q.a.P q.a.g q.settings F v f J)
    (vanish : Ev (∀ i j, ∀ x ∈ Scan.avoid q.a, v i j =ᶠ[𝓝 x] 0)) :
    Patch q 600000 n F f J := by
  have grow := r.grows
  rw [phys] at grow
  exact {
    trial := ev_and.mpr ⟨r.center, (grow (fun _ => ⟨0, hm⟩) _).cd⟩
    grows := fun j => grow j _
    repair := fun j => by
      have fake := h.std.map Challenge.fake
      have e := r.retract (d := Surgery.depth) (k := Surgery.input n)
        (proj := q.R) j (by decide) fake (by
          rw [phys]
          exact h.legal.mono fun a => a.solve.near)
      rwa [phys, Surgery.input, Nat.add_sub_cancel] at e
    inside := r.inside
    privateRead := by
      filter_upwards [h.legal, vanish, r.outside] with _ h hv ext
      obtain ⟨_, header⟩ := h.bed.header
      exact privacy header hv ext
    gauge := r.constraint
    errs := fun j => r.errs j _
  }

end

open SmoothBranching.Micro Stabilization.Branching.Micro in
public theorem proof [SiteCore] [Scan.API] [Slots.API] [HeaderFace]
    [Bank.LoadAPI] [MarkerAPI] [BaseAPI] [Trim.API]
    [Taylor.API] [ClipAPI] [Ground.RegAPI]
    [WardAPI] [CovarianceAPI]
    [LabelAPI] [Machine.ThermalAPI] [Return.API] [RunAPI] [StabilityAPI]
    [He.RenewalAPI] [GridAPI] [ParaPhysAPI] : API where
  responds {_ _ _ _ _ g _} hn mem sound base p := by
    have turn := p.uses.turn (by decide) base.strong
    have dial := sound.dial (k := 600000) (by decide) (le_trans (by decide) hn) mem 5
    refine ⟨?_, ?_, ?_⟩
    · have e := (turn.D1.of_le (by decide)).comp (x := g) dial (by decide)
      exact e
    · have e := (turn.D2.of_le (by decide)).comp (x := g) dial (by decide)
      exact e
    · filter_upwards [(dial.around (by decide)).eventually turn.primed]
      exact fun _ h => h.uses.symm

  test := by
    obtain ⟨s, scan⟩ := Scan.API.scan
    refine ⟨s, fun d m n hm hn => threshold hn ?_⟩
    intro _ _ q h quad
    have base := h.stage fun k => (h.stable (by omega)).mono fun t => McRepair.protect t
    have std := h.std
    obtain ⟨c, v, sound, waves, echo⟩ := scan m quad h.input (std.map Challenge.h)
      (h.legal.mono fun a => a.aim)
    obtain ⟨quiet, F, shot⟩ := Slots.API.play hm base.std_γ (by ustd [std])
      (std.map Challenge.base) (std.map Challenge.t) (std.map Challenge.o) (.of_forall rfl)
      (fun _ lo => ev_and.mpr ⟨h.backed lo, (h.stable lo).mono fun a => a.toBase.strong⟩)
      (.of_forall rfl) (.of_forall rfl) (std.map Challenge.y) (std.map Challenge.z)
      (std.map Challenge.tests) sound echo
    obtain ⟨f, J, r⟩ := McRepair.Probe.repair (r := v)
      ⟨base, base.launches (.of_forall rfl) (.of_forall rfl) waves, quiet, shot.toShotBase⟩
    exact (patch hm h r waves.vanish).wins h.listens h shot (by decide)

end Trial
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Trial.proof

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization
