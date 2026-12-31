module

public import OAI.MathematicalPhysics.VacuumCollapse.IVDualStrands
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabPBWard
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Wiring
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Reflection.Loom

open scoped Names

open_stabilization_methods

open Stabilization

/-!
# Ward argument: source and correction

## The source of the reflection

On a chamber with suitably stabilized gauges (`Tailored`), the modes
inject into physical modes modulo gauge. This is done in elementary terms:
we just need

* physical vacuum, after reinstating the scale; and
* vanishing, if the mode is purely gauge (with suitable twist).

All conclusions are on the lens. The first step, the linearized
constraint, uses also that sensors are on the lens.

Several support checks are included also for test-function use in
the target chamber.
-/

set_option autoImplicit false
noncomputable section

@[expose] public section
open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix
open Stabilization.Branching

open Set Filter SmoothBranching.Ha Stabilization.Branching.Ha SmoothBranching.WJ Stabilization.Branching.WJ SmoothBranching.EAlg Stabilization.Branching.EAlg SmoothBranching.Cyl Stabilization.IBP
open scoped Topology Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "G" => Ten ℝ
local notation "X" => Vec ℝ
local notation "U" => Ground (Ten ℝ)
local notation "W" => Ground (Vec ℝ)

variable {l : Loom} {s : Side} {P : ℝ}
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {S : Z ≃ₗ[ℝ] Z}

section

abbrev span (l : Loom) := l.scene.setup.span

variable (r : l.Silver s P)
namespace Silver

include r

lemma span_pos : 0 < l.span := r.shape.span_pos

lemma env : Profile 150 (l.scene.env l.u) :=
  (r.shape.of_le (by decide)).env orthodox l.u

lemma env_per : Function.Periodic (l.scene.env l.u) P :=
  r.period.env orthodox r.periodic

lemma desk (x) : l.scene.Desk s.ch l.u x :=
  ⟨r.shape.of_le (by decide), r.paint,
    r.profile.cd.contDiffAt.of_le (by decide), r.good _⟩

lemma senders : l.scene.senders ⊆ lens := by
  unfold Scene.senders
  rw [r.paint]
  change _ ∪ footprint (0 : W) ⊆ _
  rw [footprint_zero, union_empty]
  exact fun _ hx => r.locus (.inr hx)

lemma sendC (i) : Probe l.span 200 (l.scene.setup.sendC i) :=
  let ⟨_, hp, ht⟩ := r.shape.timed
  Probe.of_support (r.shape.smooth.setup.sendC i)
    (quiet_late (ht.setup.sendC i) r.span_pos hp)
    (fun _ hx => r.locus (.inr (Setup.sendC_subset _ i hx)))

lemma recvC (i) : Probe l.span 200 (l.scene.setup.recvC i) :=
  let ⟨_, hp, ht⟩ := r.shape.timed
  Probe.of_support (r.shape.smooth.setup.recvC i)
    (quiet_early (ht.setup.recvC i) r.span_pos hp)
    (fun _ hx => r.locus (.inl (Setup.recvC_subset _ i hx)))

private lemma sendX (i) : Probe l.span 200 (l.scene.setup.sendX i) :=
  let ⟨_, hp, ht⟩ := r.shape.timed
  Probe.of_support (r.shape.smooth.setup.sendX i)
    (quiet_late (ht.setup.sendX i) r.span_pos hp)
    (fun _ hx => r.locus (.inr (Setup.sendX_subset _ i hx)))

end Silver

abbrev gauge (l : Loom) := l.scene.dC l.u
abbrev correct (l : Loom) := l.scene.B l.u

/-! ## Linearized constraint -/

private def loc (l : Loom) (v : U) : W := fun t x =>
  fderiv ℝ Reduced.C (l.scene.auxState l.u t x) (0, v.j1 t x)

private def wave (l : Loom) (v : U) : W :=
  push l.span l.scene.setup.nx l.scene.setup.sendX (l.scene.setup.readX v)

namespace Silver

variable {v w : U} {x : V 4}

private lemma loc_off (he : v.j1.uncurry x = 0) : (l.loc v).uncurry x = 0 := by
  change fderiv ℝ Reduced.C _ (0, v.j1.uncurry x) = 0
  rw [he, Prod.mk_zero_zero, map_zero]

include r

private lemma loc_profile (h : Profile 120 v) : Profile 100 (l.loc v) := by
  have a : Profile 100 (l.scene.auxState l.u) :=
    (r.env.of_le (by decide)).prodMk (r.profile.of_le (by decide)).j1
  have b : Profile 100 v.j1 := (h.of_le (by decide)).j1
  constructor
  · refine contDiff_iff_contDiffAt.mpr fun x => ?_
    have c : ContDiffAt ℝ (100+1) Reduced.C ((l.scene.auxState l.u).uncurry x) :=
      Reduced.C_cd contDiffAt_id (r.good x)
    exact (c.fderiv_right_succ.comp x a.cd.contDiffAt).clm_apply
      (contDiffAt_const.prodMk b.cd.contDiffAt)
  · intro t x i
    rw [loc, loc, a.per t x i, b.per t x i]

private lemma wave_probe (v) : Probe l.span 100 (l.wave v) :=
  (Probe.pushed r.span_pos r.sendX _ _).lower (by decide)

variable [WardAPI]

private lemma gauge_split (v) : l.gauge v = l.loc v + l.wave v :=
  on_ground fun x => (r.desk x).dC_eq v

lemma gauge_probe (h : Probe l.span 120 v) : Probe l.span 100 (l.gauge v) := by
  rw [r.gauge_split]
  refine Probe.plus ⟨r.loc_profile h.profile, fun hx => ?_⟩ (r.wave_probe v)
  exact (jet_off (h.off hx)).mono fun _ hy => loc_off hy

private lemma gauge_fine (h : Fine s 120 v) : Fine s 100 (l.gauge v) := by
  rw [r.gauge_split]
  have g := r.wave_probe v
  refine ⟨(r.loc_profile h.profile).add g.profile, Bound.plus ?_ (g.bound s)⟩
  intro t x hx
  rw [← Ground.uncurry_tx (l.loc v)]
  exact loc_off (by rw [Ground.uncurry_tx]; exact h.bound.jet t x hx)

private lemma gauge_add (h : Profile 1 v) (k : Profile 1 w) :
    l.gauge (v+w) = l.gauge v + l.gauge w := by
  simp only [r.gauge_split]
  rw [add_add_add_comm (l.loc v)]
  apply congrArg₂ (· + ·)
  · funext t x
    simp only [loc, jet_add h k, Pi.add_apply, ← map_add, Prod.mk_add_mk, add_zero]
  · have a : l.scene.setup.readX (v+w) = l.scene.setup.readX v + l.scene.setup.readX w :=
      funext fun _ => r.shape.smooth.setup.readX_add
        (fun _ _ => h.cd.continuous.continuousAt)
        (fun _ _ => k.cd.continuous.continuousAt)
    simp only [wave, a, push_add]

private lemma gauge_smul (c : ℝ) (v) : l.gauge (c • v) = c • l.gauge v := by
  rw [r.gauge_split, r.gauge_split, smul_add]
  apply congrArg₂ (· + ·)
  · funext t x
    simp only [loc, jet_smul, Pi.smul_apply, ← map_smul, Prod.smul_mk, smul_zero]
  · simp only [wave, Setup.readX_smul, push_smul]

private lemma gauge_yarn {h : Z → U} (hh : Yarn s P 120 S h) :
    Yarn s P 100 S (fun z => l.gauge (h z)) where
  add x y := by
    have d z : Profile 1 (h z) := (hh.fine z).profile.of_le (by decide)
    rw [hh.add, r.gauge_add (d x) (d y)]
  smul _ _ := by rw [hh.smul, r.gauge_smul]
  shift z t := by
    have q := r.period.dCfull_shift orthodox l.u (h z) 1 t
    simp only [Int.cast_one, one_mul, hh.shift z, r.periodic _] at q
    exact q
  fine z := r.gauge_fine (hh.fine z)

private lemma gauge_congr (h : EqOn v.uncurry w.uncurry lens) :
    EqOn (l.gauge v).uncurry (l.gauge w).uncurry lens := by
  have a : l.scene.setup.readX v = l.scene.setup.readX w :=
    funext fun _ => Setup.readX_congr _ (fun _ hx => h (r.locus (.inl hx.2)))
  intro x hx
  have e : v.j1.uncurry x = w.j1.uncurry x := by
    rw [Ground.uncurry_j1, Ground.uncurry_j1]
    exact j1_congr ((lens_open.eventually_mem hx).mono h)
  exact ((r.desk x).dC_eq v).trans (by rw [a, e]; exact ((r.desk x).dC_eq w).symm)

end Silver

/-! ## Physical equation -/

namespace Silver

include r

private lemma correct_clear {w : W} (h : Clear w) : Clear (l.correct w) := by
  have a : l.scene.setup.readC w = 0 := by
    have e : l.scene.setup.readC w = l.scene.setup.readC 0 :=
      funext fun _ => Setup.readC_congr _ (fun _ hx => h (r.locus (.inl hx.2)))
    simpa only [zero_smul, e] using l.scene.setup.readC_smul 0 w
  intro x hx
  have b := (jet_off (f := w) ((lens_open.eventually_mem hx).mono h)).eq_of_nhds
  change w.j1 (x 0) (sp x) = 0 at b
  simp [correct, Scene.B, Scene.localB, Ground.uncurry, a, b, push]

variable [WardAPI] {x : V 4}

omit [WardAPI] in
private lemma C_vac : (l.scene.C l.u).j1.uncurry x = 0 :=
  (jet_off (by rw [r.vacuum.1]; exact EventuallyEq.refl _ _)).eq_of_nhds

private lemma F_vac (hx : x ∈ lens) : (l.scene.F l.u).uncurry x = 0 := by
  rw [← NE_eq_zero (r.good x), (r.desk x).ward, r.vacuum.2 hx,
    r.correct_clear (w := l.scene.C l.u) (by rw [r.vacuum.1]; intro; intros; rfl) hx,
    Scene.alloc_eq_zero r.no_alloc]
  exact (sub_zero _).trans (add_zero _)

lemma dward {v : U} (h : Profile 2 v) (hx : x ∈ lens) :
    (NE l.u (l.red.raw v)).uncurry x =
      dWeft s.ch l.u v x + (l.correct (l.gauge v)).uncurry x := by
  have e := (r.desk x).dward h.cd.contDiffAt 0 r.C_vac (r.F_vac hx)
    (fun _ _ => by rw [r.vacuum.1]; rfl)
  rw [Scene.alloc_eq_zero r.no_alloc] at e
  rw [r.raw]
  exact e.trans (sub_zero _)

lemma correct_div {w : W} (h : Profile 2 w) (x) :
    rip s.ch l.u (l.correct w) x =
      (NC l.u ((l.aux .c).raw w)).uncurry x := by
  rw [r.aux_raw]
  exact ((r.desk x).aux_c h.cd.contDiffAt).symm

variable [GeometryAPI]

private lemma propagated {v : U} (hv : Profile 3 v)
    (hw : Profile 2 (l.gauge v)) (he : Clear (l.red.raw v)) :
    Clear ((l.aux .c).raw (l.gauge v)) := by
  intro x hx
  change _ = 0
  rw [← Aux.N_eq_zero .c (r.good x), ← r.correct_div hw]
  have e : (l.correct (l.gauge v)).uncurry =ᶠ[𝓝 x] (-1 : ℝ) • dWeft s.ch l.u v := by
    filter_upwards [lens_open.eventually_mem hx] with y hy
    rw [Pi.smul_apply, neg_one_smul, eq_neg_iff_add_eq_zero, add_comm,
      ← r.dward (hv.of_le (by decide)) hy, NE_eq_zero (r.good y)]
    exact he hy
  have b := dvg_fderiv_ein (gland_cd s.ch (r.desk x).cd)
    (dGland_cd s.ch (r.desk x).cd hv.cd.contDiffAt) (gland_det _ (r.good x)) 0
  rw [← weft, r.vacuum.2 hx, Pi.zero_apply, Matrix.mulVec_zero, add_zero] at b
  rw [rip, j1_congr e, j1_smul, dvg_smul]
  unfold dWeft
  rw [b, smul_zero]

end Silver

/-! ## Gauge removal -/

namespace Silver

include r

variable [WardAPI]

omit [WardAPI] in
private lemma undo {a : W} {h : U}
    (rel : ∀ x ∈ lens, dGland s.ch l.u h x +
      lie (j1 (gland s.ch l.u) x) (j1 a.uncurry x) = 0) :
    EqOn ((-1 : ℝ) • h).uncurry (drape s.ch l.u a) lens := by
  intro x hx
  rw [eq_drape_iff _ (r.good x), dGland_smul, neg_one_smul]
  exact (eq_neg_of_add_eq_zero_right (rel x hx)).symm

private lemma pure_gauge {a : W} {h : U} (ha : Profile 2 a) (hc : Clear (l.gauge h))
    (rel : EqOn ((-1 : ℝ) • h).uncurry (drape s.ch l.u a) lens) :
    Clear ((l.aux .x).raw a) := by
  intro x hx
  have e : EqOn (l.scene.J l.u a).uncurry ((-1 : ℝ) • h).uncurry lens :=
    fun y hy => ((r.desk y).J_eq a).trans (rel hy).symm
  change _ = 0
  rw [r.aux_raw, ← Aux.N_eq_zero .x (r.good x),
    (r.desk x).aux_x ha.cd.contDiffAt r.C_vac, r.gauge_congr e hx,
    r.gauge_smul, unc_smul, Pi.smul_apply, hc hx]
  exact smul_zero _

omit r [WardAPI] in
private lemma clear_pure_gauge {a : W} {h : U} (hc : Clear a)
    (rel : EqOn ((-1 : ℝ) • h).uncurry (drape s.ch l.u a) lens) :
    Clear h := by
  intro x hx
  have e : a.uncurry =ᶠ[𝓝 x] (0 : W).uncurry := (lens_open.eventually_mem hx).mono hc
  have q := rel hx
  rw [unc_smul, Pi.smul_apply, neg_one_smul, drape, j1_congr e, ← drape, drape_zero] at q
  exact neg_eq_zero.mp q

end Silver

namespace Tailored

open Stabilization.Return

variable [WardAPI] [GeometryAPI] [FiniteDimensional ℝ Z]
variable (t : l.Tailored s P) (grow : Grows S (-P)) {h : Z → U}
  (y : Yarn s P 120 S h) (eqn : ∀ z, Clear (l.red.raw (h z)))
include t grow y eqn

private lemma gauged (z) : Clear (l.gauge (h z)) :=
  let q := t.toSilver.gauge_yarn y
  t.silent grow .c (q.lower (by decide)) ⊤ (fun _ _ => trivial)
    (fun i _ => t.toSilver.propagated
      ((y.fine i).profile.of_le (by decide))
      ((q.fine i).profile.of_le (by decide)) (eqn i)) z trivial

/-- A twisted mode gives a physical variation. -/
lemma physical (z) : EqOn (dWeft s.ch l.u (h z)) 0 lens := by
  intro x hx
  have e := t.toSilver.dward ((y.fine z).profile.of_le (by decide)) hx
  rw [t.toSilver.correct_clear (t.gauged grow y eqn z) hx, Pi.zero_apply, add_zero] at e
  exact e.symm.trans ((NE_eq_zero (t.good x)).mpr (eqn z hx))

/-- If the output of the shuttle vanishes then so does its input.
Only the thread identity for the output is needed here. -/
lemma reflects {v : Z → U} {a : Z → W} {n : Loom}
    (hv : Yarn s P 40 (turnBy (s.step P) S) v)
    (ha : Yarn s P 40 S a)
    (thread : ∀ z, ThreadEq s.ch l.u n.u (h z) (v z).rev (a z))
    (z) (hc : Clear (v z)) : Clear (h z) := by
  let ker : Submodule ℝ Z := {
    carrier := {z | Clear (v z)}
    add_mem' := by
      intro x y (hx : Clear _) (hy : Clear _) j hj
      rw [hv.add, unc_add, Pi.add_apply, hx hj, hy hj]
      exact add_zero _
    zero_mem' := by
      have e : v 0 = 0 := map_zero hv.toSpiral.bundle
      intro x _
      rw [e]; rfl
    smul_mem' := by
      intro c x (hx : Clear _) j hj
      rw [hv.smul, unc_smul, Pi.smul_apply, hx hj]
      exact smul_zero _ }
  have stable i (hi : i ∈ ker) : S i ∈ ker := by
    rw [← ker.smul_mem_iff (Real.exp_ne_zero (s.step P)), ← turnBy_apply]
    intro x hx
    rw [← Mantle.uncurry_shift (hv.shift i)]
    exact (show Clear (v i) from hi) (by rw [Mantle.plus_tx, lens_tx];exact hx)
  have rel i (hi : i ∈ ker) :
      EqOn ((-1 : ℝ) • h i).uncurry (drape s.ch l.u (a i)) lens := by
    refine t.toSilver.undo (fun x hx => ?_)
    have d : (v i).rev.uncurry (revT x) = 0 := by
      simp only [Ground.uncurry, Ground.rev_apply, revT_zero, neg_neg, sp_revT]
      exact (show Clear (v i) from hi) hx
    rw [thread i x (le_of_lt hx), d, Matrix.mulVec_zero, Matrix.mulVec_zero]
  have qa := t.silent grow .x ha ker stable (fun i hi =>
    t.toSilver.pure_gauge ((ha.fine i).profile.of_le (by decide))
      (t.gauged grow y eqn i) (rel i hi)) z hc
  exact Silver.clear_pure_gauge qa (rel z hc)

end Tailored

end

/-!
## Both sides of the correction

On one side: `correct_probe`, the constraint correction `B` applies
to probes. On the other: `adjoint`, we represent its transpose in
slab pairings. The adjoint gets all the properties needed as a source
for an auxiliary mode equation, including twisted periodicity.

The calculation uses the local term (one derivative) and feedback
(block finite rank) separately.
-/

open SmoothBranching.Extensions

private abbrev Op := Jet1 X →L[ℝ] G

private def coeff (l : Loom) : Ground Op :=
  fun t x => Reduced.B (l.scene.env l.u t x, l.u t x)

private def raised (l : Loom) (i : ℕ) : U :=
  fun t x => Reduced.sendRaise (l.u t x) (l.scene.setup.sendC i t x)

private abbrev echo (l : Loom) (u : W) :=
  push l.span l.scene.setup.nc l.raised (l.scene.setup.readC u)

private lemma split (l : Loom) (u : W) :
    l.correct u = l.scene.localB l.u u + l.echo u := by
  unfold correct Scene.B echo
  congr 1
  funext
  simp [push, raised]

namespace Silver

variable (r : l.Silver s P)
include r

private lemma coeff_ok :
    Profile 120 l.coeff ∧ Function.Periodic l.coeff P := by
  have a : Profile 120 _ := (r.env.of_le (by decide)).prodMk (r.profile.of_le (by decide))
  refine ⟨⟨contDiff_iff_contDiffAt.mpr (fun x =>
    Reduced.B_cd a.cd.contDiffAt (r.good x)), fun t x i => congrArg Reduced.B (a.per t x i)⟩, ?_⟩
  intro t
  funext x
  simp only [coeff, r.env_per t, r.periodic t]

private lemma raised_probe (i) : Probe l.span 200 (l.raised i) := by
  have a := r.sendC i
  refine ⟨⟨contDiff_iff_contDiffAt.mpr (fun x =>
    (Reduced.sendRaise_cd r.profile.cd.contDiffAt (r.good x)).clm_apply
      a.profile.cd.contDiffAt), ?_⟩, ?_⟩
  · intro t x j
    simp only [raised, r.profile.per t x j, a.profile.per t x j]
  · intro x hx
    filter_upwards [a.off hx] with y hy
    change Reduced.sendRaise _ ((l.scene.setup.sendC i).uncurry y) = 0
    rw [hy, Pi.zero_apply, map_zero]

private lemma raised_per (i) : Function.Periodic (l.raised i) P := by
  intro t
  funext x
  simp only [raised, r.periodic t, r.period.setup.sendC i t]

lemma correct_probe {u : W} (h : Probe l.span 100 u) : Probe l.span 2 (l.correct u) := by
  rw [split]
  have a : Profile 2 l.coeff := r.coeff_ok.1.of_le (by decide)
  have b : Probe l.span 2 u.j1 := (h.lower (by decide)).jet
  refine Probe.plus (f := fun t x => l.coeff t x (u.j1 t x))
    ⟨⟨a.cd.clm_apply b.profile.cd, ?_⟩, ?_⟩
    ((Probe.pushed r.span_pos r.raised_probe _ _).lower (by decide))
  · intro t x i
    simp only [a.per t x i, b.profile.per t x i]
  · intro x hx
    filter_upwards [b.off hx] with y hy
    change (l.coeff.uncurry y) (u.j1.uncurry y) = 0
    rw [hy, Pi.zero_apply, map_zero]

end Silver

/-! ## The local adjoint -/

private def flipJet (b : Op) (d : G) : Jet1 X :=
  (fun j => d ⬝ᵥ b (Pi.single j 1, 0),
    fun i j => d ⬝ᵥ b (0, Pi.single i (Pi.single j 1)))

private lemma flipJet_dot (b : Op) (d : G) (y : Jet1 X) :
    d ⬝ᵥ b y = dotJ (flipJet b d) y := by
  have e : (∑ j, y.1 j • ((Pi.single j 1, 0) : Jet1 X)) +
      (∑ i, ∑ j, y.2 i j • ((0, Pi.single i (Pi.single j 1)) : Jet1 X)) = y := by
    ext <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [← e]
  rw [dotJ, dotProduct_comm (flipJet _ _).1]
  simp only [map_add, map_sum, map_smul, dotProduct_add, dotProduct_sum, dotProduct_smul,
    dotProduct_comm ((flipJet _ _).2 _)]
  rfl

private def thin (y : Jet1 (Jet1 X)) : X :=
  y.1.1 - ∑ i, (y.2 i).2 i

private def shed (m : Ground (Jet1 X)) : W :=
  fun t x => thin (m.j1 t x)

private def momentum (l : Loom) (k : U) : Ground (Jet1 X) :=
  fun t x => flipJet (l.coeff t x) (k t x)

variable {t : Side}

private lemma shed_yarn {m : Z → Ground (Jet1 X)}
    (h : Yarn t P 120 S m) : Yarn t P 100 S (fun z => shed (m z)) := by
  apply (h.lower (by decide)).jet.post thin
  · refine contDiff_fst.fst.sub (ContDiff.sum fun i _ => ?_)
    exact contDiff_pi.mp (contDiff_pi.mp contDiff_snd i).snd i
  · intro y z
    simp [thin, Finset.sum_add_distrib, add_sub_add_comm]
  · intro r y
    simp [thin, smul_sub, Finset.smul_sum]

private lemma Silver.momentum_yarn (r : l.Silver s P) {k : Z → U}
    (h : Yarn t P 120 S k) : Yarn t P 120 S (fun z => l.momentum (k z)) := by
  apply h.through r.coeff_ok.1 flipJet
  · intro x y
    refine ContDiff.contDiffAt (ContDiff.prodMk (contDiff_pi.mpr fun _ => ?_)
      (contDiff_pi.mpr fun _ => contDiff_pi.mpr fun _ => ?_)) <;>
      exact contDiff_snd.dotProduct (contDiff_fst.clm_apply contDiff_const)
  · intro b d e
    ext <;> simp [flipJet]
  · intro b a d
    ext <;> simp [flipJet]
  · intro _ m _
    rw [r.coeff_ok.2 m]

private lemma local_green {u : W} {k : U} {n : ℤ}
    (hp : 0 < l.span)
    (hm : Profile 1 (l.momentum k)) (hu : Probe l.span 1 u) :
    clasp l.span n k (l.scene.localB l.u u) =
      clasp l.span n (shed (l.momentum k)) u := by
  let m := l.momentum k
  let c (i) : Ground ℝ := fun t x => (m t x).2 i ⬝ᵥ u t x
  refine clasp_div hp (m := c) (fun i => ⟨(contDiff_pi.mp hm.cd.snd i).dotProduct
    hu.profile.cd, fun t x j => ?_⟩) ?_ ?_
  · simp only [c, m, hm.per t x j, hu.profile.per t x j]
  · intro i
    funext x
    simp [c, hu.quiet.eq]
  intro x
  have e i : pd i (c i).uncurry x =
      ((m.j1.uncurry x).2 i).2 i ⬝ᵥ u.uncurry x + (m.uncurry x).2 i ⬝ᵥ (u.j1.uncurry x).2 i := by
    have d : DifferentiableAt ℝ m.uncurry x := hm.diff_one x
    change pd i (fun y => (m.uncurry y).2 i ⬝ᵥ u.uncurry y) x = _
    rw [pd_dotProduct (differentiableAt_pi.mp d.snd i) (hu.profile.diff_one x),
      pd_apply d.snd, pd_snd d, Ground.uncurry_j1, Ground.uncurry_j1]
    rfl
  change k.uncurry x ⬝ᵥ (l.coeff.uncurry x) (u.j1.uncurry x) -
    thin (m.j1.uncurry x) ⬝ᵥ _ = _
  rw [flipJet_dot]
  change dotJ (m.uncurry x) _ - _ = _
  simp only [dotJ, thin, show (u.j1.uncurry x).1 = u.uncurry x from rfl,
    show (m.j1.uncurry x).1 = m.uncurry x from rfl, e, sub_dotProduct, sum_dotProduct,
    Finset.sum_add_distrib]
  abel

/-! ## Reversing the feedback -/

private def hearing (l : Loom) (k : U) : Slots ℝ :=
  fun n i => clasp l.span n k (l.raised i)

private def back (l : Loom) (k : U) : W :=
  push l.span l.scene.setup.nc l.scene.setup.recvC (l.hearing k)

open MeasureTheory

namespace Silver

variable (r : l.Silver s P)
include r

private lemma hearing_shift {k h : U} (hk : Profile 120 k) (hh : Profile 120 h)
    (e : ∀ a, k (a+P) = h a) {m n : ℤ} (hs : tick l.span m = tick l.span n + P) (i) :
    l.hearing k m i = l.hearing h n i := by
  have c := (r.raised_probe i).profile
  have hs' : tick l.span (m+1) = tick l.span (n+1) + P := by
    rw [tick_next, tick_next, hs, add_right_comm]
  unfold hearing clasp
  rw [brickForm_eq hk.class c.class, brickForm_eq hh.class c.class,
    brickPair_eq hk.class c.class, brickPair_eq hh.class c.class,
    integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (tick_lt r.span_pos m).le,
    ← intervalIntegral.integral_of_le (tick_lt r.span_pos n).le,
    hs, hs', ← intervalIntegral.integral_comp_add_right]
  simp only [e, r.raised_per i _]

private lemma back_yarn {k : Z → U} (h : Yarn t P 120 S k) :
    Yarn t P 100 S (fun z => l.back (k z)) where
  add x y := by
    have e : l.hearing (k (x+y)) = l.hearing (k x) + l.hearing (k y) := by
      funext n i; simp [hearing, h.add]
    simp only [back, e, push_add]
  smul c x := by
    have e : l.hearing (k (c • x)) = c • l.hearing (k x) := by
      funext n i; simp [hearing, h.smul]
    simp only [back, e, push_smul]
  fine z :=
    let q := (Probe.pushed r.span_pos r.recvC l.scene.setup.nc (l.hearing (k z))).lower
      (by decide : 100 ≤ 200)
    ⟨q.profile, q.bound t⟩
  shift z a := by
    let n := slabNo l.span a
    let m := n + l.scene.setup.reps P
    have ha : a ∈ pane l.span n := in_pane r.span_pos _
    have hs : tick l.span m = tick l.span n + P := by
      simp [tick, m, span, add_mul, r.period.setup.reps]
    have ha' : a + P ∈ pane l.span m :=
      ⟨by rw [hs]; exact add_le_add_left ha.1 _, by
        rw [tick_next, hs, add_right_comm, ← tick_next]
        exact add_le_add_left ha.2 _⟩
    funext x
    rw [back, back, push_pane r.span_pos (fun i _ => (r.recvC i).quiet) _ ha',
      push_pane r.span_pos (fun i _ => (r.recvC i).quiet) _ ha]
    exact Finset.sum_congr rfl fun i _ => by
      rw [r.hearing_shift (h.fine z).profile (h.fine (S z)).profile (h.shift z) hs,
        r.period.setup.recvC i a]

-- As in readings_pane: read half-slab including silent second half.

private lemma read {u : W} (h : Profile 1 u) (n i) :
    clasp l.span n u (l.scene.setup.recvC i) = l.scene.setup.readC u n i := by
  have hp := r.span_pos
  have v := r.recvC i
  rw [clasp_comm, clasp, brickForm_eq v.profile.class h.class,
    brickPair_eq v.profile.class h.class]
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
    (s := first l.span n) measurableSet_Icc ?_ ?_
  · refine Icc_subset_Icc le_rfl ?_
    rw [tick_next]
    exact add_le_add_right (half_le_self hp.le) _
  intro a ha
  refine setIntegral_eq_zero_of_forall_eq_zero (fun x _ => ?_)
  have hz : l.scene.setup.recvC i a x = 0 := by
    by_cases e : a = tick l.span (n+1)
    · rw [e, v.quiet.eq]
    obtain ⟨_, hp', ht⟩ := r.shape.timed
    by_contra ne
    have h' := (ht.setup.recvC i a x ne).2
    rw [slabNo_pane hp ha.1 e] at h'
    exact ha.2 ⟨ha.1.1, by unfold span; linarith only [h', hp']⟩
  rw [hz, zero_dotProduct]

private lemma echo_green {u : W} (h : Profile 1 u) (k : U) (n) :
    clasp l.span n k (l.echo u) = clasp l.span n (l.back k) u := by
  rw [clasp_comm _ _ (l.back k), back]
  unfold clasp echo
  rw [brickForm_push r.span_pos (fun i _ => (r.raised_probe i).quiet),
    brickForm_push r.span_pos (fun i _ => (r.recvC i).quiet)]
  exact Finset.sum_congr rfl fun i _ => by rw [← r.read h, mul_comm]; rfl

lemma adjoint {k : Z → U} (h : Yarn t P 120 S k) :
    ∃ f : Z → W, Yarn t P 100 S f ∧
      ∀ z n (u : W), Probe l.span 1 u →
        clasp l.span n (k z) (l.correct u) = clasp l.span n (f z) u := by
  have m := r.momentum_yarn h
  refine ⟨_, (shed_yarn m).plus (r.back_yarn h), fun z n u hu => ?_⟩
  rw [split, map_add, map_add, LinearMap.add_apply,
    r.echo_green hu.profile, local_green r.span_pos ((m.fine z).profile.of_le (by decide)) hu]

end Silver

end

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Reflection.Loom
