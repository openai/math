module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabPBCore
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Sensor
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Scene

open scoped Names

open_stabilization_methods

/-!
# Constraint correction with C-channels

Auxiliary facts on locality, linearity, regularity and echo. The correction
`B` is linear in the constraint, as long as the constraint has the necessary
regularity at sensors and at the observation point. In particular it kills
germs of solutions with vanishing constraint if there are no incoming stresses.
-/

set_option autoImplicit false
noncomputable section

open SmoothBranching.Extensions
open scoped Extensions.Matrix
open SmoothBranching

open _root_.Set _root_.Filter Topology SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg
open scoped _root_.ContDiff
open scoped SmoothBranching.FastInstances Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

local notation "G" => Ten ℝ
local notation "X" => Vec ℝ

@[expose] public def pushC (s : Scene) (a : Ground X) : Ground G :=
  push s.setup.span s.setup.nc s.setup.sendC (s.setup.readC a)

public lemma B_eq (s : Scene) (u : Ground G) (a : Ground X) :
    s.B u a = s.localB u a + (fun t x => Reduced.sendRaise (u t x) (s.pushC a t x)) := rfl

variable {s : Scene} {u : Ground G} {a b : Ground X} {t : ℝ} {x : V 3} {k : ℕ∞}

/-- Full sensor locality, even in the absence of timing assumptions. -/
public lemma B_congr
    (e : a.j1 t x = b.j1 t x)
    (f : ∀ z ∈ s.setup.sensors, z 0 ∈ first s.setup.span (slabNo s.setup.span t) →
      a.uncurry z = b.uncurry z) :
    s.B u a t x = s.B u b t x := by
  rw [B_eq, B_eq]
  unfold localB pushC
  simp only [Pi.add_apply, e, push]
  refine congrArg (_ + ·) ?_
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  congr 1
  apply sample_dot_congr
  exact fun z hz hz' => f z (s.setup.recvC_subset i hz') hz.1

public lemma B_smul (s : Scene) (u : Ground G) (r : ℝ) (a : Ground X) :
    s.B u (r • a) = r • s.B u a := by
  funext t x
  have e : (r • a).j1 t x = r • a.j1 t x := by
    refine Prod.ext rfl (funext fun i => ?_)
    change pd i (r • a.uncurry) (tx t x) = _
    rw [pd, fderiv_const_smul_field]
    rfl
  have f n i : s.setup.readC (r • a) n i = r • s.setup.readC a n i := by
    unfold Setup.readC senses
    rw [← sample_smul]
    exact congrArg _ (funext fun t => funext fun x => dotProduct_smul r _ (a t x))
  simp only [B_eq, localB, pushC, push, Pi.add_apply, Pi.smul_apply, e, f, map_sum,
    map_smul, smul_add,
    Finset.smul_sum, smul_eq_mul, mul_smul]

@[simp] public lemma B_zero (s : Scene) (u : Ground G) : s.B u 0 = 0 := by
  simpa using B_smul s u 0 0

public lemma B_eq_zero
    (e : a.j1 t x = 0)
    (f : ∀ z ∈ s.setup.sensors, z 0 ∈ first s.setup.span (slabNo s.setup.span t) →
      a.uncurry z = 0) :
    s.B u a t x = 0 := by
  rw [B_congr (b := 0) _ f, B_zero]
  · rfl
  · rw [e]
    refine Prod.ext rfl (funext fun i => ?_)
    change 0 = pd i (0 : V 4 → X) _
    simp [pd]

public lemma B_add
    (hs : s.setup.Smooth k)
    (ha : DifferentiableAt ℝ a.uncurry (tx t x))
    (hb : DifferentiableAt ℝ b.uncurry (tx t x))
    (fa : ∀ z ∈ s.setup.sensors, z 0 ∈ first s.setup.span (slabNo s.setup.span t) →
      ContinuousAt a.uncurry z)
    (fb : ∀ z ∈ s.setup.sensors, z 0 ∈ first s.setup.span (slabNo s.setup.span t) →
      ContinuousAt b.uncurry z) :
    s.B u (a + b) t x = s.B u a t x + s.B u b t x := by
  have e : (a + b).j1 t x = a.j1 t x + b.j1 t x :=
    Prod.ext rfl (funext fun i => pd_add ha hb (i := i))
  let n := slabNo s.setup.span t
  have f i : s.setup.readC (a+b) n i = s.setup.readC a n i + s.setup.readC b n i := by
    unfold Setup.readC senses
    have c := (hs.recvC i).cd.continuous
    rw [← sample_add (sampleCont_dot c (fun z hz hz' =>
      fa z (s.setup.recvC_subset _ hz') hz.1))
      (sampleCont_dot c (fun z hz hz' => fb z (s.setup.recvC_subset _ hz') hz.1))]
    exact congrArg _ (funext fun t => funext fun x => dotProduct_add _ (a t x) (b t x))
  unfold n at f
  simp only [B_eq, localB, pushC, push, Pi.add_apply, e, f, map_add, add_smul, Finset.sum_add_distrib]
  exact add_add_add_comm ..

public lemma pushC_zero (hx : x ∈ cube)
    (hs : tx t x ∉ s.setup.senders) : s.pushC a t x = 0 := by
  unfold pushC push
  refine Finset.sum_eq_zero fun i _ => ?_
  have : s.setup.sendC i t x = 0 := by
    by_contra h
    exact hs (s.setup.sendC_subset i (tx_mem_footprint hx h))
  rw [this, smul_zero]

public lemma pushC_cd (a : Ground X) (hs : s.setup.Smooth k)
    (hp : 0 < s.setup.span) (ht : ∃ pad > 0, s.setup.Timed pad) :
    ContDiff ℝ k (s.pushC a).uncurry := by
  obtain ⟨pad, pos, tm⟩ := ht
  apply contDiff_iff_contDiffAt.mpr
  intro z
  unfold Ground.uncurry pushC push
  refine ContDiffAt.sum (fun i _ => ?_)
  let v (t : ℝ) := s.setup.readC a (slabNo s.setup.span t) i
  have c : ContDiffAt ℝ k (fun y => v (z 0) • (s.setup.sendC i).uncurry y) z :=
    (contDiffAt_const (c := v (z 0))).smul (hs.sendC i).cd.contDiffAt
  refine c.congr_of_eventuallyEq ?_
  have cz := (continuous_apply 0).continuousAt (x := z)
  unfold v Ground.uncurry
  rcases (slabNo_le hp (z 0)).lt_or_eq with g|g
  · filter_upwards [cz.eventually (eventually_slabNo hp g)] with y hy
    rw [hy]
  · filter_upwards [cz.eventually ((tm.sendC i).eventually_zero hp pos
      (by linarith only [g,hp]))] with y hy
    rw [hy, Pi.zero_apply, smul_zero, smul_zero]

public lemma B_cd {z : V 4} (hs : s.setup.Smooth k)
    (hp : 0 < s.setup.span) (ht : ∃ pad > 0, s.setup.Timed pad)
    (he : ContDiffAt ℝ k (s.env u).uncurry z)
    (hu : ContDiffAt ℝ k u.uncurry z) (hg : Reduced.Good (u.uncurry z))
    (ha : ContDiffAt ℝ (k + 1 : ℕ∞ω) a.uncurry z) :
    ContDiffAt ℝ k (s.B u a).uncurry z := by
  have jet : ContDiffAt ℝ k a.j1.uncurry z := by
    rw [Ground.uncurry_j1]
    exact (ha.of_le le_self_add).prodMk (contDiffAt_pi.mpr fun i => ha.pd i le_rfl)
  exact ((Reduced.B_cd (he.prodMk hu) hg).clm_apply jet).add
    ((Reduced.sendRaise_cd hu hg).clm_apply (pushC_cd a hs hp ht).contDiffAt)

private lemma shift_jet (a : Ground X) (p t : ℝ) (x : V 3) :
    a.j1 (t + p) x = Ground.j1 (fun r => a (r + p)) t x := by
  have e : Ground.uncurry (fun r => a (r + p)) =
      fun z => a.uncurry (z + tx p 0) := by
    funext z
    simp [Ground.uncurry, sp_add]
  refine Prod.ext rfl (funext fun i => ?_)
  simp only [Ground.j1, e, grad, pd, fderiv_comp_add_right, ← tx_add, add_zero]

public lemma B_shift {P : ℝ} (hp : s.setup.Periodic P)
    (hu : Function.Periodic u P) (he : Function.Periodic (s.env u) P)
    (a : Ground X) (m : ℤ) (t : ℝ) :
    s.B u a (t + m * P) = s.B u (fun r => a (r + m * P)) t := by
  funext x
  rw [B_eq, B_eq]
  unfold localB pushC
  simp only [Pi.add_apply, push]
  rw [period_add _ he, period_add _ hu, shift_jet _ (_ * P), hp.slabNo_shift]
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hp.readC_shift, period_add _ (hp.sendC i)]

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Scene
