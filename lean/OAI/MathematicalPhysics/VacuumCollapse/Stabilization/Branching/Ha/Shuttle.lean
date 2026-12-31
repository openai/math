module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabPBWard
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabPBComb
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabPBLease
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Extension
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Shuttle.StabPBCell
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Wiring
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.CuffAcross
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Scene
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabRegAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.IVPairTemporal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Param.CalTurfArith
import Mathlib.Analysis.Normed.Operator.Banach
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Shuttle

open scoped Names

open_stabilization_methods

/-!
# Rank transfer: chamber and pair operators

For Ha5. The stability hypotheses concern individual chambers,
but the rank statements require simultaneous solutions on both.
At a stable periodic station we have a clean linear operator calculus
on fields in the closed chambers themselves (`Cell`); also on
matched pairs (no exterior or gluing choices here).
We descend Ward operators to these spaces, prove compatibility
with the overlap laws, and derive the main paired solvability laws.

* `Bay`: one chamber. Descended real operators: linearized
  vacuum operator E, divergence D, infinitesimal diffeo J, constraint
  variation C, correction B, allocator read H and stress insertion A.
  T = E + BC and L = T - AH. Wave links, e.g. `Bay.L_cut`: L corresponds
  to linearized residual times a pointwise normalizer.
* `Station` (base and twist): the two chambers. E etc now paired operators
  (`Twin.act`). They respect the matching laws (`Moves`) and the geometric
  identities EJ = 0, DE = 0. We already know the station solves the vacuum
  and constraint equations (`Station.clear`).
* `Station.DB_inverts`, `CJ_inverts`, `L_continues`: the lifting
  of the one-sided stability hypotheses (see `Cell`).
  The first two are invertibilities on pairs, without imposing
  any rank condition. The last is an extension of a known solution
  in the first chamber. All with derivative loss.

## Rank argument

This file implements `CombAPI`; in particular:

* Ha5.1 from **already upgraded** solvability of the linear vacuum
  problem (`Cured`);
* Ha5.2 to **approximate linear vacuum** solvability (`FaintCured`).

Regularity levels are adjusted; we don't need a uniform operator
bound in the transfers themselves. Here is the argument, omitting
the fixed losses. Work on one twist, one base, on pairs as above.

Allocator dictionary: variations with prescribed output y are
solutions of T h = A y; take δξ = y − H h (`warp_witness`).
`Warp` is precisely this rank condition. And any stress splits
uniquely as q + B c with D q = 0, using DB inversion (`split`).

* Outbound (Ha5.1), assume Cured. Solve T h = p by splitting p.
  By Cured solve E h = q; add J v to h to achieve C h = c, by
  CJ inversion (`correct`). This gives both Warp (apply to A y)
  and `Reed` (apply to any prescribed acceleration on the first
  chamber — transferred to a stress and extended arbitrarily).
  Similarly, starting with any solution of E h = 0, adding J v
  for C h = 0 gives a variation with zero output (`gauge`).
* Inbound (Ha5.2), assume Warp and Reed for smooth acceleration.
  Again we try to solve T h = p; by uniqueness of splitting this gives
  E h = the conserved component of p (`split_unique`). We can do it
  when the west forcing admits smooth acceleration (`solve`):
  first solve L h = p by Reed and L_continues. Then just subtract
  the solution for T with source AH h (by Warp).
  For an arbitrary conserved stress p we may add a small
  perturbation so as to satisfy that condition (`SmoothAccelAPI`),
  thus solving for E with right side p plus the conserved component
  of the perturbation. This error can be taken arbitrarily small:
  the splitting of a tiny stress can be taken with small conserved
  component (`tiny`, including exterior values in the estimates).
  We get this by open mapping on the Banach space of triples
  (p,q,c) satisfying the splitting equations; the only analytic
  input here besides completeness of our gauges is continuity to
  ensure sequential closedness.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

open SmoothBranching.Extensions
open scoped Extensions.Matrix SmoothBranching.Ultra.UPar
open SmoothBranching SmoothBranching.Ha SmoothBranching.Ha.Shuttle

open Branching.Ground SmoothBranching.Ground _root_.Set Branching.EAlg SmoothBranching.EAlg
open scoped _root_.ContDiff ENat _root_.Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.Ha.Shuttle.FastModule

sb_fix_matrix

local notation "G" => Ten ℝ
local notation "X" => Vec ℝ
local notation "S" => Slots ℝ

/-- One chamber at a periodic solution. Every point in the chamber is
in the closure of the interior. We work up to order `k`. -/
structure Bay (P : ℝ) (k : ℕ) (K : Set (V 3)) where
  s : Scene
  c : Cyl.Ch
  u : Ground G
  high : 100 ≤ k
  shape : Shape k s
  periodic : s.Periodic P
  paint : s.paint = Paint.basic c.sgn
  sensors : s.setup.sensors ⊆ sp ⁻¹' K
  dense {x} : sp x ∈ K → x ∈ closure (interior (sp ⁻¹' K))
  cd : Local K k u
  period : Function.Periodic u P
  good {x} : sp x ∈ K → Reduced.Good (u.uncurry x)
  vacuum {x} : sp x ∈ K → weft c u x = 0
  C_eq {x} : sp x ∈ K → (s.C u).uncurry x = 0
  F_eq {x} : sp x ∈ K → (s.F u).uncurry x = 0

variable {P : ℝ} {k : ℕ} {K : Set (V 3)} {x : V 4} (b : Bay P k K)

namespace Bay

def E : Cell K G →ₗ[ℝ] Cell K G := induce K (Ground.curry ∘ dWeft b.c b.u)
def D : Cell K G →ₗ[ℝ] Cell K X := induce K (Ground.curry ∘ rip b.c b.u)
def J : Cell K X →ₗ[ℝ] Cell K G := induce K (Ground.curry ∘ drape b.c b.u)
def C : Cell K G →ₗ[ℝ] Cell K X := induce K (b.s.dC b.u)
def B : Cell K X →ₗ[ℝ] Cell K G := induce K (b.s.B b.u)

def H : Cell K G →ₗ[ℝ] S := descend K b.s.setup.readA

lemma alloc_add (a c) : b.s.alloc (a+c) = b.s.alloc a + b.s.alloc c := push_add ..
lemma alloc_smul (r : ℝ) (a) : b.s.alloc (r • a) = r • b.s.alloc a := push_smul ..

def A : S →ₗ[ℝ] Cell K G :=
  (cut K).comp ({
    toFun := b.s.alloc
    map_add' := b.alloc_add
    map_smul' r a := b.alloc_smul r a
  } : S →ₗ[ℝ] Ground G)

def T : Cell K G →ₗ[ℝ] Cell K G := b.E + b.B.comp b.C

def L : Cell K G →ₗ[ℝ] Cell K G := b.T - b.A.comp b.H

end Bay

section Calculus

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Pointwise criterion for acting on the chamber. -/
structure At (P : ℝ) (k : ℕ) (K : Set (V 3)) (op : Ground E → V 4 → F)
    (x : V 4) : Prop where
  congr {u v} : Local K 4 u → Local K 4 v → cut K u = cut K v → op u x = op v x
  add {u v} : Local K 4 u → Local K 4 v → op (u + v) x = op u x + op v x
  smul {u} : Local K 4 u → ∀ r : ℝ, op (r • u) x = r • op u x
  shift (u) : op u (adv P x) = op (roll P u) x
  cd {u} {n : ℕ} : n+10 ≤ k → Local K (n+10) u → ContDiffAt ℝ (n : ℕ∞ω) (op u) x

lemma At.action {op : Ground E → Ground F}
    (h : ∀ x, sp x ∈ K → At P k K (Ground.uncurry ∘ op) x) :
    Action K P k op where
  desc := {
    congr hu hv e := cut_ext fun x hx => (h x hx).congr hu hv e
    add hu hv := funext fun x => (h x x.2).add hu hv
    smul hu r := funext fun x => (h x x.2).smul hu r
  }
  regular hn hu _ hx := (h _ hx).cd hn hu
  shift _ := cut_ext fun x hx => by rw [roll_uncurry]; exact (h x hx).shift _

lemma At.action' {op : Ground E → V 4 → F}
    (h : ∀ x, sp x ∈ K → At P k K op x) : Action K P k (Ground.curry ∘ op) := by
  apply At.action
  simpa [Function.comp_def] using h

variable {n : ℕ} {u : Ground E}

lemma Local.one (hu : Local K 4 u) (hx : sp x ∈ K) :
    ContDiffAt ℝ 1 u.uncurry x := (hu _ hx).of_le (by decide)

lemma Local.two (hu : Local K 4 u) (hx : sp x ∈ K) :
    ContDiffAt ℝ 2 u.uncurry x := (hu _ hx).of_le (by decide)

lemma Local.one' (hu : Local K (n+10) u) (hx : sp x ∈ K) :
    ContDiffAt ℝ (n+1 : ℕ∞ω) u.uncurry x :=
  (hu _ hx).of_le (by rw [Nat.cast_add]; exact add_le_add_right (by decide) _)

lemma Local.two' (hu : Local K (n+10) u) (hx : sp x ∈ K) :
    ContDiffAt ℝ (n+2 : ℕ∞ω) u.uncurry x :=
  (hu _ hx).of_le (by rw [Nat.cast_add]; exact add_le_add_right (by decide) _)

end Calculus

namespace Bay

lemma cd4 : Local K 4 b.u := b.cd.lower (le_trans (by decide) b.high)

/-! ## Geometric actions -/

lemma Eaction : Action K P k (Ground.curry ∘ dWeft b.c b.u) := At.action' fun _ hx => {
  congr hu hv e := dWeft_congr _ (b.dense hx) (b.cd4.two hx) (b.cd4.two hx)
    (fun _ _ => rfl) (hu.two hx) (hv.two hx) (fun _ h => uncut e h)
  add hu hv := dWeft_add _ (b.cd4.two hx) (hu.two hx) (hv.two hx)
  smul _ _ := dWeft_smul ..
  shift _ := dWeft_shift _ b.period (fun _ => rfl) (b.good hx)
  cd hn hu := dWeft_cd _ ((b.cd.lower hn).two' hx) (hu.two' hx) (b.good hx)
}

lemma E_cut {u : Ground G} (hu : Local K 4 u) :
    b.E (cut K u) = cut K (Ground.curry (dWeft b.c b.u u)) :=
  b.Eaction.cut_eq hu

lemma Daction : Action K P k (Ground.curry ∘ rip b.c b.u) := At.action' fun _ hx => {
  congr hu hv e := rip_congr _ (b.dense hx) (b.cd4.one hx) (b.cd4.one hx)
    (fun _ _ => rfl) (hu.one hx) (hv.one hx) (fun _ h => uncut e h)
  add hu hv := rip_add _ _ (hu.one hx) (hv.one hx)
  smul _ _ := rip_smul ..
  shift _ := rip_shift _ b.period (fun _ => rfl) _
  cd hn hu := rip_cd _ ((b.cd.lower hn).one' hx) (hu.one' hx) (b.good hx)
}

lemma D_cut {u : Ground G} (hu : Local K 4 u) :
    b.D (cut K u) = cut K (Ground.curry (rip b.c b.u u)) :=
  b.Daction.cut_eq hu

lemma Jaction : Action K P k (Ground.curry ∘ drape b.c b.u) := At.action' fun _ hx => {
  congr hu hv e := drape_congr _ (b.dense hx) (b.cd4.one hx) (b.cd4.one hx)
    (fun _ _ => rfl) (hu.one hx) (hv.one hx) (fun _ h => uncut e h)
  add hu hv := drape_add _ _ (hu.one hx) (hv.one hx)
  smul _ _ := drape_smul ..
  shift _ := drape_shift _ b.period (fun _ => rfl) _
  cd hn hu := drape_cd _ ((b.cd.lower hn).one' hx) (hu.one' hx) (b.good hx)
}

lemma J_cut {u : Ground X} (hu : Local K 4 u) :
    b.J (cut K u) = cut K (Ground.curry (drape b.c b.u u)) :=
  b.Jaction.cut_eq hu

section
variable [GeometryAPI]

lemma EJ {a : Cell K X} (ha : Silk 14 a) : b.E (b.J a) = 0 := by
  obtain ⟨u, hu, rfl⟩ := ha
  have hd := b.Jaction.regular (n := 4) (le_trans (by decide) b.high) hu
  rw [Function.comp_apply] at hd
  rw [b.J_cut (hu.lower (by decide)), b.E_cut hd]
  funext ⟨x, hx⟩
  rw [cut_at, uncurry_curry]
  refine drape_vacuum (b.dense hx) (b.cd4 x hx) ((hu _ hx).of_le (by decide))
    (hd.two hx) (b.good hx) (fun _ h => b.vacuum h) ?_
  exact fun y _ => congrFun (uncurry_curry _) y

lemma DE {a : Cell K G} (ha : Silk 14 a) : b.D (b.E a) = 0 := by
  obtain ⟨u, hu, rfl⟩ := ha
  have hd := b.Eaction.regular (n := 4) (le_trans (by decide) b.high) hu
  rw [Function.comp_apply] at hd
  rw [b.E_cut (hu.lower (by decide)), b.D_cut hd]
  funext ⟨x, hx⟩
  rw [cut_at, uncurry_curry]
  refine dWeft_bianchi (b.dense hx) ((b.cd4 x hx).of_le (by decide))
    ((hu _ hx).of_le (by decide)) (b.good hx) (hd.one hx) (b.vacuum hx) ?_
  exact fun y _ => (congrFun (uncurry_curry _) y).symm

end

/-! ## Scene actions -/

lemma shape4 : Shape 4 b.s :=
  b.shape.of_le (by exact_mod_cast show 4 ≤ k from le_trans (by decide) b.high)

lemma desk (hx : sp x ∈ K) : b.s.Desk b.c b.u x :=
  ⟨b.shape4, b.paint, (b.cd4 _ hx).of_le (by decide), b.good hx⟩

lemma timed : ∃ pad > 0, b.s.setup.Timed pad := by
  obtain ⟨_, h, ht⟩ := b.shape.timed
  exact ⟨_, h, ht.setup⟩

lemma shape' {n} (hn : n+10 ≤ k) : Shape (n+1 : ℕ∞) b.s :=
  b.shape.of_le (by exact_mod_cast show n+1 ≤ k by omega)

lemma env {n} (hn : n+10 ≤ k) : Local K n (b.s.env b.u) :=
  Local.of_cd ((b.shape' hn).env _ _).cd

lemma jet_cd {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n} {u : Ground F} (hu : Local K (n+10) u) : Local K n u.j1 := by
  intro x hx
  rw [uncurry_j1]
  exact WJ.j1_cd (hu.one' hx) le_rfl

lemma auxState {n} (hn : n+10 ≤ k) : Local K n (b.s.auxState b.u) :=
  fun _ hx => (b.env hn _ hx).prodMk (jet_cd (b.cd.lower hn) _ hx)

include b in
lemma jet_cut_eq {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u v : Ground F} (hu : Local K 4 u) (hv : Local K 4 v) (e : cut K u = cut K v)
    (hx : sp x ∈ K) : u.j1.uncurry x = v.j1.uncurry x := by
  rw [uncurry_j1, uncurry_j1]
  exact j1_closure (hu.one hx) (hv.one hx) (b.dense hx) (fun _ h => uncut e h)

lemma Cj (hx : sp x ∈ K) : (b.s.C b.u).j1.uncurry x = 0 := by
  have hd : Local K 4 (b.s.C b.u) := fun _ hy =>
    Reduced.C_cd (b.auxState (le_trans (by decide) b.high) _ hy) (b.good hy)
  rw [b.jet_cut_eq hd Local.zero (cut_ext (fun _ hy => b.C_eq hy)) hx, uncurry_j1]
  refine Prod.ext rfl (funext fun i => ?_)
  change pd i (0 : V 4 → X) x = 0
  simp [pd]

lemma Baction : Action K P k (b.s.B b.u) := by
  apply At.action
  intro x hx
  exact {
    congr hu hv e :=
      Scene.B_congr (b.jet_cut_eq hu hv e hx) fun _ h _ => uncut e (b.sensors h)
    add hu hv := by
      refine Scene.B_add b.shape.smooth.setup ?_ ?_
        (fun _ h _ => (hu _ (b.sensors h)).continuousAt)
        (fun _ h _ => (hv _ (b.sensors h)).continuousAt)
      · rw [tx_sp]
        exact (hu.one hx).differentiableAt one_ne_zero
      · rw [tx_sp]
        exact (hv.one hx).differentiableAt one_ne_zero
    smul _ _ := by rw [Function.comp_apply, Scene.B_smul]; rfl
    shift u := by
      simp only [Function.comp_apply, uncurry_apply, adv_time, adv_sp]
      have e := Scene.B_shift b.periodic.setup b.period (b.periodic.env _ b.period) u 1 (x 0)
      simp only [Int.cast_one, one_mul] at e
      rw [e]
      rfl
    cd hn hu :=
      Scene.B_cd ((b.shape' hn).of_le le_self_add).smooth.setup b.shape.span_pos b.timed
        (b.env hn _ hx) (b.cd.lower (le_trans (by omega) hn) _ hx) (b.good hx) (hu.one' hx)
  }

lemma B_cut {u : Ground X} (hu : Local K 4 u) :
    b.B (cut K u) = cut K (b.s.B b.u u) :=
  b.Baction.cut_eq hu

private lemma probe_eq {u v : Ground G} (e : cut K u = cut K v) {n} :
    EqOn u.uncurry v.uncurry (b.s.setup.probe n) :=
  fun _ h => uncut e (b.sensors h.2)

private lemma probe {u : Ground G} (hu : Local K 4 u) {n} :
    ContNear (b.s.setup.probe n) u :=
  fun _ h => (hu _ (b.sensors h.2)).continuousAt

section

lemma C_cd {u : Ground G} {n} (hn : n+10 ≤ k) (hu : Local K (n+10) u) :
    Local K n (b.s.dC b.u u) := by
  intro x hx
  have hc : ContDiffAt ℝ (n + 1 : ℕ∞ω) Reduced.C ((b.s.auxState b.u).uncurry x) :=
    Reduced.C_cd contDiffAt_id (b.good hx)
  have he := (b.shape' hn).denvξ orthodox b.u u 0
  exact ((hc.fderiv_right le_rfl).comp x (b.auxState hn _ hx)).clm_apply
    (he.cd.contDiffAt.prodMk (jet_cd hu _ hx))

variable [WardAPI]

lemma Caction : Action K P k (b.s.dC b.u) := by
  apply At.action
  intro x hx
  have hc := (b.desk hx).dC_eq
  refine ⟨?_, ?_, ?_, ?_, fun hn hu => b.C_cd hn hu _ hx⟩ <;> simp only [Function.comp_apply]
  · intro u v hu hv e
    have er : b.s.setup.readX u = b.s.setup.readX v :=
      funext fun _ => b.s.setup.readX_congr (b.probe_eq e)
    rw [hc, hc, b.jet_cut_eq hu hv e hx, er]
  · intro u v hu hv
    have er : b.s.setup.readX (u+v) = b.s.setup.readX u + b.s.setup.readX v :=
      funext fun _ => b.shape.smooth.setup.readX_add (b.probe hu) (b.probe hv)
    have ej : (u+v).j1.uncurry x = u.j1.uncurry x + v.j1.uncurry x := by
      rw [uncurry_j1, uncurry_j1, uncurry_j1]
      exact j1_add ((hu.one hx).differentiableAt one_ne_zero)
        ((hv.one hx).differentiableAt one_ne_zero)
    rw [hc, hc, hc, ej, er, push_add, ← add_add_add_comm _ _ _ _, ← map_add]
    simp [uncurry]
  · intro u _ r
    have ej : (r • u).j1.uncurry x = r • u.j1.uncurry x := j1_smul_at ..
    rw [hc, hc, ej, Setup.readX_smul, push_smul, smul_add, ← map_smul]
    simp [uncurry]
  · intro u
    simp only [uncurry_apply, adv_time, adv_sp]
    have e := b.periodic.dCfull_shift orthodox b.u u 1 (x 0)
    simp only [Int.cast_one, one_mul, b.period _] at e
    exact congrFun e (sp x)

lemma C_cut {u : Ground G} (hu : Local K 4 u) :
    b.C (cut K u) = cut K (b.s.dC b.u u) :=
  b.Caction.cut_eq hu

end

/-! ## Allocator -/

lemma H_cut {u : Ground G} (hu : Local K 4 u) : b.H (cut K u) = b.s.setup.readA u := by
  refine Descends.apply ?_ hu
  exact {
    congr _ _ e := funext fun _ => b.s.setup.readA_congr (b.probe_eq e)
    add ha hc := funext fun _ => b.shape.smooth.setup.readA_add (b.probe ha) (b.probe hc)
    smul _ _ := Setup.readA_smul ..
  }

def hop (y : S) : S := fun n => y (n + b.s.setup.reps P)

lemma H_turn {u} (hu : Silk 4 u) : b.H (turn P u) = b.hop (b.H u) := by
  obtain ⟨f, h, rfl⟩ := hu
  rw [← cut_roll, b.H_cut (h.roll P), b.H_cut h]
  funext n
  simpa only [Int.cast_one, one_mul] using! (b.periodic.setup.readA_shift f 1 n).symm

lemma H_valid {z} {f} (hf : Grade P z 4 f) :
    b.s.setup.ValidTwist P z (Cx.map b.H f) where
  shift w _ := by rw [Cx.map_apply, Cx.map_apply, ← hf.turn w, b.H_turn (hf.silk w)]; rfl
  zero w n i hi := by
    obtain ⟨_, _, ht⟩ := b.timed
    obtain ⟨_, h, e⟩ := hf.silk w
    rw [Cx.map_apply, ← e, b.H_cut h]
    exact ht.readA_zero _ _ hi

lemma A_eq (y) : b.A y = cut K (b.s.alloc y) := rfl

lemma A_silk (y) : Silk k (b.A y) := by
  obtain ⟨_, hp, ht⟩ := b.timed
  have h : Profile k (b.s.alloc y) :=
    Profile.push b.shape.smooth.setup.sendA ht.sendA b.shape.span_pos hp _ _
  exact (Local.of_cd h.cd).silk

lemma A_turn (y) : turn P (b.A y) = b.A (b.hop y) := by
  rw [b.A_eq, b.A_eq, ← cut_roll]
  congr 1
  funext t x
  have e := b.periodic.setup.slabNo_shift t 1
  simp only [Int.cast_one, one_mul] at e
  simp only [roll_at, Scene.alloc, push, e, b.periodic.setup.sendA _ _, hop]

lemma A_grade {z y} (hy : b.s.setup.ValidTwist P z y) : Grade P z k (Cx.map b.A y) where
  silk _ := b.A_silk _
  turn w := (b.A_turn _).trans (congrArg b.A (funext (hy.shift w)))

lemma AH_arrow : Arrow P k 10 (b.A.comp b.H) where
  silk hn _ := (b.A_silk _).lower (le_trans (by omega) hn)
  turn _ hu := by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, b.A_turn, b.H_turn (hu.lower (by omega))]

lemma A_zero (y) (hx : sp x ∈ K) (hc : sp x ∈ cube)
    (he : x ∉ b.s.setup.senders) : b.A y ⟨x, hx⟩ = 0 := by
  have h : footprint (b.s.alloc y) ⊆ b.s.setup.senders :=
    footprint_push b.s.setup.sendA_subset
  by_contra hn
  exact he (h ⟨subset_tsupport _ hn, hc⟩)

end Bay

/-! ## Wave normalizers -/

section
variable {d : ℕ} {M : V 4 → Mat d d}

lemma matrix_dye (hs : ∀ x, sp x ∈ K → M (adv P x) = M x)
    (hc : ∀ x, sp x ∈ K → ContDiffAt ℝ k M x) :
    Dye P k K (fun x => (M x).mulVecLin) where
  shift x hx := by rw [hs x hx]
  smooth hx hn _ hh := ((hc _ hx).of_le (by exact_mod_cast hn)).matrix_mulVec hh

lemma matrix_ink (hs : ∀ x, sp x ∈ K → M (adv P x) = M x)
    (hc : ∀ x, sp x ∈ K → ContDiffAt ℝ k M x)
    (hd : ∀ x, sp x ∈ K → (M x).det ≠ 0) :
    Ink P k K (fun x => (M x).mulVecLin) (fun x => (M x)⁻¹.mulVecLin) where
  dye := matrix_dye hs hc
  dye_rev := matrix_dye (fun x hx => congrArg Inv.inv (hs x hx))
    (fun x hx => (hc x hx).matrix_inv (hd x hx))
  left x hx := inv_mv (hd x hx)
  right x hx := mv_inv (hd x hx)

end

namespace Bay

def N (x : V 4) : G →ₗ[ℝ] G := (Reduced.normE (b.u.uncurry x)).mulVecLin
def invN (x : V 4) : G →ₗ[ℝ] G := (Reduced.normE (b.u.uncurry x))⁻¹.mulVecLin

def M (a : Aux) (x : V 4) : X →ₗ[ℝ] X := (a.normal (b.u.uncurry x)).mulVecLin
def invM (a : Aux) (x : V 4) : X →ₗ[ℝ] X := (a.normal (b.u.uncurry x))⁻¹.mulVecLin

lemma adv_u (x) : b.u.uncurry (adv P x) = b.u.uncurry x := by
  rw [uncurry_apply, adv_time, adv_sp, b.period]; rfl

lemma N_ink : Ink P k K b.N b.invN :=
  matrix_ink (M := fun x => Reduced.normE (b.u.uncurry x))
    (fun x _ => congrArg _ (b.adv_u x))
    (fun _ hx => Reduced.normE_cd (b.cd _ hx) (b.good hx))
    (fun _ hx => (b.good hx).normE_det)

lemma M_ink (a) : Ink P k K (b.M a) (b.invM a) := by
  refine matrix_ink (M := fun x => a.normal (b.u.uncurry x))
    (fun x _ => congrArg _ (b.adv_u x)) ?_ (fun _ hx => a.normal_det (b.good hx))
  intro x hx
  cases a
  · exact Reduced.normC_cd (b.cd _ hx) (b.good hx)
  · exact Reduced.normX_cd (b.cd _ hx) (b.good hx)

/-! ## Wave equations on cells -/

variable [WardAPI]

/-- Linearized field equation:
`T` (`E + BC`) minus allocator stress. -/
lemma dward {u : Ground G} (hu : Local K 14 u) (η) :
    b.T (cut K u) - b.A (b.H (cut K u) + η) =
      stamp K b.N (cut K (b.s.dFξ b.u u η)) := by
  have h4 := hu.lower (by decide : 4 ≤ 14)
  have hd := b.Caction.regular (n := 4) (le_trans (by decide) b.high) hu
  rw [T, LinearMap.add_apply, LinearMap.comp_apply, b.E_cut h4, b.C_cut h4, b.H_cut h4,
    b.B_cut hd, b.A_eq]
  funext ⟨x, hx⟩
  rw [Pi.sub_apply, Pi.add_apply, cut_at, cut_at, cut_at, uncurry_curry]
  exact ((b.desk hx).dward (h4.two hx) η (b.Cj hx) (b.F_eq hx)
    (fun _ g => b.C_eq (b.sensors g))).symm

lemma L_cut {u : Ground G} (hu : Local K 14 u) :
    b.L (cut K u) = stamp K b.N (cut K (b.s.dF b.u u)) := by
  simpa only [add_zero] using! b.dward hu 0

lemma aux_c {u : Ground X} (hu : Local K 14 u) :
    b.D (b.B (cut K u)) = stamp K (b.M .c) (cut K (b.s.aux .c b.u u)) := by
  have h4 := hu.lower (by decide : 4 ≤ 14)
  rw [b.B_cut h4, b.D_cut (b.Baction.regular (le_trans (by decide) b.high) hu)]
  funext ⟨x, hx⟩
  rw [cut_at, uncurry_curry]
  exact ((b.desk hx).aux_c (h4.two hx)).symm

lemma aux_x {u : Ground X} (hu : Local K 14 u) :
    b.C (b.J (cut K u)) = stamp K (b.M .x) (cut K (b.s.aux .x b.u u)) := by
  have h4 := hu.lower (by decide : 4 ≤ 14)
  have hd := b.Jaction.regular (n := 4) (le_trans (by decide) b.high) hu
  rw [Function.comp_apply] at hd
  rw [b.J_cut h4, b.C_cut hd]
  funext ⟨_, hx⟩
  exact ((b.desk hx).aux_x' (h4.two hx) (b.Cj hx) (fun _ h => b.desk (b.sensors h))).symm

end Bay

/-! ## The two chambers at a stable periodic station -/

structure Station where
  θ : Turf
  i : Setup
  e : Setup
  ξ : S
  r : ℝ
  u : Ground G
  v : Ground G
  P : ℝ
  z : ℂ
  ceiling : ℕ∞
  /-- Working level. -/
  k : ℕ
  valid : θ.Valid
  pos : 0 < P
  unit : ‖z‖ = 1
  high : 1000000 ≤ k
  top : 200 * k ≤ 199 * θ.S
  margin : (↑(k+10000 : ℕ) : ℕ∞) ≤ ceiling
  fort : Fort θ i e ξ r u v ceiling P
  clear :
    (∀ t x, x ∈ ki → i.shrink.C u t x = 0) ∧
    (∀ t x, x ∈ ke r → (e.expand ξ).C v t x = 0) ∧
    VacPair r u v

namespace Station

variable (s : Station)

lemma le : (s.k : ℕ∞) ≤ s.ceiling := le_trans (by exact_mod_cast Nat.le_add_right ..) s.margin

lemma large : 1000000 ≤ s.ceiling := le_trans (by exact_mod_cast s.high) s.le
lemma big : 100 ≤ s.k := le_trans (by decide) s.high
lemma radius : s.r ∈ Icc 0.193 0.202 := s.fort.hallE.studio.radius

lemma radius' : 0.133 ≤ s.r := le_trans (by norm_num) s.radius.1

def west : Bay s.P s.k ki where
  s := s.i.shrink
  c := .i
  u := s.u
  high := s.big
  shape := s.fort.hallI.setup.shape.of_le s.le
  periodic := s.fort.hallI.setup.periodic.shrink
  paint := rfl
  sensors x h :=
    have e : rad (sp x) < 0.120 := s.fort.hallI.setup.supp (Or.inl h)
    show rad (sp x) ≤ 0.133 from e.le.trans (by norm_num)
  dense := closure_sp_ki
  cd := Local.of_cd (s.fort.hallI.profile.of_le s.le).cd
  period := s.fort.hallI.periodic
  good hx := s.fort.hallI.good _ _ hx
  vacuum := s.clear.2.2.i _
  C_eq := s.clear.1 _ _
  F_eq := s.fort.west_eq _ _

def east : Bay s.P s.k (ke s.r) where
  s := s.e.expand s.ξ
  c := .e
  u := s.v
  high := s.big
  shape := (s.fort.hallE.studio.setup.shape _).of_le s.le
  periodic := s.fort.hallE.studio.setup.periodic.expand s.fort.hallE.studio.valid
  paint := rfl
  sensors _ h :=
    have e := s.fort.hallE.studio.setup.supp (Or.inl h)
    ⟨le_trans (by norm_num) e.1.le, e.2.le.trans (le_trans (by norm_num) s.radius.1)⟩
  dense := closure_sp_ke (le_trans (by norm_num) s.radius.1)
  cd := Local.of_cd (s.fort.hallE.profile.of_le s.le).cd
  period := s.fort.hallE.periodic
  good hx := s.fort.hallE.studio.good _ _ hx
  vacuum := s.clear.2.2.e _
  C_eq := s.clear.2.1 _ _
  F_eq := s.fort.pair.solves _ _

open SmoothBranching.World

lemma cuff : Cuff s.u s.v := s.fort.pair.cuff

lemma westIn : Inside ki :=
  ⟨isClosed_le continuous_rad continuous_const,
    fun _ hx => (norm_le_rad _).trans_lt
      (lt_of_le_of_lt (show rad _ ≤ 0.133 from hx) (by norm_num))⟩

lemma keIn {r : ℝ} (_hr : r ≤ 0.202) : Inside (ke r) :=
  ⟨isClosed_Icc.preimage continuous_radF,
    fun _ hx => (norm_le_rad _).trans_lt (((le_radF_iff (by norm_num) (by norm_num)).mp hx.1).trans_lt
      (by norm_num [rflip]))⟩

lemma eastIn : Inside (ke s.r) := keIn s.radius.2

lemma west_rim (hx : x ∈ overlap) : sp (switchF x) ∈ ki :=
  ki_overlap (switchF_overlap hx)

lemma east_rim (hx : x ∈ overlap) : sp x ∈ ke s.r :=
  ke_overlap s.radius' hx

lemma switch_adv (P) (x) : switchF (adv P x) = adv (-P) (switchF x) := by
  rw [adv, switchF_add (sp_tx ..), adv, sub_eq_add_neg, ← tx_neg, neg_zero]

lemma rim : Rim s.P s.k ki (ke s.r) (ke 0.133) switchF where
  inside := keIn (by norm_num)
  west _ := west_rim
  east _ h := ⟨h.1, h.2.trans s.radius'⟩
  smooth _ _ := contDiff_switchF.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
  shift _ _ := switch_adv ..

/-! ## Colors: the matching laws for fields of different types -/

section
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

abbrev wrap (ℓ : V 4 → F →ₗ[ℝ] F) := pattern ki (ke s.r) (ke 0.133) switchF ℓ

lemma unit_ne : s.z ≠ 0 := norm_ne_zero_iff.mp (s.unit ▸ one_ne_zero)
lemma unit_inv : ‖s.z⁻¹‖ = 1 := by rw [norm_inv, s.unit, inv_one]

/-- Hue properties include extending from the west chamber to
a global pair with this type of matching. -/
abbrev Hues (c : Color ki (ke s.r) F) := Hue s.P s.z s.k (ke 0.133) c

lemma hues {ℓ : V 4 → F →ₗ[ℝ] F} (d : Dye s.P s.k (ke 0.133) ℓ) : s.Hues (s.wrap ℓ) :=
  s.rim.hue s.pos s.unit_ne d westIn

end

def waveFiber (x : V 4) : G →ₗ[ℝ] G :=
  (fderiv ℝ (pass x) (s.u.uncurry (switchF x))).toLinearMap

def wave := s.wrap s.waveFiber
def stress := s.wrap fun x => (weigh (jacmat switchF x)).mulVecLin
def vector := s.wrap fun x => (jacmat switchF x)⁻¹.mulVecLin
def covector := s.wrap fun x => (jacmat switchF x)ᵀ.mulVecLin
def density := s.wrap fun x => (|(jacmat switchF x).det| • (jacmat switchF x)⁻¹).mulVecLin

lemma jac_adv (P) (x) : jacmat switchF (adv P x) = jacmat switchF x := by
  simp only [jacmat, pd, fderiv_switchF_eq (adv_sp P x)]

lemma jac_inf : ContDiffAt ℝ ∞ (jacmat switchF) x :=
  contDiff_switchF.contDiffAt.jacmat (by decide)

lemma jac_cd : ContDiffAt ℝ (k : ℕ∞ω) (jacmat switchF) x :=
  jac_inf.of_le (WithTop.coe_le_coe.mpr le_top)

lemma jac_det (hx : x ∈ overlap) : (jacmat switchF x).det ≠ 0 :=
  (Cyl.over_eiP (belt_overlap hx)).det

lemma stress_hue : s.Hues s.stress :=
  s.hues (matrix_dye (fun _ _ => by rw [jac_adv]) (fun _ hx => weigh_cd jac_cd (jac_det hx)))

lemma vector_hue : s.Hues s.vector :=
  s.hues (matrix_dye (fun _ _ => by rw [jac_adv]) (fun _ hx => jac_cd.matrix_inv (jac_det hx)))

lemma covector_hue : s.Hues s.covector :=
  s.hues (matrix_dye (fun _ _ => by rw [jac_adv]) (fun _ _ => jac_cd.matrix_transpose))

lemma jac_abs (hx : x ∈ overlap) : ContDiffAt ℝ (k : ℕ∞ω) (fun y => |(jacmat switchF y).det|) x := by
  simp only [← Real.sqrt_sq_eq_abs]
  exact (jac_cd.matrix_det.pow 2).sqrt (pow_ne_zero _ (jac_det hx))

lemma density_hue : s.Hues s.density :=
  s.hues (matrix_dye (fun _ _ => by rw [jac_adv])
    (fun _ hx => (jac_abs hx).smul (jac_cd.matrix_inv (jac_det hx))))

lemma pass_cd (hx : x ∈ overlap) :
    ContDiffAt ℝ ∞ (Function.uncurry pass) (x, s.u.uncurry (switchF x)) := by
  have hs := s.fort.pair.tunnel.sliced x hx
  have h : ContDiffAt ℝ ∞ (Function.uncurry switchMat) (x, s.u.uncurry (switchF x)) := by
    have j := (jac_inf (x := x)).comp (x, s.u.uncurry (switchF x)) contDiffAt_fst
    exact ((contDiffAt_const.mul
      (contDiff_radClockF.contDiffAt.comp _ contDiffAt_fst.sp)).exp).smul
      ((j.matrix_transpose.matrix_mul (Reduced.decode_cd contDiffAt_snd)).matrix_mul j)
  exact Reduced.encode_cd h hs

lemma wave_adv (x) : s.waveFiber (adv s.P x) = s.waveFiber x := by
  have p : pass (adv s.P x) = pass x := by
    funext q
    rw [pass, pass, switchMat, switchMat, adv_sp, jac_adv]
  rw [waveFiber, waveFiber, p, switch_adv, uncurry_apply, adv_time, adv_sp]
  rw [s.fort.hallI.periodic.neg]
  rfl

lemma wave_hue : s.Hues s.wave := by
  refine s.hues ⟨fun _ _ => s.wave_adv _, ?_⟩
  intro x n hx hn g hg
  have hu : ContDiffAt ℝ (n : ℕ∞ω) (s.u.uncurry ∘ switchF) x :=
    (s.west.cd.lower hn _ (west_rim hx)).comp x
      (contDiff_switchF.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
  exact ((s.pass_cd hx).fderiv hu (by
    rw [← Nat.cast_add_one]; exact WithTop.coe_le_coe.mpr le_top)).clm_apply hg

lemma join_wave (a c) :
    s.wave.join (cut ki a) (cut (ke s.r) c) ↔ DCuff s.u s.v a c := by
  rw [s.fort.pair.tunnel.dcuff_riff s.cuff]
  simp only [EqOn, uncurry_apply, dAcross, tx_sp]
  exact s.rim.cut_iff s.waveFiber a c

lemma join_stress (a c) :
    s.stress.join (cut ki a) (cut (ke s.r) c) ↔ Seamless a c :=
  s.rim.cut_iff _ a c

lemma join_vector (a c) :
    s.vector.join (cut ki a) (cut (ke s.r) c) ↔
      EqOn c.uncurry (fun x => (jacmat switchF x)⁻¹ *ᵥ a.uncurry (switchF x)) overlap :=
  s.rim.cut_iff _ a c

lemma join_covector (a c) :
    s.covector.join (cut ki a) (cut (ke s.r) c) ↔ HemOne a c :=
  s.rim.cut_iff _ a c

lemma join_density (a c) :
    s.density.join (cut ki a) (cut (ke s.r) c) ↔
      EqOn c.uncurry (fun x => |(jacmat switchF x).det| •
        ((jacmat switchF x)⁻¹ *ᵥ a.uncurry (switchF x))) overlap := by
  simp only [← Matrix.smul_mulVec]
  exact s.rim.cut_iff _ a c

/-! ## Actions on pairs -/

section
variable (F F' : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup F'] [NormedSpace ℝ F']

abbrev Pair := Duo ki (ke s.r) F
abbrev Op := Twin ki (ke s.r) F F'

variable {F F'}

abbrev Paired := Match (E := F) (K := ki) («S» := ke s.r) s.P s.z
abbrev Acts := Moves (K := ki) («S» := ke s.r) (E := F) (F := F') s.P s.k

end

def E : s.Op G G := (s.west.E, s.east.E)
def D : s.Op G X := (s.west.D, s.east.D)
def J : s.Op X G := (s.west.J, s.east.J)
def C : s.Op G X := (s.west.C, s.east.C)
def B : s.Op X G := (s.west.B, s.east.B)
def T : s.Op G G := (s.west.T, s.east.T)
def L : s.Op G G := (s.west.L, s.east.L)

def AH : s.Op G G :=
  (s.west.A.comp s.west.H, s.east.A.comp s.east.H)

def DB := s.D.comp s.B
def CJ := s.C.comp s.J

/-- Allocator stress (west zero, east slot input). -/
def A : Cx S →ₗ[ℂ] s.Pair G := (LinearMap.prod 0 (Cx.map s.east.A))

/-- Read allocator signals from the east. -/
def H (p : s.Pair G) : Cx S := Cx.map s.east.H p.2

lemma west_A (y) : s.west.A y = 0 := by
  rw [s.west.A_eq, Scene.alloc_eq_zero s.fort.hallI.setup.no_alloc, map_zero]

lemma AH_apply (p) : s.AH.act p = s.A (s.H p) :=
  Prod.ext (Cx.ext fun _ => s.west_A _) rfl

lemma T_apply (p) : s.T.act p = s.E.act p + s.B.act (s.C.act p) := rfl

lemma L_apply (p) : s.L.act p = s.T.act p - s.A (s.H p) := by rw [← s.AH_apply]; rfl

lemma A_join (y) : s.stress.join 0 (s.east.A y) := by
  rw [s.stress_hue.blank]
  intro i hi
  refine s.east.A_zero y i.2 ?_ ?_
  · exact mem_closedBall_zero_iff.mpr
      ((s.eastIn.small _ i.2).le.trans (by norm_num))
  · intro h
    have r := (s.fort.hallE.studio.setup.supp (Or.inr h)).1
    exact (show (0.133 : ℝ) < 0.138 from by norm_num).not_ge (r.le.trans hi.2)

lemma A_pair {y} (hy : s.e.ValidTwist s.P s.z⁻¹ y) :
    s.Paired s.stress s.k (s.A y) :=
  ⟨.zero, s.east.A_grade hy, fun _ => s.A_join _⟩

lemma H_valid {p} (hp : s.Paired s.wave 4 p) : s.e.ValidTwist s.P s.z⁻¹ (s.H p) :=
  s.east.H_valid hp.east

lemma AH_acts : s.Acts 10 s.wave s.stress s.AH := by
  refine ⟨s.west.AH_arrow, s.east.AH_arrow, fun _ _ _ _ => ?_⟩
  change s.stress.join (s.west.A _) _
  rw [s.west_A]
  exact s.A_join _

private lemma acts {F F' : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup F'] [NormedSpace ℝ F']
    {red : Color ki (ke s.r) F} {blue : Color ki (ke s.r) F'} {a c}
    (w : Action ki s.P s.k a) (e : Action (ke s.r) s.P s.k c)
    (h : ∀ u v, Local ki 4 u → Local (ke s.r) 4 v →
      red.join (cut ki u) (cut (ke s.r) v) →
      blue.join (cut ki (a u)) (cut (ke s.r) (c v))) :
    s.Acts 10 red blue (induce ki a, induce (ke s.r) c) := by
  refine ⟨w.arrow, e.arrow, ?_⟩
  rintro _ _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
  have hu' := hu.lower (by decide : 4 ≤ 10)
  have hv' := hv.lower (by decide : 4 ≤ 10)
  dsimp only
  rw [w.cut_eq hu', e.cut_eq hv']
  exact h _ _ hu' hv'

section
variable [CovarianceAPI]

lemma E_acts : s.Acts 10 s.wave s.stress s.E := by
  apply s.acts s.west.Eaction s.east.Eaction
  intro a c ha hc
  rw [s.join_wave, s.join_stress]
  intro h x hx
  have hw := west_rim hx
  have he := s.east_rim hx
  simp only [Function.comp_apply, uncurry_curry]
  exact dWeft_switch (belt_overlap hx) (closure_overlap hx) (s.west.cd4.two hw) (s.east.cd4.two he)
    (s.west.good hw) s.cuff (ha.two hw) (hc.two he) h

lemma D_acts : s.Acts 10 s.stress s.density s.D := by
  apply s.acts s.west.Daction s.east.Daction
  intro a c ha hc
  rw [s.join_stress, s.join_density]
  intro h x hx
  have hw := west_rim hx
  have he := s.east_rim hx
  simp only [Function.comp_apply, uncurry_curry]
  exact rip_switch (belt_overlap hx) (closure_overlap hx) (s.west.cd4.one hw) (s.east.cd4.one he)
    (s.west.good hw) s.cuff (ha.one hw) (hc.one he) h

lemma J_acts : s.Acts 10 s.vector s.wave s.J := by
  apply s.acts s.west.Jaction s.east.Jaction
  intro a c ha hc
  rw [s.join_vector, s.join_wave]
  intro h x hx
  have hw := west_rim hx
  have he := s.east_rim hx
  exact (drape_switch (belt_overlap hx) (closure_overlap hx) (s.west.cd4.one hw) (s.east.cd4.one he)
    (s.west.good hw) s.cuff (ha.one hw) (hc.one he) h
    (congrFun (uncurry_curry _) _) (s.east.good he)).mp (congrFun (uncurry_curry _) _)

end

section
variable [LapAPI]

lemma lap : LapLaws s.i s.e s.ξ s.u s.v :=
  s.fort.cipher.laps (le_trans (by decide) s.large) s.ξ s.cuff
    (fun _ hx => (s.west.cd4 _ (ki_overlap hx)).of_le (by decide))
    (fun _ hx => (s.east.cd4 _ (s.east_rim hx)).of_le (by decide))
    (fun _ hx => s.west.good (ki_overlap hx))
    (fun _ hx => s.east.good (s.east_rim hx))

lemma B_acts : s.Acts 10 s.covector s.stress s.B := by
  apply s.acts s.west.Baction s.east.Baction
  intro a c ha hc
  rw [s.join_covector, s.join_stress]
  exact s.lap.lap_B (fun _ hx => ha.two (ki_overlap hx)) (fun _ hx => hc.two (s.east_rim hx))

lemma DB_acts [CovarianceAPI] : s.Acts 20 s.covector s.density s.DB :=
  s.D_acts.comp s.B_acts

variable [WardAPI]

lemma C_acts : s.Acts 10 s.wave s.covector s.C := by
  apply s.acts s.west.Caction s.east.Caction
  intro a c ha hc
  rw [s.join_wave, s.join_covector]
  exact s.lap.lap_dC (fun _ hx => (ha _ (ki_overlap hx)).of_le (by decide))
    (fun _ hx => (hc _ (s.east_rim hx)).of_le (by decide))

variable [CovarianceAPI]

lemma CJ_acts : s.Acts 20 s.vector s.covector s.CJ :=
  s.C_acts.comp s.J_acts

lemma T_acts : s.Acts 20 s.wave s.stress s.T :=
  (s.E_acts.mono (by decide)).add (s.B_acts.comp s.C_acts)

lemma L_acts : s.Acts 20 s.wave s.stress s.L :=
  s.T_acts.sub (s.AH_acts.mono (by decide))

end

lemma EJ [GeometryAPI] {p} (hp : s.Paired s.vector 14 p) :
    s.E.act (s.J.act p) = 0 :=
  Prod.ext (Cx.ext fun w => s.west.EJ (hp.west.silk w))
    (Cx.ext fun w => s.east.EJ (hp.east.silk w))

lemma DE [GeometryAPI] {p} (hp : s.Paired s.wave 14 p) :
    s.D.act (s.E.act p) = 0 :=
  Prod.ext (Cx.ext fun w => s.west.DE (hp.west.silk w))
    (Cx.ext fun w => s.east.DE (hp.east.silk w))

end Station

/-! ## Lifting stability -/

section

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {m n : ℕ} {u : Ground F} {z : ℂ}

lemma Vib.profile (hu : Vib n u) (hm : m < n) : Profile m u := by
  obtain ⟨_, h⟩ := (hu.lower hm).iso
  exact ⟨contDiff_iff_contDiffAt.mpr (fun _ => (Iso_class h isOpen_univ).at trivial),
    fun t => hu.per t trivial⟩

lemma Vib.localAt (hu : Vib n u) (hm : m < n) : Local K m u :=
  Local.of_cd (hu.profile hm).cd

lemma tw_grade {f : Cx (Ground F)} (hf : TwField P z n f) (hm : m < n) :
    Grade P z m (crop K f) :=
  Grade.crop (fun w => .of_cd (hf.cd hm w)) (fun w => congrArg _ (funext (hf.shift w)))

variable [TwRunAPI]

lemma Grade.tw {f : Cx (Cell K F)} (hf : Grade P z n f) (hK : Inside K) (hp : 0 < P)
    (hz : ‖z‖ = 1) : ∃ g, TwField P z n g ∧ Shuttle.crop K g = f := by
  obtain ⟨_, e, hc, h, hg⟩ := hf.extend hK hp (norm_ne_zero_iff.mp (hz ▸ one_ne_zero))
  exact ⟨_, TwRunAPI.field hp hz hg h hc, e⟩

lemma bridge (hK : Inside K) (hp : 0 < P) (hz : ‖z‖ = 1) : Bridge P z K F where
  cd hu := (hu.profile (by omega)).cd
  vib hf w := by
    obtain ⟨_, hg, rfl⟩ := hf.tw hK hp hz
    exact ⟨_, ⟨hg.iso w, hg.per w⟩, rfl⟩

lemma periodic_iso (hp : 0 < P) (hu : Profile n u) (h : Function.Periodic u P) :
    (Iso n univ).mem u := by
  have hh : TwField P 1 n (Cx.single u) := by
    refine TwRunAPI.field hp norm_one ?_ ?_ ?_
    · intro w t
      simp [h t]
    · intro w
      rw [Cx.single_apply]
      exact fun _ _ => (hu.per _).const_smul _
    · intro w
      rw [Cx.single_apply]
      exact contDiff_const.smul hu.cd
  simpa using hh.iso 1

end

section Cut

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {R : Set (V 3)}

lemma cut_eq {u v : Ground F} :
    cut K u = cut K v ↔ ∀ t x, x ∈ K → u t x = v t x :=
  ⟨fun h t x hx => by simpa using uncut h (x := tx t x) (by simpa), fun h =>
    cut_ext fun _ hx => h _ _ hx⟩

lemma cut_zero {u : Ground F} :
    cut K u = 0 ↔ ∀ t x, x ∈ K → u t x = 0 :=
  cut_eq (v := 0)

lemma blank_cut (h : R ⊆ K) (u : Ground F) :
    Blank R (cut K u) ↔ ∀ t x, x ∈ R → u t x = 0 := by
  rw [← cut_zero]
  exact ⟨fun e => funext fun i => e ⟨i, h i.2⟩ i.2, fun e i hi => congrFun e ⟨i, hi⟩⟩

end Cut

namespace Station

variable (s : Station) {R : Set (V 3)}

lemma aux_lease {C : Scene} {u : Ground G} (h : C.Lease s.θ u K R s.ceiling)
    (hR : R ⊆ K) (a : Aux) : Lease K R s.k (C.aux a u) where
  unique hw bw e :=
    cut_zero.mpr (h.zero a _ (hw.profile (by decide)) (hw.lower (by decide)).iso
      ((blank_cut hR _).mp bw) (cut_zero.mp e))
  solve {n f} hn hk hf bf := by
    have hc : (↑(n+200 : ℕ) : ℕ∞) + 3000 ≤ s.ceiling :=
      le_trans (by exact_mod_cast show n+200+3000 ≤ s.k+10000 by omega) s.margin
    obtain ⟨w, hw, hi, hb, e, -⟩ := h.solve a (n+200) (by omega) hc
      (by have := s.top; omega) f (hf.profile (by omega)) (hf.lower (by omega)).iso
      ((blank_cut hR _).mp bf)
    rw [Nat.add_sub_cancel] at hi
    exact ⟨w, ⟨hi, fun _ _ => hw.per _⟩, (blank_cut hR _).mpr hb, cut_eq.mpr e⟩

section
variable [LeaseAPI]

lemma aux_leaseI (a) : Lease ki ∅ s.k (s.west.s.aux a s.u) :=
  s.aux_lease (s.fort.hallI.leaseI s.large s.fort.armorI s.valid) (empty_subset _) _

lemma aux_leaseE (a) : Lease (ke s.r) (ke 0.133) s.k (s.east.s.aux a s.v) :=
  s.aux_lease (s.fort.hallE.leaseE s.large s.fort.armorE s.valid) s.rim.east _

end

variable [TwRunAPI]

lemma bridgeI {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] :
    Bridge s.P s.z ki F :=
  bridge westIn s.pos s.unit

lemma bridgeE {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] :
    Bridge s.P s.z⁻¹ (ke s.r) F :=
  bridge s.eastIn s.pos s.unit_inv

section

variable [CovarianceAPI] [LapAPI] [WardAPI] [LeaseAPI]

lemma DB_inverts : Inverts s.P s.z s.k s.covector s.density s.DB := by
  refine s.DB_acts.inverts (by decide) s.covector_hue s.density_hue ?_ ?_
  · exact (s.aux_leaseI .c).stable (s.west.M_ink .c) s.bridgeI s.bridgeI
      s.DB_acts.west (by decide) (fun _ hu => s.west.aux_c (hu.localAt (by decide)))
  · exact (s.aux_leaseE .c).stable (s.east.M_ink .c) s.bridgeE s.bridgeE
      s.DB_acts.east (by decide) (fun _ hu => s.east.aux_c (hu.localAt (by decide)))

lemma CJ_inverts : Inverts s.P s.z s.k s.vector s.covector s.CJ := by
  refine s.CJ_acts.inverts (by decide) s.vector_hue s.covector_hue ?_ ?_
  · exact (s.aux_leaseI .x).stable (s.west.M_ink .x) s.bridgeI s.bridgeI
      s.CJ_acts.west (by decide) (fun _ hu => s.west.aux_x (hu.localAt (by decide)))
  · exact (s.aux_leaseE .x).stable (s.east.M_ink .x) s.bridgeE s.bridgeE
      s.CJ_acts.east (by decide) (fun _ hu => s.east.aux_x (hu.localAt (by decide)))

end

omit [TwRunAPI] in
lemma range {n} (hn : 1000000 ≤ n) (hk : n ≤ s.k) : Extension.Range s.θ n :=
  ⟨hn, by have := s.top; omega⟩

lemma safe {n} (hk : n ≤ s.k) : Extension.Safe s.θ s.r s.P n s.e s.ξ s.v := by
  have le := le_trans (show (n : ℕ∞) ≤ s.k by exact_mod_cast hk) s.le
  have h := s.fort.hallE
  exact {
    studio := { h.studio with setup := h.studio.setup.of_le le }
    guard := s.fort.armorE.guard
    iso := periodic_iso s.pos (h.profile.of_le le) h.periodic
    per := fun _ _ => h.profile.per _
    periodic := h.periodic
  }

variable [Extension.Stability]

lemma metric_lease : Lease (ke s.r) (ke 0.133) s.k (s.east.s.dF s.v) where
  unique hw bw e := by
    rw [blank_cut s.rim.east] at bw
    refine cut_zero.mpr (Extension.Stability.zeroOn (s.range s.high le_rfl) (s.safe le_rfl)
      hw.per (hw.lower (by decide)).iso
      (fun _ _ h => bw _ _ ⟨h.1, h.2.trans (by norm_num)⟩) (cut_zero.mp e))
  solve hn hk hf bf := by
    obtain ⟨w, -, hp, hi, hb, e⟩ := Extension.Stability.force (s.range (by omega) hk)
      (s.safe hk) hf.iso ((blank_cut s.rim.east _).mp bf)
    exact ⟨w, (Vib.mk hi hp).lower (by omega), (blank_cut s.rim.east _).mpr hb,
      cut_eq.mpr fun _ _ h => e _ h⟩

variable [CovarianceAPI] [LapAPI] [WardAPI]

lemma L_continues : Continues s.P s.z s.k s.wave s.stress s.L :=
  s.L_acts.continues (by decide) s.wave_hue s.stress_hue
    (s.metric_lease.stable s.east.N_ink s.bridgeE s.bridgeE
      s.L_acts.east (by decide) (fun _ hu => s.east.L_cut (hu.localAt (by decide))))

end Station

/-! ## Raw fields -/

local notation "U" => Ground G

/-- Raw field pair (including exterior values). -/
abbrev Bundle (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] :=
  Cx (Ground F) × Cx (Ground F)

namespace Station

variable (s : Station) {m n : ℕ}

section Pair

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

def cl : Bundle F →ₗ[ℝ] s.Pair F :=
  ((crop ki).prodMap (crop (ke s.r))).restrictScalars ℝ

structure Cross (c : Color ki (ke s.r) F) (n : ℕ) (p : Bundle F) : Prop where
  west : TwField s.P s.z n p.1
  east : TwField s.P s.z⁻¹ n p.2
  join (w) : c.join (cut ki (p.1 w)) (cut (ke s.r) (p.2 w))

variable [FiniteDimensional ℝ F] {c : Color ki (ke s.r) F}

lemma paired {p} (hp : s.Cross c n p) (hm : m < n) : s.Paired c m (s.cl p) :=
  ⟨tw_grade hp.west hm, tw_grade hp.east hm, hp.join⟩

lemma rep [TwRunAPI] {p} (hp : s.Paired c n p) :
    ∃ a, s.Cross c n a ∧ s.cl a = p := by
  obtain ⟨x, hx, ex⟩ := hp.west.tw westIn s.pos s.unit
  obtain ⟨y, hy, ey⟩ := hp.east.tw s.eastIn s.pos s.unit_inv
  refine ⟨(x,y), ⟨hx, hy, fun w => ?_⟩, Prod.ext ex ey⟩
  have h := hp.join w
  rw [← ex, ← ey] at h
  exact h

lemma canonI [TwRunAPI] {f : Cx (Cell ki F)} (hf : Grade s.P s.z n f) (hm : m + 20 ≤ n) :
    ∃ x, TwField s.P s.z m x ∧ crop ki x = f ∧ ∀ w, CanonI (x w) := by
  obtain ⟨_, ha, rfl⟩ := hf.tw westIn s.pos s.unit
  obtain ⟨_, hx, hc, e⟩ := TwRunAPI.canonical_i ha hm
  exact ⟨_, hx, Cx.ext (fun w => cut_eq.mpr (e w)), hc⟩

lemma canonical [TwRunAPI] {p} (hp : s.Paired c n p) (hm : m + 20 ≤ n) :
    ∃ a, s.Cross c m a ∧ s.cl a = p ∧ (∀ w, CanonI (a.1 w)) ∧ ∀ w, CanonE s.r (a.2 w) := by
  obtain ⟨x, hx, ex, hi⟩ := s.canonI hp.west hm
  obtain ⟨_, hy', ey'⟩ := hp.east.tw s.eastIn s.pos s.unit_inv
  obtain ⟨y, hy, he, e⟩ := TwRunAPI.canonical_e s.radius hy' hm
  have ey : crop (ke s.r) y = p.2 := by
    rw [← ey']
    exact Cx.ext fun w => cut_eq.mpr (e w)
  refine ⟨(x,y), ⟨hx, hy, fun w => ?_⟩, Prod.ext ex ey, hi, he⟩
  have h := hp.join w
  rw [← ex, ← ey] at h
  exact h

end Pair

/-! ## Dictionaries -/

lemma loc {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {P : ℝ} {z : ℂ} {f : Cx (Ground F)}
    (h : TwField P z n f) (hm : m < n) {K} (w) : Local K m (f w) :=
  .of_cd (h.cd hm w)

lemma act_eq {F F' : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup F'] [NormedSpace ℝ F']
    (a : s.Op F F') (p : Bundle F) (q) :
    a.act (s.cl p) = q ↔
      (∀ w, a.1 (cut _ (p.1 w)) = q.1 w) ∧
      (∀ w, a.2 (cut _ (p.2 w)) = q.2 w) :=
  ⟨by rintro rfl; exact ⟨fun _ => rfl, fun _ => rfl⟩,
    fun h => Prod.ext (Cx.ext h.1) (Cx.ext h.2)⟩

section
variable {P : ℝ} {k : ℕ} {K : Set (V 3)} (b : Bay P k K)

lemma D_zero {u} (hu : Local K 4 u) :
    b.D (cut K u) = 0 ↔ ∀ x, sp x ∈ K → rip b.c b.u u x = 0 := by
  rw [b.D_cut hu]
  simp only [funext_iff, Subtype.forall, cut_at, uncurry_curry, Pi.zero_apply]

lemma E_eq {u} (hu : Local K 4 u) (f) :
    b.E (cut K u) = cut K f ↔ ∀ x, sp x ∈ K → dWeft b.c b.u u x = f.uncurry x := by
  rw [b.E_cut hu]
  simp only [funext_iff, Subtype.forall, cut_at, uncurry_curry]

end

lemma charge_iff (hn : 4 < n) (p : Bundle G) :
    Charge s.r s.u s.v s.P s.z n p.1 p.2 ↔
      s.Cross s.stress n p ∧ s.D.act (s.cl p) = 0 := by
  rw [s.act_eq]
  constructor
  · intro h
    exact ⟨⟨h.west, h.east, fun w => (s.join_stress ..).mpr (h.seamless w)⟩,
      fun w => (D_zero s.west (loc h.west hn w)).mpr (h.i w),
      fun w => (D_zero s.east (loc h.east hn w)).mpr (h.e w)⟩
  · rintro ⟨h, e⟩
    exact ⟨h.west, h.east, fun w => (s.join_stress ..).mp (h.join w),
      fun w => (D_zero s.west (loc h.west hn w)).mp (e.1 w),
      fun w => (D_zero s.east (loc h.east hn w)).mp (e.2 w)⟩

lemma discharge_iff (hn : 4 < n) (p q : Bundle G) :
    Discharge s.r s.u s.v s.P s.z n p.1 p.2 q.1 q.2 ↔
      s.Cross s.wave n p ∧ s.E.act (s.cl p) = s.cl q := by
  rw [s.act_eq]
  constructor
  · intro h
    exact ⟨⟨h.west, h.east, fun w => (s.join_wave ..).mpr (h.cuff w)⟩,
      fun w => (E_eq s.west (loc h.west hn w) _).mpr (h.i w),
      fun w => (E_eq s.east (loc h.east hn w) _).mpr (h.e w)⟩
  · rintro ⟨h, e⟩
    exact ⟨h.west, h.east, fun w => (s.join_wave ..).mp (h.join w),
      fun w => (E_eq s.west (loc h.west hn w) _).mp (e.1 w),
      fun w => (E_eq s.east (loc h.east hn w) _).mp (e.2 w)⟩

section
variable [WardAPI]

omit [WardAPI] in
lemma west_L (x) : s.west.L x = s.west.T x :=
  sub_eq_self.mpr (s.west_A _)

lemma west_force {a} (ha : Local ki 14 a) (f) :
    s.west.T (cut ki a) = stamp ki s.west.N (cut ki f) ↔
      ∀ t x, x ∈ ki → s.i.shrink.dF s.u a t x = f t x := by
  rw [← s.west_L, s.west.L_cut ha, s.west.N_ink.injective.eq_iff, cut_eq]
  rfl

lemma west_zero {a} (ha : Local ki 14 a) :
    s.west.T (cut ki a) = 0 ↔ ∀ t x, x ∈ ki → s.i.shrink.dF s.u a t x = 0 := by
  simpa only [map_zero, Pi.zero_apply] using s.west_force ha 0

lemma east_force {a b} (hb : Local (ke s.r) 14 b)
    (h : s.wave.join (cut ki a) (cut (ke s.r) b)) {η y} (hy : s.e.readA b + η = y) :
    s.east.T (cut (ke s.r) b) = s.east.A y ↔ Variation s.e s.ξ s.r s.u s.v a b η := by
  have ho : s.east.H (cut _ b) + η = y := by
    rw [s.east.H_cut (hb.lower (by decide))]
    exact hy
  rw [← ho, ← sub_eq_zero, s.east.dward hb η, ← map_zero (stamp (ke s.r) s.east.N),
    s.east.N_ink.injective.eq_iff, cut_zero]
  exact ⟨fun e => ⟨(s.fort.pair.tunnel.dcuff_iff s.cuff).mp ((s.join_wave ..).mp h), e⟩,
    fun v => v.solves⟩

lemma warp_use (hw : Warp s.i s.e s.ξ s.r s.u s.v s.P n) (hn : 14 < n) (hm : m < n)
    {y} (hy : s.e.ValidTwist s.P s.z⁻¹ y) :
    ∃ p, s.Paired s.wave m p ∧ s.T.act p = s.A y := by
  obtain ⟨a, b, η, ha, hb, -, h⟩ := hw s.z s.unit y hy
  have cr : s.Cross s.wave n (a,b) :=
    ⟨ha, hb, fun w => (s.join_wave ..).mpr (s.fort.pair.dcuff (h w).2.2.2.1)⟩
  refine ⟨_, s.paired cr hm, (s.act_eq ..).mpr ⟨fun w => ?_, fun w => ?_⟩⟩
  · exact (s.west_zero (loc ha hn w)).mpr (h w).2.2.1
  · obtain ⟨-, -, -, hv, ho⟩ := h w
    exact (s.east_force (loc hb hn w) (cr.join w) ho).mpr hv

lemma warp_witness [TwRunAPI] (hn : 14 < n)
    {y} (hy : s.e.ValidTwist s.P s.z⁻¹ y)
    {p} (hp : s.Paired s.wave (n+20) p) (he : s.T.act p = s.A y) :
    ∃ (a b : Cx U) (η : Cx S), s.cl (a,b) = p ∧
      TwField s.P s.z n a ∧ TwField s.P s.z⁻¹ n b ∧ s.e.ValidTwist s.P s.z⁻¹ η ∧
      ∀ w, CanonI (a w) ∧ CanonE s.r (b w) ∧
        (∀ t x, x ∈ ki → s.i.shrink.dF s.u (a w) t x = 0) ∧
        Variation s.e s.ξ s.r s.u s.v (a w) (b w) (η w) ∧ s.e.readA (b w) + η w = y w := by
  obtain ⟨⟨a,b⟩, h, rfl, hi, hc⟩ := s.canonical hp le_rfl
  refine ⟨a, b, y - s.H (s.cl (a,b)), rfl, h.west, h.east, ?_, fun w => ?_⟩
  · simpa [sub_eq_add_neg] using hy.add ((s.H_valid (hp.lower (by omega))).smul (-1))
  · have hb := loc (K := ke s.r) h.east hn w
    have er : s.H (s.cl (a,b)) w = s.e.readA (b w) := s.east.H_cut (hb.lower (by decide))
    obtain ⟨hw,hv⟩ := (s.act_eq ..).mp he
    rw [Cx.sub_apply, er]
    exact ⟨hi w, hc w, (s.west_zero (loc h.west hn w)).mp (hw w),
      (s.east_force hb (h.join w) (add_sub_cancel ..)).mp (hv w), add_sub_cancel ..⟩

end

/-! ## Algebra -/

-- Used as a package through the pair solves.

section
variable [WardAPI] [LapAPI] [CovarianceAPI] [TwRunAPI] [LeaseAPI]

/-- Every stress splits into a conserved stress plus a correction. -/
lemma split (hn : 2000000 ≤ n) (hk : n + 30000 ≤ s.k)
    {p} (hp : s.Paired s.stress (n+30000) p) :
    ∃ q c, s.Paired s.stress n q ∧ s.Paired s.covector n c ∧
      s.D.act q = 0 ∧ p = q + s.B.act c := by
  have hd : s.Paired s.density (n+10+20000) (s.D.act p) :=
    s.D_acts.act (by omega) (hp.lower (by omega))
  obtain ⟨c, hc, e⟩ := s.DB_inverts.solve (by omega) (by omega) hd
  refine ⟨p-s.B.act c, c,
    (hp.lower (by omega)).sub (s.B_acts.act (by omega) hc), hc.lower (by omega),
    ?_, (sub_add_cancel ..).symm⟩
  rw [map_sub, sub_eq_zero]
  exact e.symm

variable [GeometryAPI]

lemma split_unique (hk : 2000000 ≤ s.k)
    {q} (hq : s.D.act q = 0)
    {c} (hc : s.Paired s.covector 1000000 c)
    {p} (hp : s.Paired s.wave 2000000 p)
    (h : s.T.act p = q + s.B.act c) :
    s.E.act p = q := by
  rw [s.T_apply] at h
  have hp' : s.Paired s.covector 1000000 (s.C.act p) :=
    s.C_acts.act (by omega) (hp.lower (by decide))
  have he : s.DB.act (s.C.act p) = s.DB.act c := by
    have hh := congrArg s.D.act h
    rw [map_add, map_add, s.DE (hp.lower (by decide)), hq] at hh
    exact add_left_cancel hh
  have ker := s.DB_inverts.unique (hp'.sub hc) (by rw [map_sub, he, sub_self])
  rw [sub_eq_zero.mp ker] at h
  exact add_right_cancel h

/-- Add a Lie derivative to hit a prescribed constraint. -/
lemma correct (hn : 2000000 ≤ n) (hk : n + 30000 ≤ s.k)
    {p} (hp : s.Paired s.wave (n+30000) p) {c} (hc : s.Paired s.covector (n+30000) c) :
    ∃ x a, s.Paired s.vector n x ∧ s.Paired s.wave n a ∧
      a = p + s.J.act x ∧ s.T.act a = s.E.act p + s.B.act c := by
  have h : s.Paired s.covector (n+10+20000) (c - s.C.act p) :=
    (hc.lower (by omega)).sub (s.C_acts.act (by omega) (hp.lower (by omega)))
  obtain ⟨x,hx,e⟩ := s.CJ_inverts.solve (by omega) (by omega) h
  refine ⟨x, _, hx.lower (by omega),
    (hp.lower (by omega)).add (s.J_acts.act (by omega) hx), rfl, ?_⟩
  change s.C.act (s.J.act x) = _ at e
  rw [s.T_apply, map_add, map_add s.C.act, s.EJ (hx.lower (by omega)), add_zero,
    e, add_sub_cancel]

/-! ## Outbound -/

def Onto (m : ℕ) : Prop :=
  ∀ p, s.Paired s.stress (s.k-1) p →
    ∃ x, s.Paired s.wave (m+20) x ∧ s.T.act x = p

lemma onto {l} (hm : 2000000 ≤ m) (hn : m+50000 ≤ n) (hl : n ≤ l) (hk : l+50000 ≤ s.k)
    (hc : Cured s.r s.u s.v s.P l n) :
    s.Onto m := by
  intro p hp
  obtain ⟨q, c, hq, hw, hd, e⟩ :=
    s.split (n := l) (by omega) (by omega) (hp.lower (by omega))
  obtain ⟨a, ha, rfl⟩ := s.rep hq
  obtain ⟨f,g,hg⟩ := hc s.z s.unit _ _ ((s.charge_iff (by omega) a).mpr ⟨ha, hd⟩)
  obtain ⟨hf, he⟩ := (s.discharge_iff (by omega) (f,g) a).mp hg
  obtain ⟨-, x, -, hx, -, hx'⟩ :=
    s.correct (n := m+20) (by omega) (by omega)
      (s.paired hf (by omega)) (hw.lower (by omega))
  exact ⟨x, hx, by rw [hx', he, ← e]⟩

end

def liftWest := Cx.map (stamp ki s.west.N)

lemma reed [WardAPI] [TwRunAPI] (ho : s.Onto m) (hm : 14 < m)
    {f : Cx U} (hf : TwField s.P s.z s.k f) :
    ∃ x : Cx U, TwField s.P s.z m x ∧ (∀ w, CanonI (x w)) ∧
      ∀ w t x', x' ∈ ki → s.i.shrink.dF s.u (x w) t x' = f w t x' := by
  have hf' : Grade s.P s.z (s.k-1) (s.liftWest (crop ki f)) :=
    s.west.N_ink.dye.grade (by omega) (tw_grade hf (by have := s.high; omega))
  obtain ⟨q,hq⟩ := s.stress_hue.lend (by omega) hf'
  obtain ⟨p,hp,e⟩ := ho _ hq
  obtain ⟨x, hx, ex, hi⟩ := s.canonI hp.west le_rfl
  have h : Cx.map s.west.T p.1 = s.liftWest (crop ki f) := congrArg Prod.fst e
  rw [← ex] at h
  exact ⟨x, hx, hi, fun w => (s.west_force (loc hx hm w) _).mp (DFunLike.congr_fun h w)⟩

open SmoothBranching.World

lemma drape_eq {P} {k} {K} (b : Bay P k K)
    {f a x} (hx : Local K 4 x)
    (e : cut K f = cut K (Cx.single a 1) + b.J (cut K x)) :
    ∀ z, sp z ∈ K → f.uncurry z = a.uncurry z + drape b.c b.u x z := by
  rw [b.J_cut hx] at e
  intro z hz
  simpa [cut_at] using congrFun e ⟨z,hz⟩

lemma gauge [WardAPI] [LapAPI] [CovarianceAPI] [GeometryAPI] [TwRunAPI] [LeaseAPI]
    (hz : s.z = 1) (hm : 2000000 ≤ m) (hk : m+50000 ≤ s.k)
    {a b} (ha : Texture s.P s.k a) (hb : Texture s.P s.k b)
    (hc : DCuff s.u s.v a b) (hv : VacVariation s.r s.u s.v a b) :
    ∃ f g η, Weave s.i s.e s.ξ s.r s.u s.v s.P m f g η 0 ∧
      ∃ x y : Ground X,
        Texture s.P m x ∧ Texture s.P m y ∧
        (∀ z, sp z ∈ ki → f.uncurry z = a.uncurry z + drape .i s.u x z) ∧
        (∀ z, sp z ∈ ke s.r → g.uncurry z = b.uncurry z + drape .e s.v y z) ∧
        EqOn y.uncurry (fun z => (jacmat switchF z)⁻¹ *ᵥ x.uncurry (switchF z)) overlap := by
  have hd : Discharge s.r s.u s.v s.P s.z s.k (Cx.single a) (Cx.single b) 0 0 := by
    rw [hz]
    exact {
      west := ha.twField
      east := by simpa using hb.twField
      cuff _ := by rw [Cx.single_apply, Cx.single_apply]; exact hc.smul _
      i _ _ h := by rw [Cx.single_apply, dWeft_smul, hv.i _ h, smul_zero]; rfl
      e _ _ h := by rw [Cx.single_apply, dWeft_smul, hv.e _ h, smul_zero]; rfl
    }
  obtain ⟨hp, he⟩ := (s.discharge_iff (by omega) (Cx.single a,Cx.single b) 0).mp hd
  rw [map_zero] at he
  obtain ⟨q,p,hq,hp',e,et⟩ :=
    s.correct (n := m+20) (by omega) (by omega)
      (s.paired hp (by omega)) (Match.zero (red := s.covector))
  rw [he, map_zero, add_zero] at et
  obtain ⟨f,g,η,ef,hf,hg,hη,h⟩ :=
    s.warp_witness (by omega) (s.e.validTwist_zero ..) hp' (by rw [et, map_zero])
  obtain ⟨⟨x,y⟩,hx,rfl⟩ := s.rep (hq.lower (by omega : m ≤ m+20))
  have hx' : TwField s.P s.z m x := hx.west
  have hy' : TwField s.P s.z⁻¹ m y := hx.east
  obtain ⟨hi,hc',hs,hv',ho⟩ := h 1
  rw [hz] at hf hx'
  rw [hz, inv_one] at hg hη hy'
  refine ⟨_, _, _, ⟨hf.texture 1, hg.texture 1, hη.valid 1, hi, hc', hs, hv', ho⟩,
    _, _, hx'.texture 1, hy'.texture 1, ?_, ?_, (s.join_vector ..).mp (hx.join 1)⟩
  · exact drape_eq s.west (loc hx' (by omega) 1)
      (DFunLike.congr_fun (congrArg Prod.fst (ef.trans e)) 1)
  · exact drape_eq s.east (loc hy' (by omega) 1)
      (DFunLike.congr_fun (congrArg Prod.snd (ef.trans e)) 1)

/-! ## Inbound algebra -/

section

variable [WardAPI] [LapAPI] [CovarianceAPI] [TwRunAPI] [Extension.Stability]

/-- Solve T if the left forcing admits smooth acceleration.
First solve L by Reed in the west and stability in the east.
Then correct for the allocator reading using Warp. -/
lemma solve (hr : Reed s.i s.u s.P ⊤ s.k) (hw : Warp s.i s.e s.ξ s.r s.u s.v s.P s.k)
    (hm : 2000000 ≤ m) (hk : m+10000 < s.k)
    {p} (hp : s.Paired s.stress (m+10000) p)
    {f} (hf : ∀ j, TwField s.P s.z j f)
    (he : s.liftWest (crop ki f) = p.1) :
    ∃ x, s.Paired s.wave m x ∧ s.T.act x = p := by
  obtain ⟨a,ha,-,ea⟩ := hr s.z s.unit f fun j _ => hf j
  have e : Cx.map s.L.1 (crop ki a) = p.1 := by
    rw [← he]
    refine Cx.ext fun w => ?_
    change s.west.L _ = _
    rw [s.west_L]
    exact (s.west_force (loc ha (by omega) w) (f w)).mpr (ea w)
  obtain ⟨b,hx,ex⟩ := s.L_continues hm hk.le hp (tw_grade ha hk) e
  obtain ⟨y,hy,ey⟩ := s.warp_use hw (by omega) (by omega : m < s.k)
    (s.H_valid (hx.lower (by omega)))
  exact ⟨_, hx.sub hy, by rw [map_sub, ey, ← s.L_apply, ex]⟩

end

def pairIso (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] (k : ℕ) :
    Gauge (Bundle F) := (Iso k univ).cx.prod (Iso k univ).cx

/-! ## Small splittings (Banach argument)

The splitting used on the *error* must return a small conserved
component. We give this by open mapping applied to a closed space of
triples of raw fields (source, conserved component, correction).
No uniformity in twist/delay/etc. is needed here; moreover we need
no explicit norm estimate on the lifting of a charge representative.
-/

open _root_.Filter Topology

section
variable {V₁ V₂ : Type} [AddCommGroup V₁] [Module ℝ V₁]
  [AddCommGroup V₂] [Module ℝ V₂] {p : Gauge V₁} {q : Gauge V₂}

structure Ready (p : Gauge V₁) : Prop where
  good : p.Valid
  sep : p.Separated
  done : p.Complete

open SmoothBranching.Gauge.Valid

lemma Ready.lift (hp : Ready p) (hq : Ready q)
    (f : V₁ →ₗ[ℝ] V₂) (hf : ∀ x r, p x r → q (f x) r)
    (ho : ∀ y, q.mem y → ∃ x, p.mem x ∧ f x = y)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ y, q y δ → ∃ x, p x ε ∧ f x = y := by
  let M : hp.good.Space →ₗ[ℝ] hq.good.Space :=
    { toFun := fun x => ⟨f x.val, _, hf _ _ x.ball⟩
      map_add' := fun _ _ => Space.ext (map_add f _ _)
      map_smul' := fun _ _ => Space.ext (map_smul f _ _) }
  let L := M.mkContinuous 1 fun x => by
    rw [one_mul]
    exact Space.ball_iff.mp (hf _ _ x.ball)
  have hs : Function.Surjective L := by
    intro y
    obtain ⟨x,hx,e⟩ := ho _ y.mem
    exact ⟨⟨x,hx⟩, Space.ext e⟩
  have := hp.good.completeSpace hp.done
  have := hq.good.completeSpace hq.done
  let := hp.good.normed hp.sep
  let := hq.good.normed hq.sep
  obtain ⟨C,hC,h⟩ := L.exists_preimage_norm_le hs
  refine ⟨ε/C, div_pos hε hC, fun y hy => ?_⟩
  let z : hq.good.Space := ⟨y, _, hy⟩
  obtain ⟨x,e,b⟩ := h z
  have hz : ‖z‖ ≤ ε/C := Space.ball_iff.mp hy
  exact ⟨x.val, Space.ball_iff.mpr (b.trans ((le_div_iff₀' hC).mp hz)), congrArg Space.val e⟩

structure Flow (p : Gauge V₁) (x : ℕ → V₁) (a : V₁) : Prop where
  mem : p.mem a
  tends : p.Tendsto x atTop a

lemma Ready.restrict (hp : Ready p) (D : V₁ → Prop)
    (h0 : D 0) (ha : ∀ ⦃x y⦄, D x → D y → D (x+y))
    (hs : ∀ c : ℝ, ∀ ⦃x⦄, D x → D (c • x))
    (hd : ∀ x a, Flow p x a → (∀ i, D (x i)) → D a) :
    Ready (p.pullOn D id) where
  good := hp.good.pullOn h0 ha hs (by intros; rfl) (by intros; rfl)
  sep _ h := hp.sep h.2
  done x hx hc := by
    have hx' i : D (x i) := (hx i).choose_spec.1
    obtain ⟨a, ba, t⟩ := hp.done x (fun i => ⟨_, (hx i).choose_spec.2⟩)
      (fun ε h => (hc ε h).imp fun _ b i hi j hj => (b i hi j hj).2)
    have da := hd x a ⟨ba,t⟩ hx'
    have dn : D (-a) := by simpa using hs (-1) da
    exact ⟨a, ⟨_, da, ba.choose_spec⟩, fun ε h => (t ε h).mono fun i hi =>
      ⟨by rw [sub_eq_add_neg]; exact ha (hx' i) dn, hi⟩⟩

lemma mem_pair (hp : p.Valid) (hq : q.Valid) {x} (ha : p.mem x.1) (hb : q.mem x.2) :
    (p.prod q).mem x :=
  ⟨_, hp.mono ha.choose_spec (le_max_left ..), hq.mono hb.choose_spec (le_max_right ..)⟩

lemma Ready.prod (hp : Ready p) (hq : Ready q) : Ready (p.prod q) where
  good := hp.good.prod hq.good
  sep _ h := Prod.ext (hp.sep h.1) (hq.sep h.2)
  done x hx hc := by
    obtain ⟨a, ba, ta⟩ := hp.done (fun i => (x i).1) (fun i => ⟨_, (hx i).choose_spec.1⟩)
      (fun ε h => (hc ε h).imp fun _ b i hi j hj => (b i hi j hj).1)
    obtain ⟨b, bb, tb⟩ := hq.done (fun i => (x i).2) (fun i => ⟨_, (hx i).choose_spec.2⟩)
      (fun ε h => (hc ε h).imp fun _ b i hi j hj => (b i hi j hj).2)
    exact ⟨(a,b), mem_pair hp.good hq.good ba bb, fun ε h => (ta ε h).and (tb ε h)⟩

omit [Module ℝ V₁] [Module ℝ V₂] in
lemma Flow.fst {x a} (h : Flow (p.prod q) x a) : Flow p (fun i => (x i).1) a.1 :=
  ⟨⟨_, h.mem.choose_spec.1⟩, fun ε e => (h.tends ε e).mono fun _ b => b.1⟩
omit [Module ℝ V₁] [Module ℝ V₂] in
lemma Flow.snd {x a} (h : Flow (p.prod q) x a) : Flow q (fun i => (x i).2) a.2 :=
  ⟨⟨_, h.mem.choose_spec.2⟩, fun ε e => (h.tends ε e).mono fun _ b => b.2⟩
lemma Ready.cx (hp : Ready p) : Ready p.cx :=
  ⟨hp.good.cx, hp.good.cx_separated hp.sep, hp.good.cx_complete hp.done⟩

lemma Flow.probe (hp : p.Valid) {x a} (h : Flow p.cx x a) (w : ℂ) :
    Flow p (fun i => x i w) (a w) where
  mem := ⟨_, Gauge.cx_apply h.mem.choose_spec w⟩
  tends ε he := by
    have hw : 0 < ‖w‖+1 := by positivity
    refine (h.tends _ (div_pos he hw)).mono fun _ b => hp.mono (Gauge.cx_apply b w) ?_
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (div_pos he hw).le).trans
      (div_mul_cancel₀ _ hw.ne').le

end

section

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

lemma iso_ready : Ready (Iso (E := F) n univ) where
  good := Iso_valid
  sep _ h := funext fun t => funext fun x => norm_le_zero_iff.mp (Iso_eval h (mem_univ t) x)
  done x hx hc := by
    have ho : (Gauge.ofNorm (E := F)).Complete :=
      Gauge.ofNorm_valid.complete_of_compact fun r => by
        change IsCompact {x : F | ‖x‖ ≤ r}
        simpa [Metric.closedBall] using isCompact_closedBall (0 : F) r
    obtain ⟨y,b,t⟩ := Gauge.ofNorm_valid.cube_complete (k := n) (s := {z | z 0 ∈ @univ ℝ})
      ho (fun i => (x i).uncurry) hx hc
    rw [← uncurry_curry y] at b t
    exact ⟨Ground.curry y, b, t⟩

lemma pairIso_ready : Ready (pairIso F n) := iso_ready.cx.prod iso_ready.cx

omit [NormedSpace ℝ F] [FiniteDimensional ℝ F] in
lemma Flow.eval {x : ℕ → Ground F} {a} (h : Flow (Iso n univ) x a) (t y) :
    Tendsto (fun i => x i t y) atTop (𝓝 (a t y)) := by
  refine Metric.tendsto_nhds.mpr fun ε he => (h.tends _ (half_pos he)).mono fun i b => ?_
  rw [dist_eq_norm]
  exact (Iso_eval b (mem_univ t) y).trans_lt (half_lt_self he)

section
omit [FiniteDimensional ℝ F]

lemma Flow.eval_cut {x : ℕ → Ground F} {a} (h : Flow (Iso n univ) x a) {K} (y) :
    Tendsto (fun i => cut K (x i) y) atTop (𝓝 (cut K a y)) :=
  h.eval _ _

lemma Flow.tw {P z} {x : ℕ → Cx (Ground F)} {a} (h : Flow (Iso n univ).cx x a)
    (hx : ∀ i, TwField P z n (x i)) : TwField P z n a where
  iso w := (h.probe Iso_valid w).mem
  per w t ht y k :=
    have ev := (h.probe Iso_valid w).eval t
    tendsto_nhds_unique_of_eventuallyEq (ev _) (ev _)
      (Eventually.of_forall fun i => (hx i).per w t ht y k)
  shift w t := funext fun y => tendsto_nhds_unique_of_eventuallyEq
    ((h.probe Iso_valid _).eval _ _) ((h.probe Iso_valid _).eval _ _)
    (Eventually.of_forall fun i => congrFun ((hx i).shift w t) y)

variable {s} {c : Color ki (ke s.r) F}

lemma Cross.zero : s.Cross c n 0 :=
  ⟨.zero, .zero, fun _ => c.zero⟩

lemma Cross.add {x y} (hx : s.Cross c n x) (hy : s.Cross c n y) : s.Cross c n (x+y) :=
  ⟨hx.west.add hy.west, hx.east.add hy.east, fun w => c.add (hx.join w) (hy.join w)⟩

lemma Cross.smul (r : ℝ) {x} (hx : s.Cross c n x) : s.Cross c n (r • x) :=
  ⟨hx.west.smul_real _, hx.east.smul_real _, fun w => c.smul (hx.join w) _⟩

lemma Cross.mem {x} (hx : s.Cross c n x) : (pairIso F n).mem x :=
  mem_pair Iso_valid.cx Iso_valid.cx hx.west.cx_mem hx.east.cx_mem

end

variable {s}

lemma Flow.cross {ℓ} {x : ℕ → Bundle F} {a} (h : Flow (pairIso F n) x a)
    (hx : ∀ i, s.Cross (s.wrap ℓ) n (x i)) : s.Cross (s.wrap ℓ) n a where
  west := h.fst.tw fun i => (hx i).west
  east := h.snd.tw fun i => (hx i).east
  join w y hy he hw := tendsto_nhds_unique_of_eventuallyEq ((h.snd.probe Iso_valid w).eval_cut _)
    (((ℓ y).continuous_of_finiteDimensional.tendsto _).comp ((h.fst.probe Iso_valid w).eval_cut _))
    (Eventually.of_forall fun i => (hx i).join w y hy he hw)

end

section

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {P : ℝ} {k : ℕ} {K : Set (V 3)} (b : Bay P k K)

lemma Flow.local4 {x : ℕ → Ground F} {a} (h : Flow (Iso n univ) x a) (hn : 4 < n) :
    ∀ᶠ i in atTop, Local K 4 (x i-a) :=
  (h.tends 1 zero_lt_one).mono fun _ hi _ _ =>
    (Iso_class (Iso_of_le hi hn) isOpen_univ).at (mem_univ _)

lemma Flow.jet {x : ℕ → Ground F} {a} (h : Flow (Iso n univ) x a) (hn : 4 < n) (t y) :
    Tendsto (fun i => (x i-a).j1 t y) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => (h.tends _ (half_pos he)).mono fun i hi => ?_
  rw [dist_zero_right]
  have u := Iso_of_le hi (by omega : 1+1 ≤ n)
  exact (Iso_eval (Iso_j1 u (Iso_class u isOpen_univ) .univ) (mem_univ t) y).trans_lt
    (half_lt_self he)

lemma cont_dvg (g) : Continuous (dvg g) := by
  unfold dvg; fun_prop

lemma Flow.diverge {x : ℕ → U} {a} (h : Flow (Iso n univ) x a) (hn : 4 < n) (y) :
    Tendsto (fun i => b.D (cut K (x i)) y) atTop (𝓝 (b.D (cut K a) y)) := by
  have ej : Tendsto (fun i => WJ.j1 (x i-a).uncurry y) atTop (𝓝 0) := by
    simp only [← uncurry_j1]
    exact h.jet hn _ _
  have er : Tendsto (fun i => rip b.c b.u (x i-a) y) atTop (𝓝 0) := by
    unfold rip
    have e : dvg (WJ.j1 (gland b.c b.u) y) 0 = 0 := by simp [dvg]
    exact e ▸ (((cont_dvg _).tendsto _).comp ej)
  refine tendsto_sub_nhds_zero_iff.mp (er.congr' ?_)
  refine (h.local4 (K := K) hn).mono fun i hi => ?_
  dsimp only
  rw [← Pi.sub_apply, ← map_sub, ← map_sub, b.D_cut hi, cut_at, uncurry_curry]

lemma Flow.read {x : ℕ → Ground X} {a} (h : Flow (Iso n univ) x a) (j l) :
    Tendsto (fun i => b.s.setup.readC (x i-a) j l) atTop (𝓝 0) := by
  let v := b.s.setup.recvC l
  let T := b.s.setup.span
  have ht : 0 < T := b.shape.span_pos
  have cv : Continuous v.uncurry := (b.shape.smooth.setup.recvC l).cd.continuous
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have ho : IsOpen {p : V 4 × X | ‖v.uncurry p.1 ⬝ᵥ p.2‖ < ε/T} :=
    isOpen_lt ((cv.comp continuous_fst).dotProduct continuous_snd).norm continuous_const
  obtain ⟨_,_,_,op,hj,h0,hb⟩ := generalized_tube_lemma
    (show IsCompact (window T j) from isCompact_window)
    (isCompact_singleton (x := (0 : X))) ho (by
      rintro ⟨z,u⟩ ⟨-, (e : u = 0)⟩
      simpa [e] using div_pos he ht)
  obtain ⟨δ,hδ,g⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (op.mem_nhds (h0 rfl))
  refine (h.tends _ hδ).mono fun i hi => ?_
  rw [dist_zero_right]
  have hs : ε/T*(T/2) < ε := by rw [← mul_div_assoc, div_mul_cancel₀ _ ht.ne']; exact half_lt_self he
  refine (sample_bound ht fun t h1 y h2 => ?_).trans_lt hs
  rw [← uncurry_tx (b.s.setup.recvC l)]
  exact le_of_lt (@hb (tx t y, (x i-a) t y)
    ⟨hj (tx_mem_window.mpr ⟨h1,h2⟩), g (by simpa using Iso_eval hi (mem_univ t) y)⟩)

lemma Flow.raw {x : ℕ → Ground X} {a} (h : Flow (Iso n univ) x a)
    (hn : 4 < n) (t y) : Tendsto (fun i => b.s.B b.u (x i-a) t y) atTop (𝓝 0) := by
  simp only [Scene.B_eq, Scene.localB, Scene.pushC, push, Pi.add_apply]
  rw [← add_zero (0 : G)]
  refine Tendsto.add ?_ ?_
  · let L := Reduced.B (b.s.env b.u t y, b.u t y)
    rw [← map_zero L]
    exact (L.continuous.tendsto _).comp (h.jet hn t y)
  · let L := Reduced.sendRaise (b.u t y)
    rw [← map_zero L]
    refine (L.continuous.tendsto _).comp ?_
    rw [← Finset.sum_const_zero (s := Finset.range b.s.setup.nc) (M := G)]
    refine tendsto_finsetSum _ fun j _ => ?_
    simpa using (h.read b (slabNo _ t) j).smul_const (b.s.setup.sendC j t y)

lemma Flow.correct {x : ℕ → Ground X} {a} (h : Flow (Iso n univ) x a)
    (hn : 4 < n) (y) :
    Tendsto (fun i => b.B (cut K (x i)) y) atTop (𝓝 (b.B (cut K a) y)) := by
  refine tendsto_sub_nhds_zero_iff.mp ((h.raw b hn (y.1 0) (sp y)).congr' ?_)
  refine (h.local4 (K := K) hn).mono fun i hi => ?_
  dsimp only
  rw [← Pi.sub_apply, ← map_sub, ← map_sub, b.B_cut hi]; rfl

end

section
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

structure Drip (x : ℕ → s.Pair F) (a : s.Pair F) : Prop where
  left (w y) : Tendsto (fun i => (x i).1 w y) atTop (𝓝 (a.1 w y))
  right (w y) : Tendsto (fun i => (x i).2 w y) atTop (𝓝 (a.2 w y))

lemma Flow.cl {x : ℕ → Bundle F} {a} (h : Flow (pairIso F n) x a) :
    s.Drip (fun i => s.cl (x i)) (s.cl a) :=
  ⟨fun w => (h.fst.probe Iso_valid w).eval_cut,
   fun w => (h.snd.probe Iso_valid w).eval_cut⟩

lemma Flow.div {x a} (h : Flow (pairIso G n) x a) (hn : 4 < n) :
    s.Drip (fun i => s.D.act (s.cl (x i))) (s.D.act (s.cl a)) :=
  ⟨fun w => (h.fst.probe Iso_valid w).diverge s.west hn,
   fun w => (h.snd.probe Iso_valid w).diverge s.east hn⟩

lemma Flow.corr {x a} (h : Flow (pairIso X n) x a) (hn : 4 < n) :
    s.Drip (fun i => s.B.act (s.cl (x i))) (s.B.act (s.cl a)) :=
  ⟨fun w => (h.fst.probe Iso_valid w).correct s.west hn,
   fun w => (h.snd.probe Iso_valid w).correct s.east hn⟩

variable {s} {x y : ℕ → s.Pair F} {a b : s.Pair F}

lemma Drip.add (h : s.Drip x a) (g : s.Drip y b) :
    s.Drip (fun i => x i + y i) (a+b) :=
  ⟨fun _ _ => (h.left ..).add (g.left ..), fun _ _ => (h.right ..).add (g.right ..)⟩

lemma Drip.const (a : s.Pair F) : s.Drip (fun _ => a) a :=
  ⟨fun _ _ => tendsto_const_nhds, fun _ _ => tendsto_const_nhds⟩

lemma Drip.eq (h : s.Drip x a) (g : s.Drip y b) (e : ∀ i, x i = y i) : a = b := by
  rw [funext e] at h
  exact Prod.ext (Cx.ext fun _ => funext fun _ => tendsto_nhds_unique (h.left ..) (g.left ..))
    (Cx.ext fun _ => funext fun _ => tendsto_nhds_unique (h.right ..) (g.right ..))

end

/-! ## The splitting graph -/

abbrev Trial := Bundle G × Bundle G × Bundle X

def trial (m n : ℕ) : Gauge Trial :=
  (pairIso G n).prod ((pairIso G m).prod (pairIso X m))

structure Splitting (m n : ℕ) (x : Trial) : Prop where
  inp : s.Cross s.stress n x.1
  out : s.Cross s.stress m x.2.1
  corr : s.Cross s.covector m x.2.2
  conserved : s.D.act (s.cl x.2.1) = 0
  eqn : s.cl x.1 = s.cl x.2.1 + s.B.act (s.cl x.2.2)

lemma Flow.splitting {x a} (h : Flow (trial m n) x a) (hm : 4 < m)
    (hx : ∀ i, s.Splitting m n (x i)) :
    s.Splitting m n a where
  inp := h.fst.cross fun i => (hx i).inp
  out := h.snd.fst.cross fun i => (hx i).out
  corr := h.snd.snd.cross fun i => (hx i).corr
  conserved := (h.snd.fst.div s hm).eq (.const 0) fun i => (hx i).conserved
  eqn := (h.fst.cl s).eq ((h.snd.fst.cl s).add (h.snd.snd.corr s hm)) fun i => (hx i).eqn

def graphGauge (m n : ℕ) := (trial m n).pullOn (s.Splitting m n) id
def sourceGauge (n : ℕ) := (pairIso G n).pullOn (s.Cross s.stress n) id

lemma source_ready : Ready (s.sourceGauge n) :=
  pairIso_ready.restrict _ Cross.zero (fun _ _ => Cross.add)
    (fun _ _ => Cross.smul _) (fun _ _ h => h.cross)

lemma graph_ready (hm : 4 < m) : Ready (s.graphGauge m n) := by
  have r : Ready (trial m n) := pairIso_ready.prod (pairIso_ready.prod pairIso_ready)
  refine r.restrict _ ?_ ?_ ?_ (fun _ _ h => h.splitting s hm)
  · exact ⟨.zero, .zero, .zero, by simp, by simp⟩
  · intro x y hx hy
    exact ⟨hx.inp.add hy.inp, hx.out.add hy.out, hx.corr.add hy.corr,
      by simp [hx.conserved, hy.conserved],
      by simp only [Prod.fst_add, Prod.snd_add, map_add, hx.eqn, hy.eqn]; rw [add_add_add_comm]⟩
  · intro c x hx
    exact ⟨hx.inp.smul _, hx.out.smul _, hx.corr.smul _,
      by simp [hx.conserved], by simp [hx.eqn, smul_add]⟩

lemma graph_hits [WardAPI] [LapAPI] [CovarianceAPI] [TwRunAPI] [LeaseAPI]
    (hm : 2000000 ≤ m) (hn : m+30000 < n) (hk : n ≤ s.k)
    (p) (hp : (s.sourceGauge n).mem p) :
    ∃ x, (s.graphGauge m n).mem x ∧ x.1 = p := by
  have h : s.Cross s.stress n p := hp.choose_spec.1
  obtain ⟨_,_,hq',hc',hd,e⟩ := s.split hm (by omega) (s.paired h hn)
  obtain ⟨q,hq,rfl⟩ := s.rep hq'
  obtain ⟨c,hc,rfl⟩ := s.rep hc'
  obtain ⟨r,hr⟩ : (trial m n).mem (p,q,c) :=
    mem_pair pairIso_ready.good (pairIso_ready.good.prod pairIso_ready.good) h.mem
      (mem_pair pairIso_ready.good pairIso_ready.good hq.mem hc.mem)
  exact ⟨(p,q,c), ⟨r, ⟨h,hq,hc,hd,e⟩, hr⟩, rfl⟩

lemma tiny [WardAPI] [LapAPI] [CovarianceAPI] [TwRunAPI] [LeaseAPI]
    (hm : 2000000 ≤ m) (hk : m+50000 ≤ s.k) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ p, s.Cross s.stress (m+50000) p →
      pairIso G (m+50000) p δ →
      ∃ q c, s.Cross s.stress m q ∧ s.Paired s.covector 1000000 c ∧
        s.D.act (s.cl q) = 0 ∧ s.cl p = s.cl q + s.B.act c ∧ pairIso G m q ε := by
  obtain ⟨δ,hδ,h⟩ := (s.graph_ready (m := m) (by omega)).lift s.source_ready
    (LinearMap.fst ..) (fun _ _ b => ⟨b.1.inp, b.2.1⟩) (s.graph_hits hm (by omega) hk) hε
  refine ⟨δ,hδ,fun p hp b => ?_⟩
  obtain ⟨⟨_,q,c⟩, ⟨sp,bs⟩, rfl⟩ := h p ⟨hp,b⟩
  exact ⟨q, s.cl c, sp.out, s.paired sp.corr (by omega), sp.conserved, sp.eqn, bs.2.1⟩

section
variable [WardAPI] [LapAPI] [CovarianceAPI] [GeometryAPI]
  [TwRunAPI] [LeaseAPI] [Extension.Stability] [SmoothAccelAPI]

lemma inbound (hm : 2000000 ≤ m) (hk : m+50000 < s.k)
    (hr : Reed s.i s.u s.P ⊤ s.k) (hw : Warp s.i s.e s.ξ s.r s.u s.v s.P s.k)
    (p : Bundle G) (hc : Charge s.r s.u s.v s.P s.z s.k p.1 p.2)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (x q : Bundle G),
      Discharge s.r s.u s.v s.P s.z m x.1 x.2 (p+q).1 (p+q).2 ∧
        s.Cross s.stress m q ∧ pairIso G m q ε := by
  obtain ⟨δ,hδ,sp⟩ := s.tiny hm hk.le hε
  obtain ⟨hp, hd⟩ := (s.charge_iff (by omega) p).mp hc
  have hi := s.fort.hallI
  obtain ⟨f, a, b, hf, e, ha, hb, hc', ba, bb⟩ :=
    SmoothAccelAPI.approximate s.pos s.unit hp.west hi.periodic
      (periodic_iso s.pos (hi.profile.of_le s.le) hi.periodic) hi.good hk hδ
  have hab : s.Cross s.stress (m+50000) (a,b) :=
    ⟨ha,hb,fun _ => (s.join_stress ..).mpr (hc' _)⟩
  obtain ⟨q,c,hq,hc,dq,eq,bq⟩ := sp _ hab ⟨ba,bb⟩
  have pp : s.Paired s.stress (m+10000) (s.cl p + s.cl (a,b)) :=
    (s.paired hp (by omega)).add (s.paired hab (by omega))
  have ee : s.liftWest (crop ki f) = (s.cl p + s.cl (a,b)).1 :=
    Cx.ext fun w => funext fun i => e w _ _ i.2
  obtain ⟨x, hx, ex⟩ := s.solve hr hw hm (by omega) pp hf ee
  rw [eq, ← add_assoc, ← map_add] at ex
  obtain ⟨u, hu, rfl⟩ := s.rep hx
  refine ⟨u, q, (s.discharge_iff (by omega) u _).mpr ⟨hu, ?_⟩, hq, bq⟩
  exact s.split_unique (by omega) (by rw [map_add, map_add, hd, dq, add_zero]) hc (hx.lower hm) ex

end

end Station

/-! ## Assemble -/

def station [BarrierAPI] {θ : Turf} {i e ξ r u v P ceiling} {k : ℕ} {z : ℂ}
    (hθ : θ.Valid) (hP : 1 ≤ P) (hf : Fort θ i e ξ r u v ceiling P)
    (hz : ‖z‖ = 1) (hk : 1000000 ≤ k) (ht : 200 * k ≤ 199 * θ.S)
    (hm : (↑(k+10000 : ℕ) : ℕ∞) ≤ ceiling) : Station :=
  ⟨θ, i, e, ξ, r, u, v, P, z, ceiling, k, hθ, zero_lt_one.trans_le hP, hz, hk, ht, hm, hf,
    hf.clear (le_trans (by exact_mod_cast show 1000000 ≤ k+10000 by omega) hm)⟩

lemma room {θ : Turf} (hθ : θ.Valid) : 100000000 ≤ θ.S := by upar at hθ.tower

def at88 [BarrierAPI] {θ : Turf} {i e ξ r u v P ceiling} {z : ℂ}
    (hθ : θ.Valid) (hP : 1 ≤ P) (hf : Fort θ i e ξ r u v ceiling P)
    (hk : (↑(θ.S*90/100 : ℕ) : ℕ∞) ≤ ceiling)
    (hz : ‖z‖ = 1) : Station :=
  have big := room hθ
  station (k := θ.S*88/100) hθ hP hf hz (by omega) (by omega)
    (le_trans (by exact_mod_cast show θ.S*88/100 + 10000 ≤ θ.S*90/100 by omega) hk)

public theorem comb [BarrierAPI] [WardAPI] [LapAPI] [LeaseAPI] [TwRunAPI]
    [Extension.Stability] [CovarianceAPI] [GeometryAPI] [SmoothAccelAPI] : CombAPI where
  gauge {θ _ _ _ _ _ _ _ _ _ _} hθ hP hf hk ha hb hc hv := by
    have big := room hθ
    have h : θ.S*76/100 + 50000 ≤ θ.S*88/100 := by omega
    exact (at88 hθ hP hf hk (z := 1) norm_one).gauge (m := θ.S*76/100) rfl (by omega) h ha hb hc hv
  outbound := by
    intro θ i e ξ r u v P k hθ hP hf hk hc
    have big := room hθ
    have hm : 14 < θ.S*76/100 := by omega
    have hl : θ.S*85/100 + 50000 ≤ θ.S*88/100 := by omega
    have ho {z : ℂ} (hz : ‖z‖ = 1) : (at88 hθ hP hf hk hz).Onto (θ.S*76/100) :=
      (at88 hθ hP hf hk hz).onto (n := θ.S*82/100) (by omega) (by omega)
        (by omega : θ.S*82/100 ≤ θ.S*85/100) hl hc
    constructor
    · intro z hz f h
      exact (at88 hθ hP hf hk hz).reed (ho hz) hm (h _ (le_refl _))
    · intro z hz y hy
      let s := at88 hθ hP hf hk hz
      obtain ⟨p,hp,ep⟩ := ho hz _ ((s.A_pair hy).lower (Nat.sub_le ..))
      obtain ⟨_,_,_,-,h⟩ := s.warp_witness hm hy hp ep
      exact ⟨_,_,_,h⟩
  inbound := by
    intro θ i e ξ r u v P k m n p q hθ hP hf hm hn ht hk hr hw hp hq z hz a b h ε hε
    let s := station hθ hP hf hz (by omega : 1000000 ≤ n) ht (le_trans
      (by exact_mod_cast show n+10000 ≤ 100000+n by omega) hk)
    obtain ⟨x,w,hx,hc,bw⟩ := s.inbound (by omega) (by omega : m+50000 < n)
      (hr.mono le_rfl hp) (hw.mono hq) (a,b) h hε
    exact ⟨_,_,_,_,hx,hc.west,hc.east,bw.1,bw.2⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Ha.Shuttle.comb

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Shuttle
