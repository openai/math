module

public import OAI.MathematicalPhysics.NewtonianGravity.Tide
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Compact.Newton
public import OAI.MathematicalPhysics.NewtonianGravity.Physics
public import OAI.MathematicalPhysics.NewtonianGravity.Three.TracksSpec
import OAI.MathematicalPhysics.NewtonianGravity.AnalyticAt.Analytic
import OAI.MathematicalPhysics.NewtonianGravity.FlowBasic
import OAI.MathematicalPhysics.NewtonianGravity.TidePass
import OAI.MathematicalPhysics.NewtonianGravity.RegSys.RegPass
import OAI.MathematicalPhysics.NewtonianGravity.Three.Form

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Compact

open Triple Two Final Filter
open scoped Topology FastNormed FastBox FastBoxCLM FastCoord
set_option maxSynthPendingDepth 3

variable {D : Dim}

/-! ## Setup -/

/-! ### Sections in the synthetic coupling -/

/-- Anchor to epoch: the comparison full lift. -/
def entry (I : D.Idx) (A : Anchor D.d) (a : D.Args) : D.Args :=
  (a.1, fullLift I A.push (epochPrim D.d) a)

/-- State at an anchor. -/
def anchored (I : D.Idx) (A : Anchor D.d) (a : D.Args) : D.TS :=
  epochPoint I A.cut (entry I A a)

namespace Shoot

open Newton ContinuousLinearMap

/-! ### Shooting arguments -/

/-- Energy, time (step correction), spinor, reduced coordinates, sticking,
in this order to simplify block inversion. -/
abbrev Step (D : Dim) := Block.Step (Spinor D.d) D.Z D.Stick

abbrev Vec (D : Dim) := Tape (Step D)

abbrev dt (x : Step D) : ℝ := x.1.1.1.2

/-- Embed the shifting components as an argument tangent. -/
def inc (D : Dim) : Step D →L[ℝ] D.Args :=
  LinearMap.toContinuousLinearMap {
    toFun v := ((0, 0, v.1.1.1.1), (v.2, v.1.1.2), v.1.2)
    map_add' _ _ :=
      Prod.ext (Prod.ext (add_zero _).symm (Prod.ext (add_zero _).symm rfl)) rfl
    map_smul' s _ :=
      Prod.ext (Prod.ext (smul_zero s).symm (Prod.ext (smul_zero s).symm rfl)) rfl
  }

/-- Shift arguments, definitionally keeping certain parameters fixed. -/
def shift (a : D.Args) (x : Step D) : D.Args :=
  ((a.1.1, a.1.w, a.1.e + x.1.1.1.1), a.2 + ((x.2, x.1.1.2), x.1.2))

theorem shift_eq (a : D.Args) (x : Step D) : shift a x = a + inc D x :=
  Prod.ext (Prod.ext (add_zero _).symm (Prod.ext (add_zero _).symm rfl)) rfl

theorem shift_zero (a : D.Args) : shift a 0 = a := by
  rw [shift_eq, map_zero, add_zero]

def along (a : D.Args) (v : Vec D) (j : ℕ) : D.Args :=
  shift a (prefixMap j v)

theorem along_start (a : D.Args) (v : Vec D) : along a v 0 = a := by
  rw [along, prefix_zero, shift_zero]

theorem along_succ (a : D.Args) (v : Vec D) (j : ℕ) :
    along a v (j + 1) = shift (along a v j) (v j) := by
  simp only [along, shift_eq, prefix_succ, map_add, add_assoc]

theorem along_zero (a : D.Args) (j : ℕ) : along a 0 j = a := by
  rw [along, map_zero, shift_zero]

/-- Reset field to zero for linearization. -/
def ref (a : D.Args) : D.Args :=
  ((0, a.1.2), a.2)

/-! ### Pointwise definitions -/

variable (I : D.Idx) (t : Track D.d)

/-- Comparison lift, including arguments. -/
def cmp (a : D.Args) : D.Args :=
  (a.1, fullLift I t.iso t.dst.prim a)

/-- Signed duration at the step, lifted to encounter units. -/
def dur (j : ℕ) (a : D.Args) : ℝ :=
  a.1.time I a.2.1.1 * t.steps.t j (a.loc I)

/-- Exterior time shift at boundary j, in triple units (accumulated duration
plus initial anchor adjustment). -/
def clock (j : ℕ) (a : D.Args) : ℝ :=
  t.src.push.clock (epochPrim D.d) (a.loc I) +
    ∑ i ∈ Finset.range j, t.steps.t i (a.loc I)

/-- Mesh state by lifting the track. -/
def reference (j : ℕ) (a : D.Args) : D.TS :=
  (a.1.internalMap I a.2.1 (t.steps.x j (a.loc I)),
    (a.1.advance I a.2.1 (clock I t j a) 0).1)

/-- Replace the two endpoints by genuine embeddings. -/
def mesh (j : ℕ) (a : D.Args) : D.TS :=
  if j = 0 then anchored I t.src a
  else if j = t.steps.count then anchored I t.dst (cmp I t a)
  else reference I t j a

theorem mesh_src (a : D.Args) : mesh I t 0 a = anchored I t.src a :=
  ite_eq_left rfl

theorem mesh_dst (a : D.Args) (h : 0 < t.steps.count) :
    mesh I t t.steps.count a = anchored I t.dst (cmp I t a) := by
  rw [mesh, ite_eq_right h.ne', ite_eq_left rfl]

/-- State after flowing from the mesh state, starting extra momentum at 0. -/
def finish (j : ℕ) (a : D.Args) (dt : ℝ) : Extended D :=
  (sys I a.1).flowOrd (dur I t j a + dt) (extend a.1 (mesh I t j a) 0)

/-- Minus extra momentum increment. -/
def fee (j : ℕ) (a : D.Args) (dt : ℝ) : ℝ := -(finish I t j a dt).2.2

/-- The shooting problem. -/
def prob : Problem D.Args (Step D) D.TS where
  count := t.steps.count
  step := inc D
  residual j a x := mesh I t (j + 1) (shift a x) - (finish I t j a (dt x)).1

/-- Solved increments. -/
def solve (a : D.Args) : Vec D := (prob I t).solve (ref a) a

def travel (a : D.Args) (v : Vec D) : ℝ :=
  ∑ j ∈ Finset.range t.steps.count, (dur I t j (along a v j) + dt (v j))

/-- True output args before comparison update. (The energy will match.) -/
def last (a : D.Args) : D.Args := along a (solve I t a) t.steps.count

def F (a : D.Args) : D.Box := (cmp I t (last I t a)).2

def G (a : D.Args) : ℝ :=
  ∑ j ∈ Finset.range t.steps.count,
    fee I t j (along a (solve I t a) j) (dt (solve I t a j))

/-- Slot realization, with harmonics normalized by the damping factors. -/
def realize : Realization D where
  F := F I t
  G := G I t
  h j p := Harmonic.damp j * t.steps.moment j p

/-! ### Predicates for regular shooting -/

/-- The mesh is within safe ranges, and in the comparison case (δ = 0)
it is the genuine isolated path. -/
structure Chart (cost : ℝ) (a : D.Args) : Prop where
  count : 0 < t.steps.count
  src : a ∈ (anchorCrossing I t.src).dom
  cmp_ok : LiftOK I t.iso t.src.prim t.dst.prim a
  dst : cmp I t a ∈ (anchorCrossing I t.dst).dom
  adv j (hj : j ≤ t.steps.count) : a.1.AdvanceOK I a.2.1 (clock I t j a)
  ana_mesh j (hj : j ≤ t.steps.count) : AnalyticAt ℝ (mesh I t j) a
  ana_dur j (hj : j < t.steps.count) : AnalyticAt ℝ (dur I t j) a
  isolated (h : a.1.delta = 0) j (hj : j ≤ t.steps.count) :
    mesh I t j a = reference I t j a
  step j (hj : j < t.steps.count) :
    Split.B.Pass a.1.w.mu (t.steps.t j (a.loc I))
      (t.steps.x j (a.loc I)) (t.steps.x (j + 1) (a.loc I))
  stick (hp : Slot.Phys a.1) :
    dist (D.sticking I (a.1.w.mass I) a.1.lam ((anchorCrossing I t.src).emb a))
      a.2.1.1 ≤ a.1.lam * cost

/-- Regular passage through a mesh step (and uniform cost if physical). -/
structure Shot (cost : ℝ) (a : D.Args) (j : ℕ) (τ : ℝ) : Prop where
  pass : (sys I a.1).PassOrd (extend a.1 (mesh I t j a) 0)
    (finish I t j a τ) (dur I t j a + τ)
  physical (hp : Slot.Phys a.1) :
    D.PaidPass I (a.1.w.mass I) a.1.lam cost
      (a.1.toPhysical I (mesh I t j a)) (a.1.toPhysical I (finish I t j a τ).1)
      (dur I t j a + τ)

/-- Regular shooting with a given trial tape. -/
structure Safe (cost : ℝ) (a : D.Args) (v : Vec D) : Prop where
  chart j (hj : j ≤ t.steps.count) : Chart I t cost (along a v j)
  shot j (hj : j < t.steps.count) : Shot I t cost (along a v j) j (dt (v j))

/-- Regular shooting at a zero-field reference point. -/
structure Nominal (cost : ℝ) (a : D.Args) : Prop where
  zero : a.1.1 = 0
  nhds : ∀ᶠ x in 𝓝 a, Safe I t cost x 0

/-- Hypothesis package giving regularity of the slot at a point (when
assumed as a germ). -/
structure Valid (cost radius rate : ℝ) (a : D.Args) : Prop where
  nominal : Nominal I t cost (ref a)
  analytic : AnalyticAt ℝ (solve I t) a
  solved : Solved ((prob I t).sweep (ref a) a) radius rate
  safe v (hv : ‖v‖ ≤ radius) : Safe I t cost a v
  sign :
    if t.forward then 0 < travel I t a (solve I t a)
    else travel I t a (solve I t a) < 0

end Shoot

/-! ## Synthetic section properties -/

section

variable {I : D.Idx} {A : Anchor D.d} {a : D.Args}

theorem entry_analytic (ha : a ∈ (anchorCrossing I A).dom) :
    AnalyticAt ℝ (entry I A) a :=
  (analyticAt_fst.prod ha.1.analytic :)

theorem anchored_analytic (ha : a ∈ (anchorCrossing I A).dom) :
    AnalyticAt ℝ (anchored I A) a :=
  ((epochOK_of_mem ha.2).nc.analyticAt.comp_of_eq (entry_analytic ha) rfl :)

theorem anchored_energy (H : EpochCut.API D.d)
    (ha : a ∈ (anchorCrossing I A).dom) (p : ℝ) :
    (sys I a.1).H (extend a.1 (anchored I A a) p) = a.1.e :=
  (energy_epoch H (epochOK_of_mem ha.2) p :)

theorem anchored_symmetry (ha : a ∈ (anchorCrossing I A).dom) (g : D.Symmetry) :
    anchored I A (g.vargs a) = g.ts (anchored I A a) := by
  have he : entry I A (g.vargs a) = g.vargs (entry I A a) :=
    Prod.ext rfl (ha.1.fullLift_symmetry g)
  rw [anchored, he]
  exact (epochPoint_symmetry (a := entry I A a) g (epochOK_of_mem ha.2).good A.cut :)

private theorem lift_sheet (I : D.Idx) (θ : D.Inputs) (B : Arr D.d) (t : Prim D.d)
    (s : Sheet D) :
    fullLift I B t (sheet θ s) = fullLift I B t (θ, s.2) := rfl

private theorem anchored_dx (ha : a ∈ (anchorCrossing I A).dom) (w : Sheet D) :
    fderiv ℝ (anchored I A) a (sheet 0 w) =
      fderiv ℝ (epochPoint I A.cut) (entry I A a)
        (sheet 0 (w.1, fderiv ℝ (fullLift I A.push (epochPrim D.d)) a (0, w.2))) := by
  have hs := dx_sheet a.1 (here a) w
  have hl := ((Dx.const (here a) w a.1).prodMk (Dx.id (here a) w).snd).via ha.1.analytic rfl
  have he : Dx (here a) w (fun z => entry I A (sheet a.1 z))
      (sheet 0 (w.1, fderiv ℝ (fullLift I A.push (epochPrim D.d)) a (0, w.2))) := by
    simp only [entry, lift_sheet]
    exact (hs.fst.prodMk hl :)
  exact (hs.via (anchored_analytic ha) rfl).eq.symm.trans
    (he.via (epochOK_of_mem ha.2).nc.analyticAt rfl).eq

/-- Form relation, allowing variation in δ. -/
theorem anchored_form (H : EpochCut.API D.d)
    (ha : a ∈ (anchorCrossing I A).dom) (u v : Sheet D)
    (h : a.1.lam = 0 → u.2.1.1 = 0 ∧ v.2.1.1 = 0) :
    stickForm _ _ a.1.lam
      (fderiv ℝ (anchored I A) a (sheet 0 u))
      (fderiv ℝ (anchored I A) a (sheet 0 v)) =
      fullForm I A.prim a u.2 v.2 := by
  rw [anchored_dx ha, anchored_dx ha]
  exact (epoch_form H (a := entry I A a) ha.2 _ _).trans
    (ha.1.preserves_apply u.2 v.2 h)

end

/-! ## Basic identities and regularity of a shot -/

namespace Shoot

open Newton

variable {I : D.Idx} {t : Track D.d} {a : D.Args} {cost : ℝ} {j : ℕ} {τ : ℝ}

/-- Regular flow from a mesh state with time correction τ. -/
def Flows (I : D.Idx) (t : Track D.d) (a : D.Args) (j : ℕ) (τ : ℝ) : Prop :=
  (sys I a.1).PassOrd (extend a.1 (mesh I t j a) 0)
    (finish I t j a τ) (dur I t j a + τ)

theorem Shot.flows (h : Shot I t cost a j τ) : Flows I t a j τ := h.pass

/-- Isolated internal dynamics, in encounter units. -/
def innerSys (I : D.Idx) (θ : D.Inputs) :=
  Split.B.reg (I.triple (θ.w.mass I)) D.d

namespace Chart

variable (h : Chart I t cost a)
include h

theorem good : a.1.Good I a.2.1 := h.cmp_ok.good

theorem analytic_cmp : AnalyticAt ℝ (cmp I t) a :=
  (analyticAt_fst.prod h.cmp_ok.analytic :)

theorem mass : (a.1.w.mass I).Pos := h.good.pos.mass_pos I

theorem tidal :
    I.Tidal (a.1.w.mass I) a.1.lam a.1.U (innerSys I a.1)
      (Split.B.writeQ (I.triple (a.1.w.mass I))) (sys I a.1) :=
  I.tidal .B h.mass _ _

theorem finish_inner (hf : Flows I t a j τ) (hd : a.1.delta = 0) :
    (innerSys I a.1).PassOrd (mesh I t j a).1
      (finish I t j a τ).1.1 (dur I t j a + τ) :=
  (h.tidal.inner hf (.inl hd) :)

theorem finish_outer (hf : Flows I t a j τ) (hd : a.1.delta = 0) :
    a.1.lam * (dur I t j a + τ) ∈ (a.1.exterior I).times (mesh I t j a).2 ∧
    (a.1.exterior I).flow (a.1.lam * (dur I t j a + τ)) (mesh I t j a).2 =
      (finish I t j a τ).1.2 :=
  (h.tidal.outer hf (.inl hd) :)

theorem step_inner (hj : j < t.steps.count) (hd : a.1.delta = 0) :
    (innerSys I a.1).PassOrd (mesh I t j a).1 (mesh I t (j + 1) a).1 (dur I t j a) := by
  rw [h.isolated hd _ hj.le, h.isolated hd _ hj]
  exact (h.good.pass_internal .B (h.step _ hj) :)

private theorem mesh_outer (hj : j ≤ t.steps.count) (hd : a.1.delta = 0) :
    (mesh I t j a).2 =
      (a.1.exterior I).flow (a.1.lam * a.1.time I a.2.1.1 * clock I t j a) a.2.1.1 := by
  rw [h.isolated hd _ hj]
  rfl

theorem mesh_zero (hj : j ≤ t.steps.count) (hd : a.1.delta = 0) (hl : a.1.lam = 0) :
    (mesh I t j a).2 = a.2.1.1 := by
  rw [h.mesh_outer hj hd, hl, zero_mul, zero_mul, VF.flow_zero]

/-- Without perturbation, flowing to the next mesh boundary solves
the shooting equation. -/
theorem finish_mesh (hj : j < t.steps.count) (hf : Flows I t a j 0)
    (hd : a.1.delta = 0) :
    (finish I t j a 0).1 = mesh I t (j + 1) a := by
  apply Prod.ext
  · have he := h.finish_inner hf hd
    rw [add_zero] at he
    exact he.unique (h.step_inner hj hd) h.tidal.base
  · have he := h.finish_outer hf hd
    rw [add_zero, h.mesh_outer hj.le hd] at he
    have ho := ((a.1.exterior I).flow_add_pair (h.adv _ hj.le).times he.1).2.trans he.2
    rw [← ho, h.mesh_outer hj hd]
    apply congrArg (fun r => (a.1.exterior I).flow r a.2.1.1)
    rw [clock, clock, Finset.sum_range_succ, ← add_assoc, dur, ← mul_assoc, add_comm, ← mul_add]

theorem residual_zero (hj : j < t.steps.count) (hf : Flows I t a j 0)
    (hd : a.1.delta = 0) :
    (prob I t).residual j a 0 = 0 := by
  change mesh I t (j + 1) (shift a 0) - (finish I t j a 0).1 = _
  rw [shift_zero, h.finish_mesh hj hf hd, sub_self]

theorem regular (hj : j < t.steps.count) (hf : Flows I t a j τ) :
    AnalyticAt ℝ (fun p : D.Args × ℝ => finish I t j p.1 p.2) (a, τ) ∧
    ∀ᶠ p in 𝓝 (a, τ), Flows I t p.1 j p.2 := by
  let q := parameters I a.1
  have ha : q.1.Pos := h.mass
  have hp : (I.tideFamily .B D.d q).PassOrd (extend a.1 (mesh I t j a) 0)
      (finish I t j a τ) (dur I t j a + τ) := hf
  have H := I.tide_familyOn .B D.d
  have x := analyticAt_fst (𝕜 := ℝ) (p := (a, τ))
  have hq := (parameters_nc I h.good.pos).analyticAt.comp_of_eq (AnalyticAt.ngFst x) rfl
  have hd := ((h.ana_dur j hj).comp_of_eq x rfl).add analyticAt_snd
  have hs := ((h.ana_mesh j hj.le).comp_of_eq x rfl).prod
    ((AnalyticAt.ngSnd (AnalyticAt.ngSnd (AnalyticAt.ngFst (AnalyticAt.ngFst x)))).prod
      (analyticAt_const (v := (0 : ℝ))))
  have hz := hq.prod (hd.prod hs)
  have hi := (H.analyticAt_flowOrd (a := q) ha hp).comp_of_eq hz rfl
  exact ⟨hi, (hz.continuousAt.eventually (H.eventually_passOrd (a := q) ha hp) :)⟩

end Chart

theorem Safe.start {v} (h : Safe I t cost a v) : Chart I t cost a := by
  have h' := h.chart 0 (Nat.zero_le _)
  rwa [along_start] at h'

theorem Safe.flows_zero (h : Safe I t cost a 0) (hj : j < t.steps.count) :
    Flows I t a j 0 := by
  have h' := (h.shot j hj).flows
  rw [along_zero] at h'
  exact h'

theorem analytic_shift (D : Dim) (a : D.Args) (x : Step D) :
    AnalyticAt ℝ (Function.uncurry shift) (a, x) := by
  have e : Function.uncurry shift = (fun z : D.Args × Step D => z.1 + inc D z.2) :=
    funext fun _ => shift_eq ..
  rw [e]
  exact analyticAt_fst.add (AnalyticAt.ngClm analyticAt_snd _)

theorem tendsto_shift (a : D.Args) : Tendsto (shift a) (𝓝 0) (𝓝 a) := by
  have h := leaf_analytic (analytic_shift D a 0)
  have h' : Tendsto (shift a) (𝓝 0) (𝓝 (shift a 0)) := h.continuousAt
  rwa [shift_zero] at h'

namespace Nominal

variable (h : Nominal I t cost a)
include h

theorem safe : Safe I t cost a 0 := h.nhds.self_of_nhds

theorem chart : Chart I t cost a := h.safe.start

theorem lam : a.1.lam = 0 := congrArg Prod.fst h.zero

theorem delta : a.1.delta = 0 := congrArg (fun z => z.2.2) h.zero

theorem nearby : ∀ᶠ x in 𝓝 0, Safe I t cost (shift a x) 0 :=
  (tendsto_shift a).eventually h.nhds

theorem flows (hj : j < t.steps.count) : Flows I t a j 0 := h.safe.flows_zero hj

theorem regular (hj : j < t.steps.count) :
    AnalyticAt ℝ (fun p : D.Args × ℝ => finish I t j p.1 p.2) (a, 0) ∧
    ∀ᶠ p in 𝓝 (a, 0), Flows I t p.1 j p.2 :=
  h.chart.regular hj (h.flows hj)

theorem analytic_residual (hj : j < t.steps.count) :
    AnalyticAt ℝ (Function.uncurry ((prob I t).residual j)) (a, 0) := by
  have x := analyticAt_snd (𝕜 := ℝ) (p := (a, (0 : Step D)))
  have ht := analyticAt_fst.prod (AnalyticAt.ngSnd
    (AnalyticAt.ngFst (AnalyticAt.ngFst (AnalyticAt.ngFst x))))
  have hf := (h.regular hj).1.comp_of_eq ht rfl
  have hm := (h.chart.ana_mesh _ hj).comp_of_eq (analytic_shift D a 0) (shift_zero a)
  exact (hm.sub (AnalyticAt.ngFst hf) :)

theorem shifted (hj : j < t.steps.count) :
    ∀ᶠ x in 𝓝 0, (prob I t).residual j (a + (prob I t).step x) 0 = 0 := by
  refine h.nearby.mono fun x hx => ?_
  have he := hx.start.residual_zero hj (hx.flows_zero hj) h.delta
  have es : shift a x = a + (prob I t).step x := shift_eq a x
  rw [← es]
  exact he

end Nominal
end Shoot
end OAI.MathematicalPhysics.NewtonianGravity.Three.Compact
