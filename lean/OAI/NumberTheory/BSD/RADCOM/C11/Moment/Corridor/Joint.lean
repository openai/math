module
public import OAI.NumberTheory.BSD.RADCOM.C11.Moment.Corridor.StageFrame
public import OAI.NumberTheory.BSD.RADCOM.C11.Graded.MatrixChart
public import OAI.NumberTheory.BSD.RADCOM.C05.EI.Services
public import OAI.NumberTheory.BSD.RADCOM.C11.World.TestPD
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.SumEnergy
import OAI.NumberTheory.BSD.RADCOM.C11.Graded.GradeEI
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Calls
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.PDBound

/-!
# Joint limit shell

Sequences of graded frames with energy bounded at test 1. This gives
EI and energy bounds generally. Stable under sums.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.Moment
open Sheet Energy Filter
open scoped Topology

variable {B : Blocks} {v : Dims B} {u : Ultrafilter ℕ} [UPTheory]
  {C D : Sheet} [C.Length] [C.Complete] {F : (UP u (fun _ => C)).Map D}
  {r : Corridor F v}

namespace Stage.Frame
omit [UPTheory]
variable {s : Stage C v} (A B' : s.Frame)

abbrev cost := (A.lat.test 1).energy

theorem test_base (X : Form v) (hX : 0 ≤ X) : (A.lat.test X).EBase :=
  (A.valid.chart_law X hX).eBase_lat trivial

private theorem small {b : ℝ} (hb : A.cost ≤ (b : EReal)) : (A.lat.test 1).Small :=
  (hb.trans_lt (EReal.coe_lt_top _)).ne

private theorem feas {b : ℝ} (hb : A.cost ≤ (b : EReal)) :
    ((s.chart.test 1).D A).Feasible :=
  (A.valid.chart_law 1 zero_le_one).feasible_lat.mp
    (Deg.EFin.feasible ⟨A.test_base _ zero_le_one, A.small hb⟩)

theorem plus_cost {a b : ℝ} (ha : A.cost ≤ (a : EReal)) (hb : B'.cost ≤ (b : EReal)) :
    (A.plus B').cost ≤ ((a+b : ℝ) : EReal) := by
  rw [EReal.coe_add]
  exact le_trans ((A.valid.chart_law 1 zero_le_one).energy_plus
    (A.feas ha) (B'.feas hb)).le (add_le_add ha hb)

theorem ei [GradedEI.{1}] {X : Form v} (hX : X.PD) (hs : (A.lat.test X).Small) :
    A.lat.EI (A.gr.rk • s.e) := by
  rw [A.rk]
  apply Deg.ei_gradeFil A.chain _ A.filters (Deg.Same.refl _) hX hs
  rw [A.base]
  exact A.valid.raw_ei _

end Stage.Frame

namespace Corridor

structure Joint (r : Corridor F v) where
  A : ∀ i, (r.s i).Frame
  m : F.UPLink
  obj : D.Ob
  ends : m.Endpoints (fun i => (A i).gr) obj
  bdd : ∃ b : ℝ, ∀ᶠ i in u, (A i).cost ≤ (b : EReal)

def Joint.plus (a b : r.Joint) : r.Joint where
  A i := (a.A i).plus (b.A i)
  m := a.m.plus b.m
  obj := a.obj ⊞ b.obj
  ends := a.ends.plus b.ends
  bdd := by
    obtain ⟨x, hx⟩ := a.bdd
    obtain ⟨y, hy⟩ := b.bdd
    exact ⟨x+y, (hx.and hy).mono fun _ hi => Stage.Frame.plus_cost _ _ hi.1 hi.2⟩

def shell (r : Corridor F v) : Shell D where
  F := r.Joint
  Ok _ := True
  η := Joint.obj
  plus := Joint.plus
  ok_plus _ _ := trivial
  eta_plus _ _ := rfl

def links (r : Corridor F v) : r.shell.Links (fun i => (r.s i).shell) F :=
  fun (a : r.Joint) A m => A = a.A ∧ m = a.m

theorem Joint.links (a : r.Joint) : r.links a a.A a.m := ⟨rfl, rfl⟩

theorem linked (r : Corridor F v) : Shell.Linked r.links where
  ok _ := trivial
  ev _ := .of_forall fun _ => trivial
  src := by rintro a _ _ ⟨rfl, rfl⟩; exact (Joint.ends a).src
  tgt := by rintro a _ _ ⟨rfl, rfl⟩; exact (Joint.ends a).tgt
  exists_link {a} _ := ⟨_, _, Joint.links a⟩
  plus := by rintro _ _ _ _ _ _ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩

variable [D.Length] [F.PP] [F.LengthPreserving]

theorem Joint.tendsto_rk (a : r.Joint) :
    Tendsto (fun i => (a.A i).gr.rk) u (𝓝 a.obj.rk) :=
  a.ends.full.len

theorem Joint.eiNet [GradedEI.{1}] (a : r.Joint) (h : r.Valid) :
    Deg.EINet u (fun i => (a.A i).lat) (fun i => (a.A i).gr.rk • (r.s i).e)
      (a.obj.rk • r.e) := by
  have ht := a.tendsto_rk.smul h.e_lim
  obtain ⟨b, hb⟩ := a.bdd
  have he := hb.mono fun i hi => (a.A i).ei Form.pd_one ((a.A i).small hi)
  refine ⟨?_, he, ht⟩
  obtain ⟨c,hc⟩ := ((((ht.norm.mul_const (‖(1:Form v)‖^2)).const_add b).const_mul 2).sqrt.div_const
    1).isBoundedUnder_le
  rw [eventually_map] at hc
  refine ⟨c, ?_⟩
  filter_upwards [hb,he,hc] with i hcost hei hbound
  exact (Deg.Ineq.bound_of_pd hei.ineq hei.toEBase zero_lt_one (one_smul ℝ _).le hcost).mono hbound

theorem Joint.matrixNet [GradedEI.{1}] (a : r.Joint) (h : r.Valid) :
    Deg.MatrixNet u (fun i => (a.A i).D) (fun i => (a.A i).gr) where
  host := .of_forall fun _ _ hx => Stage.Frame.host _ hx
  eiNet := ⟨_, _, a.eiNet h⟩

structure Limit (r : Corridor F v) where
  c : Chart r.shell (Form v)
  h : r.Valid
  formLimit : c.FormLimit (fun i => (r.s i).chart) r.links

variable [D.Complete]

theorem Valid.limit [GradedEI.{1}] [Deg.MatrixLimitService.{0}] [FreeUl u]
    (h : r.Valid) : Nonempty r.Limit := by
  have ex (a : r.Joint) := (a.matrixNet h).exists_relax a.ends
  choose d hd using ex
  refine ⟨⟨⟨d⟩, h, ?_⟩⟩
  exact {
    toLinked := r.linked
    ok_of_reg := fun _ => trivial
    net := by rintro _ a _ ⟨rfl, rfl⟩; exact Joint.matrixNet a h
    relax := by rintro _ a _ ⟨rfl, rfl⟩; exact hd a }

namespace Limit
variable (w : r.Limit)

theorem total (a : r.Joint) : w.c.d a = 0 :=
  tendsto_nhds_unique (w.formLimit.tendsto_d a.links)
    (tendsto_const_nhds.congr (fun i => (a.A i).total.symm))

theorem relax {X : Form v} (hX : X.PD) :
    (w.c.test X).Relax (fun i => (r.s i).chart.test X) r.links :=
  w.formLimit.testPD tendsto_const_nhds hX (.of_forall fun i =>
    (w.h.stage i).chart_law X hX.nonneg)

theorem matrixLaw : w.c.MatrixLaw :=
  Chart.MatrixLaw.of_pd fun _ hX => (w.relax hX).law

theorem law (X : Form v) (hX : 0 ≤ X) : (w.c.test X).Law :=
  w.matrixLaw.test hX

end Limit
end Corridor
end OAI.NumberTheory.BSD.RADCOM.C11.Moment
