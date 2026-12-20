module

public import OAI.NumberTheory.BSD.C11.A.Bridge.Full
import OAI.NumberTheory.BSD.Prob.Degree.Law
public import OAI.NumberTheory.BSD.C05.Energy.Grad.Degree
public import OAI.NumberTheory.BSD.Prob.Degree.RegularUSC

/-!
# Laws on graded systems

Preservation of regular upper semicontinuity and law formulas. Used
for variance bounds.
-/

public section
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Filter Topology

namespace OAI.NumberTheory.BSD.Degree

variable {ι : Type*} [Fintype ι] {M : ι → Type*} [∀ i, RankLat (M i)]
variable {L L' : Type*} [RankLat L] [RankLat L']
variable {d : ∀ i, Degree (M i)} {D : Degree L} {E : Degree L'} {g : Grading L}

lemma regularUSC_pi (h : ∀ i, (d i).RegularUSC) : (pi d).RegularUSC := by
  classical
  let reg : Set (LatPi M) := {x | (pi d).reg x}
  have one (i) : UpperSemicontinuousOn (fun x => (d i).d (x i)) reg :=
    (h i).usc.comp (WProd.uniformContinuous_apply i).continuous.continuousOn
      (fun _ hx => hx i)
  have all (s : Finset ι) :
      UpperSemicontinuousOn (fun x => ∑ i ∈ s, (d i).d (x i)) reg := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact continuousOn_const.upperSemicontinuousOn
    | insert j s hj ih =>
      simp only [Finset.sum_insert hj]
      exact (one j).add ih
  exact RegularUSC.of_eqOn (all Finset.univ) fun _ hx => d_pi d hx

lemma RegularUSC.cell (h : D.RegularUSC) (hg : D.GradingRegular g) (i) :
    (D.cell hg i).RegularUSC :=
  h.interval (hg i).1 (hg i).2

lemma RegularUSC.graded (h : D.RegularUSC) (hg : D.GradingRegular g) :
    (D.graded hg).RegularUSC :=
  regularUSC_pi (h.cell hg)

lemma RegularUSC.center (h : D.RegularUSC) : D.center.RegularUSC := h.shift _

lemma FullEmbedding.regularUSC_iff {f : L → L'} (h : D.FullEmbedding E f) :
    E.RegularUSC ↔ D.RegularUSC := by
  constructor
  · intro hE
    apply RegularUSC.of_eqOn (hE.usc.comp h.isometry.continuous.continuousOn
      (show Set.MapsTo f {x | D.reg x} {y | E.reg y} from fun _ hx => (h.reg _).mpr hx))
    exact fun x _ => (h.d x).symm
  · intro hD y hy b hb
    obtain ⟨x,rfl⟩ := h.surj hy
    obtain ⟨ε,hε,hb'⟩ := Metric.mem_nhdsWithin_iff.mp
      (hD x ((h.reg _).mp hy) b ((h.d x).symm.trans_lt hb))
    refine Metric.mem_nhdsWithin_iff.mpr ⟨ε,hε,?_⟩
    rintro y' ⟨hy',hy'r⟩
    obtain ⟨x',rfl⟩ := h.surj hy'r
    rw [Metric.mem_ball, h.isometry.dist_eq] at hy'
    exact (h.d x').trans_lt (hb' ⟨hy',(h.reg _).mp hy'r⟩)

lemma law_pi (h : ∀ i, (d i).RegularUSC) :
    (pi d).law = ∑ i, (d i).law := by
  refine law_eq_of_call (funext fun s => ?_)
  rw [Law.call_sum, call_pi]
  exact Finset.sum_congr rfl fun i _ => congrFun (h i).call_law s

lemma law_cell (D : Degree L) (hg : D.GradingRegular g) (i : g.I) :
    (D.cell hg i).law = D.lawBetween (g.lo i) (g.hi i) :=
  D.law_interval (hg i).1 (hg i).2

lemma RegularUSC.law_graded (h : D.RegularUSC) (hg : D.GradingRegular g) :
    (D.graded hg).law = ∑ i, D.lawBetween (g.lo i) (g.hi i) := by
  rw [Degree.graded, law_pi (h.cell hg)]
  simp only [D.law_cell]

lemma Closed.law_graded (h : D.Closed) (hg : D.GradingRegular g) :
    (D.graded hg).law = ∑ i, D.lawBetween (g.lo i) (g.hi i) :=
  h.regularUSC.law_graded hg

end OAI.NumberTheory.BSD.Degree
