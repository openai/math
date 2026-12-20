module
public import OAI.NumberTheory.BSD.C11.G.Start
public import OAI.NumberTheory.BSD.C05.Energy.Grad.API
import OAI.NumberTheory.BSD.C05.Energy.Grad.Transport
import OAI.NumberTheory.BSD.C05.Energy.Limit.Tail
import OAI.NumberTheory.BSD.Prob.Energy.Area
import OAI.NumberTheory.BSD.C11.G.Anchor
import OAI.NumberTheory.BSD.C11.G.VectorGrades
import OAI.NumberTheory.BSD.C11.G.PairEnergy
import OAI.NumberTheory.BSD.C11.GradeColumn.Binary

/-! # Building a Trial at one stage -/

noncomputable section
namespace OAI.NumberTheory.BSD.C11.G
open HeckeWeil.AR Paints ShaFiniteness Stage Obj Plane

variable {β : Set.Ioc (0 : ℝ) 1} {C : Stage} [C.Full] {I : Type} {W V H X : C.Obj}

section
variable [PartialOrder I] [Fintype I]

variable {m : Mural I W V} {D : PlaneDegree β W.Cut} {E : PlaneDegree β V.Cut}

open MeasureTheory Set in
lemma Receipt.finite {L M : Type*} [RankLat L] [RankLat M] {d : Degree L} {e : Degree M}
    {u v : M} {k K}
    (r : Receipt d e u v k K) (f : d.Finite) : e.Finite := by
  have h : d.HasTail := Degree.finite_iff_area.mp f
  rw [Degree.finite_iff_area, ← Ioc_union_Ioi_eq_Ioi (r.nn.trans r.le)]
  refine (e.integrable_tailPart 0 K).union
    ((h.int K).mono' e.continuous_tailDensity.aestronglyMeasurable ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_of_nonneg (e.tailDensity_nonneg t)]
  exact add_le_add (r.call (le_of_lt ht)) (r.put (le_of_lt ht))

lemma lift [GradeTheory] {e : (twoInk β).Euler} {flip : Bool}
    (ei : D.EI e) (h : Grades D E m) (f : (E.pp (A flip)).Finite) : E.EI e := by
  obtain ⟨r,b⟩ := graded_embed (D := D) (E := E) (m := m) (fun _ hx => by
    rw [D.view_eq_pp,E.view_eq_pp]
    exact h _ (hx ()))
  exact b.ei_iff.mpr (ei.graded (b.usable_iff.mp ⟨_,sw_pd β (A_pd flip),f⟩))

lemma has_grades (h : ∀ S, 0 ≤ S → m.net.Flat (D.pp S)) :
    ∃ E, Grades D E m := by
  obtain ⟨E,he⟩ := exists_grades (m := m) (D := D) (fun _ hS => by
    rw [D.view_eq_pp]; exact h _ (hS ()))
  exact ⟨E,fun _ hS => by rw [MatrixDegree.pp, MatrixDegree.pp]; exact he _ (sw_nonneg β hS)⟩

lemma Grades.dm_top (g : Grades D E m) : E.dm ⊤ = D.dm ⊤ := by
  refine Plane.eq_iff.mpr fun S hS => ?_
  rw [← E.d_pp hS, ← D.d_pp hS]
  simpa using (g S hS).d_top

lemma Grades.reg (g : Grades D E m) {U} (h : D.reg U) : E.reg (m.linear U) := by
  rw [← E.reg_pp 0]
  exact (g 0 le_rfl).reg_linear (by rw [D.reg_pp]; exact h)

lemma Grades.le (g : Grades D E m) {U} (h : D.reg U) : D.dm U ≤ E.dm (m.linear U) := by
  refine Plane.le_iff.mpr fun S hS => ?_
  rw [← D.d_pp hS, ← E.d_pp hS]
  exact (g S hS).d_le_linear (by rw [D.reg_pp]; exact h)

open GradeColumn in
lemma Pairing.mk_prod {n : Mural I H X} {mid : PlaneDegree β H.Cut}
    {F : PlaneDegree β (W ×ₒ H).Cut} {G : PlaneDegree β X.Cut}
    (p : Pairing D mid F) (h : Grades D E m) (g : Grades mid G n) :
    ∃ J, Grades F J (m.prod n) ∧ Pairing E G J := by
  have b (S) (hS : 0 ≤ S) : Bipair (D.pp S) (mid.pp S) (F.pp S) := (p.pp hS).prod
  obtain ⟨J,j⟩ := has_grades (m := m.prod n) fun S hS =>
    (b _ hS).flat_prod (h _ hS).flat (g _ hS).flat
  refine ⟨J,j,Pairing.mk' fun x => ?_⟩
  have z := Plane.outer_nonneg x
  exact ⟨(b _ z).grades (h _ z) (g _ z) (j _ z)⟩

namespace Start
variable {p : Platform β V} {flip : Bool} (s : Start flip p m)

def linear : Start flip p m.toLinear where
  __ := s
  grade S hS := by
    have h := (s.grade _ hS).linearize Net.order Net.order_mono
    -- definitionally zero composed
    exact h
  mark i j := (m.linear_toLinear _).trans (s.mark i j)
  cross i j := (s.cross i j).linearize Net.order Net.order_mono

lemma pattern (n : Mural I p.H X) :
    Pattern p.mark p.cross X.vol (fun i j => (m.prod n).linear (s.P.graph i j)) where
  pos i := by
    have h := (m.prod n).linear_mono (s.P.pattern.pos i)
    rwa [Mural.linear_prod, Mural.linear_top, s.mark] at h
  neg i := by
    have h := (m.prod n).linear_mono (s.P.pattern.neg i)
    rwa [Mural.linear_prod, Mural.linear_bot, s.mark] at h
  length i j := by
    rw [Mural.len_linear, s.P.pattern.length, ← s.mark, Mural.len_linear, n.vol_eq]
  map i j :=
    (((s.cross i j).prodMap (.refl n)).map_linear _).trans
      ((m.prod n).linear_mono (s.P.pattern.map i j))

lemma anchor : Anchor (s.P.graph true false) where
  single := by
    refine le_bot_iff.mp fun y hy => ?_
    exact (s.P.q true false).cover.unique hy ((s.P.graph true false).zero_mem)
  onto := by
    apply top_unique
    intro y _
    obtain ⟨w,hw⟩ := (s.P.q true false).cover.hit y
    exact Hom.mem_map.mpr ⟨(w,y),hw,rfl⟩

end Start
end

namespace Start
variable [LinearOrder I] [Fintype I]
variable {m : Mural I W V} {p : Platform β V} {flip : Bool} (s : Start flip p m)
variable {k K : ℝ}

lemma stall (hk : 0 ≤ k) (lt : k < K) :
    ∃ c, Stalled (s.mid.pp (A flip)) k K (s.anchor.net m) c := by
  refine exists_stalled (by rw [s.pre]; exact s.attains) (fun t => ?_) hk lt
  rw [MatrixDegree.reg_pp]
  have r := (s.grade 0 le_rfl).flat.reg t
  have hr : (s.old.pp 0).reg (s.P.graph true false) := by rw [s.old.reg_pp]; exact s.reg _ _
  rw [← s.mid.reg_pp 0]
  change (s.mid.pp 0).reg (lead _ _)
  exact (s.pair.zero.split_left ((s.old.pp 0).reg_inf hr
    (s.pair.zero.reg r (s.mid.pp 0).reg_top))).2.1

lemma has_grade {n : Mural I p.H X}
    (st : Stalled (s.mid.pp (A flip)) k K (s.anchor.net m) n.net) :
    ∃ G, Grades s.mid G n := by
  apply has_grades
  intro S _
  refine Net.flat_of_linear _ _ fun t => ?_
  rw [s.mid.reg_pp, ← s.mid.reg_pp (A flip)]
  exact st.reg t

lemma has_trial [GradeTheory] (n : Mural I p.H X)
    (st : Stalled (s.mid.pp (A flip)) k K (s.anchor.net m) n.net) :
    Nonempty (Trial flip p k K) := by
  obtain ⟨G,g⟩ := s.has_grade st
  obtain ⟨J,j,pair⟩ := s.pair.mk_prod s.grade g
  have a := (A_pd flip).nonneg
  have r := receipt s.anchor st (g _ a)
  have f := r.finite (by
    rw [MatrixDegree.pp]
    exact s.mid_ei.finite (sw_nonneg _ a))
  rw [s.pre] at r
  exact ⟨{
    X, E := G, F := J, vol := n.vol_eq.symm, pair
    ei := lift s.mid_ei g f
    mixed := lift s.old_ei j ((pair.pp a).finite s.fin f)
    zero := g.dm_top.trans s.zero
    L := fun i l => (m.prod n).linear (s.P.graph i l)
    pattern := s.pattern n
    reg := fun i l => j.reg (s.reg i l)
    good := fun i l => (s.good i l).trans (j.le (s.reg i l))
    receipt := r
  }⟩

include s in
lemma ready [GradeTheory] : p.Ready flip := by
  intro _ _ hk lt
  obtain ⟨c,hc⟩ := s.stall hk lt
  exact s.has_trial c.mural hc

end Start

public theorem trialStepProof [GradeTheory] : TrialStep where
  ready s := s.linear.ready

end OAI.NumberTheory.BSD.C11.G
