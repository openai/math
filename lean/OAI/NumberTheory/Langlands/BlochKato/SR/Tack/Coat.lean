module

public import OAI.NumberTheory.Langlands.BlochKato.EngineCore
public import OAI.NumberTheory.Langlands.BlochKato.SR.Tack.Fork
public import OAI.NumberTheory.Langlands.BlochKato.Script.Product
import OAI.NumberTheory.Langlands.BlochKato.LogWorks
import OAI.NumberTheory.Langlands.BlochKato.Script.Products
import OAI.NumberTheory.Langlands.BlochKato.Family.WorksBasic

/-!
# Lock improvement after extending to a spectator
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.SR.Tack

open Lab EN

variable {X : Geo finiteKit} {Y Z W : Lab finiteKit}
  (j : Tack Y Z W)

/-- Cost of locking to y. -/
def Loss (f : Concave (State X W)) (y : State X Z) (r : ℝ) : Prop :=
  ∀ x ∈ f.dom, j.lock y x ∈ f.dom ∧ f x ≤ f (j.lock y x) + r * dist x (j.lock y x)

lemma aug_loss {D : Family X} {T : Test X} (h : D.Works T) {y r}
    (s : (D Z).SlopeLe y r) (z : T.Refs Y) :
    j.Loss (D.aug T (T.push j.gate.symm (T.tens z 0))) y r := by
  intro x hx
  obtain ⟨t,rfl⟩ := push_surjective j.gate.symm x
  have ht := (h.law.push_mem _ _).mp hx
  obtain ⟨ha,hb,e⟩ := h.aug_split z 0 ht
  have hl := (h.adds.dom ..).mpr ⟨ha,s.mem⟩
  have d := j.dist_right_le (push j.gate.symm t) (j.lock y (push j.gate.symm t))
  rw [lock,j.project_merge] at d
  have eq : j.project (push j.gate.symm t) = split t := by simp [project]
  rw [eq] at d
  rw [lock,eq,merge]
  refine ⟨(h.law.push_mem ..).mpr hl,?_⟩
  rw [h.aug_push _ _ ht,h.aug_push _ _ hl,h.aug_tens _ _ ha s.mem,add_assoc]
  refine e.trans (add_le_add le_rfl ?_)
  rw [h.aug_nil]
  exact sub_le_iff_le_add'.mp ((s.le hb).trans (mul_le_mul_of_nonneg_left (by
    rw [dist_comm y]; exact d) s.nonneg))

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {R : Remote B X} {E : Engine B}

def patch (s : Script B.D Y) : Script B.D W :=
  Script.pull j.gate (s.product 0)

def patchRig (q : R.Refs Y) : R.Refs W :=
  R.push j.gate.symm (R.tens q 0)

@[instance_reducible] def coat (P : Plan R Y) : Plan R W where
  L := P.L
  rel := j.patch P.rel
  axis b k := j.patch (P.axis b k)
  rig := j.patchRig P.rig

@[instance_reducible] private def dress {P : Plan R Y} (L : P.Log) :
    (j.coat P).Log where
  rel := (L.rel.padRight Z).pull j.gate
  axis b k := ((L.axis b k).padRight Z).pull j.gate

theorem coat_loss {P : Plan E.remote Y} (h : E.Works) (v : P.Valid)
    (b : Bool) {y r} (s : ((E.free Z).side b).SlopeLe y r) :
    j.Loss ((E.obj (j.coat P)).side b) y r := by
  obtain ⟨L,hl⟩ := v.exists_log
  have w : (j.dress L).Good := {
    rel := (hl.rel.padRight Z).pull _
    axis b k := ((hl.axis b k).padRight Z).pull _
    relative := hl.relative
    axial := hl.axial
  }
  let T := L.test E b
  have g {X : Geo finiteKit} {t : Tone Y} (ht : t.Good) :
      (Tone.pull j.gate (t.product 0)).state X = j.merge (t.state X) 0 := by
    rw [Tone.state_pull _ _ (ht.product Tone.good_zero),Tone.state_product _ ht Tone.good_zero,
      Tone.state_zero]
    rfl
  have e : (j.dress L).refs E b = T.push j.gate.symm (T.tens (L.refs E b) 0) := by
    funext a
    rcases a with p|i|⟨k,i⟩
    · rfl
    · exact g (hl.rel.1.tone _)
    · exact g ((hl.axis _ _).1.tone _)
  rw [h.objective _ w,e]
  exact j.aug_loss (h.log_works L hl b) s _

end OAI.NumberTheory.Langlands.BlochKato.SR.Tack
