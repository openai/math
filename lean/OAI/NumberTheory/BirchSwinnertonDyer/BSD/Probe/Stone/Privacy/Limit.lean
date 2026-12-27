module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Stone.Privacy.Group
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Stone.Channel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Stone.Finite
import Mathlib.Topology.Separation.Profinite

/-! Limits in the lattice of privacy fields. -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

noncomputable section

namespace BSD.Probe.Stone.Privacy

universe u

variable {P : Probe.{u}} {B : P.Stone} {U : P.C}
variable {q : B.Privacy}

public theorem agree.eq_quiet {u v : B.X U} (h : q.agree u v) (hq : P.k.quiet U) :
    u = v := by
  classical
  by_contra hn
  obtain ⟨s,hs,hu,hv⟩ := exists_isClopen_of_totally_separated hn
  have e := q.read_quiet hq (.ofIsClopen hs) u v h
  simp [LocallyConstant.ofIsClopen,hu] at e
  exact hv e

section

variable {ι : Sort*} [Nonempty ι] (S : ι → B.Privacy)

def family : B.Channel where
  rel u v := ∀ i, (S i).agree u v
  fwd a _ _ h i := (h i).fwd a
  eq_quiet hq _ _ h := (h (Classical.choice ‹_›)).eq_quiet hq

variable {S} {A : Type*}

theorem of_respects (h : Directed (· ≤ ·) S) {x : B.L U A}
    (hx : (family S).respects x) : ∃ i, (S i).read x := by
  classical
  let G := {g : B.L U Bool // ∃ i, (S i).read g}
  obtain ⟨s,hs⟩ := finite_depends (fun g : G => g.val) x
    (fun u v e => hx u v fun i g hg => e ⟨g,i,bit_iff.mp hg⟩)
  have joint (t : Finset G) : ∃ i, ∀ g ∈ t, (S i).read g.val := by
    induction t using Finset.induction with
    | empty => exact ⟨Classical.choice ‹_›, by simp⟩
    | @insert g _ _ ih =>
      obtain ⟨i,hi⟩ := ih
      obtain ⟨j,hj⟩ := g.property
      obtain ⟨k,p,q⟩ := h i j
      refine ⟨k,fun f hf => ?_⟩
      rcases Finset.mem_insert.mp hf with rfl | hf
      · exact hj.mono q
      · exact (hi f hf).mono p
  obtain ⟨i,hi⟩ := joint s
  exact ⟨i,fun u v e => hs u v (fun g hg => hi g hg u v e)⟩

public theorem read_iSup (h : Directed (· ≤ ·) S) {x : B.L U A} :
    (⨆ i, S i).read x ↔ Loc (fun a => ∃ i, (S i).read (B.pull a x)) := by
  constructor
  · intro hx
    have le : (⨆ i, S i) ≤ (family S).privacy :=
      iSup_le fun i => le_iff.mpr fun _ _ hx =>
        Channel.respects.read (fun u v huv => hx u v (huv i))
    exact (((family S).read_iff x).mp (hx.mono le)).mono fun _ => of_respects h
  · intro hl
    apply read_local
    exact hl.mono fun _ ⟨i,hi⟩ => hi.mono (le_iSup S i)

public theorem group_iSup {M : Type u} [AddCommGroup M] (h : Directed (· ≤ ·) S) :
    (⨆ i, S i).group q M = ⨆ i, (S i).group q M := by
  refine le_antisymm ?_ (iSup_le fun i => group_mono (le_iSup S i))
  rw [← Subobject.part_le_iff]
  apply group_part_le
  intro U x hx
  apply RAb.Part.of_loc
  apply ((read_iSup h).mp hx).mono
  rintro V a ⟨i,hi⟩
  rw [res_cls]
  exact Subobject.part_mono (le_iSup _ i) (q.cls_group hi)

public theorem info_iSup (h : Directed (· ≤ ·) S) :
    (⨆ i, S i).info q A = ⨆ i, (S i).info q A := by
  refine le_antisymm ?_ (iSup_le fun i => info_mono q (le_iSup S i) A)
  apply info_le
  intro U x hx
  apply price_le_local
  exact ((read_iSup h).mp hx).mono fun _ ⟨i,hi⟩ =>
    le_iSup_of_le i (price_le_info _ _ hi)

end
end BSD.Probe.Stone.Privacy

end
end OAI.NumberTheory.BirchSwinnertonDyer
