module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Slice
import OAI.NumberTheory.Langlands.EN.GeoBasic

/-!
# Remote rig under meter and frost cuts; slab-only plans
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Cal EN Lab Filter _root_.MeasureTheory
open scoped Topology

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n m : ℕ} {B : Movie K n m} {S : Roll K} {T : Screen B S} {a : T.R}

section

variable {X Y Z : Lab finiteKit} {G : Geo finiteKit}

theorem endSwap_tens (x : State G X) (y : State G Y) (z : State G Z) :
    push (endSwap ..) ((x ⊗ₑ y) ⊗ₑ z) = (x ⊗ₑ z) ⊗ₑ y := by
  rw [endSwap,push_trans,push_assoc,push_trans,push_prod,push_swap,push_refl,push_assoc_symm]

theorem assoc_silence (x : State G X) (Y Z : Lab finiteKit) :
    push (Gate.assoc X Y Z) ((x ⊗ₑ 0) ⊗ₑ 0) = x ⊗ₑ 0 := by
  rw [push_assoc,zero_tens_zero]

theorem repair_silence (x : State G X) (Y Z : Lab finiteKit) :
    push (Gate.assoc X Y Z).symm (x ⊗ₑ 0) = (x ⊗ₑ 0) ⊗ₑ 0 := by
  rw [← assoc_silence,push_symm_push]

end

namespace Render

variable (r : Render a) (i : T.I)

def rotated : Gate (r.full i).lab ((T.Y i).prod (r.pack i)).lab :=
  Gate.assoc (T.Y i).lab (T.wire i a.ι).lab (r.array i).lab

theorem rotated_rig : (r.E i).remote.push (r.rotated i) (r.plan i).rig =
    (r.E i).remote.tens (A' := (r.pack i).lab) (T.refs r.o i) 0 := by
  funext b p
  exact assoc_silence (T.refs r.o i b p) (T.wire i a.ι).lab (r.array i).lab

end Render

namespace Frost

variable {i : T.I} (F : Frost T a i) (r : Render a)

@[instance_reducible] def plan : Plan (r.E i).remote (F.slab r).lab where
  L := r.L
  rel := 0
  axis b k := B.C.axisInk S (T.k i) b r.A.p (F.starter r b k)
  rig := (r.E i).remote.tens (A' := (r.array i).lab)
    ((r.E i).remote.tens (A' := F.Q.lab) (T.refs r.o i) 0) 0

theorem cut_rig : (r.E i).remote.push (F.cut r) (r.plan i).rig =
    (r.E i).remote.tens (A' := F.A) (F.plan r).rig 0 := by
  funext b p
  have state (x : State ((r.E i).remote.H b p) (T.Y i).lab) :
      push (F.cut r) ((x ⊗ₑ (0 : State _ (T.wire i a.ι).lab)) ⊗ₑ (0 : State _ (r.array i).lab))
      = ((x ⊗ₑ (0 : State _ F.Q.lab)) ⊗ₑ (0 : State _ (r.array i).lab)) ⊗ₑ (0 : State _ F.A) := by
    rw [cut,push_trans,push_prod,push_trans,push_refl,push_prod,push_refl,push_zero,
      repair_silence,endSwap_tens]
  exact state (T.refs r.o i b p)


theorem plan_valid (h : r.A.Good) : (F.plan r).Valid where
  rel := .zero
  relOnly := by funext x y; simp [plan,Script.relOnly]
  axis b k := B.C.axisInk_valid S _ b _ _ h.good (fun g => (F.bell r h b k g).good)
  axisOnly _ _ := B.C.axisInk_axisOnly ..

theorem starter_axis (hp : r.A.p ∈ B.C.good) (b k z) :
    ((F.plan r).axis b k).axis b r.A.p z = F.starter r b k (T.mark i z) :=
  B.C.axisInk_axis S _ b _ _ hp z

theorem starter_away (b k) {p} (hp : p ≠ r.A.p) :
    ((F.plan r).axis b k).axis b p = 0 :=
  B.C.axisInk_axis_of_ne S _ b _ _ (.inr hp)

end Frost
end OAI.NumberTheory.Langlands.BlochKato.SR
