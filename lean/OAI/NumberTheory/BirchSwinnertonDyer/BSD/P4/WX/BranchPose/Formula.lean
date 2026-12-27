module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Remove
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.BranchPose.Fire
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Pose.Lays.Record
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.FullMotion
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Accessor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Marked

/-!
# Formula for branch removal on high sections and bands

In a window, with positions as in [Fire](Fire.lean), the global Wide
arrow for branch removal is always given by a solution through
the section zigzag of that file, at endpoints where the bill is
paid. This works for high sections themselves, and also for bands,
with both endpoints presented at actual full twists and equal marks.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open P2 SharedCat

open _root_.CategoryTheory CategoryTheory


namespace WX

variable {C : Context} {W : WX C}
variable {p q : W.Pose} {X Y : W.α → Ribbon} {b : W.α → Branch}
variable {hx : p.Lays X} {hy : q.Lays Y}

namespace BranchPose

variable (h : W.BranchPose hx hy b)

variable [Nonempty W.α] {a c : W.Cap}

/-- Formula on sections. -/
lemma onE (pay : a + h.cost ≤ c) :
    hx.records.OnE hy.records a c
      (fun i => Ribbon.remove C (X i) (Y i) (b i))
      (h.fired pay).hom := by
  rw [remove_eq]; exact h.onE_removal pay


variable (v : W.Plc) {k l k' l' : W.Depth}

/-- Formula on bands of equal length.
The formula uses a root mark as in `BranchPose.passR`. -/
lemma through_onR
    (pay : a + h.cost ≤ c)
    (ha : v.get a = -k) (hc : v.get c = -k')
    (len : l-k = l'-k') :
    ∃ f, (h.passR v pay len).zig.Through f ∧
      hx.records.OnR hy.records v l l' ha hc
        (fun i => (Ribbon.remove C (X i) (Y i) (b i)).localMap (v i)) f := by
  rw [remove_eq]; exact h.through_removal v pay ha hc len


/-- Lift the band map at arbitrary depths paying the bill at
both endpoints. -/
lemma exists_onB
    (start : k' ≤ k - v.get h.cost)
    (stop : l' ≤ l - v.get h.cost) :
    ∃ f, hx.records.OnB hy.records v k l k' l'
      (fun i => (Ribbon.remove C (X i) (Y i) (b i)).localMap (v i)) f := by
  obtain ⟨_,_,R⟩ := h.through_onR v le_rfl
    (v.get_single (-k)) (by simp [sub_eq_add_neg,add_comm] : _ = -(k-v.get h.cost))
    (by abel : l-k = l-v.get h.cost - (k-v.get h.cost))
  have T := hy.records.onB_tr v _ _ start stop
  exact ⟨_,(R.onB.comp T).congr (fun _ => Category.comp_id _) rfl⟩


end BranchPose
end WX

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
