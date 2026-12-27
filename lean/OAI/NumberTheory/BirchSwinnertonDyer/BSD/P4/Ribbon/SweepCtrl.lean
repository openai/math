module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sweep
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Gaps

/-!
# Controlling the interval stars in a positive cube
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

namespace Ribbon

variable {α ι : Type} {J : Finset ι}
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

/-- Control of the activation thresholds. -/
abbrev ActivationGap (u : α → ℝ) (X : α → Corners J → Ribbon) : Prop :=
  Gaps u (fun i => X i (start J)) (fun i => X i (finish J))

namespace ActivationGap

variable {C : Context} {u : α → ℝ} {X : α → Corners J → Ribbon} {f : α → ι → ℝ}

lemma of_squeeze (h : ∀ i, Squeeze (X i) (f i)) : ActivationGap u X := by
  refine Gaps.of_subset fun i j hj => ?_
  rcases (((h i).fromStart (finish J)).mem j).mp hj with a | ⟨k,hk,rfl⟩
  · exact a
  · exact (h i).active _ hk

lemma activation (h : ActivationGap u X)
    (hc : Ctrl C u (fun i => X i (finish J))) :
    ExpLin u (fun i => activation (X i)) :=
  h.bonus hc

lemma dart_gap (h : ActivationGap u X) (hs : ∀ i, Sweep (X i) (f i)) (t : Triad J) :
    Gaps u (fun i => (dart (X i) (f i) t).X) (fun i => (dart (X i) (f i) t).Y) := by
  unfold ActivationGap at h
  unfold Gaps at h ⊢
  let m : FringeDiff (fun i => X i t.base) (fun i => X i t.endpt) →
      FringeDiff (fun i => X i (start J)) (fun i => X i (finish J)) :=
    fun j => ⟨j.1, by
      obtain ⟨_,ha,_,hb,_⟩ := (hs j.1.1).extra (t := t) j.2
      exact Finset.mem_sdiff.mpr ⟨hb,ha⟩⟩
  refine (h.comp m).congr ?_
  rintro ⟨⟨i,j⟩,he⟩
  obtain ⟨_,_,_,_,e⟩ := (hs i).extra (t := t) he
  change ((X i (finish J)).width j - ((X i (finish J)).star.spoke j).mass)⁻¹ =
    ((X i t.endpt).width j - ((X i t.endpt).star.spoke j).mass)⁻¹
  rw [e,(hs i).width t.endpt (finish J)]

lemma dart_ctrl (h : ActivationGap u X) (hs : ∀ i, Positive (X i) (f i))
    (hc : ∀ s, Ctrl C u (fun i => X i s)) (t : Triad J) :
    Dart.Ctrl C u (fun i => dart (X i) (f i) t) :=
  ⟨hc _, hc _, fun i => (hs i).valid (fun s => (hc s).valid i) t,
    h.dart_gap (fun i => (hs i).toSweep) t⟩

end ActivationGap

end Ribbon
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
