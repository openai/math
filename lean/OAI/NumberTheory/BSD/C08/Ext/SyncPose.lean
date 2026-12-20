module

public import OAI.NumberTheory.BSD.C08.Ext.Shadow
public import OAI.NumberTheory.BSD.C08.Ext.SyncProd
public import OAI.NumberTheory.BSD.C08.Pose.Seg
import OAI.NumberTheory.BSD.C08.Pose.Law
import OAI.NumberTheory.BSD.Cat.Neutral.Semistable

/-!
# More on synchronized poses

Segmentation, scaling of slope laws.

At the identity we can make a clear approximation to the pose by
approximating both endpoints; clamp the lower one below the upper.
-/

public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj Filter Topology OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.Deck
open AC Bundle.Pose

variable {G : PhaseGroup} {D : Deck G}
variable {I : Type} {u : Ultrafilter I} {r : BareRate u} {f : Facet}
variable {B : I → D.A.Bundle} {X : I → f.Param G → D.A.Bundle}
variable {P : ∀ i z, (B i).Pose (X i z)}
variable {U V : ∀ i z, (X i z).Cut}

/-! ## Poses from endpoints, and induced poses of sub and quotient -/

theorem Sync.seg {L H} (l : D.Sync r f B L) (h : D.Sync r f B H)
    (hle : ∀ i z, L i z ≤ H i z) :
    D.SyncPose r f (fun i z =>
      (B i).seg (L i z) (H i z) (l.good ..) (h.good ..) (hle i z)) where
  lo := l.congr fun _ _ => (Bundle.seg_lo ..).symm
  hi := h.congr fun _ _ => (Bundle.seg_hi ..).symm

theorem SyncPose.sub (hp : D.SyncPose r f P) (h : D.SyncPre r f P U) :
    D.SyncPose r f (fun i z => (P i z).sub (U i z) (h.good i z)) where
  lo := hp.lo.congr fun _ _ => (Bundle.Pose.sub_lo ..).symm
  hi := h.sync.congr fun _ _ => (Bundle.Pose.sub_hi ..).symm

theorem SyncPose.quot (hp : D.SyncPose r f P) (h : D.SyncPre r f P U) :
    D.SyncPose r f (fun i z => (P i z).quot (U i z) (h.good i z)) where
  lo := h.sync.congr fun _ _ => (Bundle.Pose.quot_lo ..).symm
  hi := hp.hi.congr fun _ _ => (Bundle.Pose.quot_hi ..).symm

/-! ## Clear -/

theorem SyncPose.isClear (hp : D.SyncPose r f P) (hf : f = .hor) (i) (z) :
    (P i z).IsClear :=
  ⟨hp.lo.clear hf i z, hp.hi.clear hf i z⟩

theorem SyncPre.isClear (h : D.SyncPre r f P U) (hp : D.SyncPose r f P) (hf : f = .hor)
    (i) (z) : (X i z).Clear (U i z) :=
  ((hp.isClear hf i z).pre _).mp (h.sync.clear hf i z)

theorem SyncPose.of_isClear {Y : I → D.A.Bundle} {Q : ∀ i, (B i).Pose (Y i)}
    (hb : D.SyncBase r f B) (c : ∀ i, (Q i).IsClear) :
    D.SyncPose r f (fun i _ => Q i) :=
  ⟨.of_clear (fun i => (c i).lo) hb.bound, .of_clear (fun i => (c i).hi) hb.bound⟩

theorem SyncPre.hor_iff (hp : D.SyncPose r f P) (hf : f = .hor) :
    D.SyncPre r f P U ↔ ∀ i, (X i 1).Clear (U i 1) := by
  subst f
  exact Sync.hor_iff.trans (forall_congr' fun i => (hp.isClear rfl i 1).pre _)

theorem SyncPose.exists_shadow (hp : D.SyncPose r f P) :
    ∃ (Y : I → D.A.Bundle) (Q : ∀ i, (B i).Pose (Y i)),
      Shadow u (fun i => P i 1) Q := by
  obtain ⟨L, cl, dl⟩ := hp.lo.approx
  obtain ⟨H, ch, dh⟩ := hp.hi.approx
  have cl' (i) := (cl i).inf (ch i)
  refine ⟨_, fun i => (B i).seg (L i ⊓ H i) (H i) (cl' i).good (ch i).good inf_le_right,
    ?_, ?_⟩
  · intro i
    constructor
    · rw [Bundle.seg_lo]; exact cl' i
    · rw [Bundle.seg_hi]; exact ch i
  rw [Obj.Pose.near_id_iff]
  simp only [Bundle.Pose.fiber_lo, Bundle.Pose.fiber_hi, Bundle.seg_lo, Bundle.seg_hi]
  refine ⟨?_, dh.tendsto.congr' (Eventually.of_forall fun _ => dist_comm ..)⟩
  exact ((dl.add dh).of_le' (fun _ => dist_nonneg) (fun i => by
    rw [dist_comm]
    simpa only [inf_eq_left.mpr (P i 1).le] using
      dist_inf_le (P i 1).lo (P i 1).hi (L i) (H i))).tendsto

theorem SyncPre.exists_shadowCut (h : D.SyncPre r f P U)
    {Y : I → D.A.Bundle} {Q : ∀ i, (B i).Pose (Y i)}
    (s : Shadow u (fun i => P i 1) Q) :
    ∃ W, ShadowCut u (fun i => P i 1) Q (fun i => U i 1) W := by
  obtain ⟨_, c, d⟩ := h.sync.approx
  exact ⟨_, s.part c d.tendsto⟩

/-! ## Scaling -/

theorem Sync.lawBetween_eq {L H} (l : D.Sync r f B L) (h : D.Sync r f B H)
    (i) (z) (le : L i 1 ≤ H i 1) :
    (B i).D.lawBetween (L i z) (H i z) =
      ((B i).D.lawBetween (L i 1) (H i 1)).scale (f.label z).freq := by
  rw [← l.tr_base i z, ← h.tr_base i z]
  exact D.lawBetween_tr (l.code ..) (h.code ..) le _

theorem SyncPre.lawBetween_eq (h : D.SyncPre r f P U) (k : D.SyncPre r f P V)
    (i) (z) (le : U i 1 ≤ V i 1) :
    (X i z).D.lawBetween (U i z) (V i z) =
      ((X i 1).D.lawBetween (U i 1) (V i 1)).scale (f.label z).freq := by
  have e := h.sync.lawBetween_eq k.sync i z ((P i 1).pre_mono le)
  rw [(P i z).lawBetween_pre (h.good ..), (P i 1).lawBetween_pre (h.good ..)] at e
  exact e

theorem SyncPre.lawOn_eq (h : D.SyncPre r f P U) (hp : D.SyncPose r f P) (i) (z) :
    (X i z).D.lawOn (U i z) = ((X i 1).D.lawOn (U i 1)).scale (f.label z).freq :=
  hp.pre_bot.lawBetween_eq h i z bot_le

theorem SyncPose.law_eq (hp : D.SyncPose r f P) (i) (z) :
    (X i z).law = (X i 1).law.scale (f.label z).freq :=
  hp.pre_top.lawOn_eq hp i z

end OAI.NumberTheory.BSD.Deck
