module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.CarrierFormula
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Region
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Zone.Anchor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.CarrierAccess

/-!
# Carrier representation

In the exact Arch paint. Coherence for steps and exterior products.
-/

set_option maxHeartbeats 30000

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Zone

open _root_.CategoryTheory CategoryTheory SharedCat Log P6 P2 Motion

variable {C : Context} {s t z : Finset ℝ} {I J : Type} {v : J → ℝ}
variable (h : C.Zone s) (u : I → ℝ)

lemma p_criterion (k : I → ℝ → Dock) : h.IsCarrier u k (C.p s ∘ k) := by
  rw [p_def]; exact CarrierImpl.criterion h u k

abbrev mark (k : I → Docking) : (h.wx u).T :=
  h.anchor u (fun i => (k i).dock)

variable (k : I → Docking)

abbrev image : C.exactCat s u := (h.vac u k).obj
abbrev imageι : h.image u k ⟶ vunit _ := (h.image u k).inclusion
abbrev imageπ : vunit _ ⟶ h.image u k := (h.image u k).projection

lemma mono_imageι : Mono (h.imageι u k) :=
  mono_of_mono_fac (h.image u k).inclusion_projection

abbrev hearth := (h.ink u).tray (h.wx u).unitTray

lemma pose_conc : Concentrated (h.hearth u) (h.mark u k) :=
  ((h.ink u).txn _ []).conc (h.anchor_conc u _ _)

private lemma exists_pose :
    ∃ r : RepAt (h.hearth u) (h.mark u k) (h.image u k),
      r.Rel (h.ink u).unitRep (h.anchorInc u (fun i => (k i).dock)) (h.imageι u k) := by
  obtain ⟨e,he,a⟩ := h.p_criterion u (fun i => (k i).dock)
  refine he.split_rep _ (h.imageπ u k) ?_ (h.image u k).inclusion_projection
  apply Proj.Hom.ext
  rw [Proj.Hom.mat_comp,Proj.mat_projection,Proj.mat_inclusion]
  ext i _ _
  rw [MF.mul_apply, Matrix.mul_apply]
  exact (Fintype.sum_unique (fun _ : Unit => _)).trans
    (((h.vac u k).idem i).trans (a i).symm)

/-- Carrier representation. -/
def pose : RepAt (h.hearth u) (h.mark u k) (h.image u k) :=
  (exists_pose h u k).choose

lemma pose_ι : (h.pose u k).Rel (h.ink u).unitRep
    (h.anchorInc u (fun i => (k i).dock)) (h.imageι u k) :=
  (exists_pose h u k).choose_spec

lemma step_pose {r : J → I} (hr : Bound.Lin v (u ∘ r)) :
    ((h.inkAlong hr).txn ((h.wx u).blank_unit _) ((h.wx v).blank_unit _)
      (h.step r hr).match_unit).repIsoTo (h.step_anchor u r hr _)
      (h.pose u k) (h.pose v (k ∘ r)) =
        Iso.refl _ := by
  let S := (h.inkAlong hr).txn ((h.wx u).blank_unit _) ((h.wx v).blank_unit _)
    (h.step r hr).match_unit
  have := h.mono_imageι v (k ∘ r)
  apply Iso.ext
  apply (S.rel_repIsoTo ..).unique
  exact ((h.inkAlong hr).rel_unit (h.inkAlong_pointed hr) (h.step_base hr)).via_inclusion
    ((h.pose_ι u k).change _) (h.pose_ι v (k ∘ r))
    (S.naturalityTo _ _ _ _) ((Category.comp_id _).trans (Category.id_comp _).symm)


lemma joint_imageι (hz : C.Zone z) (d : SplitZone s t z) (u : I → ℝ) (k : I → Docking) :
    (hz.exactTensor d u).map ((d.zoneL hz).imageι u k) ((d.zoneR hz).imageι u k) ≫
      (Vec.prodIso (hz.exactTensor d u)).inv =
    (d.vacJoin hz u k).unit.hom ≫ hz.imageι u k :=
  (d.vacJoin hz u k).unit.square (hz.exactKron d u).unitRelabel.symm
    ((hz.exactKron d u).mapRep ((d.zoneL hz).image u k).inclusionRep
      ((d.zoneR hz).image u k).inclusionRep)
    (hz.image u k).inclusionRep (fun i _ _ => ((d.vacJoin hz u k).eqn i).symm)

lemma product_pose (hz : C.Zone z) (d : SplitZone s t z) (u : I → ℝ) (k : I → Docking)
    (w : WX.Limb.QWeft (d.limbL hz u) (d.limbR hz u) (.clear _)
      ((d.zoneL hz).wx u).unitTray ((d.zoneR hz).wx u).unitTray (hz.wx u).unitTray) :
    ((hz.inkPair d u).stack w).repIsoTo (d.tm_anchor hz u _)
      ((d.zoneL hz).pose u k) ((d.zoneR hz).pose u k) (hz.pose u k) =
        (d.vacJoin hz u k).unit.iso := by
  let S := (hz.inkPair d u).stack w
  have := hz.mono_imageι u k
  apply Iso.ext
  apply (S.rel_repIsoTo ..).unique
  exact ((hz.inkPair d u).rel_unit (hz.inkPair_pointed d u) w (hz.tm_base d u)).via_inclusion
    (((d.zoneL hz).pose_ι u k).day _ ((d.zoneR hz).pose_ι u k))
    (hz.pose_ι u k)
    (S.naturalityTo _ _ _ _ _) (hz.joint_imageι d u k)

lemma pose_le {k k' : I → Docking} (le : h.mark u k ≤ h.mark u k') :
    (h.pose u k).Rel (h.pose u k') ((Γ _).map (homOfLE le)) (h.imageι u k ≫ h.imageπ u k') := by
  let f := (Γ (h.hearth u)).map (homOfLE le)
  have a := (h.pose u k).rel_send (h.pose u k') f
  have b := a.comp (h.pose_ι u k')
  have e : (h.pose u k).send (h.pose u k') f ≫ h.imageι u k' = h.imageι u k := by
    apply b.unique
    have g : f ≫ h.anchorInc u (fun i => (k' i).dock) = _ := (Functor.map_comp ..).symm
    rw [g]
    exact h.pose_ι u k
  rw [← e,Category.assoc,(h.image u k').inclusion_projection,Category.comp_id]
  exact a

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Zone
