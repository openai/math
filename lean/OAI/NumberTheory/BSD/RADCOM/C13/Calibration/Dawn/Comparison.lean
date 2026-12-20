module
public import OAI.NumberTheory.BSD.RADCOM.C13.Calibration.Dawn.Theory
public import OAI.NumberTheory.BSD.RADCOM.C07.B.VMark.JointTheory
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.MarkerAPI
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.HJetAPI
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Core
import OAI.NumberTheory.BSD.RADCOM.C13.Calibration.Dawn.Deck
import OAI.NumberTheory.BSD.RADCOM.C13.Calibration.Dawn.Turn
import OAI.NumberTheory.BSD.RADCOM.Pencil.Hom
import OAI.NumberTheory.BSD.RADCOM.C07.B.LegalAPI

/-!
# Unary-to-many comparison
-/


noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C13.Calibration.Dawn

open Sheet Cones Pen

namespace Target
variable {b : Bank} {x : Target b} {i j : ℕ}

variable (p : x.Pair i j)

namespace Pair

def unary (p : x.Pair i j) : Target b where
  z := {j}
  p := .one i j
  room :=
    have hz := Finset.singleton_subset_iff.mpr p.z
    ⟨x.room.disjoint.mono_right hz, fun h => x.room.color (hz h)⟩
  valid := Pairing.valid_one p.y (Finset.mem_singleton_self j)
  signed _ _ := SignedTag.id

include p

lemma split_z : {j} ∪ x.z.erase j = x.z := by simp [p.z]

lemma split_axes : p.unary.axes ∪ x.z.erase j = x.axes := by
  change b.y ∪ {j} ∪ _ = _
  rw [Finset.union_assoc, p.split_z]

lemma disjoint : Disjoint p.unary.axes (x.z.erase j) :=
  Finset.disjoint_union_left.mpr
    ⟨x.room.disjoint.mono_right (Finset.erase_subset ..),
      Finset.disjoint_singleton_left.mpr (Finset.notMem_erase _ _)⟩

lemma split_spot {a} (ha : x.Spot a) :
    ∃ w c, p.unary.Spot w ∧ c.DP (x.z.erase j) ∧ w+c = a := by
  have h := ha.dp
  rw [← p.split_axes] at h
  obtain ⟨w,c,hw,hc,rfl⟩ := h.split p.disjoint
  refine ⟨w,c,⟨hw,Event.legal_coneConst.mpr ?_⟩,hc,rfl⟩
  intro k hk t ht
  change k ∈ ({i} : Finset ℕ) at hk
  have hk' := Finset.mem_singleton.mp hk
  rw [hk']
  change b.e < cap (w.diagonal i) (w.diagonal j) t

  have hi : i ∉ x.z.erase j := fun hi => p.not_z (Finset.mem_of_mem_erase hi)
  simpa [capAt,p.mate,hc.on.diagonal_eq_zero hi,
    hc.on.diagonal_eq_zero (Finset.notMem_erase _ _)] using ha.small p.mem ht

end Pair

variable [VMark.JointTheory]

abbrev slot (x : Target b) := (b.v.slot x.z b.B b.w).gen

lemma slot_mem {w : HMat ℕ} (h : w.DP x.axes) : w ∈ x.slot.dom :=
  let k := (b.valid.toActions.jointLaw x.room.disjoint).slot_pd b.B b.w
  show w ∈ (b.v.slot x.z b.B b.w).dom from k.dom.symm ▸ h.toPD


variable [Coh.MarkerAPI] [Coh.HJetAPI] [Pen.Laws]
    [FormTheory] [PhaseV.ProfileTheory]

lemma compares {a} (ha : x.Spot a)
    (off : ∃ Δ, ∀ g, x.p.tag i g = g + Δ) :
    x.ComparesTo p.unary a := by
  let u := p.unary
  obtain ⟨Δ,off⟩ := off
  obtain ⟨t,turn⟩ := b.turn (x.room.color p.z) Δ
  obtain ⟨w,c,hw,hc,rfl⟩ := p.split_spot ha
  have dj : Disjoint ({j} : Finset ℕ) (x.z.erase j) :=
    Finset.disjoint_singleton_left.mpr (Finset.notMem_erase _ _)
  have h := spectator b.valid.toActions (by rw [p.split_z]; exact x.room.disjoint)
    dj hc.toPD turn.tor b.B b.w
  rw [p.split_z] at h
  obtain ⟨e,iso,eq⟩ := h
  change (u.slot.tensR (b.O c)).Iso (x.slot.slice u.axes c) e at iso
  have comb {d : HMat ℕ} (hd : d.DP u.z) : (d+c).DP x.z :=
    p.split_z ▸ hd.add_union hc
  let D := {r : HMat ℕ | r.DP u.axes ∧ w ≤ r}
  have lift {r} (hr : r ∈ D) : (r+c).DP x.axes := p.split_axes ▸ hr.1.add_union hc
  have pre {r f} (hr : r ∈ D) (hf : f ≤ b.B.profile) :
      (e r).map (u.pre f r * (b.O c).full) = x.pre f (r+c) := by

    obtain ⟨l,d,hl,hd,rfl⟩ := hr.1.split u.room.disjoint
    unfold Target.pre
    rw [eq hl hd, add_assoc, (u.prefixes hf).dp hl hd, (x.prefixes hf).dp hl (comb hd)]
    exact turn.profile hd hc dj hl f
  have fu := FormTheory.form u
  have fx := FormTheory.form x
  refine ⟨b.O c, c, D, e, w, ?_, ⟨hw.dp, le_rfl⟩, rfl, hw⟩
  exact {
    subset := by rw [fx.supp, fu.supp, ← p.split_axes]; exact Finset.subset_union_left
    shift := by rw [fx.supp, ← p.split_axes]; exact hc.width.mono Finset.subset_union_right
    cofinal := by
      rw [fu.supp]
      intro r hr
      obtain ⟨d,hd,-,hrd⟩ := dp_cofinal _ r hr
      change d.DP u.axes at hd
      have k := hd.add hw.dp
      exact ⟨_,⟨k, le_add_of_nonneg_left hd.nonneg⟩, k.width,
        hrd.trans (le_add_of_nonneg_right hw.dp.nonneg)⟩
    mem hr := ⟨(hw.mono hr.1 hr.2).mem, (ha.mono (lift hr) (by gcongr; exact hr.2)).mem⟩
    iso := by
      rw [fu.supp]
      have k := IsoOn.mono iso (show D ⊆ _ from fun r hr =>
        ⟨slot_mem hr.1, hr.1.width, slot_mem (lift hr)⟩)
      exact ⟨⟨k.on, k.natural⟩, k.isIso⟩

    cone hr := by
      obtain ⟨l,d,hl,hd,rfl⟩ := hr.1.split u.room.disjoint
      rw [eq hl hd, add_assoc, fu.dp hl hd, fx.dp hl (comb hd)]
      exact turn.cone hd hc dj hl p.y x.p p.mate off p.mem
    left hr := pre hr b.below
    right hr := pre hr b.le_top
  }

end Target

public theorem comparisonTheory [VMark.JointTheory] [Coh.MarkerAPI] [Coh.HJetAPI]
    [Pen.Laws] [FormTheory] [PhaseV.ProfileTheory] : ComparisonTheory where
  compares _ _ _ _ p s off := ⟨p.unary,rfl,rfl,Target.compares p s off⟩

end OAI.NumberTheory.BSD.RADCOM.C13.Calibration.Dawn
