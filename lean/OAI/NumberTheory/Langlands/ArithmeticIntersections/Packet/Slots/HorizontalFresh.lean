module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.DivisorMore
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.DivisorMaker
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutZone
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ApartMore
import OAI.NumberTheory.Langlands.CutMetric

/-!
# Invariant and freshness tools
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Slots

open Langlands

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
variable {S : Space}
variable {A : Slots G ι S}
variable {P Q R T : Chart G ι} {a b : Cut S}
variable {D E : A.Divisor}
variable {V : Type*} [MulAction Sym V] {v : V}
variable {x y : Cut S} {d : ℝ} {W : Chart G ι → Cut S}

lemma Invariant.apart (hw : A.Invariant d W) (hp : P.width = d) (dv : Apart v P) :
    Apart v (W P) :=
  dv.imp fun g hg => by rw [hw.smul hp g,hg]

lemma Divisor.apart (D : A.Divisor) (dv : Apart v P) : Apart v (D P) :=
  (D.invariant _).apart rfl dv

lemma Inv.supports (hx : A.Inv P x) (h : A.MDS) : Supports {P.wire} x := by
  intro g hg
  exact (hx.image g ((P.supports g hg).symm ▸ h.hiso_ident P)).symm.trans hx.has.image_ident

lemma Inv.apart (hx : A.Inv P x) (h : A.MDS) (dv : Apart v P) : Apart v x := by
  rw [Chart.apart_right,←apart_singleton] at dv
  exact dv.of_support (.singleton _) (hx.supports h)

lemma Generated.inv_slot (h : A.Generated) (P X) : A.Inv P (A.slot P X) where
  has := h.mds.has_slot ..
  image _ _ hu := by rw [h.mobile.smul_slot,hu.slot]

section
omit [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]

lemma Inv.sup (hx : A.Inv P x) (hy : A.Inv P y) : A.Inv P (x ⊔ y) where
  has := hx.has.sup hy.has
  image _ _ hu := by rw [hu.iso.image_sup hx.has,hx.image _ hu,hy.image _ hu, Cut.smul_sup]

lemma Inv.inf (hx : A.Inv P x) (hy : A.Inv P y) : A.Inv P (x ⊓ y) where
  has := hx.has.inf hy.has
  image _ _ hu := by rw [hu.iso.image_inf hx.has,hx.image _ hu,hy.image _ hu, Cut.smul_inf]

lemma closed_inv (A : Slots G ι S) (P : Chart G ι) : IsClosed {x | A.Inv P x} := by
  apply isClosed_iff_forall_filter.mpr
  intro x f nf hm hl
  have hx := Filter.tendsto_id'.mpr hl
  have hw : ∀ᶠ y in f, A.Inv P y := Filter.le_principal_iff.mp hm
  exact ⟨isClosed_Icc.mem_of_tendsto hx (hw.mono fun _ hy => hy.has),
    fun g a ha => (isClosed_eq (f := a.image) (g := fun y => g • y)
      (Cut.continuous_image.comp (continuous_const.prodMk continuous_id))
      (by
        apply Isometry.continuous
        apply Isometry.of_dist_eq
        intro x y
        simp only [Cut.dist_eq_gap,Cut.gap_smul])).mem_of_tendsto hx (hw.mono fun _ hy => hy.image g ha)⟩


lemma Mobile.apart_res (h : A.Mobile) (dq : Apart v Q) (da : Apart v a) (X) :
    Apart v (A.res Q X a) :=
  (dq.prod da).imp fun g hg => by
    have ⟨eq,ea⟩ := Prod.mk.inj hg
    rw [h.smul_res,eq,ea]

end

lemma Horizontal.apart_of_res [A.ArrowLaws] (h : A.Scene) (ha : A.Horizontal P Q a)
    {X : MP G ι} (hp : X.mass < P.width) (hq : X.mass < Q.width)
    (dp : Apart v P) (dq : Apart v Q) (dx : Apart v (A.res Q X a)) : Apart v a :=
  ((dp.prod dq).prod dx).imp fun g hg => by
    have ⟨epq,ex⟩ := Prod.mk.inj hg
    have ⟨ep,eq⟩ := Prod.mk.inj epq
    have ha' := ha.smul h.mobile g
    rw [ep,eq] at ha'
    rw [h.mobile.smul_res,eq] at ex
    exact (h.res_bij P Q X hp hq).injOn ha' ha ex

variable [A.DetectionLaws] (h : A.Scene)
include h

lemma Scene.fresh_iso (dp : Apart v P) (dq : Apart v Q) (he : P.width = Q.width) :
    ∃ a, A.HIso P Q a ∧ Apart v a := by
  obtain ⟨a,ha⟩ := h.exists_iso he
  obtain ⟨g,da,e⟩ := a.supported.relocate_fix (dp.prod dq)
  have ⟨ep,eq⟩ := Prod.mk.inj e
  exact ⟨_,(by rw [← ep,← eq]; exact ha.smul h.mobile g),da.symm⟩

lemma Divisor.fresh_rep_to (D : A.Divisor) (dp : Apart v P) (dq : Apart v Q)
    (he : Q.width = P.width - D.deg) (hq : 0 < Q.width) :
    ∃ a, D.Rep P Q a ∧ Apart v a := by
  obtain ⟨a,ha⟩ := D.exists_rep_to h he hq
  obtain ⟨g,da,e⟩ := a.supported.relocate_fix (dp.prod dq)
  have ⟨ep,eq⟩ := Prod.mk.inj e
  exact ⟨_,(by rw [← ep,← eq]; exact ha.smul_rep h.mobile g),da.symm⟩

end Slots

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
