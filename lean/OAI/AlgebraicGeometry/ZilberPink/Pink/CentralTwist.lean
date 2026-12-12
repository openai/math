module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.RealTwist
public import OAI.AlgebraicGeometry.ZilberPink.Pink.CentralTorus

/-!
# If on the full center the action factors through
a mixed torus, we have a subgroup of twisted fixed points
covering charter after Zariski closure and acting through
a relatively compact group.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set

attribute [local instance 100] LieRing.ofAssociativeRing

namespace QGrp

variable {G H : QGrp} {f : G.Hom H} {j : G}

open scoped Pointwise

lemma Hom.CoreMixed.heart_core (m : f.CoreMixed) :
    ∃ P : Subgroup G, P ≤ G.core.inside ∧ P ≤ chill j ∧
      (∀ z ∈ G.core.group.charter.inside, G.core.inc z ∈ zClosure (SetLike.coe P)) ∧
      IsCompact (closure (f '' SetLike.coe P)) := by
  obtain ⟨A,u,v,h,e⟩ := m
  let C := G.core.group.charter
  let i := G.core.inc.comp C.inc
  let P := (C.group.pts ℝ).map i.hom
  refine ⟨P,?_,?_,?_,?_⟩
  · rintro _ ⟨x,_,rfl⟩
    exact G.core.inc_mem _
  · rintro _ ⟨x,hx,rfl⟩
    change j * G.gal cc (i x) * j⁻¹ = i x
    have hc : Commute j (i x) := (G.commute_core (G.core.inc_mem _) _).symm
    rw [G.real_iff.mp (i.mem_pts hx),hc.eq,mul_inv_cancel_right]
  · intro z hz
    obtain ⟨x,rfl⟩ := (C.mem_iff _).mp hz
    refine i.regular.mapsTo_zClosure (u := SetLike.coe P) (fun y hy => ⟨y,hy,rfl⟩)
      ((dense_real G.core.group.conn_charter).ge (mem_univ x))
  · let D := A.charter
    have k : IsCompact (SetLike.coe (D.group.pts ℝ)) := h.compact_charter
    apply (k.image (v.comp D.inc).continuous).closure_of_subset
    rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    let a := (u.comp C.inc).into D (fun x => u.charter_mem (C.inc_mem x))
    exact ⟨a x,a.mem_pts hx,(e _).symm⟩

lemma RealTwist.heart (c : RealTwist j) (hc : G.Conn) (hr : G.Red) (k : CompactTwist hc j)
    (m : f.CoreMixed) :
    ∃ P : Subgroup G, P ≤ chill j ∧
      SetLike.coe G.charter.inside ⊆ zClosure (SetLike.coe P) ∧
      IsCompact (closure (f '' SetLike.coe P)) := by
  obtain ⟨T,ht,ct,e,kt⟩ := m.heart_core (j := j)
  let D := G.der hc
  let S := (D.chill j).map D.inc.hom
  have cs : S ≤ chill j := by rintro _ ⟨x,hx,rfl⟩; exact hx
  have ks : IsCompact (SetLike.coe S) :=
    (show IsCompact _ from k).image D.inc.continuous
  refine ⟨T ⊔ S,sup_le ct cs,?_,?_⟩
  · intro x hx
    obtain ⟨z,hz,y,rfl⟩ := (G.charter_decomp hc hr x).mp hx
    have w : D.inc y ∈ zClosure (SetLike.coe S) :=
      D.inc.regular.mapsTo_zClosure (u := SetLike.coe S) (fun a ha => ⟨a,ha,rfl⟩)
        ((c.dense hc (G.conn_der hc) (G.normal_der hc)).ge (mem_univ y))
    rw [← coe_zSubgroupClosure]
    refine mul_mem ?_ ?_
    · rw [← SetLike.mem_coe, coe_zSubgroupClosure]
      exact zClosure_mono (show T ≤ _ from le_sup_left) (e z hz)
    · rw [← SetLike.mem_coe, coe_zSubgroupClosure]
      exact zClosure_mono (show S ≤ _ from le_sup_right) w
  · have n : T ≤ Subgroup.normalizer (SetLike.coe S) := by
      intro x hx
      rw [Subgroup.mem_normalizer_iff]
      intro y
      rw [(G.commute_core (ht hx) y).eq,mul_inv_cancel_right]
    rw [Subgroup.coe_mul_of_left_le_normalizer_right T S n,image_mul]
    exact (kt.mul (ks.image f.continuous)).closure_of_subset
      (mul_subset_mul subset_closure subset_rfl)
