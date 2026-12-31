module

public import OAI.NumberTheory.Langlands.CutObs
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Cut.CutRank
import OAI.NumberTheory.Langlands.ObsBasic
import OAI.NumberTheory.Langlands.AcBasic
public import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Specialization on cuts

Observation of an interval, relation and operations. Domain can decrease,
kernel can increase. If domain persists (regularity), then incidences
`R.image X ≤ Y` for X in the domain specialize as well.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open ArithmeticIntersections.Packet Cut

variable {G : Type} [Ring G] [PartialOrder G]
    {S T : RankPP Mat G} (o : Obs S T) {a b : Mat}
    {X Y R : Cut S} {I J : Ivl S}

namespace Obs

theorem cut_inf_le (X Y : Cut S) : o.cut (X ⊓ Y) ≤ o.cut X ⊓ o.cut Y :=
  le_inf (o.cut_mono inf_le_left) (o.cut_mono inf_le_right)

theorem le_cut_sup (X Y : Cut S) : o.cut X ⊔ o.cut Y ≤ o.cut (X ⊔ Y) :=
  sup_le (o.cut_mono le_sup_left) (o.cut_mono le_sup_right)

@[simp] theorem cut_bot : o.cut ⊥ = ⊥ := by
  rw [← place_bot (.single 0), cut_place]
  simp

@[simp] theorem cut_axis (v : Finset Key) : o.cut (axis v) = axis v := by simp [axis]

@[simp] theorem cut_unit : o.cut unit = unit := by simp [unit]

theorem in_cut {s} (hx : X.In s) : (o.cut X).In s :=
  (le_axis.mp (by rw [← o.cut_axis X.keys]; exact o.cut_mono (le_axis.mpr X.in_keys))).mono
    (in_iff.mp hx)

theorem bare_cut (hx : X.Bare) : (o.cut X).Bare := o.in_cut hx

@[simp] theorem cut_graph (e : Frame a) (f : Frame b) (u : Mor a b) :
    o.cut (graph e f u) = graph e f u := by simp [graph]

@[simp] theorem cut_axTo (k : Key) : o.cut (axTo k) = axTo k := by simp [axTo]

@[simp] theorem cut_axFrom (v : Finset Key) (k : Key) :
    o.cut (axFrom v k) = axFrom v k := by simp [axFrom]

@[simp] theorem cut_prod (X Y : Cut S) :
    o.cut (X.prod Y) = (o.cut X).prod (o.cut Y) := by
  obtain ⟨_,_,_,_,rfl,rfl⟩ := X.exists_joint Y
  simp [← place_prod]

@[simp] theorem cut_diag (X : Cut S) : o.cut X.diag = (o.cut X).diag := by
  obtain ⟨_,_,_,rfl⟩ := X.exists_place
  rw [← place_diag, cut_place, o.sp_map_of_split _ _ (bip.lift_fst ..), place_diag, cut_place]

@[simp] theorem cut_rev (R : Cut S) : o.cut R.rev = (o.cut R).rev := by
  have he (R : Cut S) : o.cut R.rev ≤ (o.cut R).rev := by
    obtain ⟨_,_,_,_,_,rfl⟩ := R.exists_place_pair
    rw [← place_rev, cut_place, cut_place, ← place_rev, place_le_place]
    exact o.sp_pre_le ..
  exact le_antisymm (he R) (by simpa using rev_mono (he R.rev))

theorem dom_cut_le (R : Cut S) : (o.cut R).dom ≤ o.cut R.dom := by
  obtain ⟨_,_,_,_,_,rfl⟩ := R.exists_place_pair
  rw [← place_dom, cut_place, cut_place, ← place_dom, place_le_place]
  exact o.le_sp_map ..

theorem ran_cut_le (R : Cut S) : (o.cut R).ran ≤ o.cut R.ran := by
  simpa using o.dom_cut_le R.rev

theorem cut_mulVal_le (R : Cut S) : o.cut R.mulVal ≤ (o.cut R).mulVal := by
  obtain ⟨_,_,_,_,_,rfl⟩ := R.exists_place_pair
  rw [← place_mulVal, cut_place, cut_place, ← place_mulVal, place_le_place]
  exact o.sp_pre_le ..

theorem cut_ker_le (R : Cut S) : o.cut R.ker ≤ (o.cut R).ker := by
  simpa using o.cut_mulVal_le R.rev

theorem shadow_cut_le (e : Frame a) (X : Cut S) :
    shadow e (o.cut X) ≤ o.sp (shadow e X) := by
  obtain ⟨_,_,_,rfl⟩ := X.exists_place
  rw [cut_place, shadow_place_change, shadow_place_change]
  exact o.le_sp_map ..

theorem push_le_cut (u : Idx a → Key) (p : S.pred a) :
    Cut.push u (o.sp p) ≤ o.cut (Cut.push u p) := by
  obtain ⟨_,_,_,rfl⟩ := Frame.exists_factor u
  rw [← place_push, ← place_push, cut_place, place_le_place]
  exact o.le_sp_map ..

@[simp] theorem rk_interval (I : Ivl S) : (o.interval I).rk = o.scale * I.rk := by
  simp [Ivl.rk,mul_sub]

@[simp] theorem size_cut (I : Ivl S) (X : Cut S) :
    (o.interval I).size (o.cut X) = o.scale * I.size X := by simp [Ivl.size,mul_sub]

theorem has_cut (hx : I.Has X) : (o.interval I).Has (o.cut X) :=
  ⟨o.cut_mono hx.1, o.cut_mono hx.2⟩

@[simp] theorem interval_prod (I J : Ivl S) :
    o.interval (I.prod J) = (o.interval I).prod (o.interval J) := by
  apply Ivl.ext <;> simp

@[simp] theorem interval_ivl (X : Cut S) : o.interval X.ivl = (o.cut X).ivl := by
  apply Ivl.ext <;> simp

theorem rel_cut (hr : R.Rel I J) : (o.cut R).Rel (o.interval I) (o.interval J) := by
  rw [Cut.Rel, ← interval_prod]
  exact o.has_cut hr

@[simp] theorem cut_zero (I J : Ivl S) :
    o.cut (I.zero J) = (o.interval I).zero (o.interval J) := cut_prod ..

@[simp] theorem cut_ident (I : Ivl S) : o.cut I.ident = (o.interval I).ident := by
  symm
  apply Cut.eq_of_le_of_rk_ge
  · rw [Ivl.ident_eq, Ivl.ident_eq I, interval_hi, interval_lo, ← cut_diag, ← cut_prod]
    exact o.le_cut_sup ..
  · rw [rk_cut, ← rk_mulVal_add_rk_dom I.ident, ← rk_mulVal_add_rk_dom (o.interval I).ident]
    simp [mul_add]

/-- No drop of domain under observation. -/
def Regular (R : Cut S) : Prop := (o.cut R).dom = o.cut R.dom

theorem regular_iff (R : Cut S) :
    o.Regular R ↔ (o.cut R).mulVal = o.cut R.mulVal := by
  have him : (o.cut R).mulVal.rk + (o.cut R).dom.rk =
      (o.cut R.mulVal).rk + (o.cut R.dom).rk := by
    simp only [rk_mulVal_add_rk_dom, rk_cut, ← mul_add]
  constructor
  · intro h
    rw [show _ = _ from h] at him
    exact (Cut.eq_of_le_of_rk_ge (o.cut_mulVal_le R) (add_right_cancel him).le).symm
  · intro h
    rw [h] at him
    exact Cut.eq_of_le_of_rk_ge (o.dom_cut_le R) (add_left_cancel him).ge

namespace Regular

variable {o} (hr : o.Regular R)
include hr

theorem dom : (o.cut R).dom = o.cut R.dom := hr
theorem mulVal : (o.cut R).mulVal = o.cut R.mulVal := (o.regular_iff R).mp hr

theorem of_le {P : Cut S} (hp : P ≤ R) (e : P.mulVal = R.mulVal) : o.Regular P := by
  rw [regular_iff]
  refine le_antisymm ?_ (o.cut_mulVal_le _)
  rw [e, ← hr.mulVal]
  exact mulVal_mono (o.cut_mono hp)

theorem hom (h : R.Hom I J) : (o.cut R).Hom (o.interval I) (o.interval J) where
  rel := o.rel_cut h.rel
  dom := by rw [hr.dom, h.dom, interval_hi]
  mulVal := by rw [hr.mulVal, h.mulVal, interval_lo]

theorem iso (hr' : o.Regular R.rev) (h : R.Iso I J) :
    (o.cut R).Iso (o.interval I) (o.interval J) where
  hom := hr.hom h.hom
  rev_hom := by rw [← cut_rev]; exact hr'.hom h.rev_hom

/-- Incidence preservation. -/
theorem image_le (hx : X ≤ R.dom) :
    (o.cut R).image (o.cut X) ≤ o.cut (R.image X) := by
  let P := R ⊓ X.prod R.ran
  have hp : P ≤ R := inf_le_left
  have hd : P.dom = X := by
    apply le_antisymm
    · exact fun _ ⟨_,h⟩ => h.2.1
    · intro x h
      obtain ⟨y,h'⟩ := hx h
      exact ⟨y,h',h,_,h'⟩
  have hm : P.mulVal = R.mulVal := le_antisymm (mulVal_mono hp)
    (fun _ h => ⟨h,X.zero_mem,_,h⟩)
  have hrP := hr.of_le hp hm
  have hd' : (o.cut P).dom = o.cut X := by rw [hrP.dom, hd]
  have hm' : (o.cut P).mulVal = (o.cut R).mulVal := by rw [hrP.mulVal, hr.mulVal, hm]
  have hi : P.ran ≤ R.image X := fun _ ⟨_,h⟩ => ⟨_,h.2.1,h.1⟩
  refine le_trans ?_ ((o.ran_cut_le P).trans (o.cut_mono hi))
  rintro y ⟨x,hx,hxy⟩
  obtain ⟨z,hxz⟩ := show x ∈ (o.cut P).dom from hd'.symm ▸ hx
  have hmz : y - z ∈ (o.cut P).mulVal :=
    hm'.symm ▸ sub_mem_mulVal hxy (o.cut_mono hp hxz)
  rw [← sub_add_cancel y z]
  exact add_mem (mulVal_le_ran _ hmz) ⟨_,hxz⟩

theorem image_of_iso (hr' : o.Regular R.rev) (h : R.Iso I J) (hx : I.Has X) :
    (o.cut R).image (o.cut X) = o.cut (R.image X) := by
  refine le_antisymm (hr.image_le (hx.2.trans h.dom.ge)) ?_
  have hy := h.rel.has_image X
  have k := hr'.image_le (hy.2.trans h.rev.dom.ge)
  rw [h.rev_image_image hx, cut_rev] at k
  exact ((hr.iso hr' h).image_rev_image (o.has_cut hy)).ge.trans (image_mono_right k)

end Regular

theorem cutGap_add_cutBonus (X Y : Cut S) :
    o.cutGap X Y + o.cutBonus X Y = o.scale * X.gap Y := by
  rw [cutGap, cutBonus, Cut.gap, sub_add_sub_cancel, rk_cut, rk_cut, Cut.gap, mul_sub]

theorem cutBonus_comm (X Y : Cut S) :
    o.cutBonus X Y = o.cutBonus Y X := by unfold cutBonus; rw [inf_comm, inf_comm X]

theorem cutBonus_sup (X Y : Cut S) :
    o.cutBonus X Y = (o.cut (X ⊔ Y)).rk - (o.cut X ⊔ o.cut Y).rk := by
  rw [cutBonus, Cut.rk_sup, rk_cut, rk_cut, rk_cut, rk_cut, Cut.rk_sup X, mul_sub, mul_add]
  abel

theorem cutBonus_zero_iff_inf :
    o.cutBonus X Y = 0 ↔ o.cut (X ⊓ Y) = o.cut X ⊓ o.cut Y := by
  rw [cutBonus, sub_eq_zero]
  exact ⟨fun h => Cut.eq_of_le_of_rk_ge (cut_inf_le ..) h.le, fun h => by rw [h]⟩

theorem cutBonus_zero_iff_sup :
    o.cutBonus X Y = 0 ↔ o.cut (X ⊔ Y) = o.cut X ⊔ o.cut Y := by
  rw [cutBonus_sup, sub_eq_zero]
  exact ⟨fun h => (Cut.eq_of_le_of_rk_ge (le_cut_sup ..) h.le).symm, fun h => by rw [h]⟩

private theorem inf_vert (hy : R.ran ≤ Y) :
    R ⊓ Cut.prod ⊥ Y = Cut.prod ⊥ R.mulVal := by
  apply Cut.ext_pair
  intro x y
  rw [mem_inf, pair_mem_prod, pair_mem_prod, mem_bot]
  constructor
  · rintro ⟨h,rfl,-⟩; exact ⟨rfl,h⟩
  · rintro ⟨rfl,h⟩; exact ⟨h,rfl,hy (mulVal_le_ran R h)⟩

theorem regular_of_bonus_zero (hy : R.ran ≤ Y) (he : o.cutBonus R (Cut.prod ⊥ Y) = 0) :
    o.Regular R := by
  rw [cutBonus_zero_iff_inf, inf_vert hy, cut_prod, cut_prod, cut_bot,
    inf_vert ((ran_cut_le ..).trans (o.cut_mono hy))] at he
  rw [regular_iff]
  simpa using congrArg Cut.ran he.symm

section
variable [IsOrderedAddMonoid G]

theorem cutBonus_nonneg (X Y : Cut S) : 0 ≤ o.cutBonus X Y :=
  sub_nonneg.mpr (Cut.rk_mono (cut_inf_le ..))

theorem cutGap_nonneg (X Y : Cut S) : 0 ≤ o.cutGap X Y := Cut.gap_nonneg ..

theorem cutGap_le (X Y : Cut S) : o.cutGap X Y ≤ o.scale * X.gap Y := by
  rw [← cutGap_add_cutBonus]
  exact le_add_of_nonneg_right (cutBonus_nonneg ..)

theorem cutGap_zero_iff : o.cutGap X Y = 0 ↔ o.cut X ≤ o.cut Y := Cut.gap_eq_zero

theorem cutGap_triangle (X Y Z : Cut S) :
    o.cutGap X Z ≤ o.cutGap X Y + o.cutGap Y Z := Cut.gap_triangle ..

end

variable {P Q : RankPP Mat ℝ} (W : Obs P Q)

theorem dist_cut (X Y : Cut P) : dist (W.cut X) (W.cut Y) ≤ W.scale * dist X Y := by
  change _ ≤ W.scale * (X.gap Y + Y.gap X)
  rw [mul_add]
  exact add_le_add (W.cutGap_le ..) (W.cutGap_le ..)

theorem lipschitz_cut : LipschitzWith ⟨W.scale,W.nonneg⟩ W.cut :=
  LipschitzWith.of_dist_le_mul W.dist_cut

theorem continuous_cut : Continuous W.cut := W.lipschitz_cut.continuous

end Obs

namespace RankPP.Window

theorem cutGap_place (W : S.Window) (e : Frame a) (p q : S.pred a) :
    W.cutGap (place e p) (place e q) = W.gap p q := by
  rw [Obs.cutGap, Cut.gap, Obs.cut_place, Obs.cut_place,
    ← place_inf, rk_place, rk_place]
  rfl

theorem cutBonus_place (W : S.Window) (e : Frame a) (p q : S.pred a) :
    W.cutBonus (place e p) (place e q) = W.bonus p q := by
  rw [Obs.cutBonus, ← place_inf, Obs.cut_place, Obs.cut_place, Obs.cut_place,
    ← place_inf, rk_place, rk_place]
  rfl

theorem Depth.cut {U V W : S.Window} (h : U.Depth V W) (X Y Z : Cut S) :
    W.cutGap X (Y ⊔ Z) ≤ U.cutGap X Y + V.cutGap (X ⊔ Y) Z := by
  classical
  obtain ⟨_,⟨_,rfl⟩,⟨_,rfl⟩,_,rfl⟩ :=
    (X.ev_place.and (Y.ev_place.and Z.ev_place)).exists
  rw [← place_sup, ← place_sup, cutGap_place, cutGap_place, cutGap_place]
  exact h ..

end RankPP.Window
end OAI.NumberTheory.Langlands
