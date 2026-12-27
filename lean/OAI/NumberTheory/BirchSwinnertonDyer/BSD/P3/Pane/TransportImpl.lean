module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Allows
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Mask
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.MotionMeet
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PlaceOver.PlaceOverCompact

/-!
# Construction of slot transport

An arrow acts locally per target sector by some representative of the
desired motion there. This determines the arrow, and we glue such arrows
over finite covers.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits TopologicalSpace

namespace BSD.P3.Pane
open SharedCat P2 Rect

variable {C : Type*} [Category* C] [Preadditive C] {W : Pole ⥤ C}
variable {v : Place ℚ} {S T U : Pane v} {k : Pole}
variable {a b : LocallyConstant (PlaceOver v) (Motion W W)}

private lemma cover (T : Pane v) (p : Clopens (PlaceOver v) → Prop)
    (bot : p ⊥) (join : ∀ u t, p u → p t → p (u ⊔ t))
    (localize : ∀ x ∈ T.region, ∃ u, x ∈ u ∧ p u) :
    ∃ u : Clopens (PlaceOver v), T.region ⊆ (u : Set (PlaceOver v)) ∧ p u := by
  apply T.closed.isCompact.induction_on
    (p := fun s => ∃ u : Clopens (PlaceOver v), s ⊆ ↑u ∧ p u)
  · exact ⟨⊥, Set.empty_subset _, bot⟩
  · rintro s t le ⟨u,h,h'⟩; exact ⟨u,le.trans h,h'⟩
  · rintro s t ⟨u,h,h'⟩ ⟨w,g,g'⟩
    exact ⟨u ⊔ w, Set.union_subset_union h g, join u w h' g'⟩
  · intro x hx
    obtain ⟨u,hu,h⟩ := localize x hx
    exact ⟨u, mem_nhdsWithin_of_mem_nhds (u.isClopen.isOpen.mem_nhds hu), u, le_rfl, h⟩

/-- Gluing property of the clopen masks. -/
lemma via_masks (hW : Binary 0 W) {X : C} {F : X ⟶ T.obj W} (p : (X ⟶ T.obj W) → Prop)
    (zero : p 0) (add : ∀ {f g}, p f → p g → p (f+g))
    (mask : ∀ {f}, p f → ∀ u, p (f ≫ T.mask W u))
    (loc : ∀ x ∈ T.region, ∃ u : Clopens (PlaceOver v), x ∈ u ∧ p (F ≫ T.mask W u)) :
    p F := by
  suffices ∃ u : Clopens (PlaceOver v), T.region ⊆ ↑u ∧ p (F ≫ T.mask W u) by
    obtain ⟨u,hu,e⟩ := this
    rwa [mask_id hW (fun _ h => hu h), Category.comp_id] at e
  refine cover T _ ?_ ?_ loc
  · rw [mask_zero hW (fun _ _ => id), comp_zero]
    exact zero
  · intro u t h g
    rw [show u ⊔ t = u ⊔ (t ⊓ uᶜ) by rw [sup_inf_left, sup_compl_eq_top, inf_top_eq],
      mask_sup hW _ (disjoint_compl_right.mono_right inf_le_right),
      ← mask_mask hW, Preadditive.comp_add, ← Category.assoc]
    exact add h (mask g _)

lemma proj_ext_local (hW : Binary 0 W) {X : C} {F G : X ⟶ T.obj W}
    (h : ∀ x ∈ T.region, ∃ u : Clopens (PlaceOver v),
      x ∈ u ∧ F ≫ T.proj W u = G ≫ T.proj W u) : F = G := by
  apply sub_eq_zero.mp
  refine via_masks hW (· = 0) rfl (by rintro _ _ rfl rfl; simp) (by rintro _ rfl; simp) ?_
  intro x hx
  obtain ⟨u,hu,e⟩ := h x hx
  refine ⟨u,hu,?_⟩
  rw [mask, ← Category.assoc, Preadditive.sub_comp, e, sub_self, zero_comp]

omit [Preadditive C] in
lemma Allows.locate (ha : S.Allows T a) {x} (hx : x ∈ T.region) :
    ∃ u : Clopens (PlaceOver v), x ∈ u ∧ ∃ k, ∃ f : Sat W W k,
      S.CanMove k (T.trim u) ∧ ∀ y ∈ u, a y = f.motion := by
  obtain ⟨k, ⟨f,e⟩, le⟩ := ha.fee x hx
  let p := S.room T - k
  let u : Clopens (PlaceOver v) :=
    ⟨_, a.isLocallyConstant.isClopen_fiber (a x)⟩ ⊓
    ⟨_, (p.locallyConstant_lab v).isClopen_fiber (p x.lab)⟩
  have hm : S.CanMove k (T.trim u) := by
    rw [canMove_iff]
    refine ⟨fun y hy => ha.subset hy.1, fun y hy => ?_⟩
    have le' : 0 ≤ p y.lab := by
      rw [show p y.lab = p x.lab from hy.2.2]; exact sub_nonneg.mpr le
    have le'' : k y.lab ≤ S.room T y.lab := sub_nonneg.mp le'
    rw [le_room, trim_hi, trim_lo_lab, _root_.ite_eq_left (show y ∈ u from hy.2)]
    exact (le_room ..).mp le''
  exact ⟨u, ⟨rfl,rfl⟩, k, f, hm, fun y hy => (show a y = a x from hy.1).trans e.symm⟩

namespace TransportImpl

private lemma shrink (T : Pane v) {u t : Clopens (PlaceOver v)} (le : t ≤ u) :
    (T.trim u).CanMove 0 (T.trim t) := by
  simpa [trim_trim, inf_eq_right.mpr le] using (T.trim u).canMove_trim t

private structure Spot (S T : Pane v) (F : S.obj W ⟶ T.obj W)
    (u : Clopens (PlaceOver v)) {k : Pole} (f : Sat W W k) : Prop where
  move : S.CanMove k (T.trim u)
  proj : F ≫ T.proj W u = f.onPane S (T.trim u)

private def Germ (S T : Pane v) (F : S.obj W ⟶ T.obj W)
    (x : PlaceOver v) (m : Motion W W) : Prop :=
  ∃ u : Clopens (PlaceOver v), x ∈ u ∧
    ∃ k : Pole, ∃ f : Sat W W k, f.motion = m ∧ Spot S T F u f

private def Good (S T : Pane v) (a : LocallyConstant (PlaceOver v) (Motion W W))
    (F : S.obj W ⟶ T.obj W) : Prop :=
  ∀ x ∈ T.region, Germ S T F x (a x)

variable {F G : S.obj W ⟶ T.obj W}
variable (hW : Binary 0 W)
include hW

private lemma Spot.mono {u t : Clopens (PlaceOver v)} {f : Sat W W k}
    (h : Spot S T F u f) (le : t ≤ u) : Spot S T F t f := by
  refine ⟨by simpa using h.move.trans (shrink T le), ?_⟩
  rw [Pane.proj, ← move_move hW (T.canMove_trim u) (shrink T le)]
  change F ≫ T.proj W u ≫ _ = _
  rw [← Category.assoc, h.proj, Sat.onPane_move hW f h.move (shrink T le)]

private lemma Germ.congr {x m} {t : Clopens (PlaceOver v)}
    (h : Germ S T F x m) (hx : x ∈ t)
    (e : F ≫ T.proj W t = G ≫ T.proj W t) : Germ S T G x m := by
  obtain ⟨u,hu,k,f,rfl,hf⟩ := h
  have hf' := hf.mono hW (t := u ⊓ t) inf_le_left
  refine ⟨u ⊓ t, ⟨hu, hx⟩, k, f, rfl, hf'.move, ?_⟩
  unfold proj at e
  rw [← hf'.proj, proj, ← move_move hW (T.canMove_trim t) (shrink T inf_le_right),
    ← Category.assoc, ← Category.assoc, e]

private lemma Germ.eq {x m} (h : Germ S T F x m) (g : Germ S T G x m) :
    ∃ t : Clopens (PlaceOver v), x ∈ t ∧ F ≫ T.proj W t = G ≫ T.proj W t := by
  obtain ⟨u,hu,k,f,rfl,hf⟩ := h
  obtain ⟨t,ht,l,g,e,hg⟩ := g
  refine ⟨u ⊓ t, ⟨hu,ht⟩, ?_⟩
  have hf' := hf.mono hW (t := u ⊓ t) inf_le_left
  have hg' := hg.mono hW (t := u ⊓ t) inf_le_right
  have hm := ((hf'.move.sup hg'.move).below S.below_τ).fits
  have := hW.monic
  rw [hf'.proj, hg'.proj, f.onPane_eq hW (by gcongr; exact le_sup_left) hm,
    g.onPane_eq hW (by gcongr; exact le_sup_right) hm,
    Sat.app_eq_of_motion e _ (by gcongr; exact le_sup_left)]

private lemma Good.uniq (hF : Good S T a F) (hG : Good S T a G) : F = G := by
  exact proj_ext_local hW (fun x hx => (hF x hx).eq hW (hG x hx))

private lemma exists_good (ha : S.Allows T a) : ∃ F, Good S T a F := by
  let p (u : Clopens (PlaceOver v)) := ∃ F, ∀ x ∈ u, Germ S T F x (a x)
  suffices ∃ u : Clopens (PlaceOver v), T.region ⊆ ↑u ∧ p u by
    obtain ⟨_,hu,F,h⟩ := this
    exact ⟨F, fun x hx => h x (hu hx)⟩
  apply cover T p
  · exact ⟨0, fun _ h => h.elim⟩
  · rintro u t ⟨F,h⟩ ⟨G,g⟩
    refine ⟨(F ≫ T.mask W u) + (G ≫ T.mask W uᶜ), fun x hx => ?_⟩
    by_cases hx' : x ∈ u
    · apply (h x hx').congr hW hx'
      rw [Preadditive.add_comp, Category.assoc, Category.assoc,
        mask_proj hW]
      have e := mask_proj_compl hW T uᶜ
      rw [compl_compl] at e
      rw [e, comp_zero, add_zero]
    · apply (g x (Or.resolve_left hx hx')).congr hW (t := uᶜ) hx'
      rw [Preadditive.add_comp, Category.assoc, Category.assoc,
        mask_proj_compl hW, mask_proj hW, comp_zero, zero_add]
  · intro x hx
    obtain ⟨u,hu,k,f,hm,e⟩ := ha.locate hx
    refine ⟨u, hu, f.onPane S (T.trim u) ≫ T.incl W u, fun y hy =>
      ⟨u, hy, k, f, (e y hy).symm, hm, ?_⟩⟩
    rw [Category.assoc, (sums hW T u).ll, Category.comp_id]

noncomputable def arrow (S T : Pane v) (a : LocallyConstant (PlaceOver v) (Motion W W)) :
    S.obj W ⟶ T.obj W :=
  Classical.epsilon (Good S T a)

private lemma good (h : S.Allows T a) : Good S T a (arrow S T a) :=
  Classical.epsilon_spec (exists_good hW h)

lemma const (h : S.CanMove k T) (f : Sat W W k) :
    arrow S T (LocallyConstant.const _ f.motion) = f.onPane S T := by
  refine (good hW (h.allows_motion f)).uniq hW
    (fun _ _ => ⟨⊤, trivial, k, f, rfl, ⟨by simpa, ?_⟩⟩)
  exact f.onPane_move hW h (T.canMove_trim _)

lemma congr (ha : S.Allows T a) (e : ∀ x ∈ T.region, a x = b x) :
    arrow S T a = arrow S T b := by
  apply (good hW ha).uniq hW
  intro x hx
  rw [e x hx]
  exact good hW (ha.congr e) x hx

lemma add (ha : S.Allows T a) (hb : S.Allows T b) :
    arrow S T (a + b) = arrow S T a + arrow S T b := by
  refine (good hW (ha.add hb)).uniq hW (fun x hx => ?_)
  obtain ⟨u,hu,k,f,e,hf⟩ := good hW ha x hx
  obtain ⟨t,ht,l,g,e',hg⟩ := good hW hb x hx
  have hf' := hf.mono hW (t := u ⊓ t) inf_le_left
  have hg' := hg.mono hW (t := u ⊓ t) inf_le_right
  have hm := hf'.move.sup hg'.move
  refine ⟨u ⊓ t, ⟨hu,ht⟩, k ⊔ l, f.relax le_sup_left + g.relax le_sup_right,
    by simp [e, e'], hm, ?_⟩
  rw [Preadditive.add_comp, hf'.proj, hg'.proj, Sat.onPane_add,
    f.onPane_relax hW _ hm, g.onPane_relax hW _ hm]

lemma mul (hb : T.Allows U b) (ha : S.Allows T a) :
    arrow S U (b * a) = arrow S T a ≫ arrow T U b := by
  refine (good hW (hb.mul ha)).uniq hW (fun x hx => ?_)
  obtain ⟨u,hu,k,f,e,hf⟩ := good hW ha x (hb.subset hx)
  obtain ⟨t,ht,l,g,e',hg⟩ := good hW hb x hx
  have hf' := hf.mono hW (t := u ⊓ t) inf_le_left
  have hg' := hg.mono hW (t := u ⊓ t) inf_le_right
  have hm : (T.trim (u ⊓ t)).CanMove l (U.trim (u ⊓ t)) := by
    simpa only [trim_trim, inf_idem] using hg'.move.trim (u ⊓ t)
  refine ⟨u ⊓ t, ⟨hu,ht⟩, k+l, f.comp g, by simp [e, e'], hf'.move.trans hm, ?_⟩
  rw [Category.assoc, hg'.proj, Sat.onPane_comp hW hW _ _ hf'.move hm,
    ← hf'.proj, Category.assoc, proj, Sat.move_onPane hW hW _ (T.canMove_trim _) hm]

end TransportImpl
end BSD.P3.Pane

end OAI.NumberTheory.BirchSwinnertonDyer
