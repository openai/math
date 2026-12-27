module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.PerformanceMap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rational
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Over
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Columns
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.EyeSupport

/-!
# Support of arithmetic Frame arrows

All operations on their footprint (strict except halo for packet-valued portions).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P4.Rect.Backdrop
open P3.Stars Wide Log

variable {C : Context} (D : Backdrop C) {Y Z W : Primary} {p : Site}

abbrev apron (F) := C.inBlock (D.foot F)
abbrev apronQ (F) := C.inBlockQ (D.foot F)

lemma apron_mono : Monotone D.apron := fun _ _ h => C.inBlock_mono (D.foot_mono h)

lemma apronQ_mono : Monotone D.apronQ := fun _ _ h => C.inBlockQ_mono (D.foot_mono h)

lemma pay_obj {A : Set ℝ} {X : Log.Raw C.R.A} (h : X.over (C.inBlock A)) :
    ((payQ C).obj X).over (C.inBlockQ A) := h

lemma pay_hom {A : Set ℝ} {X Y : Log.Raw C.R.A} {f : X ⟶ Y} (h : f.over (C.inBlock A)) :
    ((payQ C).map f).over (C.inBlockQ A) := h

lemma larger_obj {R : Type*} [Ring R] {S T : Subring R} (st : S ≤ T) {X : Log.Raw R}
    (h : X.over S) : X.over T := fun i j => st (h i j)

lemma larger_hom {R : Type*} [Ring R] {S T : Subring R} (st : S ≤ T) {X Y : Log.Raw R}
    {f : X ⟶ Y} (h : f.over S) : f.over T := fun i j => st (h i j)

lemma w_over (Y) {s : Scene} (hs : Here C s.face) (c) :
    (D.w Y s c).Over (D.apron s.face) :=
  (D.play_valid Y hs c).wide_over

lemma wArrow_over (j : Y ⟶ Z) {s : Scene} (hs : Here C s.face) (c) :
    (D.wArrow j s c).Over (D.apron s.face) :=
  Ribbon.primary_arrow_over (D.ribbon_valid (s:=D.star s) hs) j.hom _

lemma shift_over (Y) {s t : Scene} {c d}
    (st : s ≤ t) (can : s.CanSwitch t c d) (ht : Here C t.face) :
    (D.shift Y s t c d).Over (D.apron t.face) := by
  refine (Ribbon.primary_over (X := D.loom s) (Y := D.loom t)
    (D.ribbon_valid (fun _ m ↦ ht (st.1 m))) (D.ribbon_valid ht)
    ((Aster.uniform_le ..).mpr (D.toLens.star_le_star.mpr st)) le_rfl
    ((Aster.canSwitch_uniform ..).mpr (D.toLens.canSwitch st can)) Y).mono ?_
  exact C.inBlock_mono (Set.union_subset (D.foot_mono st.1) le_rfl)

variable {s t : p.cfg.Plays} {a b : PVec p.cfg} {c d : ℝ} {v : p.cfg.V}
  {k l k' l' : ℝ}
variable (y : p.Admits Y) (z : p.Admits Z)

include y in
lemma eZ_over (hs : Here C s.val.face) (ha : (D.rate p).High s c a) :
    (D.eZ Y s c a).over (D.apron s.val.face) :=
  (D.w_over Y hs _).E (D.wideHigh y ha)

lemma bZ_over (Y) (hs : Here C s.val.face) (c v k l) :
    (D.bZ Y s c v k l).over (D.apron s.val.face) :=
  ((D.w_over Y hs _).band _).B _ _

lemma eMap_over (j : (D.rate p).Trip s t c a d b) (ht : Here C t.val.face) :
    (D.eMap y j ht).over (D.apron t.val.face) :=
  (D.shift_over Y j.le j.cut ht).onE _ _ _

lemma bMap_over (j : (D.rate p).Cost s t v k l k' l') (ht : Here C t.val.face)
    (can : s.val.CanSwitch t.val c d) :
    (D.bMap y j ht can).over (D.apron t.val.face) :=
  ((D.shift_over Y j.le can ht).localMap v.val).app _ _

lemma ebMap_over (hs : Here C s.val.face) (ha : (D.rate p).High s c a)
    (h : k ≤ -a v) (l) :
    (D.ebMap y ha h l).over (D.apron s.val.face) :=
  (D.w_over Y hs _).read _ _ _ _

lemma eArrow_over (j : Y ⟶ Z) (hs : Here C s.val.face) (ha : (D.rate p).High s c a) :
    (D.eArrow y z j hs ha).over (D.apron s.val.face) :=
  (D.wArrow_over j hs _).onE _ _ _

lemma bArrow_over (j : Y ⟶ Z) (hs : Here C s.val.face) (c v k l) :
    (D.bArrow j hs c v k l).over (D.apron s.val.face) :=
  ((D.wArrow_over j hs _).localMap v.val).app _ _

section Tune
variable (hs : Here C s.val.face) (v : p.cfg.V) (k l : ℝ)

lemma tune_over (h : c ≤ d) :
    (D.tune y hs v k l h).over (D.apronQ s.val.face) :=
  pay_hom (D.bMap_over y _ _ _)

lemma inv_tune_over (h : c ≤ d) :
    Proj.Hom.over (inv (D.tune y hs v k l h)) (D.apronQ s.val.face) := by
  obtain ⟨n,hn,g,fg,_,hg⟩ := D.tune_scaled_inverse y hs v k l h
  have p : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have e : inv (D.tune y hs v k l h) = (n : ℚ)⁻¹ • (payQ C).map g := by
    rw [← cancel_epi (D.tune y hs v k l h), IsIso.hom_inv_id,
      Linear.comp_smul,fg,← Nat.cast_smul_eq_nsmul ℚ,inv_smul_smul₀ p]
  rw [e]
  intro i j
  rw [Proj.Hom.matrix_smul, Matrix.smul_apply]
  exact (C.R.aqSupport (physical (C.model.spread (D.foot s.val.face)))).smul_mem
    (pay_hom hg i j) _

lemma tuneOut_over (c) :
    (D.tuneOut y hs v k l c).over (D.apronQ s.val.face) :=
  (D.tune_over y hs v k l _).comp (D.inv_tune_over y hs v k l _)

lemma inv_tuneOut_over (c) :
    Proj.Hom.over (inv (D.tuneOut y hs v k l c)) (D.apronQ s.val.face) := by
  unfold tuneOut
  rw [IsIso.inv_comp, IsIso.inv_inv]
  exact (D.tune_over y hs v k l _).comp (D.inv_tune_over y hs v k l _)
end Tune

open View

lemma hatch_over (hs : Here C s.val.face) (ha : (D.rate p).High s c a) :
    (D.hatch y hs ha).hom.over (D.apronQ s.val.face) :=
  shut_over _ _ (fun _ => pay_obj (D.eZ_over y hs ha))

lemma hatch_inv_over (hs : Here C s.val.face) (ha : (D.rate p).High s c a) :
    (D.hatch y hs ha).inv.over (D.apronQ s.val.face) :=
  ajar_over _ _ (fun _ => pay_obj (D.eZ_over y hs ha))

lemma porch_over (hs : Here C s.val.face) (c v k l) :
    (D.porch y hs c v k l).hom.over (D.apronQ s.val.face) :=
  (D.tuneOut_over y hs v k l c).comp (shut_over _ _ (fun _ => pay_obj (D.bZ_over Y hs _ v k l)))

lemma porch_inv_over (hs : Here C s.val.face) (c v k l) :
    (D.porch y hs c v k l).inv.over (D.apronQ s.val.face) :=
  (ajar_over _ _ (fun _ => pay_obj (D.bZ_over Y hs _ v k l))).comp
    (D.inv_tuneOut_over y hs v k l c)

private lemma enter_over {R : Type*} [Ring R] {S : Subring R} {X Y X' Y' : Log.Raw R}
    {e : X ≅ X'} {d : Y ≅ Y'} {f : X ⟶ Y} {g : X' ⟶ Y'} (h : e.hom ≫ g = f ≫ d.hom)
    (he : e.inv.over S) (hd : d.hom.over S) (hf : f.over S) :
    g.over S := by
  rw [← e.inv_hom_id_assoc g, h]
  exact he.comp (hf.comp hd)

lemma carry_over (st : s ≤ t) (c a d b) :
    ((D.perform y).carry st c a d b).over (D.apronQ t.val.face) := by
  dsimp only [carry,perform]
  split
  · next h =>
      have hs : Here C s.val.face := fun _ m => h.1 (st.1 m)
      exact (larger_hom (D.apronQ_mono st.1) (D.hatch_inv_over y hs h.2.src)).comp
        ((pay_hom (D.eMap_over y h.2 h.1)).comp (D.hatch_over y h.1 h.2.dst))
  · exact .zero

lemma scroll_over (st : s ≤ t) (v k l k' l') :
    ((D.perform y).scroll st v k l k' l').over (D.apronQ t.val.face) := by
  by_cases j : (D.rate p).Cost s t v k l k' l'
  · by_cases ht : Here C t.val.face
    · have hs : Here C s.val.face := fun _ m => ht (st.1 m)
      obtain ⟨d,can⟩ := (eventually_switch s t 0).exists
      exact enter_over (D.scroll_perform y j hs ht can)
        (larger_hom (D.apronQ_mono st.1) (D.porch_inv_over y hs 0 v k l))
        (D.porch_over y ht d v k' l') (pay_hom (D.bMap_over y j ht can))
    · rw [(D.perform_band_zero y ht ..).eq_of_tgt ((D.perform y).scroll st v k l k' l') 0]
      exact .zero
  · rw [D.scroll_zero y st j]; exact .zero

lemma expand_over (h : k ≤ -a v) :
    ((D.perform y).expand s c a v k l h).over (D.apronQ s.val.face) := by
  dsimp only [expand,perform]
  split
  · next g =>
      exact (D.hatch_inv_over y g.1 g.2).comp
        ((pay_hom (D.ebMap_over y g.1 g.2 h l)).comp (D.porch_over y g.1 c v k l))
  · exact .zero


abbrev skirtQ (F) := C.inBlockQ (C.halo (D.foot F))

lemma apronQ_skirt {F} : D.apronQ F ≤ D.skirtQ F := C.inBlockQ_mono (C.subset_halo _)

lemma skirtQ_mono : Monotone D.skirtQ :=
  fun _ _ h => C.inBlockQ_mono (C.halo_mono (D.foot_mono h))

lemma perform_see_over (s c a I) :
    ((D.perform y).see s c a I).over (D.apronQ s.val.face) := by
  dsimp only [View.see,perform]
  split
  · next g =>
      apply (D.hatch_inv_over y g.1 g.2).comp
      exact D.see_over Y _ _ _ _
  · exact .zero

lemma perform_hom_over {i k} (f : i ⟶ k) :
    ((D.perform y).map f).over (D.skirtQ k.face) := by
  cases f with
  | eyeEdge f =>
    have := D.go_over Y (D.contactY y f)
    rw [Lens.item_face] at this
    exact this
  | carry st c a d b => exact larger_hom D.apronQ_skirt <| D.carry_over y st c a d b
  | scroll st v k l k' l' => exact larger_hom D.apronQ_skirt <| D.scroll_over y st v k l k' l'
  | expand s c a v k l h => exact larger_hom D.apronQ_skirt <| D.expand_over y h
  | see s c a I => exact larger_hom D.apronQ_skirt <| D.perform_see_over y s c a I

lemma performMap_over (j : Y ⟶ Z) (i) :
    ((D.performMap y z j).app i).over (D.skirtQ i.face) := by
  cases i with
  | eye i =>
    have := D.send_over j (D.item i)
    rw [Lens.item_face] at this
    exact this
  | high s c a =>
    by_cases h : Here C s.val.face ∧ (D.rate p).High s c a
    · exact larger_hom D.apronQ_skirt <| enter_over (D.hatch_performMap y z j h.1 h.2) (D.hatch_inv_over y h.1 h.2)
        (D.hatch_over z h.1 h.2) (pay_hom (D.eArrow_over y z j h.1 h.2))
    rw [(D.perform_high_zero y h).eq_of_src ((D.performMap y z j).app _) 0]
    exact .zero
  | band s v k l =>
    by_cases h : Here C s.val.face
    · exact larger_hom D.apronQ_skirt <| enter_over (D.porch_performMap y z j h 0 v k l) (D.porch_inv_over y h 0 v k l)
        (D.porch_over z h 0 v k l) (pay_hom (D.bArrow_over j h 0 v k l))
    rw [(D.perform_band_zero y h v k l).eq_of_src ((D.performMap y z j).app _) 0]
    exact .zero

lemma perform_obj_over (i) : ((D.perform y).obj i).over (D.skirtQ i.face) := by
  have := D.performMap_over y y (𝟙 Y) i
  rw [performMap_id] at this
  exact this

lemma perform_over {A S : Set ℝ} (live : D.live ⊆ S) (axes : A ⊆ S) (cl : C.halo S ⊆ S) :
    (D.perform y).OverOn (fun i => ↑i.face ⊆ A) (C.inBlockQ S) where
  obj hi := larger_obj (C.inBlockQ_mono ((C.halo_mono (Set.union_subset (hi.trans axes) live)).trans cl))
    (D.perform_obj_over y _)
  map f _ hj := larger_hom (C.inBlockQ_mono ((C.halo_mono (Set.union_subset (hj.trans axes) live)).trans cl))
    (D.perform_hom_over y f)

end BSD.P4.Rect.Backdrop

end OAI.NumberTheory.BirchSwinnertonDyer
