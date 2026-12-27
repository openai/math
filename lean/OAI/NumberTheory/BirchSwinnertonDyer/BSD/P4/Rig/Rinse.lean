module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.GraftScore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.GInv

/-!
# Contracting homotopies in sensed lift problems

`Rig.Rinse` asks for a square-zero operator and its contracting
homotopy, both lifting. In a lift-split short exact sequence with
square-zero operators lifting:

* Rinsing on left and middle terms implies it on right term.
* If rinsing on right term and if the injection factors (liftably
  and respecting operators) through some rinseable object,
  then rinsing on left term.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Rig
open _root_.CategoryTheory CategoryTheory Limits Preadditive SharedCat

variable {P C : Type*} [Category* P] [Category* C] [Preadditive C]
    {F : P ⥤ C}
    {X Y : C} {d : X ⟶ X} {e : Y ⟶ Y}
    {x : Rig F X} {y : Rig F Y}

structure Rinse (x : Rig F X) (d : X ⟶ X) : Prop where
  lift : x.Lift x d
  sq : d ≫ d = 0
  contract : ∃ h, x.Lift x h ∧ d ≫ h + h ≫ d = 𝟙 X

lemma Rinse.retract {i : X ⟶ Y} {p : Y ⟶ X}
    (hi : x.Lift y i) (hp : y.Lift x p)
    (wi : d ≫ i = i ≫ e) (wp : e ≫ p = p ≫ d) (w : i ≫ p = 𝟙 _)
    (h : y.Rinse e) :
    x.Rinse d := by
  obtain ⟨k,l,m⟩ := h.contract
  refine ⟨(hi.comp (h.lift.comp hp)).congr ?_,?_,_,hi.comp (l.comp hp),?_⟩
  · rw [wp,← Category.assoc,w,Category.id_comp]
  · rw [← Category.comp_id (d ≫ d), ← w, Category.assoc,
      reassoc_of% wi,reassoc_of% wi,reassoc_of% h.sq]; simp
  · rw [reassoc_of% wi,Category.assoc,Category.assoc,← wp]
    simpa [comp_add,add_comp,w] using congrArg (fun t => i ≫ t ≫ p) m

lemma Rinse.conjugate {i : X ≅ Y} (hi : x.LIso y i)
    (wi : d ≫ i.hom = i.hom ≫ e)
    (h : y.Rinse e) :
    x.Rinse d :=
  h.retract hi.hom hi.inv wi
    (by rw [← cancel_epi i.hom,← Category.assoc,← wi]; simp)
    i.hom_inv_id

lemma Rinse.replace {t : Rig F X} (ht : x.LIso t (.refl _)) (h : x.Rinse d) :
    t.Rinse d :=
  h.conjugate ht.symm (by simp)

lemma Rinse.map {Q D : Type*} [Category* Q] [Category* D] [Preadditive D]
    {G : Q ⥤ D} (H : C ⥤ D) [H.Additive] {z : Rig G (H.obj X)}
    (p : ∀ {f}, x.Lift x f → z.Lift z (H.map f)) (h : x.Rinse d) :
    z.Rinse (H.map d) :=
  let ⟨_,l,m⟩ := h.contract
  ⟨p h.lift,by rw [← H.map_comp,h.sq,H.map_zero],_,p l,
    by rw [← H.map_comp,← H.map_comp,← H.map_add,m,H.map_id]⟩

private lemma contractor (h : AbsExact d d) :
    ∃ k, d ≫ k + k ≫ d = 𝟙 _ := by
  obtain ⟨a,b,w⟩ := h.weak
  have l : d ≫ a ≫ d = d := by
    simpa [comp_add,reassoc_of% h.zero] using congrArg (d ≫ ·) w.symm
  have r : d ≫ b ≫ d = d := by
    simpa [add_comp,h.zero] using congrArg (· ≫ d) w.symm
  exact ⟨a ≫ d ≫ b,by rw [reassoc_of% l,Category.assoc,Category.assoc,r,add_comm]; exact w.symm⟩

variable [Preadditive P] [F.Additive]

lemma Rinse.abs_exact (h : x.Rinse d) (inj : Function.Injective (x.ap x))
    {f} (w : x.ap x f = d) : AbsExact f f := by
  obtain ⟨_,⟨k,rfl⟩,m⟩ := h.contract
  exact ⟨inj (by rw [ap_comp x x x,ap_zero,w,h.sq]),k,k,
    inj (by rw [ap_id,ap_add,ap_comp x x x,ap_comp x x x,w,add_comm,m])⟩

lemma Rinse.of_abs {f} (h : AbsExact f f) (w : x.ap x f = d) : x.Rinse d := by
  obtain ⟨k,m⟩ := contractor h
  subst d
  exact ⟨x.lift_ap x f,by rw [← ap_comp,h.zero,ap_zero],_,x.lift_ap x k,
    by rw [← ap_comp, ← ap_comp,← ap_add,m,ap_id]⟩

end BSD.P4.Rig

namespace BSD.P4.Rig
open _root_.CategoryTheory CategoryTheory Limits Preadditive P2

variable {P C : Type*} [Category* P] [Preadditive P] [Category* C] [Abelian C]
    {S : P ⥤ C} [S.Additive]
    {X Y Z W : C}
    {x : Rig S X} {y : Rig S Y} {z : Rig S Z} {w : Rig S W}
    {i : X ⟶ Y} {p : Y ⟶ Z}
    {A : X ⟶ X} {B : Y ⟶ Y} {D : Z ⟶ Z}

omit [Preadditive P] [S.Additive] in
lemma LSM.of_rinse (h : x.LSM y i)
    (b : y.Rinse B) (e : A ≫ i = i ≫ B) :
    x.Lift x A ∧ A ≫ A = 0 := by
  have := h.split
  exact ⟨h.lift_of_comp (by rw [e]; exact h.lift.comp b.lift),
    (cancel_mono i).mp (by rw [Category.assoc,e,reassoc_of% e,b.sq]; simp)⟩

variable (wi : A ≫ i = i ≫ B) (wp : B ≫ p = p ≫ D)

include wi in
lemma LSM.retraction (h : x.LSM y i) (a : x.Rinse A)
    (b : y.Lift y B ∧ B ≫ B = 0) :
    ∃ r, y.Lift x r ∧ B ≫ r = r ≫ A ∧ i ≫ r = 𝟙 _ := by
  obtain ⟨k,hk,ek⟩ := a.contract
  obtain ⟨r,hr,er⟩ := h.exists_ret
  refine ⟨_,(b.1.comp (hr.comp hk)).add (hr.comp (hk.comp a.lift)), ?_, ?_⟩
  · simp [comp_add,add_comp,reassoc_of% b.2,a.sq]
  · rw [comp_add,reassoc_of% wi.symm,reassoc_of% er,reassoc_of% er]
    simp [ek]

include wp in
lemma LSE.section' (h : y.LSE z p) (d : z.Rinse D)
    (b : y.Lift y B ∧ B ≫ B = 0) :
    ∃ s, z.Lift y s ∧ D ≫ s = s ≫ B ∧ s ≫ p = 𝟙 _ := by
  obtain ⟨k,hk,ek⟩ := d.contract
  obtain ⟨s,hs,es⟩ := h.exists_sec
  refine ⟨_,(d.lift.comp (hk.comp hs)).add (hk.comp (hs.comp b.1)), ?_, ?_⟩
  · simp [comp_add,add_comp,b.2,reassoc_of% d.sq]
  · simp [add_comp,es,wp,reassoc_of% es,ek]

include wi wp

lemma LSES.right (h : x.LSES y z i p) (a : x.Rinse A)
    (b : y.Lift y B ∧ B ≫ B = 0) :
    ∃ s, z.Lift y s ∧ D ≫ s = s ≫ B ∧ s ≫ p = 𝟙 _ := by
  obtain ⟨r,hr,wr,er⟩ := h.lsm.retraction wi a b
  let q := 𝟙 Y - r ≫ i
  have := h.ses.epi
  refine ⟨h.ses.desc q (by simp [q,comp_sub,reassoc_of% er]), ?_, ?_, ?_⟩
  · apply h.lse.lift_of_comp
    rw [IsSES.g_desc]
    exact y.lift_id.sub (hr.comp h.lsm.lift)
  · rw [← cancel_epi p,reassoc_of% wp.symm,IsSES.g_desc,IsSES.g_desc_assoc]
    simp [q,comp_sub,sub_comp,reassoc_of% wr,wi]
  · rw [← cancel_epi p,IsSES.g_desc_assoc]
    simp [q,sub_comp,h.ses.zero]

lemma LSES.left (h : x.LSES y z i p) (d : z.Rinse D)
    (b : y.Lift y B ∧ B ≫ B = 0) :
    ∃ r, y.Lift x r ∧ B ≫ r = r ≫ A ∧ i ≫ r = 𝟙 _ := by
  obtain ⟨s,hs,ws,es⟩ := h.lse.section' wp d b
  let q := 𝟙 Y - p ≫ s
  have := h.ses.mono
  refine ⟨h.ses.lift q (by simp [q,sub_comp,es]), ?_, ?_, ?_⟩
  · apply h.lsm.lift_of_comp
    rw [IsSES.lift_f]
    exact y.lift_id.sub (h.lse.lift.comp hs)
  · rw [← cancel_mono i,Category.assoc,Category.assoc _ A i,wi,
      IsSES.lift_f,IsSES.lift_f_assoc]
    simp [q,comp_sub,sub_comp,reassoc_of% wp,ws]
  · rw [← cancel_mono i,Category.assoc,IsSES.lift_f]
    simp [q,comp_sub,h.ses.zero_assoc]

lemma LSES.coker (h : x.LSES y z i p)
    (a : x.Rinse A) (b : y.Rinse B) :
    z.Rinse D :=
  let ⟨_,hs,ws,es⟩ := h.right wi wp a ⟨b.lift,b.sq⟩
  b.retract hs h.lse.lift ws wp es

omit wi in
lemma LSES.factor (h : x.LSES y z i p)
    {H : W ⟶ W} {f : X ⟶ W} {g : W ⟶ Y}
    (i_eq : f ≫ g = i) (hf : x.Lift w f) (hg : w.Lift y g)
    (wf : A ≫ f = f ≫ H) (wg : H ≫ g = g ≫ B)
    (t : w.Rinse H)
    (b : y.Lift y B ∧ B ≫ B = 0)
    (d : z.Rinse D) :
    x.Rinse A := by
  have wi : A ≫ i = i ≫ B := by rw [← i_eq,reassoc_of% wf,wg,Category.assoc]
  obtain ⟨_,hr,wr,er⟩ := h.left wi wp d b
  exact t.retract hf (hg.comp hr) wf
    (by rw [reassoc_of% wg,wr,Category.assoc])
    (by rw [reassoc_of% i_eq,er])

end BSD.P4.Rig

end OAI.NumberTheory.BirchSwinnertonDyer
