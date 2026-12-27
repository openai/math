module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Germ.Germs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Filtered

/-!
# Representation on precision site

A sequence with growth bound gives a section of the exponential
precision object; this is zero iff it locally has decay at rate -1.
Respecting precision-good arrows.

Internal API for Disk comparator.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Prec

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter
open P3 P3.Vol P3.Precision Probe Probe.RAb

section
variable {S : Probe} {i : Index} (X Y : ℕ → Ban ℂ S) {U V : (i.site S).C}

abbrev Seq (U : (i.site S).C) := ∀ n, (X n).obj (U n)

def Rate (b : ℝ) (x : Seq X U) : Prop :=
  ∃ s : ℕ → ℝ, SublinearAt i s ∧
    ∀ᶠ n in i.U, (X n).ball (Real.exp (b*n + s n)) (x n)

def pull (a : V ⟶ U) (x : Seq X U) : Seq X V :=
  fun n => (X n).obj.res (Up.run a n) (x n)

def act (f : ∀ n, X n ⟶ Y n) (x : Seq X U) : Seq Y U :=
  fun n => (f n).hom (x n)

def pack (x : Seq X U) : starObj i X U :=
  RAb.pack _ _ x

def Fit (x : Seq X U) (y : asObj i X U) : Prop :=
  (zone i X 0).part (pack X x) ∧
    (zone i X (-1)).proj (pack X x) =
      (zone i X (-1)).gradeι (zone i X 0) y

variable {X Y}

lemma Rate.pull {x : Seq X U} {b} (h : Rate X b x) (a : V ⟶ U) :
    Rate X b (pull X a x) := by
  rcases h with ⟨s,hs,h⟩
  exact ⟨s,hs,h.mono (fun n => ((X n).ball _).res _)⟩

lemma Rate.add {x y : Seq X U} {b} (h : Rate X b x) (g : Rate X b y) :
    Rate X b (x+y) := by
  rcases h with ⟨s,hs,h⟩
  rcases g with ⟨t,ht,g⟩
  refine ⟨_,(hs.max ht).add (SublinearAt.const 1),?_⟩
  filter_upwards [h,g] with n h g
  refine Part.mono_mem (((X n).gauge.add_ball (Real.exp_pos _).le
    (Real.exp_pos _).le).trans ((X n).gauge.ball_mono ?_)) (Part.mem_add h g)
  change _ ≤ Real.exp (_ + (max (s n) (t n) + 1))
  rw [← add_assoc, Real.exp_add _ 1]
  set a := Real.exp (b*n + max (s n) (t n))
  calc
    _ ≤ a + a := by unfold a; gcongr <;> simp
    _ ≤ _ := by
      rw [← mul_two]
      exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp 1]) (Real.exp_pos _).le

lemma pull_trans {T : (i.site S).C} (x : Seq X U) (a : V ⟶ U) (z : T ⟶ V) :
    ∀ᶠ n in i.U, pull X (z ≫ a) x n = pull X z (pull X a x) n := by
  filter_upwards [Up.run_comp z a] with n hn
  rw [pull, pull, pull, hn, Pre.res_comp]

lemma Rate.congr {x y : Seq X U} {b} (h : Rate X b x)
    (e : ∀ᶠ n in i.U, y n = x n) : Rate X b y := by
  rcases h with ⟨s,hs,h⟩
  exact ⟨s,hs,by filter_upwards [e,h] with n e h; rw [e]; exact h⟩

lemma pack_pull (x : Seq X U) (a : V ⟶ U) :
    pack X (pull X a x) = (starObj i X).res a (pack X x) :=
  (res_pack ..).symm

lemma Rate.part {x : Seq X U} {b} (h : Rate X b x) :
    (zone i X b).part (pack X x) := by
  rcases h with ⟨s,hs,h⟩
  exact Part.mono_mem (star_le_zone _ _ _ hs) (Part.mem_star h)

lemma rate_loc {x : Seq X U} {b} (h : (zone i X b).part (pack X x)) :
    Loc (fun a => Rate X b (pull X a x)) := by
  rw [zone_part, Part.iSup_apply] at h
  apply h.bind
  rintro T a ⟨s,h⟩
  rw [← pack_pull] at h
  exact ((Part.star_pack ..).mp h).mono fun z hz =>
    Rate.congr ⟨_,s.property,hz⟩ (pull_trans x a z)

variable {x : Seq X U} {y : asObj i X U}

lemma Rate.fit (h : Rate X 0 x) : ∃ y, Fit X x y := by
  obtain ⟨a,e⟩ := (Subobject.part_apply ..).mp h.part
  refine ⟨Subobject.gradeπ (zone i X (-1)) (zone i X 0) a,h.part,?_⟩
  rw [← e]
  exact (congr_apply (Subobject.gradeπ_gradeι ..) a).symm

lemma Fit.uniq {z : asObj i X U} (h : Fit X x y) (g : Fit X x z) : y = z :=
  injective _ (h.2.symm.trans g.2)

lemma Fit.congr {x' : Seq X U} (h : Fit X x y) (e : ∀ᶠ n in i.U, x' n = x n) :
    Fit X x' y := by
  rw [Fit, show pack X x' = pack X x from pack_congr e]
  exact h

lemma Fit.add {x' : Seq X U} {y' : asObj i X U} (h : Fit X x y) (g : Fit X x' y') :
    Fit X (x + x') (y + y') := by
  rw [Fit, show pack X (x+x') = pack X x + pack X x' from pack_add ..]
  exact ⟨(zone i X 0).isGroup_part.add h.1 g.1, by
    rw [PreAb.Hom.app_add, PreAb.Hom.app_add, h.2, g.2]⟩

lemma Fit.pull (h : Fit X x y) (a : V ⟶ U) :
    Fit X (pull X a x) ((asObj i X).res a y) := by
  rw [Fit, pack_pull]
  exact ⟨(zone i X 0).part.res _ h.1, by
    rw [← PreAb.Hom.natural, h.2, PreAb.Hom.natural]
    rfl⟩

lemma Fit.kill_iff (h : Fit X x y) :
    y = 0 ↔ (zone i X (-1)).part (pack X x) := by
  rw [← app_eq_iff ((zone i X (-1)).gradeι (zone i X 0)),
    ← h.2, PreAb.Hom.app_zero]
  conv_rhs => rw [← Subobject.kernel_proj (zone i X (-1)), Subobject.part_kernel]
  rfl

lemma fit_loc (y : asObj i X U) :
    Loc (fun a => ∃ x, Fit X x ((asObj i X).res a y)) := by
  apply (loc_surj (Subobject.gradeπ (zone i X (-1)) (zone i X 0)) y).bind
  rintro T a ⟨z,hz⟩
  apply (loc_pack ((zone i X 0).arrow z)).mono
  rintro V b ⟨x,hx⟩
  let t := ((zone i X 0 : (i.site S).RAb)).res b z
  have h1 : pack X x = (zone i X 0).arrow t :=
    hx.trans ((zone i X 0).arrow.natural _ _)
  have h2 : (asObj i X).res (b ≫ a) y =
      Subobject.gradeπ (zone i X (-1)) (zone i X 0) t := by
    rw [Pre.res_comp]
    exact (congrArg ((asObj i X).res b) hz.symm).trans
      ((Subobject.gradeπ (zone i X (-1)) (zone i X 0)).natural _ _)
  refine ⟨x, ?_⟩
  rw [Fit, h1, h2]
  exact ⟨Subobject.arrow_part ..,(congr_apply (Subobject.gradeπ_gradeι ..) t).symm⟩

lemma represent_loc (y : asObj i X U) :
    Loc (fun a => ∃ x, Rate X 0 x ∧ Fit X x ((asObj i X).res a y)) := by
  apply (fit_loc y).bind
  rintro T a ⟨x,hx⟩
  exact (rate_loc hx.1).mono fun b hb => ⟨pull X b x, hb,
    (asObj i X).res_comp b a y ▸ hx.pull b⟩

lemma Fit.act [S.Saturated] (h : Fit X x y) {f : ∀ n, X n ⟶ Y n} (hf : IsGood f) :
    Fit Y (Prec.act X Y f x) (asMap i hf y) := by
  have e : pack Y (Prec.act X Y f x) = starHom i f (pack X x) := (starMap_pack ..).symm
  rw [Fit, e]
  constructor
  · apply Part.mono_mem (Subobject.part_mono (hf.push_le i 0))
    rw [Subobject.part_push]
    exact Part.mem_image _ h.1
  · refine Eq.trans ?_ (congr_apply (Subobject.gradeMap_gradeι
      (starHom i f) (hf.push_le i (-1)) (hf.push_le i 0)) y).symm
    refine (congr_apply (Subobject.proj_quotMap (starHom i f) (hf.push_le i (-1))) _).symm.trans ?_
    exact congrArg ((Subobject.quotMap (starHom i f) (hf.push_le i (-1))).app) h.2

end

open Germ

variable {S : Probe} [S.Saturated] {i : Index}
  {U V : (i.site S).C}
  {P Q : Idx} {d : Disk} {X Y : Entire (Ban ℂ S)}

abbrev stages (P : Idx) (X : Entire (Ban ℂ S)) (n : ℕ) := JetObj (P.n n) X.base

abbrev jet (i : Index) (P : Idx) (X : Entire (Ban ℂ S)) := asObj i (stages P X)

abbrev push (i : Index) (hP : P.Over d) (X : Entire (Ban ℂ S)) :
    jet i P X ⟶ (O i d).obj X := (ι i hP).app X

abbrev Word (P : Idx) (X : Entire (Ban ℂ S)) := Seq (i := i) (stages P X)

def changeChart (Q : Idx) (x : Word P X U) : Word Q X U :=
  act _ _ (fun _ => jump P Q _ _ X.base) x

def move (f : X ⟶ Y) (x : Word P X U) : Word P Y U :=
  act _ _ (fun _ => jAt P _ f) x

lemma changeChart_pull (Q : Idx) (a : V ⟶ U) (x : Word P X U) :
    changeChart Q (pull _ a x) = pull _ a (changeChart Q x) :=
  funext fun _ => ((jump P Q _ _ X.base).hom.natural _ _).symm

variable {x : Word P X U}

noncomputable def put (hP : P.Over d) (x : Word P X U) (h : Rate _ 0 x) :
    ((O i d).obj X).val U :=
  push i hP X h.fit.choose

lemma put_eq (hP : P.Over d) (h : Rate _ 0 x) (y : jet i P X U) (hy : Fit _ x y) :
    put hP x h = push i hP X y :=
  congrArg (fun t => push i hP X t) (h.fit.choose_spec.uniq hy)

lemma put_add (hP : P.Over d) {y : Word P X U} (h : Rate _ 0 x) (g : Rate _ 0 y) :
    put hP (x+y) (h.add g) = put hP x h + put hP y g :=
  (put_eq hP _ _ (h.fit.choose_spec.add g.fit.choose_spec)).trans
    ((push i hP X).app_add _ _)

lemma put_pull (hP : P.Over d) (h : Rate _ 0 x) (a : V ⟶ U) :
    put hP (pull _ a x) (h.pull a) = ((O i d).obj X).res a (put hP x h) :=
  (put_eq hP _ _ (h.fit.choose_spec.pull a)).trans
    ((push i hP X).natural _ _).symm

abbrev jumpPrec (i : Index) (s : P.Steps Q) (X : Entire (Ban ℂ S)) :
    jet i P X ⟶ jet i Q X := (jumpJet i s.1).app X

lemma push_jump (hP : P.Over d) (hQ : Q.Over d) (s : P.Steps Q)
    (t : jet i P X U) :
    push i hQ X (jumpPrec i s X t) = push i hP X t :=
  congr_apply (NatTrans.congr_app (jumpJet_ι i s.1 hQ) X) t

lemma Fit.jump {y : jet i P X U} (h : Fit _ x y) (s : P.Steps Q) :
    Fit _ (changeChart Q x) (jumpPrec i s X y) :=
  h.act (good_jump s.1 X.base)

lemma put_jump (hP : P.Over d) (hQ : Q.Over d) (s : P.Steps Q)
    (h : Rate _ 0 x) (h' : Rate _ 0 (changeChart Q x)) :
    put hQ (changeChart Q x) h' = put hP x h :=
  (put_eq hQ h' _ (h.fit.choose_spec.jump s)).trans
    (push_jump hP hQ s _)

lemma put_acts (hP : P.Over d) (h : Rate _ 0 x) (f : X ⟶ Y) :
    Loc (fun a => ∃ h', put hP (pull _ a (move f x)) h' =
      ((O i d).obj Y).res a ((O i d).map f (put hP x h))) := by
  let t := h.fit.choose
  have hf : Fit _ (move f x) ((asJet i P).map f t) := h.fit.choose_spec.act (good_jAt P f)
  refine (rate_loc hf.1).mono fun a h' => ⟨h', (put_eq hP h' _ (hf.pull a)).trans ?_⟩
  exact ((push i hP Y).natural _ _).symm.trans
    (congrArg _ (congr_apply ((ι i hP).naturality f) t))

private abbrev filtered (i : Index) (X : Entire (Ban ℂ S)) (d : Disk) :=
  RAb.isFilteredColimit (Germs.isColimit d ((diagram i).obj X))

section

variable {J : Type} (R : J → Idx) (over : ∀ j, (R j).Over d)
    (cofinal : ∀ P : Idx, P.Over d → ∃ j, P.Steps (R j))

include cofinal

lemma put_represents (y : ((O i d).obj X).val U) :
    Loc (fun {V} a => ∃ (j : J) (z : Word (R j) X V) (h : Rate _ 0 z),
      put (over j) z h = ((O i d).obj X).res a y) := by
  apply ((filtered i X d).surj y).bind
  rintro V a ⟨P,u,hu⟩
  obtain ⟨j,s⟩ := cofinal P P.property
  apply (represent_loc (jumpPrec i s X u)).mono
  rintro T b ⟨x,h,e⟩
  refine ⟨j,x,h, (put_eq _ _ _ e).trans ?_⟩
  rw [Pre.res_comp]
  exact ((push i (over j) X).natural _ _).symm.trans
    (congrArg _ ((push_jump P.property _ s u).trans hu))

lemma kill_later (hP : P.Over d) (t : jet i P X U) (ht : push i hP X t = 0) :
    Loc (fun a => ∃ (j : J) (s : P.Steps (R j)),
      jumpPrec i s X ((jet i P X).res a t) = 0) := by
  apply ((filtered i X d).inj (j := ⟨P,hP⟩)
    (x := t) (y := 0) (ht.trans (push i hP X).app_zero.symm)).mono
  rintro V a ⟨Q,α,h⟩
  rw [PreAb.res_zero, PreAb.Hom.app_zero] at h
  obtain ⟨j,r⟩ := cofinal Q Q.property
  let F := (diagram i).obj X
  let f : P ⟶ Q.val := (Charts.incl d).map α
  let g := homOfLE r.le
  have s : P.Steps (R j) := by
    rcases Idx.le_iff.mp f.le with e|e
    · rw [e]; exact r
    · exact e.trans r
  refine ⟨j,s,?_⟩
  have w : F.map f ≫ F.map g = jumpPrec i s X :=
    (F.map_comp f g).symm.trans (diagram_obj_map i X s)
  exact (congr_apply w _).symm.trans
    ((congrArg (F.map g).app h).trans (F.map g).app_zero)

include over

lemma put_killed (hP : P.Over d) (h : Rate _ 0 x) :
    put hP x h = 0 ↔
      Loc (fun a => ∃ j, P.Steps (R j) ∧
        Rate _ (-1) (changeChart (R j) (pull _ a x))) := by
  let t := h.fit.choose
  have hf : Fit _ x t := h.fit.choose_spec
  constructor
  · intro e
    apply (kill_later R cofinal hP t e).bind
    rintro V a ⟨j,s,hs⟩
    apply (rate_loc (((hf.pull a).jump s).kill_iff.mp hs)).mono
    intro T b hb
    refine ⟨j,s,hb.congr ?_⟩
    rw [changeChart_pull, changeChart_pull]
    exact pull_trans _ _ _
  · intro e
    apply ((O i d).obj X).sheaf.sep
    apply e.mono
    rintro V a ⟨j,s,hs⟩
    have hz := ((hf.pull a).jump s).kill_iff.mpr hs.part
    rw [PreAb.res_zero]
    refine ((push i hP X).natural a t).trans
      ((push_jump hP (over j) s _).symm.trans ?_)
    rw [hz, PreAb.Hom.app_zero]

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Prec
