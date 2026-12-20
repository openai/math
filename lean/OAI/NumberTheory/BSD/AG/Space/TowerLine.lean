module
public import OAI.NumberTheory.BSD.AG.Space.TowerAffine
public import OAI.NumberTheory.BSD.AG.VB.LineSection
import OAI.NumberTheory.BSD.AG.Space.Induction

/-!
# Sections of lines on towers

Degree-zero continuity without using higher cohomology. For towers over
a QCS base, with all levels relatively affine, sections of the pullback
of a line bundle all descend to a finite level, and equality also occurs
at a finite level. We reason locally on the base.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.AG.Tower

section Aux
variable {A B C : Space}

private theorem valcomp (f : Hom B C) (g : Hom A B) (x : Val C) :
    (f.comp g).val x = g.val (f.val x) := rfl

private def EQ (U : Open A) (x y : Val A) : Prop :=
  ∀ p ∈ U, x p.x = y p.x

private theorem EQ_iff {U : Open A} {x y : Val A} :
    EQ U x y ↔ U.incl.val x = U.incl.val y :=
  ⟨fun h => Val.ext _ _ fun {R} p => h ⟨R,p.val⟩ p.property,
    fun h p hp => congrArg (fun s => s.app (R := p.R) ⟨p.x,hp⟩) h⟩

private theorem EQ.pull {U : Open A} {x y : Val A} (h : EQ U x y) (f : Hom B A) :
    EQ (f.pre U) (f.val x) (f.val y) :=
  fun p hp => h (f.point p) hp

private theorem EQ_mul_iff {U : Open A} {x y z : Val A} (h : IsUnit z) :
    EQ U (z * x) (z * y) ↔ EQ U x y := by
  rw [EQ_iff,EQ_iff,map_mul,map_mul,(h.map U.incl.val).mul_right_inj]

private theorem glue {L : Line A} {U V : Open A} {x y}
    (hx : L.SectionOn U x) (hy : L.SectionOn V y)
    (h : EQ (U ⊓ V) x y) :
    ∃ z, L.SectionOn ((U ⊔ V : Open A) : Set (Point A)) z ∧ EQ U z x ∧ EQ V z y := by
  classical
  let z : Val A := .ofFun fun {R} p => if (⟨R,p⟩ : Point A) ∈ U then x p else y p
  have hu : EQ U z x := fun _ hp => ite_eq_left hp
  have hv : EQ V z y := fun p hp => by
    change (if p ∈ U then _ else _) = _
    split
    · exact h p ⟨‹_›,hp⟩
    · rfl
  refine ⟨z,?_,hu,hv⟩
  rintro p (hp | hp)
  · exact hx.congr U.2 (fun q hq => (hu q hq).symm) p hp
  · exact hy.congr V.2 (fun q hq => (hv q hq).symm) p hp

private theorem zero_iff {U : Open A} {x : Val A} {b : Hom A B} :
    ((0 : Line B).pull b).SectionOn U x ↔ Reg (U.incl.val x) := by
  simp [Line.SectionOn,reg_open_iff]

end Aux

variable {X : ℕ+ → Space} {Y B : Space} {T : Tower X Y}
namespace Base
variable (b : T.Base B)

private def sec (L : Line B) (U : Open B) (i : ℕ+) (x : Val (X i)) : Prop :=
  (L.pull (b.atLevel i)).SectionOn (b.levelOpen U i) x

private structure Good (L : Line B) (U : Open B) : Prop where
  desc {s} (hs : (L.pull b.atTop).SectionOn (b.topOpen U) s) :
    ∃ i x, sec b L U i x ∧ EQ (b.topOpen U) ((T.proj i).val x) s
  eqn {i x y} (hx : sec b L U i x) (hy : sec b L U i y)
    (h : EQ (b.topOpen U) ((T.proj i).val x) ((T.proj i).val y)) :
    ∃ j d, EQ (b.levelOpen U j) ((T.lower i j d).val x) ((T.lower i j d).val y)

private theorem good_zero (U : Open B) [∀ i, Affine (b.levelOpen U i).space] :
    b.Good 0 U where
  desc {s} hs := by
    obtain ⟨i,x,h⟩ := (b.preTower U).reg_descend_affine ⟨_,zero_iff.mp hs⟩
    obtain ⟨t,ht⟩ := (b.levelOpen U i).isOpenImmersion_incl.surjective_val x.val
    refine ⟨i,t,zero_iff.mpr (ht.symm ▸ x.reg),EQ_iff.mpr ?_⟩
    rw [← valcomp,← b.preTower_proj,valcomp,ht]
    exact congrArg O.val h
  eqn {i x y} hx hy h := by
    let f : O (b.levelOpen U i).space := ⟨_,zero_iff.mp hx⟩
    let g : O (b.levelOpen U i).space := ⟨_,zero_iff.mp hy⟩
    have h' := EQ_iff.mp h
    rw [← valcomp,← valcomp,← b.preTower_proj] at h'
    obtain ⟨j,d,e⟩ := (b.preTower U).reg_eq_affine (s := f) (t := g) (O.ext h')
    refine ⟨j,d,EQ_iff.mpr ?_⟩
    rw [← valcomp,← valcomp,← b.preTower_lower]
    exact congrArg O.val e

variable {L : Line B} {U V : Open B}

private theorem good_triv
    [∀ i, Affine (b.levelOpen U i).space]
    (z : (Val B)ˣ)
    (hz : L.SectionOn U z.val)
    (hz' : (-L).SectionOn U (z⁻¹).val) :
    b.Good L U where
  desc {s} hs := by
    have h := (hz'.pull b.atTop).mul hs
    rw [← Line.add_pull,neg_add_cancel] at h
    obtain ⟨i,x,hx,e⟩ := (b.good_zero U).desc h
    refine ⟨i,(b.atLevel i).val z.val * x,?_,?_⟩
    · have h' := (hz.pull (b.atLevel i)).mul hx
      rw [← Line.add_pull,add_zero] at h'
      exact h'
    · rw [map_mul,← valcomp,b.proj]
      apply (EQ_mul_iff ((z⁻¹).isUnit.map b.atTop.val)).mp
      rw [← mul_assoc,← map_mul,z.inv_mul,map_one,one_mul]
      exact e
  eqn {i x y} hx hy h := by
    have hx' := (hz'.pull (b.atLevel i)).mul hx
    have hy' := (hz'.pull (b.atLevel i)).mul hy
    rw [← Line.add_pull,neg_add_cancel] at hx' hy'
    obtain ⟨j,d,e⟩ := (b.good_zero U).eqn hx' hy' (by
      rw [map_mul,map_mul]
      exact (EQ_mul_iff (((z⁻¹).isUnit.map _).map _)).mpr h)
    rw [map_mul,map_mul] at e
    exact ⟨j,d,(EQ_mul_iff (((z⁻¹).isUnit.map _).map _)).mp e⟩

private theorem higher {s} {i x} (hx : sec b L U i x)
    (e : EQ (b.topOpen U) ((T.proj i).val x) s) {j} (d : i ∣ j) :
    sec b L U j ((T.lower i j d).val x) ∧
    EQ (b.topOpen U) ((T.proj j).val ((T.lower i j d).val x)) s := by
  rw [← valcomp,T.lower_comp_proj]
  refine ⟨?_,e⟩
  unfold sec levelOpen
  rw [← b.lower i j d]
  exact Line.SectionOn.pull hx _

private theorem project_eq {i} {x y}
    (e : EQ (b.levelOpen U i) x y) :
    EQ (b.topOpen U) ((T.proj i).val x) ((T.proj i).val y) := by
  unfold topOpen
  rw [← b.proj i]
  exact e.pull _

private theorem higher_eq {i x y j} {d : i ∣ j}
    (e : EQ (b.levelOpen U j) ((T.lower i j d).val x) ((T.lower i j d).val y))
    {k} (d' : j ∣ k) :
    EQ (b.levelOpen U k) ((T.lower i k (d.trans d')).val x)
      ((T.lower i k (d.trans d')).val y) := by
  unfold levelOpen
  rw [← T.lower_comp_lower d d',← b.lower j k d']
  exact e.pull _

private theorem sec_mono {i x} (h : sec b L V i x) (e : U ≤ V) :
    sec b L U i x :=
  fun p hp => h p (e hp)

private theorem good_sup (hu : b.Good L U) (hv : b.Good L V)
    (hw : b.Good L (U ⊓ V)) : b.Good L (U ⊔ V) where
  desc {s} hs := by
    obtain ⟨i,x,hx,ex⟩ := hu.desc (s := s) (fun p hp => hs p (.inl hp))
    obtain ⟨j,y,hy,ey⟩ := hv.desc (s := s) (fun p hp => hs p (.inr hp))
    obtain ⟨h1,e1⟩ := b.higher hx ex (dvd_mul_right i j)
    obtain ⟨h2,e2⟩ := b.higher hy ey (dvd_mul_left j i)
    obtain ⟨k,d,e⟩ := hw.eqn (b.sec_mono h1 inf_le_left)
      (b.sec_mono h2 inf_le_right) (fun p hp => (e1 p hp.1).trans (e2 p hp.2).symm)
    obtain ⟨h1',e1'⟩ := b.higher h1 e1 d
    obtain ⟨h2',e2'⟩ := b.higher h2 e2 d
    obtain ⟨z,hz,k1,k2⟩ := glue h1' h2' e
    refine ⟨k,z,hz,?_⟩
    rintro p (hp | hp)
    · exact (b.project_eq k1 p hp).trans (e1' p hp)
    · exact (b.project_eq k2 p hp).trans (e2' p hp)
  eqn {i x y} hx hy h := by
    obtain ⟨j,d,e⟩ := hu.eqn (b.sec_mono hx le_sup_left)
      (b.sec_mono hy le_sup_left) (fun p hp => h p (.inl hp))
    obtain ⟨k,d',e'⟩ := hv.eqn (b.sec_mono hx le_sup_right)
      (b.sec_mono hy le_sup_right) (fun p hp => h p (.inr hp))
    refine ⟨j*k,d.trans (dvd_mul_right _ _),?_⟩
    rintro p (hp | hp)
    · exact b.higher_eq e (dvd_mul_right _ _) p hp
    · exact b.higher_eq e' (dvd_mul_left _ _) p hp

variable [QCS B] (h : ∀ i, (b.atLevel i).IsAff)
include h

private theorem good (L : Line B) : b.Good L ⊤ := by
  have aux (U : Open B) (a : Affine U.space)
      (z : (Val B)ˣ) (hz : L.SectionOn U z.val) : b.Good L U := by
    have _ : ∀ i, Affine (b.levelOpen U i).space :=
      fun i => Hom.IsAff.affine_pre (h i) U
    refine b.good_triv z hz ?_
    rw [← Line.val_inv_unit]
    exact fun p hp => (hz _ hp).inv (z.isUnit.map (Val.eval p.x))
  refine QCS.induction_around (b.Good L)
    (aux _ (Open.affine_bot B) 1 (fun _ hp => False.elim hp)) ?_
    (fun _ _ _ => b.good_sup)
  intro p
  obtain ⟨U,hU,e⟩ := Line.regAt_iff.mp (L.regAt_frame p)
  exact ⟨U,hU,fun V le a => aux V a _ (e.mono le)⟩

public theorem line_descend (L : Line B) {s : Val Y} (hs : (L.pull b.atTop).Section s) :
    ∃ i t, (L.pull (b.atLevel i)).Section t ∧ (T.proj i).val t = s := by
  obtain ⟨i,t,ht,e⟩ := (b.good h L).desc (hs.sectionOn _)
  exact ⟨i,t,fun p => ht p trivial,Val.ext _ _ fun x => e ⟨_,x⟩ trivial⟩

public theorem line_eq (L : Line B) {i} {s t : Val (X i)}
    (hs : (L.pull (b.atLevel i)).Section s)
    (ht : (L.pull (b.atLevel i)).Section t)
    (he : (T.proj i).val s = (T.proj i).val t) :
    ∃ j d, (T.lower i j d).val s = (T.lower i j d).val t := by
  obtain ⟨j,d,e⟩ := (b.good h L).eqn (i := i) (hs.sectionOn _) (ht.sectionOn _)
    (by rw [he]; exact fun _ _ => rfl)
  exact ⟨j,d,Val.ext _ _ fun x => e ⟨_,x⟩ trivial⟩

end Base

namespace AffineLower

variable (h : T.AffineLower) [QCS (X 1)]
include h

public theorem line_descend (L : Line (X 1)) {s : Val Y}
    (hs : (L.pull (T.proj 1)).Section s) :
    ∃ i t, (L.pull (T.lower 1 i (one_dvd _))).Section t ∧ (T.proj i).val t = s :=
  T.firstBase.line_descend (fun _ => h _ _ _) L hs

public theorem line_eq (L : Line (X 1)) {i} {s t : Val (X i)}
    (hs : (L.pull (T.lower 1 i (one_dvd _))).Section s)
    (ht : (L.pull (T.lower 1 i (one_dvd _))).Section t)
    (he : (T.proj i).val s = (T.proj i).val t) :
    ∃ j d, (T.lower i j d).val s = (T.lower i j d).val t :=
  T.firstBase.line_eq (fun _ => h _ _ _) L hs ht he

public theorem reg_descend (s : O Y) :
    ∃ i t, (T.proj i).reg t = s := by
  obtain ⟨i,t,ht,e⟩ := h.line_descend 0 (s := s.val) (by simpa using s.reg)
  simp only [Line.zero_pull,Line.zero_section_iff] at ht
  exact ⟨i,⟨t,ht⟩,O.ext e⟩

public theorem reg_eq {i} {s t : O (X i)}
    (he : (T.proj i).reg s = (T.proj i).reg t) :
    ∃ j d, (T.lower i j d).reg s = (T.lower i j d).reg t := by
  obtain ⟨j,d,e⟩ := h.line_eq 0 (s := s.val) (t := t.val)
    (by simpa using s.reg) (by simpa using t.reg) (congrArg O.val he)
  exact ⟨j,d,O.ext e⟩

end AffineLower

end OAI.NumberTheory.BSD.AG.Tower
