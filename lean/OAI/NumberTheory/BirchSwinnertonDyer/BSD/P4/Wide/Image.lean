module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Band.BandMapTame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Band.Hom.BandStrict
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Pack

/-! # Image band of a strict projector -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open CategoryTheory _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound



namespace Wide
variable {C : Type*} [Category* C] [Preadditive C]

/-- A retract of an object. -/
structure Notch (X : C) where
  obj : C
  incl : obj ⟶ X
  proj : X ⟶ obj
  incl_proj : incl ≫ proj = 𝟙 _

namespace Notch

attribute [reassoc (attr := simp)] incl_proj

variable {X Y Z : C} (x : Notch X) (y : Notch Y)

instance : IsSplitMono x.incl :=
  ⟨⟨⟨x.proj,x.incl_proj⟩⟩⟩
instance : IsSplitEpi x.proj :=
  ⟨⟨⟨x.incl,x.incl_proj⟩⟩⟩

@[instance_reducible] def packed (P : Pack C) (e : X ⟶ X) (h : e ≫ e = e) :
    Notch X where
  obj := P.im e h
  incl := P.incl e h
  proj := P.proj e h
  incl_proj := P.incl_proj e h

def idemp : X ⟶ X := x.proj ≫ x.incl

@[simp] lemma packed_idemp (P : Pack C) (e : X ⟶ X) (h) :
    (packed P e h).idemp = e := P.proj_incl e h

def act (f : X ⟶ Y) : x.obj ⟶ y.obj :=
  x.incl ≫ f ≫ y.proj

/-- Both squares commute. -/
structure Rel (f : X ⟶ Y) (f' : x.obj ⟶ y.obj) : Prop where
  incl : f' ≫ y.incl = x.incl ≫ f
  proj : f ≫ y.proj = x.proj ≫ f'

attribute [reassoc] Rel.incl Rel.proj

variable {f : X ⟶ Y} {g : Y ⟶ Z}

section
omit [Preadditive C]

lemma act_id : x.act x (𝟙 _) = 𝟙 _ := by simp [act]

lemma rel (h : x.idemp ≫ f = f ≫ y.idemp) : x.Rel y f (x.act y f) where
  incl := by
    simp only [act, Category.assoc]
    rw [← idemp,← h, idemp, Category.assoc x.proj, incl_proj_assoc]
  proj := by
    rw [act, ← Category.assoc x.proj, ← idemp, ← Category.assoc, h]
    simp [idemp]

end
variable {x y} {z : Notch Z} {f' : x.obj ⟶ y.obj} {g' : y.obj ⟶ z.obj}

omit [Preadditive C] in
lemma Rel.left (hf : x.Rel y f f') (z : Notch Z) (g : Y ⟶ Z) :
    f' ≫ y.act z g = x.act z (f ≫ g) := by
  rw [act,hf.incl_assoc,act,Category.assoc]

omit [Preadditive C] in
lemma Rel.right (hg : y.Rel z g g') (x : Notch X) (f : X ⟶ Y) :
    x.act y f ≫ g' = x.act z (f ≫ g) := by
  rw [act,Category.assoc, Category.assoc,← hg.proj,act,Category.assoc]

/-- A retract of a split exact sequence splits. -/
@[instance_reducible] def split (S : Splitting f g)
    (hf : x.Rel y f f') (hg : y.Rel z g g') :
    Splitting f' g' where
  r := y.act x S.r
  s := z.act y S.s
  zero := by
    rw [← cancel_mono z.incl, Category.assoc,hg.incl,hf.incl_assoc,S.zero]
    simp
  i_r := by rw [hf.left,S.i_r,act_id]
  s_p := by rw [hg.right,S.s_p,act_id]
  total := by
    rw [hf.right,hg.left,← y.act_id,← S.total]
    simp [act]

end Notch

namespace Band

/-- Data to build an image. -/
structure Image (B : Band C) where
  frame : B.Frame
  e : B ⟶ B
  fits : e.Fits 1
  idem : e ≫ e = e

namespace Image

variable {B : Band C} (P : Pack C) (x : Image B)

def chunk (k l) : B.B k l ⟶ B.B k l :=
  x.e.app (x.fits.refl k) (x.fits.refl l)

lemma chunk_idem (k l) : x.chunk k l ≫ x.chunk k l = x.chunk k l := by
  rw [chunk, Hom.app_app]; exact Hom.congr_app x.idem ..

@[instance_reducible] def slot (k l) : Notch (B.B k l) :=
  Notch.packed P _ (x.chunk_idem k l)
variable {k l k' l' : ℝ}

def tr (a : k' ≤ k) (b : l' ≤ l) :
    (x.slot P k l).obj ⟶ (x.slot P k' l').obj :=
  (x.slot P k l).act _ (B.tr a b)

lemma rel (a : k' ≤ k) (b : l' ≤ l) :
    (x.slot P k l).Rel (x.slot P k' l') (B.tr a b) (x.tr P a b) :=
  Notch.rel _ _ (by
    simp only [slot,Notch.packed_idemp,chunk,Hom.app_tr,Hom.tr_app])

@[instance_reducible] def band : Band C where
  B k l := (x.slot P k l).obj
  tr a b := x.tr P a b
  empty h := by
    rw [Limits.IsZero.iff_id_eq_zero, ← cancel_mono (x.slot P _ _).incl]
    exact (B.empty h).eq_of_tgt _ _
  tr_refl k l := by rw [tr,B.tr_refl,Notch.act_id]
  tr_tr a b c d := by
    conv_lhs => rhs; rw [tr]
    rw [(x.rel P a b).left,B.tr_tr]
    rfl
  concat _ _ _ a b :=
    (Notch.split (x.frame.split a b) (x.rel P ..) (x.rel P ..)).ses

@[instance_reducible] def basis : (x.band P).Frame where
  split a b := Notch.split (x.frame.split a b) (x.rel P ..) (x.rel P ..)

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Band.Hom

def incl : x.band P ⟶ B :=
  (Rep.strict (fun k l => (x.slot P k l).incl)
    (fun a b => (x.rel P a b).incl)).hom

def proj : B ⟶ x.band P :=
  (Rep.strict (fun k l => (x.slot P k l).proj)
    (fun a b => (x.rel P a b).proj)).hom

theorem incl_fits : (x.incl P).Fits 1 := Rep.strict_fits _ _
theorem proj_fits : (x.proj P).Fits 1 := Rep.strict_fits _ _

lemma incl_app (k l) :
    (x.incl P).app ((x.incl_fits P).refl k) ((x.incl_fits P).refl l) =
      (x.slot P k l).incl :=
  Rep.strict_app _ _ _ _

lemma proj_app (k l) :
    (x.proj P).app ((x.proj_fits P).refl k) ((x.proj_fits P).refl l) =
      (x.slot P k l).proj :=
  Rep.strict_app _ _ _ _

@[reassoc] theorem proj_incl : x.proj P ≫ x.incl P = x.e := by
  apply Hom.ext
  intro k l
  have a := (x.proj_fits P).refl
  have b := (x.incl_fits P).refl
  refine ⟨k,l,(a k).comp (b k),(a l).comp (b l),x.fits.refl k,x.fits.refl l,?_⟩
  rw [← app_app (a k) (a l) (b k) (b l),proj_app,incl_app]
  exact P.proj_incl (x.chunk k l) _

@[reassoc] theorem incl_proj : x.incl P ≫ x.proj P = 𝟙 _ := by
  apply Hom.ext
  intro k l
  have a := (x.incl_fits P).refl
  have b := (x.proj_fits P).refl
  have c := (Fits.id (x.band P)).refl
  refine ⟨k,l,(a k).comp (b k),(a l).comp (b l),c k,c l,?_⟩
  rw [← app_app (a k) (a l) (b k) (b l),incl_app,proj_app,Notch.incl_proj]
  simp
  rfl

variable {I : Type} {B : I → Band C}

structure Tame (T : TameSys C) (u : I → ℝ) (x : ∀ i, Image (B i)) : Prop where
  frame : Frame.Tame T u (fun i => (x i).frame)
  e : MapTame T u (fun i => (x i).e)
namespace Tame
variable {T : TameSys C} {u : I → ℝ} {x : ∀ i, Image (B i)}
    (h : Tame T u x)
include h

lemma reindex {J : Type} (r : J → I) {w} (d : Poly w (u ∘ r)) :
    Tame T w (fun i => x (r i)) :=
  ⟨(h.frame.reindex r).mono d,(h.e.reindex r).mono d⟩

variable {k l : I → ℝ}

lemma chunk (mk : Moderate u k) (ml : Moderate u l) :
    T.GoodMap u (fun i => (x i).chunk (k i) (l i)) :=
  h.e.here.app mk ml mk ml (fun i => (x i).fits.refl _) (fun i => (x i).fits.refl _)

variable [T.Packs P]

lemma slot_incl (mk : Moderate u k) (ml : Moderate u l) :
    T.GoodMap u (fun i => ((x i).slot P (k i) (l i)).incl) :=
  TameSys.Packs.incl _ (h.frame.here.obj.B mk ml) (h.chunk mk ml)

lemma slot_proj (mk : Moderate u k) (ml : Moderate u l) :
    T.GoodMap u (fun i => ((x i).slot P (k i) (l i)).proj) :=
  TameSys.Packs.proj _ (h.frame.here.obj.B mk ml) (h.chunk mk ml)

variable [T.Law]

lemma basis_here :
    Frame.Test T u (fun i => (x i).basis P) where
  obj := {
    B mk ml := TameSys.Packs.im _ (h.frame.here.obj.B mk ml) (h.chunk mk ml)
    tr mk ml mk' ml' a b := (h.slot_incl P mk ml).comp
      ((h.frame.here.obj.tr mk ml mk' ml' a b).comp (h.slot_proj P mk' ml'))
  }
  split mk ml mm a b :=
    let s := h.frame.here.split mk ml mm a b
    ⟨(h.slot_incl P mk mm).comp (s.r.comp (h.slot_proj P ml mm)),
     (h.slot_incl P mk ml).comp (s.s.comp (h.slot_proj P mk mm))⟩

theorem basis :
    Frame.Tame T u (fun i => (x i).basis P) :=
  fun _ _ r d => (h.reindex r d).basis_here P

theorem incl :
    MapTame T u (fun i => (x i).incl P) := by
  intro _ _ r d
  have g := h.reindex r d
  refine .of_strict (g.basis P) g.frame (fun _ => incl_fits _ _) fun mk ml => ?_
  simp only [incl_app]
  exact g.slot_incl P mk ml

theorem proj :
    MapTame T u (fun i => (x i).proj P) := by
  intro _ _ r d
  have g := h.reindex r d
  refine .of_strict g.frame (g.basis P) (fun _ => proj_fits _ _) fun mk ml => ?_
  simp only [proj_app]
  exact g.slot_proj P mk ml

end Tame
end Image
end Band
end Wide
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
