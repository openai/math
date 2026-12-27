module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.OddTest.Betti.Color
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Knot.KnotWaist
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.FatEpic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Ops
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.More.Laws
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Over

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.High
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Capture.Glint
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Rebound.Betti

/-!
# Scalar prophecy through a unary Betti reading
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P3.OddTest.Betti

open _root_.CategoryTheory CategoryTheory Limits Log P2 SharedCat Rebound


variable {Z : Realization} {X X' Y Y' D : Log.Raw Z.A}
variable (k : Knot X D Y)

def slice (i : D.shape) : Y ⟶ X :=
  k.map (.waist X _) (𝟙 X) (Raw.row (𝟙 D) i)

def stuff (i : D.shape) : X ⟶ Y :=
  (Knot.waist X _).map k (𝟙 X) (D.dot i).hom

def slices (u : Family X) : Family Y :=
  Finset.univ.inf (fun i => pull (slice k i) u)

lemma pp_slices {u : Family X} (h : PP u) : PP (slices k u) :=
  pp_inf (fun _ => h.pull _) _

variable {k}
variable {S T U : Subring Z.A} (cross : Cross S T U)
variable {k' : Knot X' D Y'} (tight : k.Tight) (tight' : k'.Tight)
variable (hx : X.over S) (hx' : X'.over S) (hd : D.over T)

private lemma hem : Knot.Simple (vunit (Raw Z.A)) := Knot.simple_unit

include cross tight hx hd in
lemma stitch : ∑ i, slice k i ≫ stuff k i = 𝟙 _ := by
  have h (i) : slice k i ≫ stuff k i =
      k.map k (𝟙 X) (Raw.row (𝟙 D) i ≫ (Raw.col (𝟙 D) i).hom) := by
    erw [slice, stuff, (hem.tight X).map_comp k k cross hx hx.id (hd.dot i), Category.id_comp]
    rfl
  let L : (D ⟶ D) →+ (Y ⟶ Y) := .mk' _ (k.map_add₂ k (𝟙 X))
  simp_rw [h]
  erw [← map_sum L, Raw.sum_row_col, Category.id_comp]
  exact tight.map_id

variable {f : X ⟶ X'} (hf : f.over S)
include cross tight tight' hx hx' hd hf

omit tight in
lemma slice_sq (i) :
    k.map k' f (𝟙 D) ≫ slice k' i = slice k i ≫ f := by
  have hr : (Raw.row (𝟙 D) i).over T := fun _ _ => hd ..
  rw [slice, slice, tight'.map_comp _ _ cross hx' hf hr, Category.id_comp,
    Category.comp_id]
  conv_rhs => rw [← hem.waist_map f]
  rw [(hem.tight X).map_comp _ _ cross hx hx.id (hem.over T).id, Category.id_comp,
    Category.comp_id]

omit tight' in
lemma stuff_sq (i) :
    stuff k i ≫ k.map k' f (𝟙 D) = f ≫ stuff k' i := by
  rw [stuff, stuff, tight.map_comp _ _ cross hx hx.id hd.id,
    Category.comp_id, Category.id_comp]
  conv_rhs => rw [← hem.waist_map f]
  rw [(hem.tight X').map_comp _ _ cross hx' hf (hd.dot i), Category.id_comp, Category.comp_id]

omit cross tight tight' hx hx' hd hf in
lemma maps_range {s : X ⟶ Y} {u : X ⟶ X'} {v : Y ⟶ Y'} {t : X' ⟶ Y'}
    (h : s ≫ v = u ≫ t) : Maps t (range u) (range v) := by
  intro p n
  rw [range, range, ← Subobject.push_top, ← Subobject.push_top]
  exact (Subobject.MapsTo.top ((Z.eye p n).map s) _).sq_push ((CommSq.mk h).map _).w

lemma slices_range :
    slices k' (range f) = range (k.map k' f (𝟙 D)) :=
  Bounces.pull_eq (stitch cross tight' hx' hd)
    (fun i => maps_range (slice_sq cross tight' hx hx' hd hf i).symm)
    (fun i => maps_range (stuff_sq cross tight hx hx' hd hf i))

omit cross tight tight' hx hx' hd hf

lemma push_range (f : X ⟶ Y) (g : Y ⟶ X') :
    push g (range f) = range (f ≫ g) := by
  funext p n
  rw [push, range, range, ← Subobject.push_top, ← Subobject.push_top, Functor.map_comp,
    Subobject.push_comp]

lemma range_comp_of_split (f : X ⟶ Y) (e : SplitEpi f) (g : Y ⟶ X') :
    range (f ≫ g) = range g := by
  funext p n
  simp only [range, Functor.map_comp]
  have := (e.map (Z.eye p n)).epi
  rw [← Subobject.push_top, Subobject.push_comp, Subobject.push_top,
    Subobject.image_eq_top_iff.mpr this, Subobject.push_top]

end BSD.P3.OddTest.Betti

namespace BSD.P3.OddTest.Betti

open _root_.CategoryTheory CategoryTheory Limits Log P2 SharedCat Rebound P4


variable {C : Context} {X Y : Ribbon} {D : C.R.Rect} {c : ℝ} {a : Wide.Pole (Place ℚ)}

section More

variable (m : Ribbon.More C X D Y)
variable (ha : (sys C X c).High a)

lemma record_over (hx : X.Valid C) (k : ℝ) :
    (record hx ha k).over (C.inBlock (X.axes C)) :=
  ((show (star X c).Valid C from hx.tag _).wide_over.read v k ha le_rfl).comp
    ((Ribbon.betaRow_over hx Tate c ()).app _ _)

lemma record_map (k : ℝ) :
    ((star X c).peelE C D (star Y c) a).map
        ((X.tag 1).peelB C D (Y.tag 1) v (-a v) k)
        (record m.src ha k) (𝟙 _) =
      record m.tgt ((m.prim Tate c).high ha) k := by
  have s := m.prim Tate c
  have t := m.betaRow Tate c ()
  have f := Ribbon.betaRow_fits m.src Tate c ()
  erw [record, record, ← s.laws.read v k ha le_rfl,
    ← t.app (f.refl _) (f.refl _), (s.tightB ..).map_comp _ _ s.cross
      (s.src.over_B _ _ _) (s.src.wide_over.read v k ha le_rfl) s.over_specs.id, Category.id_comp]
  rfl

def amplify {k} (s : Prophecy m.src ha k) :
    Prophecy m.tgt ((m.prim Tate c).high ha) k where
  formula := slices ((X.tag 1).peelB C D (Y.tag 1) v (-a v) k) s.formula
  pp := pp_slices _ s.pp
  sound := by
    have p := m.prim Tate c
    have q := m.tag 1
    rw [s.sound, ← record_map m ha k]
    exact slices_range m.cross (p.tightE ha) (q.tightB ..)
      (p.src.over_E ha) (q.src.over_B _ _ _) m.over_specs (record_over ha m.src k)

end More

namespace Fit

abbrev rect (X : Ribbon) := X.keep ∅

variable (h : Fit C X c a)
include h

lemma ok : (rect X).Valid C := h.fat.valid h.valid ∅

abbrev res (C : Context) (X : Ribbon) (c : ℝ) :=
  Ribbon.res C (star (rect X) c) (star X c)

abbrev bare (C : Context) (X : Ribbon) :=
  (Ribbon.res C ((rect X).tag 1) (X.tag 1)).localMap v

def epic (h : Fit C X c a) : Wide.Epic (res C X c) :=
  Ribbon.Fat.epic (X := star X c) h.fat (h.valid.tag _) ∅

lemma paid : h.epic.ceil ≤ Wide.deg a := by
  rw [epic, Ribbon.Fat.epic_ceil]
  exact h.above

lemma rectHigh : (sys C (rect X) c).High a := h.epic.x.trans h.paid

lemma bare_fits : (bare C X).Fits 1 :=
  (Ribbon.Restrict.keep (X.tag 1) ∅).fits (h.ok.tag _) (h.valid.tag _) v

lemma compat :
    (res C X c).localMap v ≫ (color h.valid c).hom =
      (color h.ok c).hom ≫ bare C X := by
  rw [sign h.ok h.valid (s := 1), Units.val_one, one_smul]
  · exact (Ribbon.Restrict.keep (star X c) ∅).link (h.ok.tag _) (h.valid.tag _)
  · exact (Ribbon.Restrict.keep (X.betti Tate.obj) ∅).link (h.ok.tag _) (h.valid.tag _)
  · exact (Ribbon.Restrict.keep (X.tag 1) ∅).link (h.ok.tag _) (h.valid.tag _)
  · intro t g _
    rw [show (rect X).star.root = _ from (rfl : _ = X.star.root), div_self', map_one]

abbrev ignite := (res C X c).onE h.rectHigh h.high (h.epic.fits.refl _)

def flash (k : ℝ) :
    (band C (rect X)).B (-a v) k ⟶ (band C X).B (-a v) k :=
  (bare C X).app (h.bare_fits.refl _) (h.bare_fits.refl _)

omit h in
private lemma square
    {P : Type*} [Category* P] [Preadditive P]
    {U V : Wide (Place ℚ) P} (f : U ⟶ V) (fits : f.Fits 1)
    {A B : Wide.Band P} {g : A ⟶ B} (G : g.Fits 1)
    {l : U.band v ⟶ A} {r : V.band v ⟶ B} (L : l.Fits 1) (R : r.Fits 1)
    (sq : f.localMap v ≫ r = l ≫ g)
    (uh : U.High a) (vh : V.High a) (k) :
    (U.read v k uh le_rfl ≫ l.app (L.refl _) (L.refl _)) ≫
        g.app (G.refl _) (G.refl _) =
      f.onE uh vh (fits.refl _) ≫ V.read v k vh le_rfl ≫ r.app (R.refl _) (R.refl _) := by
  rw [← Wide.Hom.read_app_assoc _ _ _ _ v ((fits v).refl k), Category.assoc,
    Wide.Band.Hom.app_app, Wide.Band.Hom.app_app, Wide.Band.Hom.congr_app sq]

lemma record_flash (k) :
    record h.ok h.rectHigh k ≫ h.flash k = h.ignite ≫ record h.valid h.high k :=
  square _ h.epic.fits h.bare_fits (color_fits h.ok c) (color_fits h.valid c)
    h.compat h.rectHigh h.high k

def activate {k} (s : Prophecy h.ok h.rectHigh k) :
    Prophecy h.valid h.high k where
  formula := push (h.flash k) s.formula
  pp := s.pp.push _
  sound := by
    rw [s.sound, push_range, h.record_flash]
    exact range_comp_of_split _ (h.epic.split h.paid) _

omit h in
/-- With activated leaves forgotten, only the root face remains. -/
lemma rect_face (X : Ribbon) : (rect X).star.face = {(rect X).star.root} := by
  ext i; simp [rect, Ribbon.mem_face_keep]
  rintro rfl; exact X.star.root_mem

abbrev unary (C : Context) (X : Ribbon) := (rect X).crop C {(rect X).star.root}

lemma more :
    Ribbon.More C (unary C X) ((rect X).fringe C {(rect X).star.root}) (rect X) :=
  h.ok.more (by simp [rect_face])

lemma unary_base (i : ℝ) : (unary C X).base i = C.R.ref := by
  classical
  simp only [unary, Ribbon.base_crop, Set.mem_singleton_iff]
  split
  · subst i; exact h.ref
  · rfl

lemma unaryHigh : (sys C (unary C X) c).High a :=
  (h.more.prim Tate c).high_iff.mp h.rectHigh

def compose {k} (s : Prophecy h.more.src h.unaryHigh k) :
    Prophecy h.valid h.high k :=
  h.activate (amplify h.more h.unaryHigh s)

end Fit

open P5.Capture


open Real

def curtain (a : FieldPole) : Odd.Backdrop :=
  ⟨a - Finsupp.single far (a far), by simp [far]⟩

lemma cloth (C : Context) (a : FieldPole) :
    C.R.ref + Pole.uniform a = (curtain a).atDepth (start C a) := by
  simp only [Odd.Backdrop.atDepth,Odd.Backdrop.pole,curtain,start,
    Pole.uniform_sub,Pole.uniform_single,sub_smul,neg_smul]
  change C.R.b • Pole.atBase far + _ = _
  abel

/-- Use the unary sheet of equations, in scalar ribbon coordinates. -/
def leaf (s : Solo C X) (ha : (sys C X c).High a) (k : ℝ) :
    Prophecy s.valid ha k where
  formula := push (row C Tate X a k () ≫ (s.glint a k).inv)
    (C.R.sheet X.star.root Tate (curtain a) (exp c) (start C a) (stop C k))
  pp := (pp_sheet C.R Tate Primary.low_tate _ _ (exp_pos _) _ _).push _
  sound := by
    have e : range (s.ink ha k) =
        C.R.sheet X.star.root Tate (curtain a) (exp c) (start C a) (stop C k) := by
      funext p n
      rw [range,s.ink_image,cloth,Realization.sheet,log_exp]
    rw [← e, push_range, s.ink_row_assoc, Iso.hom_inv_id, Category.comp_id]
    rfl

lemma Fit.solo (h : Fit C X c a) : Solo C (unary C X) where
  valid := h.more.src
  face := rect_face X
  base := h.unary_base

def spell (h : Fit C X c a) (k : ℝ) :
    Prophecy h.valid h.high k :=
  h.compose (leaf h.solo h.unaryHigh k)

end BSD.P3.OddTest.Betti

end OAI.NumberTheory.BirchSwinnertonDyer
