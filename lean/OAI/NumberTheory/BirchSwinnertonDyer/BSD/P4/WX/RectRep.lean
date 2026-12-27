module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.PlotsRect
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Box.CapturesG.CaptureVec
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.SpectatorScalar
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.RectanglePt

/-!
# Section comparison at rectangles
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
open P2 Log SharedCat _root_.CategoryTheory CategoryTheory

attribute [local instance 2000] Preorder.smallCategory

variable {C : Context} (W : WX C)

/-- The original frame's rectangle presentation, in a test window. -/
abbrev rectDeck : Rect.Net (W.I → W.P) W.vp :=
  C.R.frectDeck W.b W.scalarAxes

abbrev rectVP (d : W.I → W.P) := W.rectDeck.obj d

lemma rect_concrete (d) : (W.rectVP d).IsConcrete := by rfl

abbrev wideRect (d : W.I → W.P) : Prop := ∀ a, 0 ≤ mass (d a)

variable {d e : W.I → W.P}

/-- Comparison from the section of the test system box
to the frame's rectangle presentation. -/
def rectRep (h : W.wideRect d) : RepBy (W.rectBox d).sec (W.rectVP d) :=
  ⟨(W.scalar.app (Twist.rectangle d)).symm ≪≫ C.R.frectIso W.b W.scalarAxes d h⟩

lemma sound_rect (h : W.wideRect d) : (W.rectBox d).Sound :=
  ⟨W.blank_unit _, (W.scalar.conc_iff _).mp
    (C.R.frame.fconc W.b W.scalarAxes ((Twist.wide_rectangle d).mpr h))⟩

abbrev scalarRectPt (h : W.wideRect d) (v : Vec (W.rectVP d)) : Pt W.scalarMat :=
  C.R.frectPt W.b W.scalarAxes d h v

private lemma liftVec_eq {P : Type*} [Category* P] [Preadditive P] [HasVectors P]
    {X : Obj P} {p : P} (r : RepBy X p) (v : Vec p) :
    r.liftVec v = (Vec.push (reps P) v).ap r.iso.inv := by
  rw [← r.vec_inj,r.vec_liftVec]
  symm
  rw [r.vec_eq, Vec.ap_hom_ap_inv]

lemma pt_rect (h : W.wideRect d) (v : Vec (W.rectVP d)) :
    (W.rectBox d).pt ((W.rectRep h).liftVec v) = W.ofScalar (W.scalarRectPt h v) := by
  rw [liftVec_eq]
  exact congrArg (W.rectBox d).pt (Vec.ap_comp
    (C.R.frectIso W.b W.scalarAxes d h).inv (W.scalar.app _).hom (Vec.push (reps W.vp) v))

variable {W} {D : W.α → C.R.Rect}

namespace PlotsRect

variable (h : W.PlotsRect d D)
include h

lemma physical (i) :
    C.R.frectBox W.b W.scalarAxes d i = (D i).physical := by
  have e : (fun a => (D i).physical ((W.scalarAxes i).k a)) = fun a => d a i :=
    funext (fun a => (Box.onAxes_apply realAxis _ (W.k i a)).trans (h.eq i a))
  have l : (D i).physical.live ⊆ Set.range (W.scalarAxes i).k := by
    unfold Box.physical; rw [Box.live_onAxes]
    rintro _ ⟨_,hx,rfl⟩
    obtain ⟨a,rfl⟩ := h.live i hx
    exact ⟨a,rfl⟩
  exact (congrArg _ e.symm).trans (Box.window_self _ _ l)

lemma raw (i) : (W.rectVP d).raw i = C.specs.obj (D i) :=
  congrArg C.R.rectW.obj (h.physical i)

lemma sound : (W.rectBox d).Sound := W.sound_rect h.width

abbrev rep := W.rectRep h.width

/-- Literal family of global rectangle matrices, with themselves
as licensed charts. -/
@[instance_reducible] def board : W.vp :=
  VP.concrete (fun i => C.specs.obj (D i)) (fun i => by rw [← h.raw]; exact (W.rectVP d).over i)
    (C.specs_good h.fast)

lemma board_concrete : h.board.IsConcrete := by rfl

lemma board_raw (i) : h.board.raw i = C.specs.obj (D i) := rfl

omit h in
private lemma concrete_eq {p q : W.α → Raw C.R.A} {a b c d}
    (e : ∀ i, p i = q i) :
    (VP.concrete p a b : W.vp) = VP.concrete q c d := by
  cases funext e; rfl

lemma eq_vp : h.board = W.rectVP d :=
  concrete_eq (c := (W.rectVP d).over) (d := (W.rect_concrete d).good)
    (fun i => (h.raw i).symm)

abbrev boardRep : RepBy (W.rectBox d).sec h.board :=
  h.rep.post (eqToIso h.eq_vp.symm)

def deck (v : Vec h.board) : Vec (W.rectVP d) := v.ap (eqToHom h.eq_vp)

lemma deck_surjective : Function.Surjective h.deck :=
  fun v => ⟨v.ap (eqToHom h.eq_vp.symm), Vec.ap_hom_ap_inv (eqToIso h.eq_vp) v⟩

lemma liftVec (v : Vec h.board) :
    h.boardRep.liftVec v = h.rep.liftVec (h.deck v) := by
  rw [← h.boardRep.vec_inj, RepBy.vec_liftVec]
  unfold boardRep
  rw [RepBy.vec_post, RepBy.vec_liftVec]
  exact (Vec.ap_hom_ap_inv _ _).symm

lemma eval_deck (v) (i) :
    Vec.push (VP.eval i) (h.deck v) =
      (Vec.push (VP.eval i) v).ap (eqToHom (h.raw i).symm) := by
  rw [deck, ← Vec.push_ap, eqToHom_map]

omit h in
private lemma heq {p q : W.vp} (v : Vec p) (e : p = q) (i) :
    (v.ap (eqToHom e)).hom.raw i ≍ v.hom.raw i := by
  cases e; rw [eqToHom_refl, Vec.ap_id]

lemma raw_deck (v) (i) : (h.deck v).hom.raw i ≍ v.hom.raw i :=
  heq v _ i

abbrev scalarPt (v : Vec h.board) := W.scalarRectPt h.width (h.deck v)

lemma pt (v) :
    (W.rectBox d).pt (h.boardRep.liftVec v) = W.ofScalar (h.scalarPt v) := by
  rw [h.liftVec]
  exact W.pt_rect _ _

end PlotsRect
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
