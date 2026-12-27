module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Graph.Camp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Bow.Array
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Disjoint

/-!
# The panel of fiber pairs

Over the chosen station, the fiber of E consists of sheets.
Take also the fiber of X, a product.
The bow gives array coordinates for relative cohomology of Y, E and X.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Graph
open Plate Common CategoryTheory Function
open scoped Analytic

@[expose] public noncomputable section

open Sing

variable {C : Camp} (S : Station C)

structure Panel where
  L : QP K
  k : L ⟶ C.E
  hk : Fib C.p S.b k
  i : S.F.prod L ⟶ C.X
  i_a : i ≫ C.a = QP.prodFst _ _ ≫ S.j
  i_g : i ≫ C.g = QP.prodSnd _ _ ≫ k
  hi : Fib (C.g ≫ C.p) S.b i
  bow : Bow (ofK S.b : C.B.pt cx)

instance : Nonempty (Panel S) := by
  obtain ⟨L,k,hk⟩ := exists_fiber C.cover S.b
  obtain ⟨i,ia,ig,hi⟩ := exists_lift_prod C.sq S.hj hk
  obtain ⟨b⟩ := C.plane.exists_bow (ofK S.b)
  exact ⟨L,k,hk,i,ia,ig,hi,b⟩


namespace Panel
variable {S} (p : Panel S)

instance : Finite (p.L.pt cx) := p.hk.finite_pc C.cover

/-- Complex points of L indexed by sheets. -/
def label : S.sh ≃ (p.L.pt cx) :=
  have := p.hk.finite_pc C.cover
  p.hk.sheetEquiv.symm.trans (Equiv.ofBijective _ ofK_bij)


abbrev fst := QP.prodFst S.F p.L
abbrev snd := QP.prodSnd S.F p.L

abbrev tag := p.hk.sheetEquiv.symm

lemma k_tag (e : S.sh) : kmap p.k (p.tag e) = e.val :=
  congrArg Subtype.val (p.hk.sheetEquiv.apply_symm_apply e)

def slice (e : S.sh) : S.F ⟶ S.F.prod p.L :=
  QP.prodLift (𝟙 _) (S.F.const (p.tag e))

lemma slice_fst (e) : p.slice e ≫ p.fst = 𝟙 _ := rfl
lemma slice_snd (e) : p.slice e ≫ p.snd = S.F.const (p.tag e) := rfl

lemma slice_i (e) : p.slice e ≫ p.i = S.res e := by
  refine C.sq.isPullback.hom_ext ?_ ?_
  · rw [Category.assoc,p.i_a,S.res_a]; rfl
  · rw [Category.assoc,p.i_g,← Category.assoc,p.slice_snd,const_comp,p.k_tag,(S.fiber _).over]

lemma range_slice (e) :
    Set.range ((p.slice e).pt cx) = p.snd.pt cx ⁻¹' {p.label e} := by
  ext z
  constructor
  · rintro ⟨x,rfl⟩; rfl
  · intro h; exact ⟨p.fst.pt cx z,Prod.ext rfl (Eq.symm h)⟩


lemma slice_ext {A : Type} [AddCommGroup A] {x y : (S.F.prod p.L).B cx A}
    (h : ∀ e, (p.slice e).B cx A x = (p.slice e).B cx A y) : x = y := by
  refine bPull_ext_clopen (fun e ↦ .of_comp ((p.slice e).cont cx) (p.fst.cont cx) ?_)
    (fun e ↦ ?_) ?_ x y h
  · exact Topology.IsEmbedding.id
  · rw [p.range_slice]
    exact (isClopen_discrete _).preimage (p.snd.cont cx)
  · simp_rw [p.range_slice]
    exact Set.eq_univ_of_forall fun z ↦ Set.mem_iUnion.mpr
      ⟨_,(p.label.apply_symm_apply (p.snd.pt cx z)).symm⟩


section

variable (t : Twist C)

def kStep := (p.hk.exists_step t.w S.fixed).choose

lemma k_w : (p.kStep t).Over t.t p.k.hom :=
  (p.hk.exists_step t.w S.fixed).choose_spec

lemma tag_run (e) : (p.kStep t).run (p.tag e) = p.tag (t.atSh S e) :=
  p.hk.inj (by rw [run_k (p.k_w t),p.k_tag,p.k_tag]; rfl)

def iStep := (p.hi.exists_step (t.above_g.comp t.w) S.fixed).choose

lemma i_w : (p.iStep t).Over t.above p.i.hom :=
  (p.hi.exists_step (t.above_g.comp t.w) S.fixed).choose_spec


lemma fst_w : (p.iStep t).Over S.s p.fst.hom := by
  apply square
  intro x
  apply S.hj.inj
  rw [run_k S.w,← kmap_comp,← kmap_comp,← p.i_a,kmap_comp,run_k (p.i_w t),
    run_k t.above_a]
  rfl

lemma snd_w : (p.iStep t).Over (p.kStep t) p.snd.hom := by
  apply square
  intro x
  apply p.hk.inj
  rw [run_k (p.k_w t),← kmap_comp,← kmap_comp,← p.i_g,kmap_comp,run_k (p.i_w t),
    run_k t.above_g]
  rfl

end


section Deck

/-- Deck map on L. -/
lemma exists_deck (d : Deck C) : ∃ v, p.k ≫ d.hom = v ≫ p.k := by
  obtain ⟨v,h,_⟩ := exists_lift p.hk (p.k ≫ d.hom) p.L.toTrivial
    (by rw [Category.assoc,d.w,p.hk.comm])
  exact ⟨v,h.symm⟩

def deck (d : Deck C) := (p.exists_deck d).choose

lemma deck_k (d : Deck C) : p.k ≫ d.hom = p.deck d ≫ p.k :=
  (p.exists_deck d).choose_spec

lemma deck_tag (d : Deck C) (e) : kmap (p.deck d) (p.tag e) = p.tag (d.atSh S e) :=
  p.hk.inj (by rw [p.k_tag,← kmap_comp,← p.deck_k,kmap_comp,p.k_tag]; rfl)


lemma deck_label (d : Deck C) (e) : (p.deck d).pt cx (p.label e) = p.label (d.atSh S e) :=
  (ofK_map (p.deck d) (p.tag e)).symm.trans (congrArg ofK (p.deck_tag d e))

lemma deck_square {t t' : Twist C} {d d' : Deck C}
    (w : t.t.Square t'.t d.hom.hom d'.hom.hom) :
    (p.kStep t).Square (p.kStep t') (p.deck d).hom (p.deck d').hom := by
  apply square
  intro x
  apply p.hk.inj
  rw [run_k (p.k_w t'),← kmap_comp,← kmap_comp,← p.deck_k,← p.deck_k,kmap_comp,
    run_k (p.k_w t),run_k w]
  rfl

end Deck


/-! ## Array coordinates -/


lemma bunY (C : Camp) : IsBundle (C.u.pt cx) := C.hu

lemma bunE (C : Camp) : IsBundle (C.p.pt cx) := (C.cover.top cx).isBundle

lemma bunX (C : Camp) : IsBundle ((C.g ≫ C.p).pt cx) :=
  (C.cover.top cx).isBundle.comp (C.hu.pull (C.sq.topPB cx))

lemma fibY (S : Station C) :
    IsFiber (C.u.pt cx) (ofK S.b) (S.j.pt cx) := S.hj.topFiber

lemma fibE : IsFiber (C.p.pt cx) (ofK S.b) (p.k.pt cx) := p.hk.topFiber

lemma fibX : IsFiber ((C.g ≫ C.p).pt cx) (ofK S.b) (p.i.pt cx) := p.hi.topFiber


abbrev Edge := p.bow.Edge

instance : Fintype p.Edge := Fintype.ofFinite _


section

variable (A : Type) [AddCommGroup A]

/-- Y relative fiber array. -/
abbrev arrY (j : p.Edge) : (S.j.relB cx A).Hom (S.F.B cx A) (-1) :=
  p.bow.array (fibY S) (bunY C) A j

abbrev rawE := p.bow.array p.fibE (bunE C) A
abbrev rawX := p.bow.array p.fibX (bunX C) A

/-- E relative fiber array, at sheet e. -/
def arrE (j : p.Edge) (e : S.sh) : p.k.relB cx A →+ A :=
  (bAtPt (p.label e)).comp (p.rawE A j).toAddMonoidHom

lemma arrE_def (j e x) :
    p.arrE A j e x = bAtPt (p.label e) (p.rawE A j x) := rfl

/-- X relative fiber array, at sheet e. -/
def arrX (j : p.Edge) (e : S.sh) : p.i.relB cx A →+ S.F.B cx A :=
  ((p.slice e).B cx A).toAddMonoidHom.comp (p.rawX A j).toAddMonoidHom

lemma arrX_def (j e x) :
    p.arrX A j e x = (p.slice e).B cx A (p.rawX A j x) := rfl

lemma arrX_ext {x y} (h : ∀ j e, p.arrX A j e x = p.arrX A j e y) : x = y :=
  (p.bow.array_bijective p.fibX (bunX C) A).injective
    (funext fun j ↦ p.slice_ext (h j))



abbrev pullY := QP.relBMap (i_a p) cx A
abbrev pullE := QP.relBMap (i_g p) cx A
abbrev deckStar (d : Deck C) := QP.relBMap (deck_k p d) cx A

lemma arrX_pullY (j e x) :
    p.arrX A j e (p.pullY A x) = p.arrY A j x := by
  rw [arrX_def]
  have ar : p.rawX A j (p.pullY A x) = p.fst.B cx A (p.arrY A j x) :=
    p.bow.array_bRelPull _ _ _ _ _ _ _
      (fun z ↦ congrArg (fun f ↦ f.pt cx z) C.sq.comm) x j
  rw [ar,QP.Hom.B_B,slice_fst,QP.Hom.B_id]
  rfl

lemma arrE_deck (d : Deck C) (j e x) :
    p.arrE A j e (p.deckStar A d x) = p.arrE A j (d.atSh S e) x := by
  have ar : p.rawE A j (p.deckStar A d x) = (p.deck d).B cx A (p.rawE A j x) :=
    p.bow.array_bRelPull _ _ _ _ _ _ _
      (fun z ↦ congrArg (fun f ↦ f.pt cx z) d.w) x j
  rw [arrE_def,ar,bAtPt_bPull,p.deck_label]
  rfl


lemma arrX_pullE (j e x) :
    p.arrX A j e (p.pullE A x) = bCnst _ A (p.arrE A j e x) := by
  rw [arrX_def,arrE_def]
  have ar : p.rawX A j (p.pullE A x) = p.snd.B cx A (p.rawE A j x) :=
    p.bow.array_bRelPull _ _ _ _ _ _ _ (fun _ ↦ rfl) x j
  rw [ar,QP.Hom.B_B,slice_snd]
  exact bPull_const _ (p.label e) _

end

section
variable (A : Type) [CommRing A]

/-- Classes from the cover times classes from X. -/
abbrev piece (x : p.k.relB cx A) (w : C.X.B cx A) : p.i.relB cx A :=
  bRelCup _ A (p.pullE A x) w

lemma arrX_piece (j e x w) :
    p.arrX A j e (p.piece A x w) = p.arrE A j e x • (S.res e).B cx A w := by
  rw [arrX_def,piece,rawX,Bow.array_bRelCup,QP.Hom.B_bCup]

  change bCup _ A (p.arrX A j e _) ((p.slice e).B cx A (p.i.B cx A w)) = _
  rw [p.arrX_pullE,QP.Hom.B_B,p.slice_i]
  exact bCup_bCnst_left ..

end

section

variable (A : Type) [CommRing A] [GalTag A]

abbrev stepE (t : Twist C) := relAct A p.k (p.k_w t)
abbrev stepX (t : Twist C) := relAct A p.i (p.i_w t)

lemma stepX_pullY (t : Twist C) (x) :
    p.stepX A t (p.pullY A x) = p.pullY A (relAct A S.j S.w x) :=
  relAct_relBMap _ _ _ _ (p.fst_w t) (t.above_a) x

lemma stepX_pullE (t : Twist C) (x) :
    p.stepX A t (p.pullE A x) = p.pullE A (p.stepE A t x) :=
  relAct_relBMap _ _ _ _ (p.snd_w t) (t.above_g) x

lemma stepE_deck {t t' : Twist C} {d d' : Deck C} {e : S.sh}
    (eq : d'.atSh S (t.atSh S e) = t'.atSh S (d.atSh S e)) (x) :
    p.stepE A t (p.deckStar A d x) = p.deckStar A d' (p.stepE A t' x) :=
  relAct_square _ _ _ _ _ (p.deck_square (Twist.square eq)) (Twist.square eq) x

end

end Panel
end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Graph
