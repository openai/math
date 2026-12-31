module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Carousel.Action
public import OAI.NumberTheory.Langlands.DG.Pre

/-!
# Operating with words on actions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Carousel

open _root_.CategoryTheory DG DG.Brand

variable {R S X Y Z U V : DGCat.{0}}

def sent (f : Enh Y Z) : Brand (Act R X Y) →* Brand (Act R X Z) :=
  post (f.post X.bar)

def pulled (f : Enh U X) : Brand (Act R X Y) →* Brand (Act R U Y) :=
  post (f.pre Y).enh

/-- Changing the map applied to the output of `A`. -/
def switchOut (A : Act R X Y) : Brand (Enh Y Z) →* Brand (Act R X Z) :=
  (pre A).comp (map (postFunctor X.bar Y Z).h)

/-- Changing who feeds `A` its input. -/
def switchIn (A : Act R X Y) : Brand (Enh U X) →* Brand (Act R U Y) :=
  (pre A).comp (push (preFunctor U.bar X Y))

lemma _root_.OAI.NumberTheory.Langlands.DG.Brand.Fits.sent {w : Brand (Act R X Y)} {A B}
    (h : w.Fits A B) (f : Enh Y Z) :
    (sent f w).Fits (send f A) (send f B) :=
  h.post _

lemma _root_.OAI.NumberTheory.Langlands.DG.Brand.Fits.pulled {w : Brand (Act R X Y)} {A B}
    (h : w.Fits A B) (f : Enh U X) :
    (pulled f w).Fits (pull f A) (pull f B) :=
  h.post _

lemma _root_.OAI.NumberTheory.Langlands.DG.Brand.Fits.switchOut {w : Brand (Enh Y Z)} {f g}
    (h : w.Fits f g) (A : Act R X Y) :
    (switchOut A w).Fits (send f A) (send g A) := by
  rw [Carousel.switchOut,MonoidHom.comp_apply]
  unfold send
  apply Brand.Fits.pre
  exact h.map (postFunctor X.bar Y Z).h

lemma _root_.OAI.NumberTheory.Langlands.DG.Brand.Fits.switchIn {w : Brand (Enh U X)} {f g}
    (h : w.Fits f g) (A : Act R X Y) :
    (switchIn A w).Fits (pull f A) (pull g A) := by
  have d := h.push (preFunctor U.bar X Y)
  rw [preFunctor_ob, preFunctor_ob] at d
  rw [Carousel.switchIn,MonoidHom.comp_apply]
  unfold pull
  apply Brand.Fits.pre
  exact d

lemma vertex_sent (f : Enh Y Z) (w : Brand (Act R X Y)) (q) :
    vertex q (sent f w) = post f (vertex q w) := by
  rw [sent,vertex_post,push_post]

lemma vertex_pulled (f : Enh U X) (w : Brand (Act R X Y)) (q) :
    vertex q (pulled f w) = pre f (vertex q w) := by
  rw [pulled,vertex_post,push_pre]

lemma vertex_switchOut (A : Act R X Y) (w : Brand (Enh Y Z)) (q) :
    vertex q (switchOut A w) = pre (A.ob q) w := by
  rw [switchOut,MonoidHom.comp_apply,vertex_pre,vertex, ←map_comp, ←Strict.comp_h,
    vert_postFunctor,pre]

lemma vertex_switchIn (A : Act R X Y) (w : Brand (Enh U X)) (q) :
    vertex q (switchIn A w) = post (A.ob q) w := by
  rw [switchIn,MonoidHom.comp_apply,vertex_pre, ←push_vert, ←push_comp,
    Strict.enh_comp, vert_preFunctor, push_post]

lemma sent_pulled (g : Enh Y Z) (f : Enh U X) (w : Brand (Act R X Y)) :
    sent g (pulled f w) = pulled f (sent g w) := by
  unfold sent pulled
  rw [←post_comp, ←post_comp, pre_then_post]

lemma sent_sent (g : Enh Z V) (f : Enh Y Z) (w : Brand (Act R X Y)) :
    sent g (sent f w) = sent (g.comp f) w := by
  unfold sent
  rw [DGCat.Obj.comp_post,post_comp]

lemma pulled_pulled (g : Enh V U) (f : Enh U X) (w : Brand (Act R X Y)) :
    pulled g (pulled f w) = pulled (f.comp g) w := by
  unfold pulled
  rw [DGCat.Obj.comp_pre, Strict.comp_enh, post_comp]

lemma pre_sent (j : Enh S R) (f : Enh Y Z) (w : Brand (Act R X Y)) :
    pre j (sent f w) = sent f (pre j w) := by
  rw [sent, sent, pre_post]

lemma pre_pulled (j : Enh S R) (f : Enh U X) (w : Brand (Act R X Y)) :
    pre j (pulled f w) = pulled f (pre j w) := by
  rw [pulled, pulled, pre_post]

lemma sent_eta (w : Brand (Act R X Y)) :
    sent Y.eta w = w := by
  rw [sent, DGCat.Obj.eta_post, post_eta]

lemma pulled_eta (w : Brand (Act R X Y)) :
    pulled X.eta w = w := by
  rw [pulled, DGCat.Obj.eta_pre, Strict.id_enh, post_eta]

lemma send_eta (A : Act R X Y) : send Y.eta A = A := by
  rw [send, DGCat.Obj.eta_post, DGCat.Obj.eta_comp]

lemma pull_eta (A : Act R X Y) : pull X.eta A = A := by
  rw [pull, DGCat.Obj.eta_pre, Strict.id_enh, DGCat.Obj.eta_comp]

/-! ### Arrow formulas -/

set_option backward.isDefEq.lazyProjDelta false

lemma send_arrow (f : Enh Y Z) (A : Act R X Y) {q q'} (u : q ⟶ q') :
    Aligned ((send f A).h.map u) (postMap f (A.h.map u)) := by
  rewrite [send, DGCat.Obj.comp_h_map]
  exact (postMap_aligned f (A.h.map u)).symm

lemma pull_arrow (f : Enh U X) (A : Act R X Y) {q q'} (u : q ⟶ q') :
    Aligned ((pull f A).h.map u) (preMap f (A.h.map u)) := by
  rewrite [pull, DGCat.Obj.comp_h_map, Strict.enh_h_map]
  exact (preMap_aligned f (A.h.map u)).symm

variable {r : Type} [SmallCategory r] [Preadditive r] [Linear ℚ r]

lemma send_cell_arrow (f : Enh Y Z) (A : Act (cpx r) X Y) {q q'} (u : q ⟶ q') :
    Aligned ((cells (send f A)).map u) (postMap f ((cells A).map u)) := by
  rewrite [cells,cells,Functor.comp_map,Functor.comp_map]
  apply send_arrow

lemma pull_cell_arrow (f : Enh U X) (A : Act (cpx r) X Y) {q q'} (u : q ⟶ q') :
    Aligned ((cells (pull f A)).map u) (preMap f ((cells A).map u)) := by
  rewrite [cells,cells,Functor.comp_map,Functor.comp_map]
  apply pull_arrow

lemma _root_.OAI.NumberTheory.Langlands.DG.Brand.Fits.cell {w : Brand (Enh (cpx r) X)} {f g}
    (h : w.Fits f g) (q : r) :
    (vertex (cpx.single r q) w).Fits ((cells f).obj q) ((cells g).obj q) :=
  h.vertex _

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Carousel
