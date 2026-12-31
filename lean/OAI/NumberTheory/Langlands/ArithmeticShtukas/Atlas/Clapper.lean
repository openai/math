module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hall.Passage
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bill.Duet

/-!
Clappers on actions.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Atlas

open _root_.CategoryTheory DG DG.Brand Hall Carousel

open Bill
set_option backward.isDefEq.lazyProjDelta false

variable {K : DGCat.{0}} {M : Type}

structure Clapper (M : Type) (K : DGCat.{0}) where
  src : K.Obj
  dst : K.Obj
  cue : src ⟶ dst
  tap : M → (dst ⟶ dst)

namespace Clapper
variable (c : Clapper M K)
variable {D E : DGCat.{0}}

@[instance_reducible] def endTap (a : Act K D E) (m : M) :
    (a.h.obj c.dst).h ⟶ (a.h.obj c.dst).h :=
  (underlying _ _).map (a.h.map (c.tap m))

lemma switch [Stable K] [Stable E] [GeneralizedBooleanAlgebra M] {Ω : M}
    (h : Switch (D := K.triCat) Ω c.tap) (a : Act K D E) (x : D.Obj) :
    Switch (D := E.triCat) Ω (fun m => (c.endTap a m).app x) := by
  change Switch (D := E.triCat) Ω (fun m => atV (a.h.map (c.tap m)) x)
  refine ⟨?_,?_,?_,?_⟩
  · rw [h.bot,Functor.map_zero,atV_zero]
  · rw [h.whole,a.h.map_id,atV_id]
  · intro m n u v
    rw [← h.mult u v,Functor.map_comp,atV_comp]
  · intro m n u v w
    rw [h.sum u v w,Functor.map_add,atV_add]

@[instance_reducible] def bow [Stable E] (a : Act K E E) : Bow E.triCat where
  A := (a.h.obj c.src).h
  T := (a.h.obj c.dst).h
  β := (underlying _ _).map (a.h.map c.cue)
  exactA := DGCat.Obj.exact _
  exactT := DGCat.Obj.exact _

end Clapper

namespace Echo

variable {A B C D : DGCat.{0}} {F : Enh A B} {G : Enh B D} {L : Enh A C} {R : Enh C D}
    {u : Brand (Enh A D)}

def matchIso (h : u.Fits (G.comp F) (R.comp L)) :
    F.h ⋙ G.h ≅ L.h ⋙ R.h :=
  NatIso.ofComponents (fun x => (h.vertex x).iso) (fun {x y} f => by
    have w := vertex_natural h f
    rw [DGCat.Obj.comp_h_map,DGCat.Obj.comp_h_map] at w
    exact w.comm)

lemma vertexSquare {F' : Enh A B} {R' : Enh C D} {v : Brand (Enh A D)}
    {f : F ⟶ F'} {r : R ⟶ R'}
    (h : Across u v (postMap G f) (preMap L r)) (x : A.Obj) :
    G.h.map (atV f x) ≫ (h.right.vertex x).iso.hom =
      (h.left.vertex x).iso.hom ≫ atV r (L.ob x) := by
  rw [← atV_postMap,← atV_preMap]
  exact (h.vertex x).comm

variable {I : Type} {V W : Venue I}
    {x : Book V} {y : Book W} {d : Stop K x y}
    {a : Act K V.A W.A} {b : Act K V.O W.O}

lemma matchStop (h : d.Fits a b) (i : I) (r : K.Obj) :
    Fits (vertex r (d.pin i)) ((y.q i).comp (d.act.h.obj r))
      ((b.h.obj r).comp (x.q i)) :=
  (h.pin i).vertex r

lemma tapSquare (h : d.Fits a b) (c : Clapper M K) (m : M) (i : I) (v) :
    let r := matchIso (matchStop h i c.dst)
    (y.q i).h.map ((c.endTap d.act m).app v) ≫ r.hom.app v =
      r.hom.app v ≫ (c.endTap b m).app ((x.q i).ob v) :=
  vertexSquare (h.pin_arrow i (c.tap m)) v

lemma sync [Stable V.O] {d : Stop K x x} {a : Act K V.A V.A} {b : Act K V.O V.O}
    (h : d.Fits a b) (c : Clapper M K) (i : I) :
    Bill.Sync (c.bow d.act) (c.bow b) (x.q i).h :=
  ⟨matchIso (matchStop h i _),matchIso (matchStop h i _),
    fun v => vertexSquare (h.pin_arrow i c.cue) v⟩

/-- In the essential range of the plain stage. -/
def Plain (x : Book V) (v : x.cat.Obj) := ∃ z, Nonempty (x.m.ob z ≅ v)

lemma plainStop (h : d.Fits a b) (r : K.Obj) {v} (w : Plain x v) :
    Plain y ((d.act.h.obj r).h.obj v) := by
  obtain ⟨z,⟨e⟩⟩ := w
  have t : Fits (vertex r d.plain) (y.m.comp (a.h.obj r)) ((d.act.h.obj r).comp x.m) :=
    h.plain.vertex r
  exact ⟨_,⟨(t.vertex z).iso ≪≫ (d.act.h.obj r).h.mapIso e⟩⟩

lemma plainLeg {L : Passport V W} {f : Enh x.cat y.cat} {l r s}
    (st : L.Stanza x y f l r s) {v} (w : Plain x v) :
    Plain y (f.h.obj v) := by
  obtain ⟨z,⟨e⟩⟩ := w
  exact ⟨_,⟨(st.plain.vertex z).iso ≪≫ f.h.mapIso e⟩⟩

lemma compound {C : Type} [SmallCategory C] {x y z t X : C}
    {f : x ⟶ y} {g : z ⟶ t} {a b}
    (h : Across a b f g) (s : x ≅ X) (t : X ≅ z) (p : sig s * sig t = a) :
    f ≫ h.right.iso.hom = s.hom ≫ t.hom ≫ g := by
  rw [h.comm,h.left.eq_iso (s ≪≫ t) ((sig_trans ..).trans p),Iso.trans_hom,Category.assoc]

/-- Square through the triangular comparison A → S → B mapped down to C → T → D. -/
lemma twoSquare
    {S T : DGCat.{0}} {P : Enh A S} {Q : Enh C T} {w : Enh S T}
    {H : Enh S B} {J : Enh T D}
    {a : Brand (Enh A T)} {b : Brand (Enh S D)} {v : Brand (Enh A D)}
    (leg : a.Fits (w.comp P) (Q.comp L)) (seed : b.Fits (G.comp H) (J.comp w))
    {f : H.comp P ⟶ F} {r : J.comp Q ⟶ R}
    (h : Across (pre P b * post J a) v (postMap G f) (preMap L r)) (x : A.Obj) :
    G.h.map (atV f x) ≫ (matchIso h.right).hom.app x =
      (matchIso seed).hom.app (P.ob x) ≫
        J.h.map ((matchIso leg).hom.app x) ≫ atV r (L.ob x) := by
  have arr := h.vertex x
  rw [atV_postMap,atV_preMap] at arr
  exact compound arr (seed.vertex (P.ob x)).iso (J.h.mapIso (leg.vertex x).iso)
    (by rw [sig_map,Fits.sig_iso,Fits.sig_iso,map_mul,vertex_pre,vertex_post]; rfl)

@[instance_reducible]
def pair {F : Enh A B} {G : Enh B C} {H : Enh A C} (v : G.comp F ⟶ H) :
    F.h ⋙ G.h ⟶ H.h where
  app x := atV v x
  naturality x y f := by
    rw [Functor.comp_map, ← DGCat.Obj.comp_h_map]
    exact ((underlying _ _).map v).naturality f

@[instance_reducible]
def triple {F : Enh A B} {G : Enh B C} {H : Enh C D} {J : Enh A D}
    (v : H.comp (G.comp F) ⟶ J) :
    (F.h ⋙ G.h) ⋙ H.h ⟶ J.h where
  app x := atV v x
  naturality x y f := by
    rw [Functor.comp_map, Functor.comp_map, ← DGCat.Obj.comp_h_map G F]
    exact (pair v).naturality f

end Echo
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Atlas
