module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Atlas.Console

/-!
Low payment interface: comparison after the indicated costumes.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Atlas

open _root_.CategoryTheory DG DG.Brand Hall Carousel

open Bill
set_option backward.isDefEq.lazyProjDelta false

variable {K : DGCat.{0}} {M : Type}

section
variable {X Y : Cast} {t : ℚ}

/-- Given a bow with clothes not yet applied, says the second
bow is the result of applying the clothes. -/
def CoatsBow {D : TriCat.{0}} (F : D ⥤ D) (a b : Bow D) : Prop :=
  ∃ (i : b.A ≅ a.A ⋙ F) (j : b.T ≅ a.T ⋙ F),
    ∀ v, b.β.app v ≫ j.hom.app v = i.hom.app v ≫ F.map (a.β.app v)

/-- Given actions B and A supplying the raw payments on T and S,
the duplex at pin level is dressed as indicated. -/
structure Feedback (c : Clapper M K)
    (B : Act K X.base.C X.base.C) (A : Act K X.base.C Y.base.C)
    (L : X.O.Coef ⥤ Y.O.Act)
    (fx : X.O.Act ⥤ X.O.Act) (fy : Y.O.Act ⥤ Y.O.Act)
    (D : Duplex M X Y t) : Prop where
  ticket : CoatsBow fx (c.bow B) D.pin.bow
  line : Nonempty (D.pin.L ≅ L ⋙ fy)
  cash (v : X.O.Act) :
    ∃ (i : D.pin.L.obj ((X.O.Γ t).obj v) ≅ fy.obj ((A.h.obj c.src).h.obj v))
      (j : D.pin.S.obj v ≅ fy.obj ((A.h.obj c.dst).h.obj v)),
      D.pin.β.app v ≫ j.hom = i.hom ≫ fy.map (atV (A.h.map c.cue) v) ∧
      ∀ m, (D.pin.tap m).app v ≫ j.hom = j.hom ≫ fy.map (atV (A.h.map (c.tap m)) v)

section
variable {Q R S : DGCat.{0}} (a : Act K Q R) (e : Enh R S)

lemma at_send {u v : K.Obj} (f : u ⟶ v) (x : Q.Obj) :
    atV ((send e a).h.map f) x = e.h.map (atV (a.h.map f) x) := by
  rw [← atV_postMap]
  exact congrArg (fun w => atV w x) (send_arrow e a f).eq

end

lemma reflcomm {C : Type} [SmallCategory C] {x y : C} {f g : x ⟶ y} (p : f = g) :
    f ≫ 𝟙 _ = 𝟙 _ ≫ g := by rw [Category.id_comp,Category.comp_id,p]

lemma CoatsBow.sending {Q : DGCat.{0}} [Stable Q] (c : Clapper M K) (b : Act K Q Q)
    (e : Enh Q Q) :
    CoatsBow e.h (c.bow b) (c.bow (send e b)) := by
  let eq z : ((send e b).h.obj z).h ≅ (b.h.obj z).h ⋙ e.h :=
    NatIso.ofComponents (fun v => Iso.refl _) (fun {v w} f =>
      reflcomm (DGCat.Obj.comp_h_map e _ f))
  exact ⟨eq _,eq _,fun v => reflcomm (at_send b e c.cue v)⟩

end

variable {V W : Venue Bill.Index} {N : Medal Bill.Index}
    [Stable V.O] [Stable V.C] [Stable W.O] [Stable W.C] [Stable N.O] [Stable N.C]
    {X : Panel V N} {Y : Panel W N} {c : Clapper M K}

theorem Record.feedback {t : ℚ}
    (L : Passport N.venue W) (Q : Passport W W)
    (A : Act K V.O W.O) (B : Act K V.O V.O)
    {a : Act K V.A W.A}
    (D : Record X Y c t (Q.comp L) a (send Q.o A))
    (fx : Enh V.O V.O) (d : Stop K X.book X.book) :
    Feedback c B A L.o.h fx.h Q.o.h (D.duo d (send fx B)) where
  ticket := CoatsBow.sending c B fx
  line := ⟨eqToIso (DGCat.Obj.comp_h Q.o L.o)⟩
  cash v := by
    refine ⟨(underlyingIso D.pin.root).app v, Iso.refl _, ?_,
      fun m => reflcomm (at_send A Q.o (c.tap m) v)⟩
    change atV (D.pin.pay c.cue) v ≫ 𝟙 _ =
          atV (D.pin.root.hom) v ≫ _
    rw [Category.comp_id,Stamp.pay,atV_comp,at_send]

section move

lemma spin {Q R : Type} [SmallCategory Q] [SmallCategory R] {F G : Q ⥤ R} (e : F ≅ G)
    {x y : R} {v w : Q} {f : x ⟶ y} {g : v ⟶ w} {i : x ≅ F.obj v} {j : y ≅ F.obj w}
    (q : f ≫ j.hom = i.hom ≫ F.map g) :
    f ≫ (j ≪≫ e.app _).hom = (i ≪≫ e.app _).hom ≫ G.map g := by
  simp only [Iso.trans_hom,Iso.app_hom]
  rw [← Category.assoc,q,Category.assoc,e.hom.naturality,Category.assoc]

lemma CoatsBow.spin {D : TriCat.{0}} {F G : D ⥤ D} {a b : Bow D} (c : CoatsBow F a b)
    (e : F ≅ G) : CoatsBow G a b := by
  obtain ⟨i,j,h⟩ := c
  exact ⟨i ≪≫ Functor.isoWhiskerLeft _ e,j ≪≫ Functor.isoWhiskerLeft _ e,
    fun v => Atlas.spin (i := i.app v) (j := j.app v) e (h v)⟩

lemma Feedback.spin {X Y : Cast} {t B A L fx gx fy gy} {D : Duplex M X Y t}
    (f : Feedback c B A L fx fy D) (x : fx ≅ gx) (y : fy ≅ gy) :
    Feedback c B A L gx gy D where
  ticket := f.ticket.spin x
  line := by obtain ⟨e⟩ := f.line; exact ⟨e ≪≫ Functor.isoWhiskerLeft _ y⟩
  cash v := by
    obtain ⟨i,j,h,g⟩ := f.cash v
    exact ⟨_,_,Atlas.spin y h,fun m => Atlas.spin y (g m)⟩

end move
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Atlas
