module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hall.Ticket

/-!
Scrutinizing a pair of passports against close prices.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Atlas

open _root_.CategoryTheory DG DG.Brand Hall Carousel

open LatticeModifications

set_option backward.isDefEq.lazyProjDelta false

variable {A B C D : DGCat.{0}} [Stable A] [Stable B] [Stable C] [Stable D]

structure Dash (P : Price A.triCat) (Q : Price B.triCat)
    (F : Enh A B) (a b : ℝ) : Prop where
  high : P.SendsHigh Q F.h a
  low : P.SendsLow Q F.h b
  bounded : P.MapBounded Q F.h

namespace Dash

variable {P : Price A.triCat} {Q : Price B.triCat} {R : Price C.triCat}
    {F : Enh A B} {G : Enh B C} {a b : ℝ}

lemma pre (h : Dash Q R G a b) (f : Dash P Q F 0 0) :
    Dash P R (G.comp F) a b where
  high _ _ x := h.high (by have y := f.high x; rw [sub_zero] at y; exact y)
  low _ _ x := h.low (by have y := f.low x; rw [add_zero] at y; exact y)
  bounded := by rw [DGCat.Obj.comp_h]; exact f.bounded.trans h.bounded

lemma display (f : P.Display Q F.h) : Dash P Q F 0 0 :=
  ⟨fun _ _ x => f.strict.high x, fun _ _ x => f.strict.low x, f.mapBounded⟩


lemma iso (h : Dash P Q F a b) {F' : Enh A B} (e : F ≅ F') :
    Dash P Q F' a b :=
  ⟨fun _ x y => Q.high_iso (h.high y) ((underlyingIso e).app x),
    fun _ x y => Q.low_iso (h.low y) ((underlyingIso e).app x),
    h.bounded.of_iso (underlyingIso e)⟩

lemma reflect (h : Dash P R (G.comp F) a b) (d : Q.Display R G.h) :
    Dash P Q F a b where
  high _ _ x := d.high_iff.mp (h.high x)
  low _ _ x := d.low_iff.mp (h.low x)
  bounded := by
    obtain ⟨⟨s,c⟩,l,y⟩ := h.bounded
    exact ⟨⟨s,fun _ _ x => d.ge_iff.mp (c.ge x),
      fun _ _ x => d.low_iff.mp (c.low x)⟩,l,fun v => by rw [← d.mass]; exact y v⟩
end Dash

/-- With a zoned tariff on each side, to check a displacement
condition we can perturb the source zone instead of the target. -/
def Budgets {Z T r : Type} (p : Z → Price A.triCat)
    (q : T → Price B.triCat) (F : r → Enh A B) : Prop :=
  ∀ (z : Z) (s s' : r) (ε : ℝ), 0 < ε →
   ∃ (z' : Z) (t : T) (a b : ℝ),
     a+b ≤ ε ∧ (p z).Disp (p z') (1/2) ∧
     Dash (p z) (q t) (F s) a b ∧ Dash (p z') (q t) (F s') a b

variable {Z T r : Type}

lemma Budgets.pack {E : SealBase} {k : Ticket E A}
    {p : Z → Price A.triCat} {q : T → Price B.triCat} {F : r → Enh A B}
    (h : Budgets p q F) (w : Set.range k.price ⊆ Set.range p) :
    ClosePack k.seal (Set.range q) F where
  poised s := by
    constructor
    · intro i
      obtain ⟨z,e⟩ := w ⟨i,rfl⟩
      obtain ⟨_,t,_,_,_,_,d,_⟩ := h z s s 1 one_pos
      rw [e] at d
      exact ⟨_,⟨t,rfl⟩,d.bounded⟩
    · intro ε εpos i
      obtain ⟨z,e⟩ := w ⟨i,rfl⟩
      obtain ⟨_,t,a,b,c,_,d,_⟩ := h z s s ε εpos
      rw [e] at d
      exact ⟨_,⟨t,rfl⟩,a,b,c,d.high,d.low⟩
  gap s s' := by
    refine ⟨3/4,by norm_num, fun i => ?_⟩
    obtain ⟨z,e⟩ := w ⟨i,rfl⟩
    obtain ⟨_,t,a,b,c,j,d,d'⟩ := h z s s' (1/4) (by norm_num)
    rw [e] at d j
    refine ⟨_,⟨t,rfl⟩,a,1/2+b,by linarith,d.high,?_⟩
    intro u X x
    rw [← add_assoc]
    exact d'.low (j.low x)


variable {I : Type} [Nonempty I] {V W : Venue I}
  [Stable V.C] [Stable V.P] [Stable W.C] [Stable W.P]

theorem accepts {s : Schedule V} {L : r → Passport V W}
    {p : Z → Price V.P.triCat} {q : T → Price W.P.triCat}
    {x : Z → Price V.C.triCat} {y : T → Price W.C.triCat}
    (pin : ∀ z i, (x z).Display (p z) (V.u i).h)
    (pin' : ∀ t i, (y t).Display (q t) (W.u i).h)
    (complete : ∀ t, (y t).Complete) (all : ∀ t, (q t).Complete)
    (close : ∀ t u, ∃ d, (q t).Close (q u) d)
    (pc : Set.range s.c.price ⊆ Set.range x)
    (pp : Set.range s.p.price ⊆ Set.range p)
    (fits : ∀ k, (L k).Fits)
    (bud : Budgets p q (fun k => (L k).p)) :
    s.Accepts (Set.range y) (Set.range q) L where
  finish := ⟨by rintro _ ⟨t,rfl⟩; exact complete t⟩
  pool := {
    complete := by rintro _ ⟨t,rfl⟩; exact all t
    close := by rintro _ ⟨t,rfl⟩ _ ⟨u,rfl⟩; exact close t u
  }
  displays i := by
    rintro _ ⟨t,rfl⟩
    exact ⟨_,⟨t,rfl⟩,pin' t i⟩
  pinPrice := bud.pack pp
  price := by
    inhabit I
    refine Budgets.pack ?_ pc
    intro z k h ε pos
    obtain ⟨z',t,a,b,c,d,dash,dash'⟩ := bud z k h ε pos
    have lift (u l) (h : Dash (p u) (q t) (L l).p a b) :
        Dash (x u) (y t) (L l).c a b :=
      ((h.pre (.display (pin u default))).iso
        ((fits l).yellow default).iso.symm).reflect (pin' t default)
    exact ⟨z',t,a,b,c,(pin _ default).disp (pin _ _) d,
      lift _ k dash,lift _ h dash'⟩
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Atlas
