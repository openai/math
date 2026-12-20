module
public import OAI.NumberTheory.BSD.RADCOM.C11.Fam.Good

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11

open AG Sheet

variable {k : Type} [Field k] {X : Space k} {C : Sheet} [C.Linear k] {W V : C.Ob}

section
variable {A : Type} [CommRing A] [Algebra k A]

/-- Intertwine algebra actions along an arrow. -/
structure Intertwines (a : A →ₐ[k] W.End) (b : A →ₐ[k] V.End) (f : C.Arr) : Prop where
  on : f :ₒ W ⟶ V
  comm (x : A) : f ⊚ (a x).arr = (b x).arr ⊚ f

end

namespace Op

variable (P : Op W X)

/-- Change the action (possibly also the object). -/
abbrev withAct (a : P.A →ₐ[k] V.End) : Op V X := ⟨P.toSpot, a⟩

theorem withAct_self : P.withAct P.act = P := rfl

variable [C.Ab] {S : Shell C}

section
variable (c : Chart S ℝ) (q : S.Shapes) (F : S.F)

/-- Descendant states for `Robust`, starting in F. -/
inductive Reach : {V : C.Ob} → (P.A →ₐ[k] V.End) → S.F → Prop
  | refl : Reach P.act F
  | twist {V : C.Ob} {a : P.A →ₐ[k] V.End} {G L s} :
      Reach a G → P.LFrame L s → Reach a ((P.withAct a).objL q G L s)
  | sub {V : C.Ob} {a : P.A →ₐ[k] V.End} {G U}
      {b : P.A →ₐ[k] (V.sub U).End} :
      Reach a G → c.Reg G U → Intertwines b a (V.incl U) → Reach b (q.sub G U)
  | quot {V : C.Ob} {a : P.A →ₐ[k] V.End} {G U}
      {b : P.A →ₐ[k] (V.quot U).End} :
      Reach a G → c.Reg G U → Intertwines a b (V.proj U) → Reach b (q.quot G U)
  | domain {V Z : C.Ob} {a : P.A →ₐ[k] V.End} {G} {f : C.Arr}
      {b : P.A →ₐ[k] Z.End} :
      Reach a G → f.Mono → c.Reg G f.im → Intertwines b a f → Reach b (q.domain G f)
  | range {V Z : C.Ob} {a : P.A →ₐ[k] V.End} {G} {f : C.Arr}
      {b : P.A →ₐ[k] Z.End} :
      Reach a G → f.Epi → c.Reg G f.ker → Intertwines a b f → Reach b (q.range G f)

/-- Evaluation stays good, with actors rational, under all operations:
line twist of base frame; restriction and quotient on regular cuts
preserved by the actors. -/
def Robust : Prop :=
  ∀ ⦃V : C.Ob⦄ ⦃a : P.A →ₐ[k] V.End⦄ ⦃G⦄,
    P.Reach c q F a G → (P.withAct a).Good c q G ∧ (P.withAct a).Rational c G

end

variable {P} {c c' : Chart S ℝ} {q : S.Shapes} {F G : S.F} {a : P.A →ₐ[k] V.End}

theorem Reach.trans (h : P.Reach c q F a G)
    {Z : C.Ob} {b : (P.withAct a).A →ₐ[k] Z.End} {H}
    (g : (P.withAct a).Reach c q G b H) : P.Reach c q F b H := by
  induction g with
  | refl => exact h
  | twist _ hs ih => exact ih.twist hs
  | sub _ r i ih => exact ih.sub r i
  | quot _ r i ih => exact ih.quot r i
  | domain _ m r i ih => exact ih.domain m r i
  | range _ e r i ih => exact ih.range e r i

theorem Reach.mono (h : P.Reach c q F a G)
    (f : ∀ ⦃H U⦄, c.Reg H U → c'.Reg H U) :
    P.Reach c' q F a G := by
  induction h with
  | refl => exact .refl
  | twist _ hs ih => exact ih.twist hs
  | sub _ r i ih => exact ih.sub (f r) i
  | quot _ r i ih => exact ih.quot (f r) i
  | domain _ m r i ih => exact ih.domain m (f r) i
  | range _ e r i ih => exact ih.range e (f r) i

namespace Robust

variable (h : P.Robust c q F)
include h

theorem good : P.Good c q F := (h .refl).1

theorem rational : P.Rational c F := (h .refl).2

theorem reach (g : P.Reach c q F a G) : (P.withAct a).Robust c q G := fun ⦃_ _ _⦄ j =>
  h (g.trans j)

theorem twist {L s} (hs : P.LFrame L s) :
    P.Robust c q (P.objL q F L s) :=
  h.reach (.twist .refl hs)

theorem subAct {U} (r : c.Reg F U) {b : P.A →ₐ[k] (W.sub U).End}
    (i : Intertwines b P.act (W.incl U)) :
    (P.withAct b).Robust c q (q.sub F U) :=
  h.reach (.sub .refl r i)

theorem quotAct {U} (r : c.Reg F U) {b : P.A →ₐ[k] (W.quot U).End}
    (i : Intertwines P.act b (W.proj U)) :
    (P.withAct b).Robust c q (q.quot F U) :=
  h.reach (.quot .refl r i)

theorem domainAct {f : C.Arr} (m : f.Mono) (r : c.Reg F f.im) (i : Intertwines a P.act f) :
    (P.withAct a).Robust c q (q.domain F f) :=
  h.reach (.domain .refl m r i)

theorem rangeAct {f : C.Arr} (e : f.Epi) (r : c.Reg F f.ker) (i : Intertwines P.act a f) :
    (P.withAct a).Robust c q (q.range F f) :=
  h.reach (.range .refl e r i)

end Robust
end Op
end OAI.NumberTheory.BSD.RADCOM.C11
