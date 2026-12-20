module

public import OAI.NumberTheory.BSD.C06.PLim.Product
public import OAI.NumberTheory.BSD.C06.PLim.Width
public import OAI.NumberTheory.BSD.C06.XP.BoxOK
public import OAI.NumberTheory.BSD.C06.XP.Split

/-!
# Links for boxes

Widths specialization of Product. Also `relXP.via`, `.base`, `.split`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.ShaFiniteness.Stage.Transport.LLink
open BSD BSD.AG BSD.LexMod

variable {ι : Type*} {C : ι → Stage} {D : Stage} {P : Transport C D} {T : LexChart}

abbrev base {F : ∀ i, LexMod T (C i)} {f : LexMod T D}
    (l : P.LLink F f) : P.Link (fun i => (F i).base) f.base := l.app _

variable [∀ i, (C i).Tensor] [D.Tensor] [P.Monoidal]

section
variable {κ : Type} [Finite κ] {S : κ → LexChart} {p : ∀ j, AG.Hom T.X (S j).X}
variable {F : ∀ j i, LexMod (S j) (C i)} {f : ∀ j, LexMod (S j) D}
variable {G : ∀ i, LexMod T (C i)} {g : LexMod T D}
variable {l : ∀ j, P.LLink (F j) (f j)} {m : P.LLink G g}
variable {X : ∀ i, XP p (fun j => F j i) (G i)} {x : XP p f g}

theorem relXP.via (r : relXP l m X x) (U : ∀ j, (S j).Obj) (V : T.Obj)
    (e : V.vb ≃ᵥ splitVB p (fun j => (U j).vb)) :
    (m.app V).relIso (.tensor fun j => (l j).app (U j))
      (fun i => (X i).via U V e) (x.via U V e) :=
  (r U).hom.comp (m.rel_map V (.ofVB _) e.hom)

theorem relXP.base (r : relXP l m X x) :
    m.base.relIso (.tensor fun j => (l j).base)
      (fun i => (X i).base) x.base :=
  r.via (fun j => (S j).baseObj) T.baseObj (Line.basePartsFrame p).iso

end

section
variable {S₁ S₂ : LexChart} {p : AG.Hom T.X S₁.X} {q : AG.Hom T.X S₂.X}
variable {F : ∀ i, LexMod S₁ (C i)} {f : LexMod S₁ D}
variable {G : ∀ i, LexMod S₂ (C i)} {g : LexMod S₂ D}
variable {H : ∀ i, LexMod T (C i)} {h : LexMod T D}
variable {l : P.LLink F f} {m : P.LLink G g} {n : P.LLink H h}
variable {X : ∀ i, XP₂ p q (F i) (G i) (H i)} {x : XP₂ p q f g h}

theorem relXP₂.via (r : l.relXP₂ m n X x) (U : S₁.Obj) (V : S₂.Obj) (W : T.Obj)
    (e : W.vb ≃ᵥ splitVB₂ p q U.vb V.vb) :
    (n.app W).relIso ((l.app U).tens (m.app V))
      (fun i => (X i).via U V W e) (x.via U V W e) :=
  (r U V).hom.comp (n.rel_map W (.ofVB _) e.hom)

theorem relXP₂.base (r : l.relXP₂ m n X x) :
    n.base.relIso (l.base.tens m.base)
      (fun i => (X i).base) x.base :=
  r.via S₁.baseObj S₂.baseObj T.baseObj (Line.basePartsFrame₂ p q).iso

end

/-! ## Widths -/

variable {E : RankCircuits.EC.Geo}

section
variable {s t u : Scope}
variable {F : ∀ i, LexMod (widthChart E s) (C i)} {f : LexMod (widthChart E s) D}
variable {G : ∀ i, LexMod (widthChart E t) (C i)} {g : LexMod (widthChart E t) D}
variable {H : ∀ i, LexMod (widthChart E u) (C i)} {h : LexMod (widthChart E u) D}
variable (l : P.LLink F f) (m : P.LLink G g)
variable (w : FParts₂ s t u)
variable (X : ∀ i, IsBox₂ (F i) (G i) (H i)) (x : IsBox₂ f g h)

section
variable [LexCogenAPI] [XPStageAPI] [P.Exact]

abbrev box₂ : P.LLink H h := l.xp₂ m (w.boxDense E) X x

theorem rel_box₂ : l.relXP₂ m (l.box₂ m w X x) X x := l.rel_xp₂ m _ X x

end

variable [stage.GradeAPI] {l m X x} {n : P.LLink H h}

theorem relXP₂.splitTo (r : l.relXP₂ m n X x)
    (U V W : Width) (a : GoodWidthIn s U) (b : GoodWidthIn t V) (e : W = U + V) :
    (n.eval W).relIso ((l.eval U).tens (m.eval V))
      (fun i => (X i).splitTo w U V W a b e) (x.splitTo w U V W a b e) :=
  r.via (.ofTag U) (.ofTag V) (.ofTag W) (XP₂.splitFrame E w U V W a b e).iso

theorem relXP₂.split (r : l.relXP₂ m n X x)
    (U V : Width) (a : GoodWidthIn s U) (b : GoodWidthIn t V) :
    (n.eval (U + V)).relIso ((l.eval U).tens (m.eval V))
      (fun i => (X i).split w U V a b) (x.split w U V a b) :=
  r.splitTo w U V _ a b rfl

end

section
variable {κ : Type} [Fintype κ] {s : κ → Scope} {t : Scope}
variable {F : ∀ j i, LexMod (widthChart E (s j)) (C i)}
variable {f : ∀ j, LexMod (widthChart E (s j)) D}
variable {G : ∀ i, LexMod (widthChart E t) (C i)} {g : LexMod (widthChart E t) D}
variable (l : ∀ j, P.LLink (F j) (f j))
variable (w : FParts s t)
variable (X : ∀ i, IsBox (fun j => F j i) (G i)) (x : IsBox f g)

section
variable [LexCogenAPI] [XPStageAPI] [P.Exact]

abbrev box [Nonempty κ] : P.LLink G g := xp l (w.boxDense E) X x

theorem rel_box [Nonempty κ] : relXP l (box l w X x) X x := rel_xp l _ X x

variable {σ : ∀ i, (C i).Scalars Kalg} {τ : D.Scalars Kalg}
variable (h : P.Linear σ τ) (a : ∀ i, (G i).IsLinear (σ i)) (b : g.IsLinear τ)

abbrev boxLinear : P.LLink G g := xpLinear l (w.boxOK E) h X x a b

theorem rel_boxLinear : relXP l (boxLinear l w X x h a b) X x :=
  rel_xpLinear l _ h X x a b

end

variable [stage.GradeAPI] {l X x} {m : P.LLink G g}

theorem relXP.splitTo (r : relXP l m X x)
    (U : κ → Width) (V : Width) (a : ∀ j, GoodWidthIn (s j) (U j)) (e : V = ∑ j, U j) :
    (m.eval V).relIso (.tensor fun j => (l j).eval (U j))
      (fun i => (X i).splitTo w U V a e) (x.splitTo w U V a e) :=
  r.via (fun j => .ofTag (U j)) (.ofTag V) (XP.splitFrame E w U V a e).iso

theorem relXP.split (r : relXP l m X x)
    (U : κ → Width) (a : ∀ j, GoodWidthIn (s j) (U j)) :
    (m.eval (∑ j, U j)).relIso (.tensor fun j => (l j).eval (U j))
      (fun i => (X i).split w U a) (x.split w U a) :=
  r.splitTo w U _ a rfl

end

end OAI.NumberTheory.ShaFiniteness.Stage.Transport.LLink
