module

public import OAI.NumberTheory.Langlands.BUP.Map
public import OAI.NumberTheory.Langlands.BUP.Cast
public import OAI.NumberTheory.Langlands.ActionA.ModuleRestrict
public import OAI.NumberTheory.Langlands.ModuleSlide

/-!
# Moving coefficients through DG arrows

No coherence required. In particular this compatibility survives
passage to bounded ultraproducts with `Cast`s.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands
open _root_.CategoryTheory DG
open scoped Ac
attribute [local irreducible] DGCat.instCategoryObj DGCat.instPreadditiveObj

variable {A : Ac.{0}} [Tensor A]

section
variable {C D E : DGCat.{0}} [Stable C] [Stable D] [Stable E]

namespace ActionA

def DSlide (s : ActionA C.triCat.ac A) (t : ActionA D.triCat.ac A)
    (f : C ⟶ D) : Prop :=
  s.Slide t (acFunctor f.rep.h)

namespace DSlide

variable {s : ActionA C.triCat.ac A} {t : ActionA D.triCat.ac A} {u : ActionA E.triCat.ac A}
  {f : C ⟶ D} {g : D ⟶ E}
  {i : AF C.triCat.ac D.triCat.ac} {j : AF D.triCat.ac E.triCat.ac}
  (F : OverAF i) (G : OverAF j)

lemma on_rep (h : s.DSlide t f) : s.Slide t (acFunctor f.rep.h) := h

lemma over (e : DMap.mk F.enh = f) : s.DSlide t f ↔ s.Slide t i := by
  let p := OverAF.basic f.rep
  let a : p.enh ≅ F.enh := DMap.isoOfEq ((DMap.mk_rep f).trans e.symm)
  exact ⟨fun h => h.on_rep.iso (p.underIso F a), fun k => k.iso (F.underIso p a.symm)⟩

lemma over_seq (e : DMap.mk F.enh = f) (d : DMap.mk G.enh = g) :
    s.DSlide u (f ≫ g) ↔ s.Slide u (i.seq j) :=
  over (F.seq G) (by rw [OverAF.seq_enh, DMap.mk_comp, e, d])

lemma on_mk (k : Enh C D) : s.DSlide t (DMap.mk k) ↔ s.Slide t (acFunctor k.h) :=
  over (.basic k) rfl

lemma id (s : ActionA C.triCat.ac A) : s.DSlide s (𝟙 C) :=
  (over (.id C) rfl).mpr (.refl s)

lemma trans (h : s.DSlide t f) (k : t.DSlide u g) : s.DSlide u (f ≫ g) :=
  (over_seq (.basic f.rep) (.basic g.rep) (DMap.mk_rep f) (DMap.mk_rep g)).mpr
    (h.on_rep.trans k.on_rep)

end DSlide
end ActionA
end

variable {B : Ac.{0}} [Tensor B]

lemma ActionA.Slide.restrict {C D : Ac.{0}} {s : ActionA C A} {t : ActionA D A}
    {F : AF C D} (h : s.Slide t F) (j : TFun B A) :
    (s.restrict j).Slide (t.restrict j) F := h.like.pre (AF.id C) j.toAF

lemma ActionA.ModData.slide {C D : Ac.{0}} {s : ActionA C A} {t : ActionA D A}
    {F : AF C D} (h : s.ModData t F) : s.Slide t F := ⟨⟨h.move, h.natural⟩⟩

namespace BUP

variable {I : Type} {U : UFrame I} {C : I → DGCat.{0}} [∀ i, Stable (C i)]
  (K : BUP U C) [Stable K.pre]

attribute [local semireducible] DGCat.instCategoryObj DGCat.instPreadditiveObj

lemma eval_surj {X Y : K.pre.triCat.ac} (f : ∀ i, Mor (K.evalAF i X) (K.evalAF i Y)) :
    ∃ g, ∀ i, (K.evalAF i).map g = f i :=
  DGCat.pi_hom_exists (X := X.1) (Y := Y.1) f

attribute [local irreducible] DGCat.instCategoryObj DGCat.instPreadditiveObj

lemma q_rafter (v : K.Valid) : K.qAF.Rafter where
  ess := IsVerdier.onto (I := OverAF.basic K.q) v.verdier
  span {x y} f := by
    obtain ⟨z,s,g,h,e⟩ := v.verdier.roof (X := x) (Y := y) f
    exact ⟨z,s,g,h.1,e⟩

lemma like_eval {A' D : Ac.{0}} {s t : BiAF D A' K.pre.triCat.ac}
    (h : ∀ i, (s.post (K.evalAF i)).Like (t.post (K.evalAF i))) : s.Like t := by
  let p := fun i => Classical.choice (h i)
  choose m e using fun x a => K.eval_surj (X := s x a) (Y := t x a)
    (fun i => ((p i).app x a).hom)
  have iso x a : (m x a).IsIso :=
    K.eval_iso (fun i => (e x a i) ▸ ((p i).app x a).hom_isIso)
  refine ⟨⟨fun x a => (iso x a).iso, ?_⟩⟩
  intro x y a b f g
  apply K.eval_ext
  intro i
  rw [AF.map_seq, AF.map_seq, Mor.IsIso.iso_hom, Mor.IsIso.iso_hom, e, e]
  exact (p i).natural f g

/-- Witness of action compatibility for a BUP. -/
structure SeriesMove (s : ∀ i, ActionA (C i).triCat.ac A)
    (t : ActionA K.cat.triCat.ac A) where
  pre : ActionA K.pre.triCat.ac A
  eval (i) : pre.Slide (s i) (K.evalAF i)
  quot : pre.Slide t K.qAF

variable {K}

def Cast.seriesMove {s : ∀ i, Performance (C i) A} (p : K.Cast s) :
    K.SeriesMove (fun i => (s i).action) p.endgame.action :=
  ⟨p.pre.action, fun i => (p.eval i).modData.slide, p.quote.modData.slide⟩

namespace SeriesMove
variable {s : ∀ i, ActionA (C i).triCat.ac A} {t : ActionA K.cat.triCat.ac A}
  (p : K.SeriesMove s t)

def restrict (j : TFun B A) : K.SeriesMove (fun i => (s i).restrict j) (t.restrict j) :=
  ⟨p.pre.restrict j, fun i => (p.eval i).restrict j, p.quot.restrict j⟩

lemma small (i) : p.pre.DSlide (s i) (K.small i) :=
  (ActionA.DSlide.over (K.pit i) rfl).mpr (p.eval i)

lemma promote : p.pre.DSlide t K.promote :=
  (ActionA.DSlide.on_mk K.q).mpr p.quot

variable {X : DGCat.{0}} [Stable X] {a : ActionA X.triCat.ac A}

lemma descend (v : K.Valid) {g : K.cat ⟶ X}
    (h : p.pre.DSlide a (K.promote ≫ g)) : t.DSlide a g :=
  ((ActionA.DSlide.over_seq (.basic K.q) (.basic g.rep)
    rfl (DMap.mk_rep g)).mp h).unpre p.quot (K.q_rafter v)

lemma assemble {g : X ⟶ K.pre}
    (h : ∀ i, a.DSlide (s i) (g ≫ K.small i)) : a.DSlide p.pre g :=
  K.like_eval fun i =>
    ((ActionA.DSlide.over_seq (.basic g.rep) (K.pit i)
      (DMap.mk_rep g) rfl).mp (h i)).post_test (p.eval i)

include p

lemma exec {f : ∀ i, X ⟶ C i} {g : X ⟶ K.cat}
    (e : K.Exec f g) (h : ∀ i, a.DSlide (s i) (f i)) : a.DSlide t g := by
  obtain ⟨_,d,rfl⟩ := e
  exact (p.assemble (fun i => by rw [d]; exact h i)).trans p.promote

variable {J : Type} {V : UFrame J} {D : J → DGCat.{0}} [∀ j, Stable (D j)]
  {L : BUP V D} [Stable L.pre] {u : ∀ j, ActionA (D j).triCat.ac A}
  {b : ActionA L.cat.triCat.ac A} (q : L.SeriesMove u b)

include q in
lemma via (v : K.Valid) {r : J → I} {f : ∀ j, C (r j) ⟶ D j} {g : K.cat ⟶ L.cat}
    (e : K.Via L r f g) (h : ∀ j, (s (r j)).DSlide (u j) (f j)) : t.DSlide b g :=
  p.descend v (q.exec e (fun j => (p.small _).trans (h j)))

end SeriesMove
end BUP
end OAI.NumberTheory.Langlands
