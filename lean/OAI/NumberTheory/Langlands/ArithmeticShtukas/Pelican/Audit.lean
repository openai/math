module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Repertoire

/-!
# Auditing realizations by a family

To play a probe-valued octave we need not assign prices
to the intermediate probe category. Instead audit
realizations by a family of price-bearing views
(all vertices, not just patch positions).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican
open _root_.CategoryTheory DG seq Carousel

set_option backward.isDefEq.lazyProjDelta false

variable {X U Y : DGCat.{0}}

/-- Predicate on views. -/
structure Audit (U Y : DGCat.{0}) where
  view : Enh U Y → Prop

namespace Audit

def Detects (m : Audit U Y) :=
  ∀ ⦃R D : DGCat.{0}⦄ ⦃S : Diag seq R → Prop⦄ ⦃j : Enh R D⦄ ⦃F : Enh D U⦄,
    (∀ e, m.view e → Realizes S j (e.comp F)) → Realizes S j F

def single (Y : DGCat.{0}) : Audit Y Y :=
  ⟨(· = Y.eta)⟩

lemma detects_single : (single Y).Detects := by
  intro _ _ _ _ F h
  rw [← DGCat.Obj.eta_comp F]
  exact h _ rfl

def vertices (K : Shape) (Y : DGCat.{0}) : Audit (K ⤇ Y) Y :=
  ⟨fun e => ∃ i : K.Obj, e = (vert Y i).enh⟩

variable [Stable X] [Stable Y]

lemma detects_vertices {K : Shape} : (vertices K Y).Detects :=
  fun _ _ _ _ _ h => realizes_pointwise (fun _ => h _ ⟨_,rfl⟩)

def Safe (m : Audit U Y) (P : Price X.triCat) (Q : Price Y.triCat) (F : Enh X U) :=
  ∀ e, m.view e → P.MapBounded Q (e.comp F).h

variable {m : Audit U Y} {P : Price X.triCat} {Q : Price Y.triCat}

lemma Safe.pre {F : Enh X U} {X' : DGCat.{0}} [Stable X'] {P' : Price X'.triCat}
    (h : m.Safe P Q F) {G : Enh X' X} (b : P'.MapBounded P G.h) :
    m.Safe P' Q (F.comp G) := by
  intro e v
  rw [← DGCat.Obj.comp_assoc, DGCat.Obj.comp_h]
  exact b.trans (h e v)

open DG.seq
lemma Detects.ties [Stable U] [RoofLaw]
    {r : Type} [SmallCategory r] [Preadditive r] [Linear ℚ r]
    {a : r ⥤ X.Obj} (d : m.Detects) (h : Repertoire P a) (c : Q.DirectComplete)
    {F G : Enh X U} (f : m.Safe P Q F) (g : m.Safe P Q G)
    (n : ∀ x y, U.NoNeg (F.ob (a.obj x)) (G.ob (a.obj y))) :
    Ties a F G := by
  obtain ⟨_,_,t,rfl⟩ := h
  exact (t.route.up _).ties
    (d fun _ v => (t.fill (f _ v)).realizes c)
    (d fun _ v => (t.fill (g _ v)).realizes c)
    (cpx.control _) n

end Audit
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican
