module
public import OAI.NumberTheory.BSD.C06.LexCut.RWidth
public import OAI.NumberTheory.BSD.C06.LexCut.Detect
public import OAI.NumberTheory.BSD.C06.Lex.WidthGrid

/-!
# Width criteria from closure and detection

* `Hom.image_eval`, `Cut.sup_eval`.
* `Cut.le_of_grid`, `Short.of_grid`, `Rational.of_grid`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD

open RankCircuits.EC (Geo)
open ShaFiniteness ShaFiniteness.Stage AG

variable {E : Geo} {J : Scope} {C : Stage} {A : AC}
variable {D : Set Width} {W : Width}

namespace LexMod

variable {F G H : LexMod (widthChart E J) C}

section

variable [C.Full]

theorem Cut.iSup_eval_of_directed {ι : Sort*} {X : ι → F.Cut} (h : Directed (· ≤ ·) X)
    (W : Width) :
    (⨆ i, X i).eval W = ⨆ i, (X i).eval W := iSup_obj_of_directed h _

theorem Cut.sup_eval (X Y : F.Cut) (h : (X ⊓ Y).Good W) :
    (X ⊔ Y).eval W = X.eval W ⊔ Y.eval W :=
  sup_obj X Y _ h.isAcyclic

namespace Hom

variable (p : F.Hom G)

theorem image_eval (h : p.ker.Good W) :
    p.image.eval W = (p.eval W).range := p.image_obj _ h.isAcyclic

theorem map_eval (X : F.Cut) (h : (X ⊓ p.ker).Good W) :
    (p.map X).eval W = (p.eval W).map (X.eval W) := p.map_obj X _ h.isAcyclic

theorem ker_good_iff (ha : F.Good W) :
    p.ker.Good W ↔
      ∀ Z, DiagonalWidthIn J Z → p.image.eval (W + Z) = (p.eval (W + Z)).range :=
  ⟨fun h _ d => p.image_eval (h.add_diag d),
   fun h => ⟨ha.valid, fun d =>
     p.ker_acyclic_of_image (.ofTag _) (ha.acyclic_add d) (h _ d)⟩⟩

end Hom
end

theorem Hom.ker_good_of_surjective (p : F.Hom G) (ha : F.Good W)
    (h : ∀ Z, DiagonalWidthIn J Z → Function.Surjective (p.eval (W + Z))) :
    p.ker.Good W :=
  ⟨ha.valid, fun d =>
    p.ker_acyclic_of_surjective (.ofTag _) (ha.acyclic_add d) (h _ d)⟩

theorem Short.good_left_iff {p : F.Hom G} {q : G.Hom H}
    (h : Short p q) (ha : G.Good W) :
    F.Good W ↔
      ∀ Z, DiagonalWidthIn J Z → Function.Surjective (q.eval (W + Z)) :=
  ⟨fun hf _ d => (h.eval (hf.add_diag d)).surjective,
   fun hh => ⟨ha.valid, fun d =>
     (h.acyclic_iff (.ofTag _) (ha.acyclic_add d)).mpr (hh _ d)⟩⟩

theorem Cut.mem_of_probes [EncodeAPI] (X : F.Cut) {ι : Type*} (w : ι → Width)
    (hc : Cogen (fun i => widthTag E J (w i))) {x : F.eval W}
    (h : ∀ i, ∀ s ∈ tagMarks E J W (w i), F.act W (w i) s x ∈ X.eval (w i)) :
    x ∈ X.eval W := by
  apply X.mem_of_cogen hc
  intro i f
  have hf := h i _ (encodeHom_mem_tag f)
  rwa [act_encodeHom] at hf

end LexMod

variable [stage.GradeAPI] [stage.SetupAPI]

namespace LexMod

variable {F G H : LexMod (widthChart E J) C}

namespace Cut

theorem mem_of_grid [EncodeAPI] (X : F.Cut) (hd : IsGrid J D) (hw : GoodWidthIn J W)
    {x : F.eval W}
    (h : ∀ V ∈ D, ∀ s ∈ marks E (V - W), F.act W V s x ∈ X.eval V) :
    x ∈ X.eval W :=
  X.mem_of_probes _ (hd.cogen E) fun V s hs =>
    h _ V.property s (by rwa [← tagMarks_eq E hw (hd.valid V.property)])

variable {X Y : F.Cut}

theorem le_of_grid (hd : IsGrid J D) (h : ∀ W ∈ D, X.eval W ≤ Y.eval W) :
    X ≤ Y :=
  le_of_cogen (hd.cogen E) fun W => h _ W.property

theorem eq_of_grid (hd : IsGrid J D) (h : ∀ W ∈ D, X.eval W = Y.eval W) :
    X = Y :=
  eq_of_cogen (hd.cogen E) fun W => h _ W.property

end Cut

theorem Hom.lExact_of_grid (hd : IsGrid J D) {p : F.Hom G} {q : G.Hom H}
    (h : ∀ W ∈ D, (p.eval W).LExact (q.eval W)) :
    ∀ V, (p.app V).LExact (q.app V) :=
  Hom.lExact_of_cogen (hd.cogen E) fun W => h _ W.property

theorem Short.of_grid (hd : IsGrid J D) {p : F.Hom G} {q : G.Hom H}
    (h : ∀ W ∈ D, (p.eval W).Short (q.eval W)) :
    Short p q :=
  Short.of_cogen (hd.cogen E) fun W => h _ W.property

end LexMod

namespace BLex

variable {F : BLex (widthChart E J) A}

theorem Rational.of_grid {X : F.gen.Cut} (hd : IsGrid J D)
    (h : ∀ W ∈ D, (F.obj (.ofTag W)).Good (X.eval W)) : F.Rational X :=
  Rational.of_cogen (hd.cogen E) fun W => h _ W.property

namespace RCut

variable {X Y : F.RCut}

theorem le_of_grid (hd : IsGrid J D) (h : ∀ W ∈ D, X.eval W ≤ Y.eval W) :
    X ≤ Y :=
  le_of_cogen (hd.cogen E) fun W => h _ W.property

theorem eq_of_grid (hd : IsGrid J D) (h : ∀ W ∈ D, X.eval W = Y.eval W) :
    X = Y :=
  eq_of_cogen (hd.cogen E) fun W => h _ W.property

end RCut
end BLex
end OAI.NumberTheory.BSD
