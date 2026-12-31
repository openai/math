module

public import OAI.NumberTheory.Langlands.ED.Section.Induct
public import OAI.NumberTheory.Langlands.ED.Section.Kan
import OAI.NumberTheory.Langlands.AFExact

/-!
# Full faithfulness of restriction

For target abelian, compare to the Kan extension. Then use realizations.
The resulting mapping property and short exactness test still don't
require `K0`-linearity.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Section

open scoped Ac
open Division Division.Laws

variable {d : Type} [Fintype d] [Division] [Laws] {C : Ac} [Abel C] {R : Ac}
  {J : Deck d C} {D : Set (Width d)}
  {X Y Z : C}

open Mor bip

variable {T : Target R} {F G H : Frag (J.Pos D) R}

lemma Frag.Natural.seq {u v} (hu : F.Natural G u) (hv : G.Natural H v) :
    F.Natural H (fun X => u X ≫ₐ v X) := by
  intro X Y hx hy f
  rw [← Mor.seq_assoc, hu hx hy, Mor.seq_assoc, hv hx hy, Mor.seq_assoc]

lemma restrict_id (F : Frag (J.Pos D) R) {W} (hw : W ∈ D) :
    (J.restrict F).map (Division.id W) = aid _ := by
  simp only [Deck.restrict]
  rw [J.line_id, F.id (.line hw)]

lemma restrict_comp (F : Frag (J.Pos D) R)
    {U V W} (hu : U ∈ D) (hv : V ∈ D) (hw : W ∈ D)
    (f : Arrow U V) (g : Arrow V W) :
    (J.restrict F).map (comp f g) = (J.restrict F).map f ≫ₐ (J.restrict F).map g := by
  simp only [Deck.restrict]
  rw [J.line_comp, F.seq (.line hu) (.line hv) (.line hw)]

lemma restrict_add (F : Frag (J.Pos D) R) {W V} (hw : W ∈ D) (hv : V ∈ D) (f g : Arrow W V) :
    (J.restrict F).map (f+g) = (J.restrict F).map f + (J.restrict F).map g := by
  simp only [Deck.restrict]
  rw [J.line_add, F.add (.line hw) (.line hv)]

section Abel

variable [Abel R]

lemma Kan.exact {A : Diagram d R} (K : Kan J D A) (ha : Pen D A) :
    Exact (ab R) K.pos where
  short hx hz _ _ s := (K.good ha).short ha.front hx hz s

namespace Exact

variable (hd : Front D) (hg : Exact (ab R) G)
include hd hg

lemma pen : Pen D (J.restrict G) where
  front := hd
  id := restrict_id G
  comp := restrict_comp G
  add := restrict_add G
  short {W} hw i := by
    have hy : J.Pos D _ := .line (hd.step hw i)
    have hz : J.Pos D _ := .line (hd.step (hd.step hw i) i)
    apply ShortExactA.of_iso (hg.short (.line hw) hz (J.axis_short W i)) (.refl _)
      (G.bipIso hy hy (hy.bip hy)) (.refl _)
    · rw [G.lift_bipIso _ _ _ (.line hw)]
      exact (aid_seq _).symm
    · rw [← G.bipIso_desc hy hy (hy.bip hy) hz, G.neg hy hz]
      exact seq_aid _

lemma comparison (K : Kan J D (J.restrict G)) :
    ∃ v, G.Natural K.pos v ∧ (∀ X, J.Pos D X → IsIso (v X)) ∧
      ∀ W ∈ D, v (J.line W) ≫ₐ K.ε W = aid _ := by
  obtain ⟨v,hv,h⟩ := K.full G (u := fun _ => aid _) (by intro _ _ _ _ _; simp [Deck.restrict])
  refine ⟨v,hv, fun X => hg.arrow (K.exact (hg.pen hd)) hv (closed_iso _) ?_, h⟩
  intro W hw
  refine ⟨_, h W hw, ?_⟩
  apply (K.ε_iso (hg.pen hd) hw).monic.cancel.mp
  rw [Mor.seq_assoc, h W hw, seq_aid, aid_seq]

lemma faithful_ab {f g} (hf : F.Natural G f) (hg' : F.Natural G g)
    (h : ∀ W ∈ D, f (J.line W) = g (J.line W)) (hx : J.Pos D X) : f X = g X := by
  obtain ⟨K⟩ := Kan.exists_kan J (hg.pen hd)
  obtain ⟨v,hv,i,_⟩ := hg.comparison hd K
  exact (i X hx).monic.cancel.mp (K.faithful (hf.seq hv) (hg'.seq hv)
    (fun W hw => by rw [h W hw]) hx)

lemma full_ab {u} (hu : (J.restrict F).Natural (J.restrict G) D u) :
    ∃ f, F.Natural G f ∧ ∀ W ∈ D, f (J.line W) = u W := by
  obtain ⟨K⟩ := Kan.exists_kan J (hg.pen hd)
  obtain ⟨v,hv,i,h⟩ := hg.comparison hd K
  obtain ⟨w,hw,e⟩ := K.full F hu
  have aux (X) : ∃ f, J.Pos D X → f ≫ₐ v X = w X := by
    by_cases hx : J.Pos D X
    · obtain ⟨j,_,r⟩ := i X hx
      exact ⟨w X ≫ₐ j, fun _ => by rw [Mor.seq_assoc, r, seq_aid]⟩
    · exact ⟨0, fun k => (hx k).elim⟩
  choose f hf using aux
  refine ⟨f, ?_, ?_⟩
  · intro X Y hx hy a
    apply (i Y hy).monic.cancel.mp
    rw [Mor.seq_assoc, hf _ hy, hw hx hy, Mor.seq_assoc, hv hx hy, ← Mor.seq_assoc, hf _ hx]
  · intro W hw
    rw [← e W hw, ← hf _ (.line hw), Mor.seq_assoc, h W hw, seq_aid]

end Exact

end Abel

namespace Exact

variable (hd : Front D) (ht : T.Effective)
include hd ht

/-- Transformations into exact functors are detected on lines. -/
theorem faithful (hg : Exact T G) {f g} (hf : F.Natural G f) (hg' : F.Natural G g)
    (h : ∀ W ∈ D, f (J.line W) = g (J.line W)) (hx : J.Pos D X) : f X = g X := by
  obtain ⟨r⟩ := ht.realization
  exact (r.bijective _ _).1 ((hg.realize r).faithful_ab hd (hf.post _) (hg'.post _)
    (fun W hw => by rw [h W hw]) hx)

/-- All transformations into exact functors lift. -/
theorem full (hg : Exact T G) {u} (hu : (J.restrict F).Natural (J.restrict G) D u) :
    ∃ f, F.Natural G f ∧ ∀ W ∈ D, f (J.line W) = u W := by
  obtain ⟨r⟩ := ht.realization
  obtain ⟨g,hg,h⟩ := (hg.realize r).full_ab hd (F := F.post r.j)
    (u := fun W => r.j.map (u W)) (by
      intro W V hw hv f
      change r.j.map ((J.restrict F).map f) ≫ₐ _ = _ ≫ₐ r.j.map ((J.restrict G).map f)
      rw [← r.j.map_seq, hu hw hv, r.j.map_seq])
  choose f hf using fun X => (r.bijective (F X) (G X)).2 (g X)
  refine ⟨f, ?_, fun W hw => (r.bijective _ _).1 ((hf _).trans (h W hw))⟩
  intro X Y hx hy a
  apply (r.bijective _ _).1
  rw [r.j.map_seq, r.j.map_seq, hf, hf]
  exact hg hx hy a

/-- Exactness can be tested on lines. -/
theorem propagate (hf : Exact T F) (hg : Exact T G) (hh : Exact T H)
    {u v} (hu : F.Natural G u) (hv : G.Natural H v)
    (lines : ∀ W ∈ D, T.short (u (J.line W)) (v (J.line W))) (hx : J.Pos D X) :
    T.short (u X) (v X) := by
  obtain ⟨r⟩ := ht.realization
  have s W hw := (r.short_iff _ _).mp (lines W hw)
  exact (r.short_iff _ _).mpr ((hf.realize r).propagate_ab (hg.realize r) (hh.realize r)
    (hu.post r.j) (hv.post r.j)
    (fun _ => (hh.realize r).faithful_ab hd ((hu.post r.j).seq (hv.post r.j))
      (g := fun _ => 0) (by intro _ _ _ _ _; simp)
      (fun W hw => (s W hw).exact.seq_eq_zero)) s hx)

end Exact

end OAI.NumberTheory.Langlands.ED.Section
