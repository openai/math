module

public import OAI.NumberTheory.BSD.C07.Pair.Plus.Chorus
public import OAI.NumberTheory.BSD.C06.Lex.Grid
import OAI.NumberTheory.BSD.Cat.Compose

/-!
# Upper regions of diagonals

Grid and step arithmetic; also reindexing helpers.
-/

public section

namespace OAI.NumberTheory.BSD.C07

variable {J : Scope} {p : Set (J → ℚ)}

theorem AxisStep.diagW_step {i : J} {a b : J → ℚ}
    (hab : AxisStep i a b) (he : b i = a i + 2) :
    diagW b = diagW a + 2 • i.val.sq := by
  rw [← sub_eq_iff_eq_add', hab.diagW_sub, he, add_sub_cancel_left, Axis.w_two]

theorem upper_step (hu : IsUpperSet p) {a} (ha : a ∈ p) (i : J) :
    ∃ b ∈ p, AxisStep i a b ∧ b i = a i + 2 := by
  let b := Function.update a i (a i + 2)
  have e : AxisStep i a b := .update
  have he : b i = a i + 2 := Function.update_self ..
  exact ⟨b, hu (e.le_of_le (by rw [he]; simp)) ha, e, he⟩

theorem diagW_add_mem (hu : IsUpperSet p) {U V}
    (h : U ∈ diagW '' p) (hd : DiagonalWidthIn J V) :
    U + V ∈ diagW '' p := by
  obtain ⟨a,ha,rfl⟩ := h
  obtain ⟨d,e,rfl⟩ := hd.1.exists_diagW hd.2
  exact ⟨a+d, hu (le_add_of_nonneg_right e) ha, diagW_add ..⟩

theorem diagW_grid (hd : AllDiv J) (hn : p.Nonempty) (hu : IsUpperSet p) :
    IsGrid J (diagW '' p) where
  nonempty := hn.image _
  valid := by rintro _ ⟨_,_,rfl⟩; exact .diagW hd
  step _ _ hw hi := diagW_add_mem hu hw (.step hi)

variable {α β : Type*} {e : α → β}

/-- Reindexing trick: reduce to data strictly pulled back. -/
theorem strictize (he : Function.Injective e)
    (R : β → Sort*) (d : ∀ b, R b) (f : ∀ a, R (e a)) :
    ∃ g : ∀ b, R b, f = fun a => g (e a) := by
  have aux (b : β) : ∃ x : R b, ∀ a (h : e a = b), (h ▸ f a) = x := by
    by_cases hb : b ∈ Set.range e
    · obtain ⟨a,rfl⟩ := hb
      exact ⟨f a, fun a' h => by cases he h; rfl⟩
    exact ⟨d b, fun a h => (hb ⟨a,h⟩).elim⟩
  choose g hg using aux
  exact ⟨g, funext (fun a => hg _ a rfl)⟩

theorem strictize₂ (he : Function.Injective e)
    (R : β → β → Sort*) (d : ∀ b c, R b c) (f : ∀ a b, R (e a) (e b)) :
    ∃ g : ∀ b c, R b c, f = fun a b => g (e a) (e b) := by
  obtain ⟨g,hg⟩ := strictize (Function.Injective.prodMap he he)
    (fun x => R x.1 x.2) (fun _ => d ..) (fun x => f x.1 x.2)
  exact ⟨fun b c => g (b,c), funext₂ (fun a b => congrFun hg (a,b))⟩

namespace Chorus

/-! ## Convenience lemmas varying the formula for the diagonal -/

open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj
open RankCircuits.EC (Geo)

variable {C : Stage} {E : Geo} {K : C.Scalars Kalg}
variable {F G : LexMod (widthChart E J) C}
variable {W : (J → ℚ) → Width} {P : Set (J → ℚ)}

theorem realize_weight [ChorusAPI] (e : ∀ d, diagW d = W d)
    {X : (J → ℚ) → C.Obj} {v : Chorus X} (h : v.Valid E K P) :
    ∃ (F : LexMod (widthChart E J) C) (f : ∀ d, F.eval (W d) ⟶ₒ X d),
      F.IsLinear K ∧ (∀ d ∈ P, F.Good (W d)) ∧
      (∀ d ∈ P, Function.Bijective (f d)) ∧
      ∀ a ∈ P, ∀ b ∈ P, ∀ i : J, AxisStep i a b →
        ∀ s ∈ marks E (i.val.w (b i - a i)), f b ∘ₒ F.act _ _ s = v.op i a b s ∘ₒ f a := by
  cases funext e
  exact ⟨_, _, h.score.linear, fun _ => h.score.good, fun _ => h.score.bij,
    fun _ ha _ hb _ hab _ hs => h.score.inter ha hb hab hs⟩

theorem Detector.extend_weight (h : Detector P)
    (hk : J = ∅ → ∃ K : C.Scalars Kalg, F.IsLinear K ∧ G.IsLinear K)
    (e : ∀ d, diagW d = W d)
    (f : ∀ d, F.eval (W d) ⟶ₒ G.eval (W d))
    (c : ∀ a ∈ P, ∀ b ∈ P, ∀ i : J, AxisStep i a b →
      ∀ s ∈ marks E (i.val.w (b i - a i)), f b ∘ₒ F.act _ _ s = G.act _ _ s ∘ₒ f a) :
    (∃ g : F.Hom G, ∀ d ∈ P, g.eval (W d) = f d) ∧
    ((∀ d ∈ P, Function.Bijective (f d)) →
      ∃ g : F.Iso G, ∀ d ∈ P, g.hom.eval (W d) = f d) := by
  cases funext e
  have hf : F.chorus.Intertwines G.chorus E P f :=
    fun i a b ha hb hab s => c a ha b hb i hab s
  exact ⟨h.lift hk hf, h.iso hk hf⟩

end Chorus
end OAI.NumberTheory.BSD.C07
