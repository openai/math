module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Family.World.Edge
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Family.World.Bits

/-!
Parallel algebra, at generic worlds
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace Narrow

open Oscillator Literal OC Filter
open scoped NNRat

variable {p : ℕ} [Fact p.Prime] {N M L Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L}
variable [Finite L] [∀ n, Finite (Ls n)]

namespace Family

variable {A : Family p N κ} {u v w : A.World}
variable {X Y Z : Raw p Ls} {x : Book N} {S : A.Basket} {t a b : ℝ}

namespace World

open Assembly Model
variable [Engine] [Nontrivial N]
variable {U : Model A.data} {α : Apt N} {C : Cell Plane}

/-- Vector of elements in all broad models indexed by world and view. -/
abbrev Screen (A : Family p N κ) (t : ℝ) :=
  ∀ (w : A.World) (s : A.View), s.stage.model.A (w.seat s) t

/-- Transfer condition. Tested after arbitrary extensions; vectors
needn't make reference to move along an extension. -/
def Twin (x : U.A w t) (y : Screen A t) : Prop :=
  ∀ ⦃v⦄ (d : w ≤ v) ⦃X : Raw p Ls⦄, Word X (U.map d x) →
    ∀ᶠ z in future v, ∀ s, Word (U := s.stage.model) X (y z s)

variable [Sound A] [Good U] {x x' : U.A w t} {y y' : Screen A t}

lemma Twin.extend (h : Twin x y) (d : w ≤ v) :
    Twin (U.map d x) y := by
  intro a k X g
  rw [Good.map_trans] at g
  exact h _ g

lemma Twin.lift (h : Twin x y) (g : Word X x) :
    ∀ᶠ z in future w, ∀ s, Word (U := s.stage.model) X (y z s) :=
  h le_rfl (by rwa [Good.map_refl])

/-- After every extension, one can move freely to a world furnishing a
common representative (broadly valid at future seats). -/
lemma twin_of_common
    (h : ∀ u (d : w ≤ u), ∃ v, ∃ c : u.Free v, ∃ X : Raw p Ls, Word X (U.map (d.trans c.le) x) ∧
      ∀ᶠ z in future v, ∀ s, Word (U := s.stage.model) X (y z s)) :
    Twin x y := by
  intro u d Z g
  refine seed fun v k => ?_
  obtain ⟨a, c, X, f, l⟩ := h v (d.trans k.le)
  have g := g.extend (k.le.trans c.le)
  rw [Good.map_trans] at g
  refine ⟨a, c, ?_⟩
  filter_upwards [l, Null.across ((g.eq_iff f).mp rfl)] with _ l e s
  exact (l s).change (e s)

lemma Twin.scalar (r : Cp p) :
    Twin (algebraMap _ (U.A w t) r) (fun _ _ => algebraMap _ _ r) := by
  refine twin_of_common (fun _ _ =>
    ⟨_, Cost.refl, Raw.sc A.rank r, ?_, .of_forall fun _ _ => Word.sc r⟩)
  rw [AlgHom.commutes]
  exact Word.sc r

lemma Holds.twin {e} (h : w.Holds (0, t) e) :
    Twin (U.bit w t e) (fun z s => s.stage.model.bit (z.seat s) t e) := by
  refine twin_of_common fun _ d => ?_
  obtain ⟨_, c, l⟩ := (h.extend d).realize
  have he := h.extend (d.trans c.le)
  refine ⟨_, c, Raw.bit κ e, ?_, ?_⟩
  · rw [Good.map_bit _ h]; exact Word.bit he l

  · filter_upwards [he.future, l.future] with _ he l s
    exact Word.bit (s.holds (he _)) (s.live (l _))

lemma Twin.add (h : Twin x y) (k : Twin x' y') :
    Twin (x+x') (fun z s => y z s + y' z s) := by
  refine twin_of_common fun _ d => ?_
  obtain ⟨v, c, g, g'⟩ := attained ((future_word (U.map d x)).and (future_word (U.map d x')))
  obtain ⟨X, g⟩ := g c.le
  obtain ⟨Y, g'⟩ := g' c.le
  rw [Good.map_trans] at g g'
  refine ⟨v, c, X+Y, by rw [map_add]; exact g.add g', ?_⟩
  filter_upwards [h _ g, k _ g'] with _ h k s
  exact (h s).add (k s)

lemma Twin.mul (h : Twin x y) (k : Twin x' y') :
    Twin (x*x') (fun z s => y z s * y' z s) := by
  refine twin_of_common fun _ d => ?_
  obtain ⟨v, c, g, g'⟩ := attained ((future_word (U.map d x)).and (future_word (U.map d x')))
  obtain ⟨X, g⟩ := g c.le
  obtain ⟨Y, g'⟩ := g' c.le
  rw [Good.map_trans] at g g'
  refine ⟨v, c, X*Y, by rw [map_mul]; exact g.mul g', ?_⟩
  filter_upwards [h _ g, k _ g'] with _ h k s
  exact (h s).mul (k s)

lemma Twin.project (h : Twin x y) (α) (C) :
    Twin ((U.cuts w t α).proj C x)
      (fun z s => (s.stage.model.cuts (z.seat s) t α).proj C (y z s)) := by
  intro v d Y g
  refine seed fun _ k => ?_
  obtain ⟨a, c, f⟩ := attained (future_word (U.map (d.trans k.le) x))
  obtain ⟨X, f⟩ := f c.le
  rw [Good.map_trans] at f
  have g := g.extend (k.le.trans c.le)
  rw [Good.map_trans, Good.map_cuts] at g
  refine ⟨a, c, ?_⟩
  filter_upwards [h _ f, project_across f g] with _ h k s
  rw [← (h s).eq]
  exact k s

end World

end Family

end Narrow

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
