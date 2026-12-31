module

public import OAI.NumberTheory.Langlands.ED.Section.Deck

import OAI.NumberTheory.Langlands.ED.Section.Deck.Efface
import OAI.NumberTheory.Langlands.ED.Section.Short
import OAI.NumberTheory.Langlands.SbFactor

/-!
# Cones over a pencil diagram

Maps of a bundle into D-lines play the role of tests. If `A` is an
additive pencil diagram valued in an abelian category, define the
value of its right Kan extension on a bundle `X` by the following
universal property: a map to it from `T` corresponds to an additive,
natural family sending tests to maps from `T` to `A` (a `Cone`).

Here we prove left exactness, at the level of the universal property:
given a bundle SES `X → Y → Z`, cones for `X` correspond to cones for
`Y` that vanish on `Z`. This is an extension problem solved by
bifurcation (`saturation`). For a test f (map X→line) a prospective
value is said to pass if whenever a postcomposition of f extends
to Y the cone on Y assigns the evident value. Uniqueness holds by
saturation. Existence does too: combine values on the two branches (s,t)
using pencil exactness. Naturality is immediate, and additivity follows
by two more applications of saturation.

Copresentations then give representability (next file).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Section

open scoped Ac
open Division Division.Laws

variable {d : Type} [Fintype d] [Division] [Laws] {C : Ac} [Abel C] {R : Ac}

open Mor bip

/-- A cone on the tests out of X. -/
structure Cone (J : Deck d C) (D : Set (Width d)) (A : Diagram d R)
    (X : C) (T : R) where
  val {W} (hw : W ∈ D) (f : Mor X (J.line W)) : Mor T (A W)
  add {W} (hw : W ∈ D) (f g : Mor X (J.line W)) :
    val hw (f + g) = val hw f + val hw g
  natural {W V} (hw : W ∈ D) (hv : V ∈ D) (f : Mor X (J.line W)) (a : Arrow W V) :
    val hv (f ≫ₐ J.line.map a) = val hw f ≫ₐ A.map a

variable {J : Deck d C} {D : Set (Width d)} {A : Diagram d R}
  {X Y Z : C} {S T : R}

namespace Cone

lemma zero (x : Cone J D A X T) {W} (hw : W ∈ D) : x.val hw 0 = 0 :=
  add_left_cancel (by rw [← x.add hw 0, add_zero, add_zero])

lemma sub (x : Cone J D A X T) {W} (hw : W ∈ D) (f g : Mor X (J.line W)) :
    x.val hw (f - g) = x.val hw f - x.val hw g := by
  rw [eq_sub_iff_add_eq, ← x.add, sub_add_cancel]

def pre (x : Cone J D A X T) (m : Mor S T) : Cone J D A X S where
  val hw f := m ≫ₐ x.val hw f
  add _ _ _ := by rw [x.add, seq_add]
  natural hw _ _ _ := by rw [x.natural hw, Mor.seq_assoc]

def along (x : Cone J D A X T) (h : Mor X Y) : Cone J D A Y T where
  val hw f := x.val hw (h ≫ₐ f)
  add _ _ _ := by rw [seq_add, x.add]
  natural hw _ _ _ := by rw [← Mor.seq_assoc, x.natural hw]

end Cone

variable [Abel R]

/-- Additive pencil diagram in an abelian category. -/
structure Pen (D : Set (Width d)) (A : Diagram d R) : Prop where
  front : Front D
  id {W} (hw : W ∈ D) : A.map (Division.id W) = aid _
  comp {U V W} (hu : U ∈ D) (hv : V ∈ D) (hw : W ∈ D)
    (f : Arrow U V) (g : Arrow V W) : A.map (comp f g) = A.map f ≫ₐ A.map g
  add {U V} (hu : U ∈ D) (hv : V ∈ D)
    (f g : Arrow U V) : A.map (f+g) = A.map f + A.map g
  short {W} (hw : W ∈ D) (j : d) :
    ShortExactA (lift (A.map (s W j)) (A.map (t W j)))
      (desc (-A.map (t (W+axis j) j)) (A.map (s (W+axis j) j)))

omit [Laws] in
lemma Pen.cancel (ha : Pen D A) {W} (hw : W ∈ D) (j : d) {f g : Mor T (A W)}
    (hs : f ≫ₐ A.map (s W j) = g ≫ₐ A.map (s W j))
    (ht : f ≫ₐ A.map (t W j) = g ≫ₐ A.map (t W j)) : f = g := by
  apply (ha.short hw j).monic.cancel.mp
  apply bip.ext_in <;> simpa

namespace Cone

omit [Abel R] in
def Pass (y : Cone J D A Y T) (i : Mor X Y) {W}
    (f : Mor X (J.line W)) (x : Mor T (A W)) : Prop :=
  ∀ ⦃V⦄ (hv : V ∈ D) (a : Arrow W V) (u : Mor Y (J.line V)),
    i ≫ₐ u = f ≫ₐ J.line.map a → x ≫ₐ A.map a = y.val hv u

variable (ha : Pen D A) {i : Mor X Y} {p : Mor Y Z}
  (hs : ShortExactA i p) (hz : J.vb Z) {y : Cone J D A Y T}
include ha

lemma Pass.post {W V} (hw : W ∈ D) (hv : V ∈ D)
    {f : Mor X (J.line W)} {x : Mor T (A W)} (h : y.Pass i f x) (a : Arrow W V) :
    y.Pass i (f ≫ₐ J.line.map a) (x ≫ₐ A.map a) := by
  intro U hu b u e
  rw [Mor.seq_assoc, ← ha.comp hw hv hu]
  apply h hu
  rw [e, Mor.seq_assoc, J.line_comp]

lemma Pass.over {W} (hw : W ∈ D) {u : Mor Y (J.line W)}
    {x} (h : y.Pass i (i ≫ₐ u) x) : x = y.val hw u := by
  have e := h hw (Division.id _) u (by rw [J.line_id, seq_aid])
  rwa [ha.id hw, seq_aid] at e

include hs hz

lemma pass_unique {W} (hw : W ∈ D) (f : Mor X (J.line W)) :
    ∀ ⦃x x'⦄, y.Pass i f x → y.Pass i f x' → x = x' := by
  apply J.saturation ha.front hs hz
    (fun _ f => ∀ ⦃x x'⦄, y.Pass i f x → y.Pass i f x' → x = x') _ _ hw
  · intro W hw u x x' h h'
    rw [h.over ha hw, h'.over ha hw]
  · intro W hw f j h₁ h₂ x x' h h'
    have hv := ha.front.step hw j
    exact ha.cancel hw j (h₁ (h.post ha hw hv _) (h'.post ha hw hv _))
      (h₂ (h.post ha hw hv _) (h'.post ha hw hv _))

lemma pass_step {W} (hw : W ∈ D) (f : Mor X (J.line W)) (j : d)
    (h₁ : ∃ x, y.Pass i (f ≫ₐ J.line.map (s W j)) x)
    (h₂ : ∃ x, y.Pass i (f ≫ₐ J.line.map (t W j)) x) :
    ∃ x, y.Pass i f x := by
  obtain ⟨l,hl⟩ := h₁
  obtain ⟨r,hr⟩ := h₂
  let W' := W + axis j
  have hw' : W' ∈ D := ha.front.step hw j
  have hw'' := ha.front.step hw' j
  have comm : l ≫ₐ A.map (t W' j) = r ≫ₐ A.map (s W' j) := by
    apply pass_unique ha hs hz hw'' _ (hl.post ha hw' hw'' _)
    have h : comp (s W j) (t W' j) = comp (t W j) (s W' j) :=
      symbol_injective (by
        rw [symbol_comp, symbol_comp, Deck.symbol_s_eq W W', Deck.symbol_t_eq W W', mul_comm])
    rw [Mor.seq_assoc, ← J.line_comp, h, J.line_comp, ← Mor.seq_assoc]
    exact hr.post ha hw' hw'' _
  obtain ⟨x, hx⟩ : ∃ x,
      x ≫ₐ lift (A.map (s W j)) (A.map (t W j)) = lift l r :=
    ⟨_, (ha.short hw j).exact.lift_seq (ha.short hw j).monic (lift l r)
      (by simp [lift, add_seq, comm, W'])⟩
  use x
  intro V hv a u e
  let V' := V + axis j
  have hv' : V' ∈ D := ha.front.step hv j
  let b : Arrow W' V' := tensor a (Division.id _)
  have sb : symbol b = symbol a := by rw [symbol_tensor, symbol_id, mul_one]
  have test {w : Arrow W W'} {v : Arrow V V'} {m}
      (eq : x ≫ₐ A.map w = m) (h : y.Pass i (f ≫ₐ J.line.map w) m)
      (same : symbol w = symbol v) :
      (x ≫ₐ A.map a) ≫ₐ A.map v = y.val hv u ≫ₐ A.map v := by
    have d : comp a v = comp w b :=
      symbol_injective (by rw [symbol_comp, symbol_comp, sb, same, mul_comm])
    rw [Mor.seq_assoc, ← ha.comp hw hv hv', d, ha.comp hw hw' hv', ← Mor.seq_assoc, eq,
      ← y.natural hv hv']
    apply h
    rw [← Mor.seq_assoc, e, Mor.seq_assoc, Mor.seq_assoc, ← J.line_comp, d, J.line_comp]
  exact ha.cancel hv j
    (test (by simpa using congrArg (· ≫ₐ fst) hx) hl (Deck.symbol_s_eq ..))
    (test (by simpa using congrArg (· ≫ₐ snd) hx) hr (Deck.symbol_t_eq ..))

theorem extend (y : Cone J D A Y T)
    (hy : ∀ ⦃W⦄ (hw : W ∈ D) g, y.val hw (p ≫ₐ g) = 0) :
    ∃ x : Cone J D A X T,
      ∀ ⦃W⦄ (hw : W ∈ D) u, x.val hw (i ≫ₐ u) = y.val hw u := by
  have pass (W) (hw : W ∈ D) (f : Mor X (J.line W)) : ∃ v, y.Pass i f v := by
    refine J.saturation ha.front hs hz (fun _ f => ∃ v, y.Pass i f v) ?_
      (fun _ => pass_step ha hs hz) hw f
    intro W hw g
    use y.val hw g
    intro V hv a u e
    rw [← y.natural hw hv]
    obtain ⟨b,hb⟩ := descend hs (g ≫ₐ J.line.map a - u)
      (by rw [seq_sub, e, Mor.seq_assoc, sub_self])
    rw [← sub_eq_zero, ← y.sub, ← hb, hy]
  choose v h using pass
  have natural {W V} (hw : W ∈ D) (hv : V ∈ D) (f : Mor X (J.line W)) (a : Arrow W V) :
      v _ hv (f ≫ₐ J.line.map a) = v _ hw f ≫ₐ A.map a :=
    pass_unique ha hs hz hv _ (h _ _ _) ((h _ hw f).post ha hw hv _)
  have over {W} (hw : W ∈ D) u : v _ hw (i ≫ₐ u) = y.val hw u :=
    (h _ hw _).over ha hw
  let H ⦃W⦄ (f g : Mor X (J.line W)) : Prop :=
    ∀ hw : W ∈ D, v _ hw (f+g) = v _ hw f + v _ hw g
  have step {W} (hw : W ∈ D) {f g : Mor X (J.line W)} (j : d)
      (h₁ : H (f ≫ₐ J.line.map (s W j)) (g ≫ₐ J.line.map (s W j)))
      (h₂ : H (f ≫ₐ J.line.map (t W j)) (g ≫ₐ J.line.map (t W j))) :
      H f g := by
    intro _
    have hv := ha.front.step hw j
    apply ha.cancel hw j <;>
      rw [add_seq, ← natural hw hv, add_seq, ← natural hw hv, ← natural hw hv]
    · exact h₁ hv
    · exact h₂ hv
  have first {W} (hw : W ∈ D) (g : Mor X (J.line W)) : ∀ u, H (i ≫ₐ u) g := by
    apply J.saturation ha.front hs hz (fun _ g => ∀ u, H (i ≫ₐ u) g) _ _ hw
    · intro W hw _ _ _
      rw [← seq_add, over, over, over, y.add]
    · intro W hw _ j h₁ h₂ u
      apply step hw j
      · rw [Mor.seq_assoc]; apply h₁
      · rw [Mor.seq_assoc]; apply h₂
  have second {W} (hw : W ∈ D) (f : Mor X (J.line W)) : ∀ g, H f g :=
    J.saturation ha.front hs hz (fun _ f => ∀ g, H f g) (fun _ hw u g => first hw g u)
      (fun _ hw _ j h₁ h₂ _ => step hw j (h₁ _) (h₂ _)) hw f
  exact ⟨⟨v _, fun hw f g => second hw f g hw, natural⟩, fun _ => over⟩

theorem detect {x x' : Cone J D A X T}
    (h : ∀ ⦃W⦄ (hw : W ∈ D) u, x.val hw (i ≫ₐ u) = x'.val hw (i ≫ₐ u))
    {W} (hw : W ∈ D) (f : Mor X (J.line W)) : x.val hw f = x'.val hw f := by
  refine J.saturation ha.front hs hz (fun _ f => ∀ hw, x.val hw f = x'.val hw f)
    (fun _ _ u hw => h hw u) ?_ hw f hw
  intro W hw f j h₁ h₂ _
  have hv := ha.front.step hw j
  apply ha.cancel hw j <;> rw [← x.natural hw hv, ← x'.natural hw hv]
  · exact h₁ hv
  · exact h₂ hv

end Cone

end OAI.NumberTheory.Langlands.ED.Section
