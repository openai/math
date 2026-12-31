module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Recipe
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Separation
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Book
import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.BoxSupport

/-! # Pockets: countable rectangle supporting low-arrow recipes -/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RC

open CategoryTheory.Langlands

open scoped Ac
open BoxAc Filter

variable {N M : Ac.{0}}

/-- A countable rectangle and chosen battery. -/
structure Pocket (N M : Ac.{0}) where
  wires : Book N
  book : Book M
  h : book.ac

namespace Pocket

abbrev J (p : Pocket N M) := p.book.ac

variable {U V : N} {A : Ac.{0}}

/-- Shadow recipe, on the battery. -/
structure Card (p : Pocket N M) (U V : N) where
  hereU : p.wires.Here U
  hereV : p.wires.Here V
  recipe : Recipe (box p.wires.ac p.J ⟨U,hereU⟩ p.h) (box p.wires.ac p.J ⟨V,hereV⟩ p.h)

@[expose] def Card.Takes {p : Pocket N M} (c : p.Card U V)
    [Abel A] [Measured A] [Tensor A]
    (w : AF N A) (χ : AF p.J A)
    (g : Mor (w U ⊗ₒ χ p.h) (w V ⊗ₒ χ p.h)) : Prop :=
  c.recipe.Takes (rect (p.wires.incl.seq w) χ) g

abbrev battery (p : Pocket N M) := p.book.incl p.h

variable [Abel M] [Measured M] [Tensor M]

@[expose] def Card.Reads {p : Pocket N M} (c : p.Card U V) (m : AF N M)
    (g : Mor (m U) (m V)) : Prop :=
  c.Takes m p.book.incl (g ⊗ₐ aid p.battery)

variable [TensorMeasured M]

private theorem has_card (m : AF N M) (g : Mor (m U) (m V)) (p : Pocket N M)
    (hu : p.wires.Here U) (hv : p.wires.Here V)
    (h : (rect (p.wires.incl.seq m) p.book.incl).Approximable
      (X := box p.wires.ac p.J ⟨bip U V,p.wires.sum hu hv⟩ p.h)
      ((tRight p.battery).sub (m.graphSb g))) :
    ∃ c : p.Card U V, c.Reads m g := by
  let X : p.wires.ac := ⟨U,hu⟩
  let Y : p.wires.ac := ⟨V,hv⟩
  let w := p.wires.incl.seq m
  let i := (box p.wires.ac p.J).right p.h
  let F := rect w p.book.incl
  let t := tRight p.battery
  let f : Mor (w X) (w Y) := g
  have a : F.Approximable (F.graphSb (X := i X) (Y := i Y) (t.map f)) := by
    apply (F.graph_approx_seq_iff i (X := X) (Y := Y) (t.map f)).mp
    have e : t.sub (w.graphSb f) = (i.seq F).graphSb (X := X) (Y := Y) (t.map f) := by
      have e := AF.transport_graphSb (tRight_scales p.battery).exact
        (AI.refl (w.seq t)) (f := f) (g := t.map f) (by simp [t])
      change (aid _).push (t.sub (w.graphSb f)) = _ at e
      rw [Mor.aid_push] at e
      exact e
    rw [← e]
    exact h
  obtain ⟨r,k⟩ := Recipe.exists_recipe a
  exact ⟨⟨hu,hv,r⟩,k⟩


end Pocket

variable [Tensor N] [Tensor M] [Abel N] [Measured N] [Abel M] [Measured M] [TensorMeasured M]
  {R : _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith} [R.NeutralTensor] {m : TFun N M} {c : Corner R m}

private theorem cards (s : OldSat c) (pack : Pack M)
    {U V : N} (g : Mor (m U) (m V)) :
    ∀ᶠ B in batteryFilter (len M), ∀ᶠ n : Book N in Book.filter N,
      ∀ᶠ j : Book M in Book.filter M, ∀ hb : j.Here B,
        ∃ a : (⟨n,j,⟨B,hb⟩⟩ : Pocket N M).Card U V, a.Reads m.toAF g := by
  filter_upwards [s.sep pack (m.graphSb g)] with B h
  filter_upwards [
    Book.here U, Book.here V,
    box_support ((tensorBi M).pre m.toAF (AF.id M))
      (X := bip U V) (Y := B) _ h] with n hu hv hab
  filter_upwards [hab] with j hab
  intro hb
  exact Pocket.has_card m.toAF g ⟨n,j,⟨B,hb⟩⟩ hu hv (hab (n.sum hu hv) hb)

theorem OldSat.pocket (s : OldSat c) (pack : Pack M)
    {U V Z W : N} (g : Mor (m U) (m V)) (e : Mor (m Z) (m W)) :
    ∃ (p : Pocket N M) (a : p.Card U V) (b : p.Card Z W),
      len M p.battery = 1 ∧ a.Reads m.toAF g ∧ b.Reads m.toAF e := by
  have : (batteryFilter (len M)).NeBot := batteryFilter.neBot (by simp) len_tObj

  obtain ⟨B,hB,h,k⟩ :=
    ((batteryFilter.mass (len M)).and ((cards s pack g).and (cards s pack e))).exists
  obtain ⟨n,h,k⟩ := (h.and k).exists
  obtain ⟨j,hb,h,k⟩ := ((Book.here B).and (h.and k)).exists
  obtain ⟨a,h⟩ := h hb
  obtain ⟨b,k⟩ := k hb
  exact ⟨_,a,b,hB,h,k⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.RC
