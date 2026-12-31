module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Tow
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Storm
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Mantle

/-! # Moving the storm -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel

open scoped Ac

open _root_.CategoryTheory LatticeModifications Emission Supply Diagonal Caravel PIT Filter Bench

variable {K : Ac.{0}} [Tensor K] {σ : SpoolData K} {S : Store.{0}}
  {s : Stage σ S} [QLinear s.D.C] [Wires.ExtensionKit.{0, 0}] [Serre.Available.{0}]
  {y : Yard s} {L : Lock y} {m : L.Officers}

omit [Serre.Available] in
private theorem passenger (bank : s.D.S.Bank y.region)
    {q : Sirocco} {P : K}
    {n : L.Line (L.hilum P) (L.hilum P)} (h : Stamp q P n)
    {X Y : L.Wire} (g : L.Line X Y) (f : L.Line (L.hilum P) Y) :
    ∃ (k : L.Line (L.hilum P) X) (a : L.Line (L.hilum P) (L.hilum P)),
      (n.after (k.after g)).Entwined (a.after (n.after f)) ∧
      Lock.ToothWins a g := by
  classical
  let A : L.Wire := L.hilum P
  let gate (i : L.I) :=
    s.D.R.stored.Supports (X := X.1 i) (Y := Y.1 i) y.region (g.1 i) ∧
    s.D.R.stored.Supports (X := A.1 i) (Y := Y.1 i) y.region (f.1 i) ∧
    s.D.R.stored.Supports (X := A.1 i) (Y := A.1 i) y.region (n.1 i) ∧
    s.D.W.Period (X := s.root P) (Y := s.root P) (n.1 i) (q.e (L.w i))
  have ev : ∀ᶠ i in L.U.f, gate i := g.2.and (f.2.and (n.2.and h))
  have he (i) : 0 ≤ q.e (L.w i) :=
    sub_nonneg.mpr (mul_le_of_le_one_left (L.w i).property.le q.small)
  choose! k a pack using fun i (b : gate i) =>
    tooth_inside s.D bank (he i) b.2.2.2 (L.w i) b.1 b.2.1 b.2.2.1
  exact ⟨⟨k, ev.mono fun i hi => (pack i hi).1⟩,
    ⟨a, ev.mono fun i hi => (pack i hi).2.1⟩,
    ev.mono fun i hi => (pack i hi).2.2.1, ev.mono fun i hi => (pack i hi).2.2.2⟩

variable {q : Sirocco} {P : K} {c : Pilot m} {u : (L.pier m).Rate}

/-- A storm after the link implies a storm here. -/
theorem Storm.follow (tow : Tow c)
    {X Y : L.Wire} (g : L.Line X Y)
    {Z : (L.pier m).C.Obj} {t : c.seat Y ⟶ Z}
    (h : Storm q P c u (c.drive g ≫ t)) : Storm q P c u t := by
  rcases h with h | ⟨n, hn, f, w⟩
  · exact .inl h
  refine .inr ⟨n, hn, f.after g, ?_⟩
  rwa [← tow.after, Category.assoc]

/-- Reeve through a link, when the chamber sees an iso. -/
theorem Storm.reeve (tow : Tow c)
    (hu : IsCharge (C := (L.pier m).C.triCat) u)
    {X Y : L.Wire} (g : L.Line X Y) (iso : IsIso (c.drive g))
    {Z : (L.pier m).C.Obj} {t : c.seat Y ⟶ Z}
    (h : Storm q P c u t) : Storm q P c u (c.drive g ≫ t) := by
  rcases h with h | ⟨n, hn, f, w⟩
  · exact .inl h
  obtain ⟨k, a, eq, wins⟩ := passenger tow.bank hn g f
  have hi := tow.wins a g wins iso
  have square := tow.entwine _ _ eq
  rw [← tow.after, ← tow.after, ← tow.after, ← tow.after] at square
  refine .inr ⟨n, hn, k, fun b hb => Eq.trans_le
    ((L.pier m).price.readIm_iso hu b (asIso (c.drive a)) (Iso.refl _) ?_) (w b hb)⟩
  rw [Iso.refl_hom, Category.comp_id, asIso_hom]
  simpa only [Category.assoc] using square =≫ t

theorem Storm.link (tow : Tow c)
    (hu : IsCharge (C := (L.pier m).C.triCat) u)
    {X Y : L.Wire} (g : L.Line X Y) (iso : IsIso (c.drive g))
    {Z : (L.pier m).C.Obj} (t : c.seat Y ⟶ Z) :
    Storm q P c u (c.drive g ≫ t) ↔ Storm q P c u t :=
  ⟨Storm.follow tow g, Storm.reeve tow hu g iso⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel
