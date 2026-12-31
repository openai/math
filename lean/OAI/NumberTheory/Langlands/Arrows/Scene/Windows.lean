module

public import OAI.NumberTheory.Langlands.Arrows.Scene.Lens
public import OAI.NumberTheory.Langlands.Arrows.Scene.Fractions
public import OAI.NumberTheory.Langlands.Win.Clock.WinClock
public import OAI.NumberTheory.Langlands.AF.SubquotDense

/-!
# Local window realization

`S.Windows` (near the end of the file) is the main API. One abelian
category `D` realizes *all* windows as in P7 wave-entropy EN4; shifts
between windows come from exact functors.

Internally we realize all fractions at once (`Display`). We use this
information when lifting exact functors.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Arrows.Scene

open scoped Ac

variable {C : Ac.{0}} (S : Scene C)

/-- Core data for window realization. -/
structure WindowData where
  /-- Realizing category. -/
  D : Ac.{0}
  [abel : Abel D]
  [measured : Measured D]
  [complete : LengthComplete D]
  /-- Coherent representation of all windows by persistence. -/
  win : AF C (Win D)
  lens (a b : ℝ) : S.Lens (win.seq (Win.eval D a b)) a (max a b)

attribute [instance] WindowData.abel WindowData.measured WindowData.complete

/-! ## Internal construction -/

/-- Realization of all fractions. -/
structure Display where
  D : Ac.{0}
  [abel : Abel D]
  [measured : Measured D]
  [complete : LengthComplete D]
  F : AF S.spans D
  dense : F.SubquotDense
  read {X} : Sb (F X) → S.P (S.base X)
  range_read (X) : Set.range (read (X := X)) = Set.Icc (S.lo X) (S.hi X)
  test {X Y} (f : Mor X Y) (u v) :
    (F.map f).push u ≤ v ↔ S.arrow.arr (read u) (S.base.map f) (read v)
  len_sb {X} (u : Sb (F X)) : (len D).sb u = rk (read u) - rk (S.lo X)

attribute [instance] Display.abel Display.measured Display.complete

/-- Window as span. -/
@[instance_reducible] def winSpan (X : C) (a b : ℝ) : S.spans :=
  S.span (S.anchor X a) (S.anchor X (max a b)) (S.anchor_mono _ (le_max_left ..))
    ⟨_, _, le_rfl, le_rfl⟩

def winSpanMor {X Y : C} (f : Mor X Y) (a b : ℝ) :
    Mor (S.winSpan X a b) (S.winSpan Y a b) :=
  S.spanMor f (S.arr_anchor f a) (S.arr_anchor f _)

@[simp] theorem base_winSpanMor {X Y : C} (f : Mor X Y) (a b : ℝ) :
    S.base.map (S.winSpanMor f a b) = f := rfl

def winSpanCh (X : C) (a b c d : ℝ) : Mor (S.winSpan X a b) (S.winSpan X c d) :=
  if h : a ≤ c ∧ b ≤ d then
    S.spanMor (aid X)
      (S.arrow.arr_id.mpr (S.anchor_mono X h.1))
      (S.arrow.arr_id.mpr (S.anchor_mono X (max_le_max h.1 h.2)))
  else 0

theorem base_winSpanCh (X : C) {a b c d : ℝ} (h : a ≤ c) (k : b ≤ d) :
    S.base.map (S.winSpanCh X a b c d) = aid X := by
  rw [winSpanCh, dite_eq_left (And.intro h k)]
  rfl

/-- Window in spans. -/
@[instance_reducible] def spanWin (X : C) : Win S.spans :=
  Win.mk (S.winSpan X) (S.winSpanCh X)
    (fun _ _ => S.base_injective (by rw [AF.map_aid]; exact S.base_winSpanCh _ le_rfl le_rfl))
    (fun h₁ h₂ h₃ h₄ => S.base_injective (by
      rw [AF.map_seq, S.base_winSpanCh X h₁ h₂, S.base_winSpanCh X h₃ h₄,
        S.base_winSpanCh X (h₁.trans h₃) (h₂.trans h₄)]
      exact Mor.aid_seq (aid X)))

/-- Window functor in spans. -/
@[instance_reducible] def spanWindows : AF C (Win S.spans) where
  obj := S.spanWin
  map {X Y} f := Win.mkMor (S.winSpanMor f) (fun h₁ h₂ => S.base_injective (by
    change S.base.map (S.winSpanCh X .. ≫ₐ _) = S.base.map (_ ≫ₐ S.winSpanCh Y ..)
    rw [AF.map_seq, AF.map_seq, S.base_winSpanCh X h₁ h₂, S.base_winSpanCh Y h₁ h₂,
      S.base_winSpanMor, S.base_winSpanMor]
    exact (Mor.aid_seq f).trans (Mor.seq_aid f).symm))
  map_aid _ := Mor.seg_ext fun _ _ => S.base_injective rfl
  map_seq _ _ := Mor.seg_ext fun _ _ => S.base_injective rfl
  map_add _ _ := Mor.seg_ext fun _ _ => S.base_injective rfl

variable {S}

@[instance_reducible] def Display.win (T : S.Display) : AF C (Win T.D) :=
  S.spanWindows.seq (Win.map T.F)

/-- Backed by a display, with the lens reading from its reader. -/
def WindowData.Backed (W : S.WindowData) : Prop :=
  ∃ (T : S.Display)
    (l : ∀ a b, S.Lens (T.win.seq (Win.eval T.D a b)) a (max a b)),
    (∀ a b (X : C) (u : Sb (T.F (S.winSpan X a b))),
      (l a b).read (X := X) u = T.read u) ∧
    W = { D := T.D, win := T.win, lens := l }

/-! ## Main interface -/

variable (S)

/-- Window realization including shifts. -/
structure Windows extends S.WindowData where
  dense (Y : D) : ∃ X a b, a ≤ b ∧
    ∃ (Z : D) (i : Mor Z (win X a b)) (p : Mor Z Y), i.Monic ∧ p.Epic
  law (X) : Win.Law (win X) (BT.mass (S.P X))
  range_read (a b X) :
    Set.range ((lens a b).read (X := X)) = Set.Icc (S.anchor X a) (S.anchor X (max a b))
  read_push {X} {a b c d : ℝ} (h : a ≤ c) (k : b ≤ d) (u : Sb (win X a b)) :
    (lens c d).read (X := X) (((win X).ch a b c d).push u) =
      (lens a b).read (X := X) u ⊔ S.anchor X c
  read_pull {X} {a b c d : ℝ} (h : a ≤ c) (k : b ≤ d) (u : Sb (win X c d)) :
    (lens a b).read (X := X) (((win X).ch a b c d).pull u) =
      (lens c d).read (X := X) u ⊓ S.anchor X (max a b)

  clock (X) : Win.Clock (win X)
  read_move {X} (s : ℝ) {a b} (u : Sb (win X a b)) :
    (lens (a+s) (b+s)).read (X := X) ((clock X).move s u) =
      shift ((lens a b).read (X := X) u) s
  shift (s : ℝ) : AF D D
  shift_exact (s) : (shift s).Exact
  len_shift (s X) : len D (shift s X) = len D X
  iso (s : ℝ) : AI (win.seq (Win.map (shift s))) (win.seq (Win.shift D s))
  move_eq (X) (s : ℝ) {a b} (u : Sb (win X a b)) :
    (clock X).move s u = (((iso s).app X).hom.seg a b).push ((shift s).sub u)

  backed : toWindowData.Backed

/-- Window realization theorem. -/
class WindowTheorem : Prop where
  realize {C : Ac.{0}} (S : Scene C) : Nonempty S.Windows

/-- A fixed realization per scene. -/
def windows [WindowTheorem] : S.Windows :=
  Classical.choice (WindowTheorem.realize S)

end OAI.NumberTheory.Langlands.Arrows.Scene
