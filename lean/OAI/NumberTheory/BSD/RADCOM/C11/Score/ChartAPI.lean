module

public import OAI.NumberTheory.BSD.RADCOM.C11.Score.Defs
public import OAI.NumberTheory.BSD.RADCOM.C11.Score.Column
public import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Shapes

/-!
# Scores and chart shapes

Transport scores by isomorphisms; to event pieces; direct sums.
-/

public section

open MeasureTheory OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.RADCOM.Label.Scored

class ChartAPI : Prop where
  corr {C : Sheet} [C.Ab] [C.Length] [C.Complete] {S T : Shell C}
      {c : Chart S ℝ} {c' : Chart T ℝ} {A : S.F} {B : T.F} {X Y : C.Ob}
      {α : Type} [MeasurableSpace α] [Nonempty α]
      {L : Label X.End α} {M : Label Y.End α} {s} {f} :
    L.Scored (c.D A) s → c.Law → c'.Law → c.Corr c' A B f →
    L.Intertwines M f → M.Scored (c'.D B) s
  event {C : Sheet} [C.Ab] [C.Length] [C.Complete] {S : Shell C}
      {c : Chart S ℝ} {A B : S.F} {X Y : C.Ob}
      {α : Type} [MeasurableSpace α] [Nonempty α]
      {L : Label X.End α} {M : Label Y.End α} {s} {f : C.Arr} {E} :
    L.Scored (c.D A) s → c.Law → c.Tight B A f → f.Mono → f.im = L.cut E →
    M.Intertwines L f → M.Scored (c.D B) s
  sub {C : Sheet} [C.Ab] [C.Length] [C.Complete] {S : Shell C} {q : S.Shapes}
      {c : Chart S ℝ} {A : S.F} {X : C.Ob}
      {α : Type} [MeasurableSpace α] [Nonempty α]
      {L : Label X.End α} {s} :
    L.Scored (c.D A) s → c.Law → c.Full q → S.η A = X → ∀ E,
    (L.sub (L.cut E)).Scored (c.D (q.sub A (L.cut E))) s
  stack {C : Sheet} [C.Ab] [C.Length] [C.Complete] {S : Shell C}
      {c : Chart S ℝ} {ι : Type} [Finite ι] {t : C.Stack ι}
      {A : ι → S.F} {B : S.F}
      {α : Type} [MeasurableSpace α] [Nonempty α]
      {L : ∀ i, Label (t.part i).End α} {s} :
    c.Law → c.Stable t A B → Measurable s → (∀ i, (L i).Scored (c.D (A i)) s) →
    (t.label L).Scored (c.D B) s

export ChartAPI (corr event sub stack)

end OAI.NumberTheory.BSD.RADCOM.Label.Scored
