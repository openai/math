module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Press.Album
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Press.Staff.Local

/-!
# Reflection of local calculations

Given an album realizing staff formulas, we can read the unit
identification and implement moves locally in the realized category.
These facts are useful in constructing invariant readings and comparing
translated price clocks.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Press

open Filter
open scoped Ac

open CategoryTheory DG Stock

variable {K : Ac} [Tensor K] {S : Store} {W : Stock K S}
  {L : Type} [Preorder L] {D : Type} [SmallCategory D] [Preadditive D]
  {C : Canvas W L D}
  {Y : Type} {P : Plate K Y} {p : Print W P L}
  {s : Staff W P} {c : P.Chain} {r : P.graph.Rep D}

theorem Frame.id (a : Frame C p r) (hc : C.Certain r)
    (hs : s.Clear p) (u) :
    r.map (s.emit u.y (aid (W.F u.X))) = 𝟙 (r.obj u) :=
  (a.acts hc hs).id u.y u.X

/-- Local implementation of moves in the realization category. -/
def Staff.Inner (s : Staff W P) (r : P.graph.Rep D) : Prop :=
  ∀ m, ∃ k : S.Region → ∀ u, r.obj u ≅ r.obj u,
    ∀ ⦃u v⦄ (e : P.edge u v), ∀ᶠ d in S.tails,
      r.map e ≫ (k d v).hom = (k d u).hom ≫ r.map (s.move m e)

theorem Frame.inner [DirectedStore S] [Countable L] (a : Frame C p r)
    (hc : C.Certain r) (hs : s.Clear p) : s.Inner r := by
  intro m
  obtain ⟨k, iso, sq⟩ := hs.implementation m
  have i (d u) : IsIso (r.map (k d u)) := (a.edge _).iso (iso d u) (hc.reflects ..)
  refine ⟨fun d u => asIso (r.map (k d u)), ?_⟩
  intro u v e
  filter_upwards [sq e] with d hd
  exact (((a.edge _).comp (a.edge _)).congr hd).eq ((a.edge _).comp (a.edge _)) (hc.checks ..)

/-- Pair on the left with a fixed auxiliary. -/
abbrev Staff.pairWith (s : Staff W P) (c : P.Chain) (q : Tandem S) (A : K) :
    P.graph.Map P.graph :=
  ⟨Cell.lay A, fun e => s.send c q (aid (W.F A)) e⟩

theorem Frame.unit (a : Frame C p r) (hc : C.Certain r)
    (hs : s.Clear p) (ch : c.Clear p) (q : Tandem S) :
    Nonempty (r.pre (s.pairWith c q (tUnit K)) ≅ r.pre (s.rename q.r)) := by
  have i (u) : IsIso (r.map (s.drop u)) := (a.edge _).iso (hs.drop_isIso u) (hc.reflects ..)
  refine ⟨Graph.Rep.isoMk (fun u => asIso (r.map (s.drop u))) ?_⟩
  intro u v e
  exact (((a.edge _).comp (a.edge _)).congr (hs.drop_send ch q e)).eq
    ((a.edge _).comp (a.edge _)) (hc.checks ..)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Press
