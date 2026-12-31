module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello.Refill
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello.Broadcast

/-!
# Cokernels of tie transitions
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello


variable {E : Point} {X : Sys E.R Area} {D : Deck} {c : Run X D}
  {I J : Finset ℕ} {A B : Pack D} {S T : Stage D c.toll}
  {x : Verse X D I} {u v : ambient X I}

/-- A single tie. -/
structure Knot (S T : Stage D c.toll) (A : Pack D) : Prop extends S.One T A where
  tie : (S.seat A).Tie (T.seat A)

namespace Knot

variable (k : Knot S T A)
include k

lemma old : S.Full := Stage.full_of k.tie.full

lemma full : T.Full := k.old.mono k.le

lemma area (I) (B) : T.spot I B .all ≤ S.spot I B .all := by
  obtain rfl|ne := eq_or_ne B A
  · exact k.tie.bed
  · exact Seat.bed_mono (k.rest B ne).ge

lemma silent (s : Silent S x) : Silent T x :=
  (Silent.full k.full).mpr fun B =>
    zeroOn_down (k.area _ _) ((Silent.full k.old).mp s B)

lemma arrow {ij : I ⊆ J} {y} (h : Arrow S ij x y) : Arrow T ij x y :=
  h.down (k.area J)

end Knot

/-- Representative of the discrepancy along the new wall. -/
def Debt (T : Stage D c.toll) (A : Pack D) (x : Verse X D I)
    (u : ambient X I) : Prop :=
  Echo T x A (x A - u)

namespace Debt

lemma sub (h : Debt T A x u) {y} (g : Debt T A y v) : Debt T A (x-y) (u-v) := by
  rw [Debt,Pi.sub_apply,sub_sub_sub_comm]
  exact Echo.sub h g

lemma smul (h : Debt T A x u) (r : E.R) : Debt T A (r • x) (r • u) := by
  rw [Debt,Pi.smul_apply,← smul_sub]
  exact Echo.smul h r

lemma zero (h : Talk T x) : Debt T A x 0 := by rw [Debt,sub_zero]; exact h A

lemma silent (h : Debt T A x u) (fi : I ⊆ D.base)
    (s : Silent T x) : u ∈ c.mode T I A .wall := by
  have p := Echo.wall h fi (fun _ _ => s _)
  simpa using (c.mode T I A .wall).sub_mem (c.still_all (s A)) p

lemma diff (h : Debt T A x u) (h' : Debt T A x v) :
    u - v ∈ zeroOn X I (T.spot I A .wall) := by
  simpa using (Echo.iff h).mp h'

end Debt

namespace Knot

variable (k : Knot S T A)
include k

lemma debt (fi : I ⊆ D.base) (g : Talk S x) : ∃ u, Debt T A x u := by
  obtain ⟨w,h⟩ := (k.toOne.before g).echo fi
  exact ⟨x A - w, by rwa [Debt,sub_sub_cancel]⟩

lemma smaller (g : Talk S x) (h : Debt T A x u) :
    u ∈ c.mode S I A .wall := by
  refine c.of_sheet ?_
  simpa using ((Echo.earlier h (Stage.mono k.le A)).iff).mp (g A)

lemma zero_iff (g : Talk S x) (h : Debt T A x u) :
    u ∈ c.mode T I A .wall ↔ Talk T x := by
  rw [Run.mode,c.still_top (k.full _)]
  constructor
  · intro e B
    obtain rfl|ne := eq_or_ne B A
    · exact (Echo.iff h).mpr (by simpa using e)
    exact k.toOne.echo_else ne g
  · intro g'
    simpa using h.diff (Debt.zero g')

lemma surj (fi : I ⊆ D.base)
    (hu : u ∈ c.mode S I A .wall) :
    ∃ x, Talk S x ∧ Debt T A x u := by
  rw [Run.mode,c.still_top (k.old _)] at hu
  obtain ⟨x,g,p,e⟩ := start_talk fi hu
  exact ⟨x,g,fun B lt => by simp [e,p B lt]⟩

variable {ij : I ⊆ J} {y : Verse X D J}

lemma outside (a : Arrow S ij x y) (fj : J ⊆ D.base)
    (ai : A.U ⊆ I) (h : Debt T A x u) :
    Debt T A y (rp X ij u) := by
  have e := (k.arrow a).echo_out fj ai h
  refine e.iff.mpr ?_
  rw [map_sub,sub_sub_sub_cancel_right]
  exact zeroOn_down Seat.bed_all ((k.arrow a A).outside ai)

lemma packed (g : Talk S x) (a : Arrow S ij x y)
    (fj : J ⊆ D.base) (ni : I.Nonempty) (n : ¬ A.U ⊆ I) :
    Debt T A y 0 := by
  rw [Debt,sub_zero]
  exact (k.arrow a).echo_in fj ni n (k.toOne.before g)

end Knot

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello
