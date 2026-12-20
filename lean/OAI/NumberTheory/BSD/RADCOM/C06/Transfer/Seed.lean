module
public import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.State
public import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Machine

/-!
# State compactness and seeding: statements
-/

@[expose] public section

namespace OAI.NumberTheory.BSD.RADCOM.C06.Transfer

open Sheet Filter

/-- The list of cash coordinates covers the controls. -/
def Controls.Covered {E : Curve} {Q : PP.Shape}
    (C : Controls E) (c : ℕ → CashIdx E Q) : Prop :=
  ∀ ⦃s r⦄ (h : r ∈ C.tests s), CashIdx.price s r (C.valid h) ∈ Set.range c

/-- Compactness of the attainable cash set in the sense required by
`Optimization`, not topological compactness. -/
class CashCompact [UPTheory] : Prop where
  compact
    {W : Coh} [W.Coords]
    {P : GoodSet} [W.RRegular P] {E : Curve}
    (M : Meter W)
    {C : Controls E} {c : ℕ → CashIdx E M.Q} :
    Facility W P C → C.Covered c →
    Optimization.Compact c (attainable W P E M)

/-- Seed a fully symmetric state with the required price bounds. -/
class Seed [UPTheory] : Prop where
  start
    {W : Coh} [W.Coords] [W.Scaled]
    {P : GoodSet} [W.RRegular P] {E : Curve}
    {C : Controls E} {K : ℝ}
    {q : PacketRF W P E} :
    Facility W P C →
    (∀ s, let w := q.shift (-HMat.diagId s); w.Full s 1 K ∧ w.Triangle s) →
    ∃ d : State W P E, d.Valid 1 ∧ ∀ s, (d.window s).Full s 1 K

namespace Controls

variable {E : Curve}

theorem exists_covered (C : Controls E) (Q : PP.Shape) :
    ∃ c : ℕ → CashIdx E Q, C.Covered c := by
  let f (s) (r : C.tests s) : CashIdx E Q := .price s r (C.valid r.property)
  let S := insert CashIdx.dummy (⋃ s, Set.range (f s))
  have count : S.Countable := by
    apply Set.Countable.insert
    refine Set.countable_iUnion fun s => ?_
    have := (C.countable s).to_subtype
    exact Set.countable_range _
  obtain ⟨c,e⟩ := count.exists_eq_range (Set.insert_nonempty ..)
  refine ⟨c, ?_⟩
  intro s r hr
  rw [← e]
  exact Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨s, ⟨⟨r,hr⟩,rfl⟩⟩)

theorem Covered.bdd {ι : Type} {U : Ultrafilter ι} {Q : PP.Shape}
    {C : Controls E} {c : ℕ → CashIdx E Q} (h : C.Covered c)
    {x : ι → Cash E Q} (hb : ∀ n, ∃ t, ∀ᶠ i in U, x i (c n) ≤ t)
    {s r} (hr : r ∈ C.tests s) :
    ∃ t, ∀ᶠ i in U, x i (.price s r (C.valid hr)) ≤ t := by
  obtain ⟨n,e⟩ := h hr
  rw [← e]
  exact hb n

end Controls

end OAI.NumberTheory.BSD.RADCOM.C06.Transfer
