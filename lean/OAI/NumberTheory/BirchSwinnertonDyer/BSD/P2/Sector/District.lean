module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Period
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Pins

/-!
# Sectors in a finite level

We sometimes use sequence spaces indexed by varying sets of places,
against *sector* tests: one test involves a fixed place at a fixed
level. Its representatives at higher levels are all extensions.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter

namespace BSD.P2.Sector

/-- "We can expand here": using a high enough level. -/
def Here : Sector → Level → Prop
  | .whole _, _ => True
  | .single E _, F => E ≤ F

lemma eventually_here (s : Sector) : ∀ᶠ F in atTop, s.Here F := by
  cases s
  · exact .of_forall (fun _ => trivial)
  · exact eventually_ge_atTop _

variable {F : Level}

/-- The district — the set of local places above a sector. -/
def district (s : Sector) (F : Level) : Finset (FPlace F) :=
  ((s.pole.finite_support_down F).preimage (f := Place.finite) (fun _ _ _ _ => Place.finite.inj)).toFinset


variable {s : Sector}

lemma mem_district {v : FPlace F} :
    v ∈ s.district F ↔ s.pole.down F (.finite v) ≠ 0 := by simp [district]

lemma Here.atLevel (hs : s.Here F) : s.pole.AtLevel F := by
  cases s with
  | whole => exact Pole.atLevel_atBase _ _
  | single E w =>
    have h : (single E w).pole.AtLevel E := Cell.atLevel _
    exact h.mono hs

lemma Here.gate (hs : s.Here F) (w : Place F) :
    s.pole.down F w ≠ 0 → s.pole.down F w = 1 ∧ ∃ v, w = .finite v := by
  cases s with
  | whole p =>
    rw [pole,Pole.down_atBase]
    split
    · cases w
      · exact fun _ => ⟨rfl,_,rfl⟩
      · contradiction
    · simp
  | single E u =>
    rw [((show (single E u).Here E from le_rfl).atLevel.down_of_le hs),pole,Pole.down_place]
    split
    · cases w
      · exact fun _ => ⟨rfl,_,rfl⟩
      · contradiction
    · simp

lemma Here.expand (hs : s.Here F) :
    s.pole = ∑ v ∈ s.district F, (Cell.place F (.finite v)).pole := by
  let q := ∑ v ∈ s.district F, (Cell.place F (.finite v)).pole
  have qp : q.IsPin := .sum fun _ _ => Cell.isPin_place _ _
  have ql : q.AtLevel F := .sum fun _ _ => Cell.atLevel _
  have p : s.pole.IsPin := by cases s <;> simp [pole]
  apply Pole.ext
  rintro (x | y)
  · rw [← hs.atLevel.down_res,← ql.down_res]
    generalize x.res F = w
    simp only [q,Pole.down_sum,Pole.down_place]
    cases w with
    | finite v =>
      classical
      simp only [Place.finite.injEq, Finset.sum_ite_eq]
      by_cases h : s.pole.down F (.finite v) = 0
      · simp [mem_district,h]
      · simp [mem_district,(hs.gate _ h).1]
    | infinite w =>
      have h := hs.gate (.infinite w)
      simpa using h
  · exact (p y).trans (qp y).symm

lemma Here.weight (hs : s.Here F) :
    ∑ v ∈ s.district F, F.mass (.finite v) = s.pole.width := by
  rw [hs.expand]
  simp

end BSD.P2.Sector

end OAI.NumberTheory.BirchSwinnertonDyer
