module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.NarrowProof
public import OAI.NumberTheory.Langlands.PlacesRestrict

/-!
# Using the same reading (and costs) over larger fields
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open _root_.NumberField

lemma pairActive_iff {F K : GField} (f : F →+* K) {ι : Type} (y : ι → 𝓞 F) :
    PairActive (fun i => RingOfIntegers.mapRingHom f (y i)) ↔ PairActive y := by
  constructor
  · intro h v
    obtain ⟨w,rfl⟩ := FinPlace.restrict_surjective f v
    simpa only [FinPlace.mem_restrict, map_sub] using h w
  · intro h w
    simpa only [FinPlace.mem_restrict, map_sub] using h (w.restrict f)

namespace Reading

variable (r : Reading) {K : GField} (inc : r.F ≤ K)

abbrev enlarge : Reading :=
  { r with
    F := K
    y := fun i => RingOfIntegers.mapRingHom (GField.incl inc) (r.y i)
    active := (pairActive_iff (GField.incl inc) r.y).mpr r.active }

lemma enlarge_y (i) :
    ((r.enlarge inc).y i : (r.enlarge inc).F) = GField.incl inc (r.y i) := rfl

/-- Budget and hence narrow formulas over a larger field bound costs of the
same reading. No need to pass to a new flag: keep reading over smaller field
throughout. -/
lemma budget_enlarge : (r.enlarge inc).budget ⊆ r.budget := by
  rintro _ ⟨g,rfl⟩
  have inc' := inc.trans g.inc
  have eq x : GField.incl inc' (r.y x) = GField.incl g.inc ((r.enlarge inc).y x) := by
    rw [enlarge_y]
    apply g.K.emb.injective
    rw [GField.emb_incl,GField.emb_incl,GField.emb_incl]

  let g' : Gauge r :=
    { g with
      inc := inc'
      disk := by
        intro σ x z
        rw [eq]
        apply g.disk }
  exact ⟨g',rfl⟩

end Reading

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
