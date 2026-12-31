module

public import OAI.NumberTheory.Langlands.PlacesRestrict

/-!
# The set of places above a finite set of places
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FinPlace

variable {F K L : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Field L] [NumberField L]
    (f : F →+* K)

open scoped Classical in
/-- The places over T. -/
def above (T : Finset (FinPlace F)) : Finset (FinPlace K) :=
  T.biUnion (fun v => v.over f)

@[simp] lemma mem_above {T} {w : FinPlace K} : w ∈ above f T ↔ w.restrict f ∈ T := by
  simp [above]

lemma above_mono : Monotone (above f) :=
  fun _ _ h _ hw => (mem_above f).2 (h ((mem_above f).1 hw))

@[simp] lemma above_empty : above f ∅ = ∅ := by ext; simp

@[simp] lemma above_singleton (v) : above f {v} = v.over f := by ext; simp

@[simp] lemma above_id (T) : above (RingHom.id F) T = T := by ext; simp [restrict_id]

lemma above_comp (g : K →+* L) (T) :
    above (g.comp f) T = above g (above f T) := by ext; simp [restrict_comp]

end OAI.NumberTheory.Langlands.FinPlace
