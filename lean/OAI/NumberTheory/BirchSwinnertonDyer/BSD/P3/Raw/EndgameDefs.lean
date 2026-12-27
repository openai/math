module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Atlas.Compact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.RangeDefs


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw
open _root_.CategoryTheory CategoryTheory Limits Common _root_.HomologicalComplex HomologicalComplex Formal

abbrev shortRange (J : Finset ℝ) : ℤ := min 2 ((J.card : ℤ) - 1)

namespace Atlas

variable {K : Type} [Field K] [NumberField K] [Places K] {S : Finset Nat.Primes}
    {C : P4.Context}

/-- Compact-support comparison in the full range; global and local low
degree comparison (H⁰,H¹ iso/H² mono on ≥3 axes). -/
structure FComparison (A : Atlas K S) (D : Sheet C) (J : Finset ℝ) : Prop where
  compact (N : FRep (GalS K S)) : Admissible S N.obj →
    Attains J.card (A.alphaC .f D J N)
  mero (N : FRep (GalS K S)) : Admissible S N.obj →
    Attains (shortRange J) (A.meroAlphaC .f D J N)
  any (w : Place K) (M) :
    Attains (shortRange J) (A.anyAlphaC .f D J w M)

/-- Sharpness of the compact comparison range. -/
def FSharp (A : Atlas K S) (D : Sheet C) (J : Finset ℝ) : Prop :=
  ∀ N : FRep (GalS K S), Admissible S N.obj → Nontrivial N.obj →
    ¬ Epi (A.alphaC .f D J N J.card)

open HomologicalComplex

variable {A : Atlas K S} {D : Sheet C} {J : Finset ℝ}

/-- Dial-change version for local comparison. -/
lemma attains_laurent_iffF (A : Atlas K S) (D : Sheet C) (J N w n) :
    Attains n (A.laurentAlphaC .f D J N w) ↔
      Attains n (A.anyAlphaC .f D J w (N.res (GalS.loc S A.ref w))) := by
  rw [← funext (A.laurentAlpha_toAnyC .f D J N w)]
  exact ⟨fun h => h.comp (.of_isIso (fun _ _ => inferInstance)),
    Attains.of_comp (fun _ _ => inferInstance)⟩

namespace FComparison

lemma laurent (h : A.FComparison D J) (N : FRep (GalS K S)) (w) :
    Attains (shortRange J) (A.laurentAlphaC .f D J N w) :=
  (A.attains_laurent_iffF ..).mpr (h.any ..)

lemma places (h : A.FComparison D J) (N : FRep (GalS K S)) :
    Attains (shortRange J) (A.placesAlphaC .f D J N) :=
  ⟨fun i l => (A.isIso_placesAlpha_iff_laurentC .f ..).mpr (fun w => (h.laurent N w.val).iso i l),
    fun i l => (A.mono_placesAlpha_iff_laurentC .f ..).mpr (fun w => (h.laurent N w.val).mono i l)⟩

lemma compact_eval (h : A.FComparison D J) (N : FRep (GalS K S)) (hn : Admissible S N.obj) :
    Attains J.card (fun i => homologyMap (A.evalC .f D J N) i) :=
  ⟨fun i l => (A.isIso_alpha_iffC .f ..).mp ((h.compact N hn).iso i l),
    fun i l => (A.mono_alpha_iffC .f ..).mp ((h.compact N hn).mono i l)⟩

lemma mero_eval (h : A.FComparison D J) (N : FRep (GalS K S)) (hn : Admissible S N.obj) :
    Attains (shortRange J) (fun i => homologyMap (A.meroEvalC .f D J N) i) :=
  ⟨fun i l => (A.isIso_meroAlpha_iffC .f ..).mp ((h.mero N hn).iso i l),
    fun i l => (A.mono_meroAlpha_iffC .f ..).mp ((h.mero N hn).mono i l)⟩

lemma any_eval (h : A.FComparison D J) (w M) :
    Attains (shortRange J) (fun i => homologyMap (A.anyEvalC .f D J w M) i) :=
  ⟨fun i l => (A.isIso_anyAlpha_iffC .f ..).mp ((h.any w M).iso i l),
    fun i l => (A.mono_anyAlpha_iffC .f ..).mp ((h.any w M).mono i l)⟩

lemma laurent_eval (h : A.FComparison D J) (N w) :
    Attains (shortRange J) (fun i => homologyMap (A.laurentEvalC .f D J N w) i) :=
  ⟨fun i l => (A.isIso_laurentAlpha_iffC .f ..).mp ((h.laurent N w).iso i l),
    fun i l => (A.mono_laurentAlpha_iffC .f ..).mp ((h.laurent N w).mono i l)⟩

lemma places_eval (h : A.FComparison D J) (N) :
    Attains (shortRange J) (fun i => homologyMap (A.placesEvalC .f D J N) i) :=
  ⟨fun i l => (A.isIso_placesAlpha_iffC .f ..).mp ((h.places N).iso i l),
    fun i l => (A.mono_placesAlpha_iffC .f ..).mp ((h.places N).mono i l)⟩

end FComparison

/-- Infinitesimal vanishing hypothesis (for arbitrary local coefficients). -/
def KVanishing (A : Atlas K S) (D : Sheet C) : Prop :=
  ∀ (J : Finset ℝ), ↑J ⊆ C.model.axes → J.Nonempty → ∀ w M (i : ℤ),
    i < (J.card : ℤ)-1 → IsZero ((A.anyC .k D J w M).homology i)

end Atlas

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw
