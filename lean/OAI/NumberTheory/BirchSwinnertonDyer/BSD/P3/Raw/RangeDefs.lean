module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Compact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Parameters

/-!
# Comparison targets

Interface for the finite comparison and the output of its stable rational
part. Indexing all degrees (including vacuous negative degrees).

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw

open Common _root_.CategoryTheory CategoryTheory Limits

section

variable {C : Type*} [Category* C] {X Y Z : ℤ → C}

/-- Isomorphisms through degree n−1 and monomorphism in degree n. -/
structure Attains (n : ℤ) (f : ∀ i, X i ⟶ Y i) : Prop where
  iso : ∀ i < n, IsIso (f i)
  mono : ∀ i ≤ n, Mono (f i)

namespace Attains

variable {n m : ℤ} {f : ∀ i, X i ⟶ Y i} {g : ∀ i, Y i ⟶ Z i}

lemma mk' (hi : ∀ i < n, IsIso (f i)) (hm : Mono (f n)) : Attains n f :=
  ⟨hi, fun i h => h.eq_or_lt.elim (fun e => e.symm ▸ hm) fun l => by
    have := hi _ l; infer_instance⟩

lemma of_isIso (h : ∀ i ≤ n, IsIso (f i)) : Attains n f :=
  ⟨fun i l => h i l.le, fun i l => by have := h i l; infer_instance⟩

lemma lower (h : Attains n f) (l : m ≤ n) : Attains m f :=
  ⟨fun _ e => h.iso _ (e.trans_le l), fun _ e => h.mono _ (e.trans l)⟩

lemma comp (h : Attains n f) (k : Attains n g) : Attains n (fun i => f i ≫ g i) :=
  ⟨fun i l => by have := h.iso i l; have := k.iso i l; infer_instance,
   fun i l => by have := h.mono i l; have := k.mono i l; infer_instance⟩

lemma of_comp (k : ∀ i < n, IsIso (g i))
    (h : Attains n (fun i => f i ≫ g i)) : Attains n f :=
  ⟨fun i l => by have := k i l; exact (isIso_comp_right_iff ..).mp (h.iso i l),
   fun i l => by have := h.mono i l; exact mono_of_mono (f i) (g i)⟩

end Attains
end

abbrev localRange (J : Finset ℝ) : ℤ := min 2 ((J.card : ℤ) - 1)

namespace Atlas

variable {K : Type} [Field K] [NumberField K] [Places K] {S : Finset Nat.Primes}
    {C : P4.Context}

/-- Compact-support comparison in the full range; global and local low
degree comparison; prime-to-residue local comparison. -/
structure Comparison (A : Atlas K S) (D : Sheet C) (J : Finset ℝ) : Prop where
  compact (N : FRep (GalS K S)) : Admissible S N.obj →
    Attains J.card (A.alpha D J N)
  mero (N : FRep (GalS K S)) : Admissible S N.obj →
    Attains (localRange J) (A.meroAlpha D J N)
  any (w : Place K) (M) :
    Attains (localRange J) (A.anyAlpha D J w M)
  coprime (v : FPlace K) (M : FRep (GalAbs (Place.finite v).Completion)) :
    Nat.Coprime (Nat.card M.obj) v.p → Attains ((J.card : ℤ)-1) (A.anyAlpha D J (.finite v) M)

/-- Sharpness of the compact comparison range. -/
def Sharp (A : Atlas K S) (D : Sheet C) (J : Finset ℝ) : Prop :=
  ∀ N : FRep (GalS K S), Admissible S N.obj → Nontrivial N.obj →
    ¬ Epi (A.alpha D J N J.card)

open _root_.HomologicalComplex HomologicalComplex

variable {A : Atlas K S} {D : Sheet C} {J : Finset ℝ}

/-- Dial-change version for local comparison. -/
lemma attains_laurent_iff (A : Atlas K S) (D : Sheet C) (J N w n) :
    Attains n (A.laurentAlpha D J N w) ↔
      Attains n (A.anyAlpha D J w (N.res (GalS.loc S A.ref w))) := by
  rw [← funext (A.laurentAlpha_toAny D J N w)]
  exact ⟨fun h => h.comp (.of_isIso (fun _ _ => inferInstance)),
    Attains.of_comp (fun _ _ => inferInstance)⟩

namespace Comparison

lemma laurent (h : A.Comparison D J) (N : FRep (GalS K S)) (w) :
    Attains (localRange J) (A.laurentAlpha D J N w) :=
  (A.attains_laurent_iff ..).mpr (h.any ..)

lemma laurent_coprime (h : A.Comparison D J) (N : FRep (GalS K S)) (v : FPlace K)
    (hc : Nat.Coprime (Nat.card N.obj) v.p) :
    Attains ((J.card : ℤ)-1) (A.laurentAlpha D J N (.finite v)) :=
  (A.attains_laurent_iff ..).mpr (h.coprime _ _ hc)

lemma places (h : A.Comparison D J) (N : FRep (GalS K S)) :
    Attains (localRange J) (A.placesAlpha D J N) :=
  ⟨fun i l => (A.isIso_placesAlpha_iff_laurent ..).mpr (fun w => (h.laurent N w.val).iso i l),
    fun i l => (A.mono_placesAlpha_iff_laurent ..).mpr (fun w => (h.laurent N w.val).mono i l)⟩

lemma compact_eval (h : A.Comparison D J) (N : FRep (GalS K S)) (hn : Admissible S N.obj) :
    Attains J.card (fun i => homologyMap (A.eval D J N) i) :=
  ⟨fun i l => (A.isIso_alpha_iff ..).mp ((h.compact N hn).iso i l),
    fun i l => (A.mono_alpha_iff ..).mp ((h.compact N hn).mono i l)⟩

lemma mero_eval (h : A.Comparison D J) (N : FRep (GalS K S)) (hn : Admissible S N.obj) :
    Attains (localRange J) (fun i => homologyMap (A.meroEval D J N) i) :=
  ⟨fun i l => (A.isIso_meroAlpha_iff ..).mp ((h.mero N hn).iso i l),
    fun i l => (A.mono_meroAlpha_iff ..).mp ((h.mero N hn).mono i l)⟩

lemma any_eval (h : A.Comparison D J) (w M) :
    Attains (localRange J) (fun i => homologyMap (A.anyEval D J w M) i) :=
  ⟨fun i l => (A.isIso_anyAlpha_iff ..).mp ((h.any w M).iso i l),
    fun i l => (A.mono_anyAlpha_iff ..).mp ((h.any w M).mono i l)⟩

lemma laurent_eval (h : A.Comparison D J) (N w) :
    Attains (localRange J) (fun i => homologyMap (A.laurentEval D J N w) i) :=
  ⟨fun i l => (A.isIso_laurentAlpha_iff ..).mp ((h.laurent N w).iso i l),
    fun i l => (A.mono_laurentAlpha_iff ..).mp ((h.laurent N w).mono i l)⟩

lemma places_eval (h : A.Comparison D J) (N) :
    Attains (localRange J) (fun i => homologyMap (A.placesEval D J N) i) :=
  ⟨fun i l => (A.isIso_placesAlpha_iff ..).mp ((h.places N).iso i l),
    fun i l => (A.mono_placesAlpha_iff ..).mp ((h.places N).mono i l)⟩

end Comparison

end Atlas

/-- Stable primary input over ℚ for a prime ℓ. The local input here need only
use coefficients coming from admissible and ℓ-primary global ones. -/
structure StableInput (C : P4.Context) (ℓ : Nat.Primes) : Prop where
  compact {S} (D : Sheet C) (J) (N : FRep (GalS ℚ S)) :
    Stable.PrimaryAt ℓ N →
      ∀ i : ℤ, 0 ≤ i → Stable.Room C J i → IsIso ((rational S).alpha D J N i)
  low {S} (D : Sheet C) (J) (N : FRep (GalS ℚ S)) :
    Stable.PrimaryAt ℓ N → Stable.Room C J 0 →
      ∀ w : SPlace ℚ S,
        IsIso ((rational S).laurentAlpha D J N w.val 0) ∧
        IsIso ((rational S).laurentAlpha D J N w.val 1) ∧
        Mono ((rational S).laurentAlpha D J N w.val 2)
  away {S} (D : Sheet C) (J) (N : FRep (GalS ℚ S)) :
    Stable.PrimaryAt ℓ N →
      ∀ v : FPlace ℚ, v.p ∈ S → v.p ≠ ℓ →
        ∀ i : ℤ, 0 ≤ i → Stable.Room C J i →
          IsIso ((rational S).laurentAlpha D J N (.finite v) i)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw
