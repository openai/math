module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Tariff.Smooth.Finite
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.NFTheorem
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Tariff.DegreeZero.Zero
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Rho.Rho
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FPlace.CardLocal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FPlace.Fiber
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Complex

/-!
# One spectrum to rule all good models
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Tariff.Smooth

open BSDSpec.Moon BSDSpec.Trace BSDSpec.Abelian
open CategoryTheory AlgebraicGeometry Filter

variable {K : Type} [Field K] [NumberField K] [Places K]
  {X : Scheme.{0}} {f : X ⟶ Spec (.of K)}
  {k : Type} [Field k] {S : Scheme.{0}} {h : S ⟶ Spec (.of k)}

/-- The special fiber of a smooth proper model at v. -/
def Special (f : X ⟶ Spec (.of K)) (v : FPlace K) (h : S ⟶ Spec (.of k)) : Prop :=
  ∃ (Y : Scheme.{0}) (g : Y ⟶ Spec (.of (LocalInt v.Completion))),
    Smooth g ∧ IsProper g ∧
    SamePull f (spm (algebraMap K v.Completion))
      g (spm (algebraMap (LocalInt v.Completion) v.Completion)) ∧
    ∃ e : LocalRes v.Completion ≃+* k,
      Pulls h (spm (e.toRingHom.comp (IsLocalRing.residue _))) g

variable {v : FPlace K}

lemma Special.card (s : Special f v h) : Nat.card k = v.q := by
  obtain ⟨_,_,_,_,_,e,_⟩ := s
  exact (Nat.card_congr e.symm.toEquiv).trans v.card_localRes

/-- Roots from number-field cohomology (negative degrees set to zero). -/
def chord (V : ℕ → Rho (Galois K)) (v : FPlace K) (i : ℤ) : Multiset ℂ :=
  if i < 0 then 0 else (V i.toNat).roots v.arithFrob⁻¹

def Reps (f : X ⟶ Spec (.of K)) (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ]
    (V : ℕ → Rho (Galois K)) : Prop :=
  ∀ w, Computes f w ℓ (V w)

variable {ℓ : Nat.Primes} [Algebra ℚ_[ℓ] ℂ] {V : ℕ → Rho (Galois K)}

lemma chord_nat (w : ℕ) : chord V v w = (V w).roots v.arithFrob⁻¹ := by simp [chord]

lemma Reps.zero [GeometricallyIntegral f] (R : Reps f ℓ V) :
    chord V v 0 = {1} := by
  have : IsIntegral (Coh.geo f) := by infer_instance
  rw [show (0 : ℤ) = ↑(0 : ℕ) by rfl, chord_nat,
    ((R 0).unique (DegreeZero.computes f ℓ)).roots_eq, Rho.roots_triv]

variable [Smooth f] [IsProper f]

theorem pure_of_computes {w} {W} (h : Computes f w ℓ W) :
    IsPure (standard K) ℓ ⊥ w W.dual := by
  obtain ⟨_,d,_⟩ := NF.decree (f := f) (w := w)
  exact (d.compatible ℓ W h).1

theorem exists_reps (f : X ⟶ Spec (.of K)) [Smooth f] [IsProper f]
    (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ] : ∃ V, Reps f ℓ V := by
  unfold Reps
  apply Classical.skolem.mp
  intro w
  obtain ⟨_,d,_⟩ := NF.decree (f := f) (w := w)
  exact d.cohomology ℓ

lemma Reps.score [Finite k] (R : Reps f ℓ V) (hne : ℓ ≠ v.p)
    (s : Special f v h) {c} (hc : Census h c) : Score h c (chord V v) := by
  obtain ⟨_,_,_,_,gen,e,sp⟩ := s
  have := sp.smooth
  have := sp.proper
  obtain ⟨L,a⟩ := exists_score h hc
  have : chord V v = L := by
    funext i
    rcases lt_or_ge i 0 with hi|hi
    · rw [chord, _root_.ite_eq_left hi, low a.toHealthy i hi]
    · obtain ⟨w,rfl⟩ := Int.eq_ofNat_of_zero_le hi
      rw [chord_nat]
      exact (NF.spectrum_place v gen e sp (a.spectrum w) (R w) hne).2
  exact this.symm ▸ a

lemma Reps.album [Finite k] [GeometricallyIntegral f]
    (R : Reps f ℓ V) (hne : ℓ ≠ v.p)
    (s : Special f v h) {c} (hc : Census h c)
    {d} (hd : SmoothOfRelativeDimension d h) :
    Album v.q d c (chord V v) := by
  rw [← s.card]
  exact (R.score hne s hc).album d hd R.zero

/-- Independence of good model, even at one fixed place. -/
theorem count_constant (f : X ⟶ Spec (.of K)) [Smooth f] [IsProper f] (v : FPlace K) :
    ∃ n, ∀ (k : Type) [Field k] [Finite k] (S : Scheme.{0}) (h : S ⟶ Spec (.of k)),
      Special f v h → size h = n := by
  obtain ⟨ℓ,hne⟩ := exists_ne v.p
  let := Common.padicComplex ℓ
  obtain ⟨V,R⟩ := exists_reps f ℓ
  let m : ℂ := ∑ᶠ i, (-1)^i * (chord V v i).sum
  refine ⟨Function.invFun (Nat.cast : ℕ → ℂ) m, fun k _ _ S h s => ?_⟩
  obtain ⟨c,hc,one⟩ := exists_census h
  have e : m = size h := by
    simpa [m, one] using (R.score hne s hc).trace 1 Nat.one_pos
  rw [e, Function.leftInverse_invFun Nat.cast_injective]

lemma eventually_unlike (ℓ : Nat.Primes) :
    ∀ᶠ v : FPlace K in cofinite, ℓ ≠ v.p := by
  have h : ∀ᶠ p in cofinite, p ≠ ℓ := (Set.finite_singleton ℓ).compl_mem_cofinite
  filter_upwards [FPlace.tendsto_p.eventually h] with v hv using hv.symm

def Printed (V : ℕ → Rho (Galois K)) (v : FPlace K) (d : ℕ) (δ : ℂ) : Prop :=
  ∃ c, Album v.q d c (chord V v) ∧ δ = (c 1 : ℂ) / (v.q : ℂ)^d

lemma Printed.curve {δ} (P : Printed V v 1 δ) :
    (V 2).char v.arithFrob⁻¹ / v.q = 1 := by
  obtain ⟨_,a,_⟩ := P
  have hq : (v.q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_zero_of_lt a.many)
  have e : chord V v (2 : ℕ) = {(v.q : ℂ)} := by simpa using a.top
  rw [← Rho.sum_roots, ← chord_nat, e, Multiset.sum_singleton, div_self hq]

open Asymptotics in
lemma print_error {d : ℕ} {δ : FPlace K → ℂ}
    (P : ∀ᶠ v in cofinite, Printed V v d (δ v)) :
    (fun v => δ v - (1 - (V 1).char v.arithFrob⁻¹ / v.q + (V 2).char v.arithFrob⁻¹ / (v.q : ℂ)^2))
      =O[cofinite] (fun v => (v.q : ℝ)^(-3/2 : ℝ)) := by
  refine isBigO_iff.mpr ⟨∑ j ∈ Finset.Ico 3 (2*d+3), ((V j).dim : ℝ), ?_⟩
  filter_upwards [P] with v pv
  obtain ⟨_,a,e⟩ := pv
  rw [e, Real.norm_of_nonneg (by positivity), ← Rho.sum_roots, ← Rho.sum_roots,
    ← chord_nat, ← chord_nat]
  have card (j : ℕ) : (chord V v j).card = (V j).dim := by rw [chord_nat, Rho.card_roots]
  simpa only [card, Nat.cast_one, Nat.cast_ofNat] using a.error

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Tariff.Smooth
