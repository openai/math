module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra.Lights
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Libra.Slope
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Deck

/-! # Dyadic slopes of the calibrated quotients -/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra
open _root_.CategoryTheory CategoryTheory P4 Spec Rect Log P3.Vol Common BSDSpec.Libra
variable {C : Context}

open Filter
open scoped Classical

/-- Clear any finite collection of fixed denominators. -/
private lemma clear {X Y : Raw C.R.A} (f : X.rational ⟶ Y.rational) :
    ∀ᶠ d : ℕ in atTop, ∃ g : X ⟶ Y, g.rational = d.factorial • f := by
  obtain ⟨n, hn, g, e⟩ := f.clear_to_integral
  filter_upwards [eventually_ge_atTop n] with d h
  obtain ⟨m, hm⟩ := Nat.dvd_factorial hn h
  exact ⟨m • g, by rw [Proj.Hom.rational_nsmul, e, hm, mul_comm n, mul_smul]⟩

private abbrev ae (C : Context) :=
  Raw.baseChange C.R.W.archAQ ⋙ Ban.evalRaw (RingHom.id _)

variable (B : Bead C)

section

variable (V : Primary) (τ : ℕ)
local notation "D" => B.D V τ
local notation:max "β" n:arg => B.bill V τ (width n)

/-- Two integral bounds on the residue projection of a high page. -/
private theorem bill_bounds (hτ : τ = 1 ∨ τ = 2) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ,
    (↑n ≤ k * Real.exp B.lo * Real.log 2 →
      ∃ g : (((sill B).wide V B.hi).E (width n)) ⟶ D, g.rational = (2^k * 2 : ℕ) • β n) ∧
    (k * Real.exp B.hi * Real.log 2 ≤ ↑n →
      ∃ s : D ⟶ (((sill B).wide V B.hi).E (width n)), (2^k : ℕ) • (s.rational ≫ β n) = (2 : ℕ) • 𝟙 _) := by
  simpa only [Nat.cast_ofNat] using! B.bill_bounds V τ hτ (⟨2,Nat.prime_two⟩ : Nat.Primes)

/--
`bill` followed by a fixed AQ projection to a fixed coordinate model
satisfies the slope bounds.
-/
private theorem swing (hτ : τ = 1 ∨ τ = 2) (U : Raw C.R.A) {ι : Type} [Finite ι]
    (p : ι → ((D).rational ⟶ U.rational))
    (q : ι → (U.rational ⟶ (D).rational))
    (qp : ∀ i j, q i ≫ p j = if i = j then 𝟙 _ else 0) :
    Slope B.lo B.hi ((sill B).span V) (sand C U) ι
      (fun {n} _ i => qDust C (β n ≫ p i)) := by
  obtain ⟨d, cleared⟩ := (eventually_all.mpr
    (fun i => (clear (p i)).and (clear (q i)))).exists
  obtain ⟨N, bounds⟩ := eventually_atTop.mp (bill_bounds B V τ hτ)
  refine ⟨2 * d.factorial, mul_pos (by decide) d.factorial_pos, N, ?_⟩
  intro n hn h k i
  constructor
  · intro hk
    obtain ⟨g, hg⟩ := (bounds n hn k).1 hk
    obtain ⟨r, hr⟩ := (cleared i).1
    refine ⟨dust C (g ≫ r), mild_dust .., ?_⟩
    change (ae C).map (g ≫ r).rational =
      (2^k * (2*d.factorial) : ℕ) • (ae C).map (β n ≫ p i)
    rw [Proj.Hom.rational_comp, hg, hr, Preadditive.nsmul_comp,
      Preadditive.comp_nsmul, ← mul_smul, mul_assoc, Functor.map_nsmul]
  · intro hk
    obtain ⟨s, hs⟩ := (bounds n hn k).2 hk
    obtain ⟨r, hr⟩ := (cleared i).2
    refine ⟨dust C (r ≫ s), mild_dust .., fun j => ?_⟩
    change (2^k : ℕ) • ((ae C).map (r ≫ s).rational ≫ (ae C).map (β n ≫ p j)) =
      if i = j then (2 * d.factorial : ℕ) • 𝟙 _ else 0
    rw [← Functor.map_comp, ← Functor.map_nsmul, Proj.Hom.rational_comp,
      Category.assoc, ← Category.assoc s.rational, ← Preadditive.comp_nsmul,
      ← Preadditive.nsmul_comp, hs, Preadditive.nsmul_comp,
      Category.id_comp, Preadditive.comp_nsmul, hr, Preadditive.nsmul_comp,
      ← mul_smul, qp]
    split
    · rw [Functor.map_nsmul, CategoryTheory.Functor.map_id]
    · rw [smul_zero, Functor.map_zero]

end

public theorem lamp_sloped : (lamp B).Sloped B.lo B.hi :=
  swing B double 2 (.inr rfl) (B.S 2)
    (fun _ : Unit => (coil B).hom) (fun _ => (coil B).inv) (by simp)

public theorem lyra_sloped (Y : GS ℚ) [Y.IsSplitSemiAV] {ι : Type} [Fintype ι]
    (b : Module.Basis ι ℚ Y.Lie) : (lyra B Y b).Sloped B.lo B.hi := by
  let W := rim B Y b
  refine swing B Y.primary 1 (.inl rfl) (B.S 1)
    (fun i => (B.projJ Y.primary).rational ≫ W.row i)
    (fun i => W.col i ≫ (B.incJ Y.primary).rational) ?_
  intro i j
  rw [Category.assoc, ← Category.assoc (B.incJ _).rational,
    ← Proj.Hom.rational_comp, (B.bipro _).jp, Proj.Hom.rational_id,
    Category.id_comp, W.col_row]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra
