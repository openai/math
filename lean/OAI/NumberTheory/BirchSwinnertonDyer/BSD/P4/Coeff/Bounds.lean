module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RamificationLocal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.ToV
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Local
public import OAI.NumberTheory.BirchSwinnertonDyer.Matrix.MatrixSplitting
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.D
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalResidue
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.DResults
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.TangentExact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Monodromy
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep.WeightsBridge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.LocalAccess

/-!
# Local arithmetic bounds on extensions
-/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff

open Common Common.Hodge CategoryTheory _root_.Matrix Matrix

variable {p ℓ : Nat.Primes}
variable {A B C : Coeff} {i : A ⟶ B} {π : B ⟶ C}

lemma v_act_one_iff (g : GalAbs ℚ_[p]) :
    (A.atPrime p ℓ).V.ρ g = 1 ↔ (A.atPrime p ℓ).act g = 1 := by
  let f := algebraMap ℤ_[ℓ] ℚ_[ℓ]
  change toLin' (((A.atPrime p ℓ).act g).map f) = LinearMap.id ↔ _
  rw [← toLin'_one, toLin'.injective.eq_iff]
  have hi : Function.Injective f := fun _ _ => PadicInt.ext
  rw [← Matrix.map_one f (_root_.map_zero _) (_root_.map_one _)]
  exact (Matrix.map_injective hi).eq_iff

lemma ramBounded_iff_rational :
    A.RamBounded p ↔
      ∃ r : ℝ, ∀ ℓ, ℓ ≠ p → ∀ g ∈ localUpper ℚ_[p] r, (A.atPrime p ℓ).V.ρ g = 1 :=
  (by simp only [← v_act_one_iff, ramBounded_iff])

lemma goodAt_iff_rational :
    A.GoodAt p ↔ IsCris (base p) (A.localRep p).V ∧
      ∀ ℓ, ℓ ≠ p → ∀ g ∈ localInertia ℚ_[p], (A.atPrime p ℓ).V.ρ g = 1 :=
  (by simp only [← v_act_one_iff, goodAt_iff, MatRep.isCris_iff])

lemma V_exact (s : Matrix.Splitting i.matrix π.matrix) (p ℓ : Nat.Primes) :
    Function.Injective (i.atPrimeV p ℓ).hom ∧
    Function.Exact (i.atPrimeV p ℓ).hom (π.atPrimeV p ℓ).hom ∧
    Function.Surjective (π.atPrimeV p ℓ).hom :=
  let t := s.map (Int.castRingHom ℚ_[ℓ])
  ⟨t.injective, t.exact_iff, t.surjective⟩

private lemma nil_exact {U V W : CRep ℚ_[ℓ] (GalAbs ℚ_[p])}
    {f : U ⟶ V} {j : V ⟶ W} (h : Function.Exact f.hom j.hom)
    (g) (hu : U.ρ g = 1) (hw : W.ρ g = 1) :
    IsNilpotent (V.ρ g - 1) := by
  refine ⟨2, LinearMap.ext fun x => ?_⟩
  obtain ⟨y,hy⟩ := (h (V.ρ g x - x)).mp (by rw [map_sub, j.comm, hw]; exact sub_self _)
  rw [sq]
  change V.ρ g (V.ρ g x - x) - (V.ρ g x - x) = 0
  rw [← hy, ← f.comm, hu]
  exact sub_self _

lemma away_nonzero (hne : ℓ ≠ p) : (ℓ.val : LocalRes ℚ_[p]) ≠ 0 := by
  have := charP_localRes ℚ_[p] p.val
  rw [Ne, CharP.cast_eq_zero_iff _ p.val, Nat.prime_dvd_prime_iff_eq p.prop ℓ.prop]
  exact fun h => hne (Subtype.ext h.symm)

lemma upper_extension (s : Matrix.Splitting i.matrix π.matrix)
    (hne : ℓ ≠ p) {r : ℝ} (hr : 0 < r)
    (ha : ∀ g ∈ localUpper ℚ_[p] r, (A.atPrime p ℓ).V.ρ g = 1)
    (hc : ∀ g ∈ localUpper ℚ_[p] r, (C.atPrime p ℓ).V.ρ g = 1) :
    ∀ g ∈ localUpper ℚ_[p] r, (B.atPrime p ℓ).V.ρ g = 1 :=
  fun _ hg => positiveUpper_le_ker (B.atPrime p ℓ).V
    (away_nonzero hne) hr (fun g h => nil_exact (V_exact s p ℓ).2.1 g (ha g h) (hc g h)) hg

/-- Uniform depth of ramification for an extension of two bounded coefficients.
A positive upper group acting trivially on both acts by square-zero deviations on
the middle term; in residual characteristic different from ℓ that means trivial. -/
lemma RamBounded.extension (ha : A.RamBounded p) (hc : C.RamBounded p)
    (s : Matrix.Splitting i.matrix π.matrix) : B.RamBounded p := by
  rw [ramBounded_iff_rational] at *
  obtain ⟨a,ha⟩ := ha
  obtain ⟨c,hc⟩ := hc
  let r := max (max a c) 1
  have hr : 0 < r := lt_of_lt_of_le zero_lt_one (le_max_right ..)
  have har : a ≤ r := le_max_of_le_left (le_max_left ..)
  have hcr : c ≤ r := le_max_of_le_left (le_max_right ..)
  exact ⟨r,fun ℓ hne => upper_extension s hne hr
    (fun g h => ha ℓ hne g (antitone_localUpper _ har h))
    (fun g h => hc ℓ hne g (antitone_localUpper _ hcr h))⟩

lemma fixed_exact {U V W : CRep ℚ_[ℓ] (GalAbs ℚ_[p])}
    {f : U ⟶ V} {j : V ⟶ W} (h : Function.Exact f.hom j.hom)
    (g) (hu : U.ρ g = 1)
    {s : Set W} (hs : Submodule.span ℚ_[ℓ] s = ⊤)
    (hl : ∀ x ∈ s, ∃ y, j.hom y = x ∧ V.ρ g y = y) : V.ρ g = 1 := by
  refine LinearMap.ext fun x => ?_
  have he : ⊤ ≤ Submodule.map j.hom (LinearMap.ker (V.ρ g - 1)) := by
    rw [← hs]
    refine Submodule.span_le.mpr fun z hz => ?_
    obtain ⟨y,rfl,hy⟩ := hl z hz
    exact ⟨y, sub_eq_zero.mpr hy, rfl⟩
  obtain ⟨y,hy,hxy⟩ := he (show j.hom x ∈ (⊤ : Submodule ℚ_[ℓ] W) from trivial)
  obtain ⟨z,hz⟩ := (h (x-y)).mp (by rw [map_sub, hxy, sub_self])
  have hy' : V.ρ g y = y := sub_eq_zero.mp hy
  rw [← sub_add_cancel x y, ← hz, map_add, hy', ← f.comm, hu]
  rfl

/-- Good reduction as soon as we have crystallinity and fixed lifts. -/
lemma GoodAt.extension (ha : A.GoodAt p) (s : Matrix.Splitting i.matrix π.matrix)
    (hb : IsCris (base p) (B.localRep p).V)
    (hl : ∀ ℓ, ℓ ≠ p → ∀ j : C.ι, ∃ y, (π.atPrimeV p ℓ).hom y = Pi.single j 1 ∧
      ∀ g, (B.atPrime p ℓ).V.ρ g y = y) :
    B.GoodAt p := by
  rw [goodAt_iff_rational] at *
  refine ⟨hb,fun ℓ hne g hg => fixed_exact (V_exact s p ℓ).2.1 g
    (ha.2 ℓ hne g hg) (Pi.basisFun ℚ_[ℓ] C.ι).span_eq ?_⟩
  rintro _ ⟨j,rfl⟩
  rw [Pi.basisFun_apply]
  obtain ⟨y,hy,e⟩ := hl ℓ hne j
  exact ⟨y,hy,e g⟩

lemma drWeights_iff_hodge {lo hi : ℤ} :
    A.DRWeights lo hi ↔ ∀ p, IsPotST (base p) (A.localRep p).V ∧
      Weights (base p) (A.localRep p).V lo hi := by
  simp only [drWeights_iff, MatRep.drWeights_iff, MatRep.isDR_iff]

lemma DRWeights.extension {lo hi : ℤ} (ha : A.DRWeights lo hi) (hc : C.DRWeights lo hi)
    (s : Matrix.Splitting i.matrix π.matrix) (hb : ∀ p, IsPotST (base p) (B.localRep p).V) :
    B.DRWeights lo hi := by
  rw [drWeights_iff_hodge] at *
  intro p
  have e := V_exact s p p
  exact ⟨hb p, Weights.extension (hb p).isDR e.1 e.2.1 e.2.2 (ha p).2 (hc p).2⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff
