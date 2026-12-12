module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CoefficientsCoreDivisor
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.EtaleDivisor

/-!
# Clearing discriminants of new divisors
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix

namespace CoefficientConstruction

open Transport Coefficients

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {ι : Type} [Finite ι]
  {Y : BoundaryPair E ι}

open Polynomial

variable {P : Plain E (Option (J ι))} {b c : ℚ}

section
omit [FiniteDimensional ℚ E] [Finite ι]

def bend {R : Type} [CommRing R] [Algebra ℚ R] (F : R[X]) (u : R) (b k : ℚ) :=
  F + C (u * algebraMap ℚ _ (b-k)⁻¹) * X

section
variable {R S : Type} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]

lemma bend_map (F : R[X]) (u : R) (b k : ℚ) (φ : R →+* S) :
    (bend F u b k).map φ = bend (F.map φ) (φ u) b k := by
  rw [bend,Polynomial.map_add,Polynomial.map_mul,map_C,map_X,map_mul,map_q]; rfl

lemma bend_zero (F : R[X]) (b k : ℚ) : bend F 0 b k = F := by simp [bend]

lemma bend_monic [Nontrivial R] {F : R[X]} (m : F.Monic) (d : 2 ≤ F.natDegree)
    (u : R) (b k : ℚ) : (bend F u b k).Monic := by
  apply m.add_of_left
  exact degree_lt_degree (lt_of_le_of_lt (natDegree_C_mul_le _ _) (by rw [natDegree_X]; omega))

end

end

structure SeparatedDivisors (Y : BoundaryPair E ι) (P : Plain E (Option (J ι))) (b c : ℚ) where
  R : Core Y
  proj : Hom P.H R.stage.H
  coord (s) : R.stage.coord (proj.pt s) = P.coord s ∘ some
  F : P.A[X]
  eqF : F = R.roots.poly.map proj.ψ
  u (s) : P.coord s none ≠ 0
  sep (k) (hk : k = 0 ∨ k = c) : (bend F (P.X none) b k).Separable
  b_ne : b ≠ 0
  c_ne : c ≠ 0
  ne : b ≠ c

private lemma branch_bend {κ : Type} [Finite κ] {Q : Plain E (Option κ)}
    (F : Q.A[X]) (m : F.Monic) (d : 2 ≤ F.natDegree) (sp : F.Separable)
    (s : Q.H.Pt) (zero : Q.coord s none = 0)
    (b k : ℚ) :
    branch (bend F (Q.X none) b k) ≠ 0 := by
  have eq := branch_map (bend_monic m d (Q.X none) b k) s.toRingHom
  rw [bend_map, show s.toRingHom _ = 0 from zero,bend_zero] at eq
  intro h
  exact ((branch_unit (m.map s.toRingHom)).mpr sp.map).ne_zero (by rw [eq,h,map_zero])

private lemma shrink_bend {κ : Type} [Finite κ] {Q : Plain E (Option κ)}
    (F : Q.A[X]) (m : F.Monic) (d : 2 ≤ F.natDegree) (sp : F.Separable)
    (z : ∃ s, Q.coord s none = 0) (b c : ℚ) :
    ∃ P : Plain E (Option κ), ∃ a : P.Shrinks Q, (∀ s, P.coord s none ≠ 0) ∧
      ∀ k, (k = 0 ∨ k = c) → (bend (F.map a.incl.ψ) (P.X none) b k).Separable := by
  obtain ⟨s,e⟩ := z
  have h := branch_bend F m d sp s e b
  obtain ⟨P,a,u⟩ := Plain.exists_unit (mul_ne_zero (var_ne Q none) (mul_ne_zero (h 0) (h c)))
  rw [map_mul,map_mul,IsUnit.mul_iff,IsUnit.mul_iff] at u
  refine ⟨P,a, ?_, fun k hk => ?_⟩
  · change ∀ s : P.H.Pt, s (P.X none) ≠ 0
    rw [← Plain.unit_hall,← a.incl_X]; exact u.1
  · rw [← a.incl_X,← bend_map,← branch_unit ((bend_monic m d ..).map _),
      branch_map (bend_monic m d ..)]
    rcases hk with rfl|rfl
    · exact u.2.1
    · exact u.2.2

lemma cyl_zero {κ : Type} [Finite κ] (Q : Plain E κ) :
    ∃ s, Q.cylinder.coord s none = 0 := by
  obtain ⟨x,h⟩ := Q.nonempty_good
  have : splice x 0 ∈ Q.cylinder.good := (Q.cylinder_good _).mpr h
  exact ⟨_,congrFun (Q.cylinder.coord_point _ this) none⟩

lemma horn_exists (Y : BoundaryPair E ι) (hb : b ≠ 0) (hc : c ≠ 0) (hne : b ≠ c) :
    ∃ P, Nonempty (SeparatedDivisors Y P b c) := by
  obtain ⟨R⟩ := core_exists Y
  obtain ⟨P,a,h,sp⟩ := shrink_bend _ (R.mon.map R.stage.cylBase.ψ)
    (by rw [R.mon.natDegree_map]; exact R.deg) R.sep.map (cyl_zero _) b c
  refine ⟨P,⟨⟨R,R.stage.cylBase.comp a.incl,fun s => ?_, _, ?_,h,sp,hb,hc,hne⟩⟩⟩
  · rw [comp_pt,R.stage.cylBase_coord,a.incl_coord]
  · rw [Polynomial.map_map]; rfl
