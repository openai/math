module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.GeneratingColumns
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.FlagCalculus

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology

/-!
# Flag gauges

Using Flare's basis adapted to a single flag; we choose
generating columns with the same degrees via multilinearity.
At another point the same columns, if still independent, must
still be adapted by duality. Thus full algebraic flag coverage.
-/
open Matrix OAI.NumberTheory.Transcendence.PeriodBounds

variable {K : Type} [Field K]

lemma select_cols {I P : Type} [Fintype I] [DecidableEq I] [Fintype P]
    (A : Matrix I I K) (ha : IsUnit A) (v : I → P → I → K)
    (c : I → P → K) (h : ∀ j, A.col j = ∑ t, c j t • v j t) :
    ∃ f : I → P, IsUnit (Matrix.of fun i j => v j (f j) i) := by
  let D := (Matrix.detRowAlternating (R := K) (n := I)).toMultilinearMap
  have crit (B : Matrix I I K) : IsUnit B ↔ D B.col ≠ 0 := by
    rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero, ← det_transpose]
    rfl
  rw [crit, funext h, D.map_sum (fun j t => c j t • v j t)] at ha
  obtain ⟨f,_,hf⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
  rw [D.map_smul_univ (fun j => c j (f j)) (fun j => v j (f j)), smul_eq_mul] at hf
  exact ⟨f, (crit _).mpr (right_ne_zero_of_mul hf)⟩

namespace LaurentComplex
variable {R : Type} [CommRing R]
variable {n : Type} [DecidableEq n] [Fintype n] {d : ℕ}

def limit (U : LaurentComplex R d n) := amp U.grade + 1

open Module

/-- Grade degrees compatible with weight under duality. A simple
dimension identity suffices. -/
def FitShape (U : LaurentComplex K d n) (e : Idx n d → ℤ) : Prop :=
  ∀ p q : ℤ, p+q = U.w+2 →
    finrank K (FlagInterpolation.std (R := K) e p) + finrank K (FlagInterpolation.std (R := K) e q) =
      Fintype.card (Idx n d)

private lemma fin_push {A : Matrix n n K} (ha : IsUnit A) (F : FlagInterpolation.Tape K n) (p) :
    finrank K (FlagInterpolation.push A F p) = finrank K (F p) :=
  ((F p).equivMapOfInjective A.mulVecLin (mulVec_injective_of_isUnit ha)).symm.finrank_eq

variable [Algebra ℚ K]

lemma Reg.fits {U : LaurentComplex K d n} (s : U.Reg) :
    FlagInterpolation.Fits U.limit U.F :=
  ⟨U.F_anti, s.F_top (fun i => by have := amp_bound U.grade i; unfold limit; omega),
    s.F_bot (fun i => by have := amp_bound U.grade i; unfold limit; omega)⟩

namespace Sound
variable {U : LaurentComplex K d n} (s : U.Sound) {M : ℕ}
include s

lemma fit_shape {e A} (h : FlagInterpolation.Shows U.F e A) : U.FitShape e := by
  intro p q hpq
  rw [← fin_push h.unit _ p, ← fin_push h.unit _ q, h.eq]
  exact s.dim_sum hpq

lemma chart_shows (r : U.Room M) {e} (h : U.FitShape e) (k : U.Pick M e)
    (hu : IsUnit (U.chart e k)) :
    FlagInterpolation.Shows U.F e (U.chart e k) := by
  have le : FlagInterpolation.push (U.chart e k) (FlagInterpolation.std e) ≤ U.F :=
    FlagInterpolation.push_le.mpr ((FlagInterpolation.maps_std_left U.F_anti).mpr fun i =>
      s.toReg.cl_mem (s.beam_at r (k i)))
  refine ⟨hu, funext fun p => Submodule.eq_of_le_of_finrank_le (le p) ?_⟩
  let q := U.w+2-p
  have hpq : p+q = U.w+2 := by unfold q; omega
  have hq := Submodule.finrank_mono (le q)
  rw [fin_push hu] at hq ⊢
  have := h p q hpq
  have := s.dim_sum hpq
  omega

lemma exists_chart (r : U.Room M) :
    ∃ e, ∃ k : U.Pick M e, FlagInterpolation.InScale U.limit e ∧ U.FitShape e ∧
      IsUnit (U.chart e k) := by
  obtain ⟨e,A,h⟩ := FlagInterpolation.exists_shows s.toReg.fits.finite
  choose k c hc using fun j => s.beam_span r (h.column j)
  obtain ⟨f,hf⟩ := select_cols A h.unit (fun j t => U.cl (U.beam (k j t))) c hc
  exact ⟨e, fun j => k j (f j), h.fits_iff.mp s.toReg.fits, s.fit_shape h, hf⟩

end Sound

lemma cover [Algebra ℚ R] (U : LaurentComplex R d n) (φ : R →+* K) (s : (U.map φ).Sound) :
    ∃ e, ∃ k : U.Pick U.size e,
      FlagInterpolation.InScale U.limit e ∧ IsUnit ((U.chart e k).map φ) ∧
      ∀ ψ : R →+* K, (U.map ψ).Sound → IsUnit ((U.chart e k).map ψ) →
      FlagInterpolation.Shows (U.map ψ).F e ((U.chart e k).map ψ) := by
  obtain ⟨e,k,he,h,hu⟩ := s.exists_chart (U.room_size φ)
  refine ⟨e,k,he, by rwa [U.map_chart e φ k s.toReg], ?_⟩
  intro ψ t
  rw [U.map_chart e ψ k t.toReg]
  exact t.chart_shows (U.room_size ψ) h k
