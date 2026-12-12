module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.Regular
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.Annihilators
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.Saturation
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.FieldTheory.IsAlgClosed.Spectrum

/-!
# Residue spectra by simultaneous annihilators
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice
open Polynomial Matrix OAI.NumberTheory.Transcendence

lemma root {R : Type} [Ring R] [Algebra ℂ R] [Algebra ℚ R]
    {x : R} {f : ℚ[X]} (e : aeval x f = 0)
    {z} (hz : z ∈ spectrum ℂ x) : aeval z f = 0 := by
  have mem := spectrum.subset_polynomial_aeval x (f.map (algebraMap ℚ ℂ)) ⟨z,hz,rfl⟩
  dsimp only at mem
  rw [aeval_map_algebraMap,e, ← coe_aeval_eq_eval,aeval_map_algebraMap] at mem
  by_contra ne
  exact mem (show IsUnit (algebraMap ℂ R _ - 0) by rw [sub_zero]; exact (isUnit_iff_ne_zero.mpr ne).map _)

lemma inter_poly {R : Type} [Ring R] [Algebra ℚ R] {a x y : R} (h : SemiconjBy a x y)
    (f : ℚ[X]) : SemiconjBy a (aeval x f) (aeval y f) := by
  induction f using Polynomial.induction_on' with
  | add _ _ u v => rw [map_add,map_add]; exact u.add_right v
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial]
    simp only [map_mul,map_pow,aeval_C,aeval_X]
    exact SemiconjBy.mul_right (Algebra.commutes _ _).symm (h.pow_right n)

variable {A n : Type} [CommRing A] [Algebra ℚ A] [Fintype n] [DecidableEq n]
  {M : Matrix n n A[X]} {p : A →+* ℂ} {g : A[X]} {F R : ℂ → Matrix n n ℂ}

lemma map_eval (P : A[X] →+* ℂ) (M : Matrix n n A[X]) (f : ℚ[X]) :
    (aeval M f).map P = aeval (M.map P) f :=
  (aeval_algHom_apply (P.mapMatrix (m := n)).toRatAlgHom M f).symm

lemma Sat.kill (sat : Sat p g F) (l : Line p g)
    (inter : ∀ c, ev p c g = 0 → SemiconjBy (F c) (M.map (ev p c)) (R c))
    {a : A[X]} {f : ℚ[X]}
    (k : ∀ c, ev p c g = 0 → ev p c a ≠ 0 → aeval (R c) f = 0)
    {P : A[X] →+* ℂ} (pg : P g = 0) (pa : P a ≠ 0) :
    aeval (M.map P) f = 0 := by
  obtain ⟨U,e⟩ := l.dvd_mat (sat (a • aeval M f) (by
    intro c hc
    rw [mat_map_smul, map_eval,Matrix.mul_smul]
    by_cases z : ev p c a = 0
    · rw [z,zero_smul]
    rw [inter_poly (inter c hc) f,k c hc z,zero_mul,smul_zero]))
  have eq := congrArg (·.map P) e
  rw [mat_map_smul,mat_map_smul,map_eval,pg,zero_smul] at eq
  exact (smul_eq_zero.mp eq).resolve_left pa

open Filter

lemma Sat.spect (sat : Sat p g F) (l : Line p g)
    (inter : ∀ c, ev p c g = 0 → SemiconjBy (F c) (M.map (ev p c)) (R c))
    {h : A[X]} (d : h ∣ g)
    (clean : ∀ c, ev p c g = 0 → ev p c h = 0 →
      ∃ f : ℚ[X], Strict f ∧ aeval (R c) f = 0)
    (other : ∀ c, ev p c g = 0 → ev p c h ≠ 0 → IsNilpotent (R c)) :
    Spect g h M where
  clean P pg ph := by
    obtain ⟨a,e⟩ := d
    obtain ⟨f,hf,k⟩ := Strict.common
      ((l.finite.inter_of_left {c | ev p c h = 0}).toFinset)
      (fun c f => aeval (R c) f = 0)
      (fun _ _ _ dv z => zero_dvd_iff.mp (z ▸ map_dvd _ dv)) (by
        intro c hc
        rw [Set.Finite.mem_toFinset] at hc
        exact clean c hc.1 hc.2)
    intro z hz
    refine hf z (root (sat.kill l inter ?_ pg (l.separate e ph)) hz)
    intro c hc ne
    apply k c
    rw [Set.Finite.mem_toFinset]
    refine ⟨hc,?_⟩
    rw [e,map_mul] at hc
    exact (mul_eq_zero.mp hc).resolve_right ne
  other P pg ph := by
    obtain ⟨m,k⟩ := (l.finite.eventually_all.mpr fun c hc =>
      show ∀ᶠ m : ℕ in Filter.atTop, ev p c h ≠ 0 → R c ^ m = 0 from by
        by_cases z : ev p c h = 0
        · simp [z]
        obtain ⟨r,e⟩ := other c hc z
        filter_upwards [Filter.eventually_ge_atTop r] with m hm _
        exact pow_eq_zero_of_le hm e).exists
    refine ⟨m,?_⟩
    simpa only [map_pow, aeval_X] using (sat.kill l inter (f := X ^ m)
      (fun c hc ne => by rw [map_pow, aeval_X]; exact k c hc ne) pg ph)
