module
public import OAI.NumberTheory.BSD.RADCOM.EC.Metric.BandAPI
import OAI.NumberTheory.BSD.RADCOM.EC.Metric.ModelWidth
import OAI.NumberTheory.BSD.RADCOM.EC.Ell.Basis
import OAI.NumberTheory.BSD.RADCOM.EC.Local.Model

/-!
# The recursive list is already a basis over the good model

Follow the matrix from band to monomial coordinates. Integral.
At a good place the lower conditioning estimate gives injectivity
over KB. More importantly, it gives surjectivity over the valuation
ring by the upper bound for all sections over the good model.
Thus no good prime divides the determinant, proving invertibility
over all smooth bases.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Curve.BandChange
open AG AG.Space Matrix

variable (E : Curve) (A : Type) [CommRing A]

section
variable [h : E.Smooth A]

lemma prime_unit {p : Nat.Primes} (hp : ¬ E.Good p) : IsUnit (p.val : A) := by
  by_cases h2 : p.val = 2
  · simpa [h2] using h.two
  by_cases h3 : p.val = 3
  · simpa [h3] using h.three
  have ge : 5 ≤ p.val := by
    have := p.property.two_le
    have := p.property.eq_two_or_odd
    omega
  have dvd : (p.val : ℤ) ∣ (4 * E.a ^ 3 + 27 * E.b ^ 2) :=
    by_contradiction fun ne => hp ⟨ge, ne⟩
  apply isUnit_of_dvd_unit _ h.discr
  simpa using map_dvd (Int.castRingHom A) dvd

lemma unit {z : ℤ} (hz : ∀ p : Nat.Primes, E.Good p → ¬ (p.val : ℤ) ∣ z) :
    IsUnit (z : A) := by
  have nat (n : ℕ) (hn : (n : ℤ) ∣ z) : IsUnit (n : A) := by
    induction n using Nat.recOnMul with
    | zero =>
      obtain ⟨p,hp⟩ := E.eventually_good.exists
      exact (hz p hp (dvd_trans (by simp) hn)).elim
    | one => simp
    | prime p hp =>
      exact prime_unit E A (p := ⟨p,hp⟩) fun h => hz _ h hn
    | mul a b ia ib =>
      rw [Nat.cast_mul] at hn ⊢
      exact (ia (dvd_of_mul_right_dvd hn)).mul (ib (dvd_of_mul_left_dvd hn))
  refine isUnit_of_dvd_unit ?_ (nat _ Int.natAbs_dvd_self)
  simpa using map_dvd (Int.castRingHom A) (Int.dvd_natAbs.mpr (dvd_refl z))

end

variable {n : ℕ} (e : Fin n ≃ Pole n)

/-- Synthesis in monomial coordinates, reindexed. -/
def monoSum (c : Fin n → A) := ∑ i, c i • E.mono A (e i)

lemma monoSum_injective : Function.Injective (monoSum E A e) := by
  intro x y h
  rw [← sub_eq_zero]
  funext i
  apply Fintype.linearIndependent_iff.mp
    ((E.mono_linearIndependent A n).comp e e.injective) (x-y) _ i
  simpa [monoSum, sub_smul, Finset.sum_sub_distrib] using sub_eq_zero.mpr h

lemma exists_monoSum {s : (E.X A).Fn} (hs : s ∈ (n • E.theta A).sects) :
    ∃ c, s = monoSum E A e c := by
  obtain ⟨c,rfl⟩ := E.mono_expansion A hs
  exact ⟨c ∘ e, (e.sum_comp (fun p => c p • E.mono A p)).symm⟩

lemma extend_monoSum {B : Type} [CommRing B] (f : A →+* B) (c : Fin n → A) :
    (E.X A).extend f (monoSum E A e c) = monoSum E B e (f ∘ c) := by
  simp only [monoSum, map_sum, extend_smul, extend_mono, Function.comp_apply]

def integralMatrix : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => (exists_monoSum E ℤ e (E.band_mem ℤ n j)).choose i

def changeMatrix := (Int.castRingHom A).mapMatrix (integralMatrix E e)

lemma band_eq (j) : E.band A n j = monoSum E A e (fun i => changeMatrix E A e i j) := by
  rw [← extend_band E ℤ n (Int.castRingHom A),
    (exists_monoSum E ℤ e (E.band_mem ℤ n j)).choose_spec, extend_monoSum]
  rfl

lemma bandSec_eq (c) :
    E.bandSec A n c = monoSum E A e (changeMatrix E A e *ᵥ c) := by
  rw [bandSec_eq_sum]
  simp_rw [band_eq E A e]
  simp only [monoSum, Finset.smul_sum, smul_smul, mulVec, dotProduct, Finset.sum_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    by rw [mul_comm (c j)]

lemma det_unit_iff :
    IsUnit ((integralMatrix E e).det : A) ↔ IsUnit (changeMatrix E A e) := by
  rw [isUnit_iff_isUnit_det, changeMatrix, ← RingHom.map_det]
  rfl

section
variable [BandAPI] {p : Nat.Primes} (hp : E.Good p) (v : Abs (some p))
include hp v

lemma kb_unit : IsUnit (changeMatrix E KB e) := by
  apply mulVec_injective_iff_isUnit.mp
  intro x y h
  have zero : E.bandSec KB n (x-y) = 0 := by
    rw [map_sub, bandSec_eq E KB e, bandSec_eq E KB e, h, sub_self]
  rw [← sub_eq_zero]
  funext i
  have := (E.bandBound_good n hp v).lower (H := 0) (c := x-y) (fun P => by simp [zero]) i
  exact v.abs.eq_zero.mp (le_antisymm (by simpa only [one_mul] using this) (v.abs.nonneg _))

lemma v_unit : IsUnit (changeMatrix E v.V e) := by
  have := hp.smooth_V v
  apply mulVec_surjective_iff_isUnit.mp
  intro y
  let φ := v.V.subtype
  obtain ⟨c,hc⟩ := mulVec_surjective_iff_isUnit.mpr (kb_unit E e hp v) (φ ∘ y)
  have eq : E.bandSec KB n c = monoSum E KB e (φ ∘ y) := by
    rw [bandSec_eq E KB e, hc]
  have small := (E.theta_exists_extend_iff v n (E.bandSec_mem KB n c)).mp
    (by
      refine ⟨monoSum E v.V e y, ?_, ?_⟩
      · exact Submodule.sum_mem _ (fun _ _ => Submodule.smul_of_tower_mem _ _ (E.mono_mem _ _))
      · rw [extend_monoSum, eq])
  let x : Fin n → v.V := fun i => ⟨c i, by
    apply v.mem_V.mpr
    simpa using (E.bandBound_good n hp v).lower small i⟩
  refine ⟨x, ?_⟩
  have em : φ ∘ (changeMatrix E v.V e *ᵥ x) = φ ∘ y := by
    apply monoSum_injective
    rw [← extend_monoSum, ← bandSec_eq, extend_bandSec]
    exact eq
  exact funext fun i => Subtype.ext (congrFun em i)

end

lemma smooth_unit [BandAPI] [E.Smooth A] : IsUnit (changeMatrix E A e) := by
  rw [← det_unit_iff]
  refine unit E A (fun p hp => ?_)
  obtain ⟨v⟩ := (inferInstance : Nonempty (Abs (some p)))
  rw [← v.V_int_unit, det_unit_iff]
  exact v_unit E e hp v

def reindex (hn : 0 < n) : Fin n ≃ Pole n :=
  (Fintype.equivFinOfCardEq (Pole.card_of_pos hn)).symm

public theorem basis [BandAPI] : BandBasis where
  injective E A _ _ n := by
    intro x y h
    by_cases hn : 0 < n
    · let e := reindex hn
      rw [bandSec_eq E A e, bandSec_eq E A e] at h
      exact mulVec_injective_of_isUnit (smooth_unit E A e) (monoSum_injective E A e h)
    · exact funext fun i => (hn i.pos).elim
  surj E A _ _ n hn s hs := by
    let e := reindex hn
    obtain ⟨y,rfl⟩ := exists_monoSum E A e hs
    obtain ⟨x,rfl⟩ := mulVec_surjective_iff_isUnit.mpr (smooth_unit E A e) y
    exact ⟨x, bandSec_eq E A e x⟩

end OAI.NumberTheory.BSD.RADCOM.Curve.BandChange
