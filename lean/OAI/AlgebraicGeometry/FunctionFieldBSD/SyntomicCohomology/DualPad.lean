module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CrystallineCohomology.Scalar
public import OAI.NumberTheory.Transcendence.Geo.Smooth.RingTangent

/-! # p-adic properties for dual numbers -/

public section

variable {R k : Type} [CommRing R] [CommRing k] {p : ℕ}

open OAI.NumberTheory.Transcendence

namespace DualNumber

lemma cast_dvd (x : R[ε]) :
    (p : R[ε]) ∣ x ↔ (p : R) ∣ x.fst ∧ (p : R) ∣ x.snd := by
  constructor
  · rintro ⟨y,rfl⟩; simp
  · rintro ⟨⟨a,ha⟩,b,hb⟩
    refine ⟨⟨a, b⟩, TrivSqZeroExt.ext ?_ ?_⟩
    · exact ha
    · change x.snd = (p : R) * b + 0 * a
      simpa only [zero_mul, add_zero] using hb

lemma smodEq_iff {n : ℕ} (x y : R[ε]) :
    x ≡ y [SMOD powerIdeal p R[ε]^n • (⊤ : Submodule R[ε] R[ε])] ↔
      x.fst ≡ y.fst [SMOD powerIdeal p R^n • (⊤ : Submodule R R)] ∧
      x.snd ≡ y.snd [SMOD powerIdeal p R^n • (⊤ : Submodule R R)] := by
  simp only [ModPower.smodEq_iff, ModPower.mk_eq_mk, ← Nat.cast_pow, cast_dvd]
  rfl

lemma adicComplete (p : ℕ) (R : Type) [CommRing R]
    [IsAdicComplete (powerIdeal p R) R] :
    IsAdicComplete (powerIdeal p R[ε]) R[ε] where
  haus' x h := by
    simp only [smodEq_iff] at h
    exact TrivSqZeroExt.ext (IsHausdorff.haus' _ (fun n => (h n).1))
      (IsHausdorff.haus' _ (fun n => (h n).2))
  prec' f h := by
    simp only [smodEq_iff] at h
    obtain ⟨a,ha⟩ := IsPrecomplete.prec' (fun n => (f n).fst) (fun e => (h e).1)
    obtain ⟨b,hb⟩ := IsPrecomplete.prec' (fun n => (f n).snd) (fun e => (h e).2)
    exact ⟨⟨a,b⟩,fun n => (smodEq_iff ..).mpr ⟨ha n,hb n⟩⟩

end DualNumber

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Crystal
open DualNumber

lemma Reduction.dual {r : R →+* k} (h : Reduction p r) :
    Reduction p (mapCoeff r) where
  surjective y := by
    obtain ⟨a,ha⟩ := h.surjective y.fst
    obtain ⟨b,hb⟩ := h.surjective y.snd
    exact ⟨⟨a,b⟩, TrivSqZeroExt.ext ha hb⟩
  eq_zero := by
    intro x; rw [cast_dvd, TrivSqZeroExt.ext_iff]; simp [h.eq_zero]

end OAI.AlgebraicGeometry.FunctionFieldBSD.Crystal
