module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Register
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SampleIVWind

/-!
# Lucidity of higher samples

Even the one-twist elliptic kernel.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Coeff

open _root_.CategoryTheory CategoryTheory Common TruncPath
open scoped Analytic _root_.Matrix

open Hodge Filter

/-- A stronger residual test, available in the higher range. -/
structure UniformResidual (A : Coeff) : Prop where
  weil (p : Nat.Primes) (d : ℤ) (hd : 0 < d) :
    ∀ᶠ ℓ in cofinite, ∀ w : WeilP p, w.deg = d →
      ∀ n x, A.modAct ℓ n w.gal *ᵥ x = x → x = 0

lemma UniformResidual.detected : Detectable UniformResidual := by
  intro A t h
  constructor
  intro p d hd
  filter_upwards [eventually_all.mpr fun i => (h i).weil p (d+d) (add_pos hd hd)]
    with ℓ e w rfl n x hx
  funext i
  obtain ⟨l,r⟩ := (t i).read (ZMod (ℓ.val ^ n))
  rw [← r x, Pi.zero_apply, ← map_zero l]
  refine congrArg l (e i (w*w) rfl n _ ?_)
  apply (t i).modFixed
  · rw [← gaussChar_eq_one, WeilP.gal_mul, map_mul, map_mul]
    rcases Int.units_eq_one_or (gaussChar ((ratPlace p).loc w.gal)) with h|h <;> simp [h]
  · rw [modAct, WeilP.gal_mul, map_mul, map_mul, Matrix.map_mul, ← Matrix.mulVec_mulVec]
    unfold modAct at hx
    rw [hx,hx]

lemma UniformResidual.bounded {A : Coeff} (h : UniformResidual A)
    (p : Nat.Primes) (d : ℕ) :
    ∀ᶠ ℓ in cofinite, ∀ K : Base p, localDeg ℚ_[p] K ≤ d → ∀ n x,
      (∀ g, A.modAct ℓ n (K.iota g) *ᵥ x = x) → x = 0 := by
  filter_upwards [(eventually_all_finite (Set.finite_Ioc 0 (d : ℤ))).mpr
    fun e he => h.weil p e he.1] with ℓ r K k n x hx
  exact r (wOver K).deg ⟨deg_wOver K, Int.ofNat_le.mpr k⟩ (wOver K) rfl n x (hx (localFrob K))

private lemma modAct_fixed {A : Coeff} {p ℓ : Nat.Primes} {g : GalAbs ℚ_[p]}
    (h : IsUnit (1 - (A.atPrime p ℓ).act g)) (n x)
    (hx : A.modAct ℓ n g *ᵥ x = x) : x = 0 := by
  have u := h.map (PadicInt.toZModPow n).mapMatrix
  rw [map_sub, map_one] at u
  obtain ⟨a,ha⟩ := u
  rw [← Matrix.one_mulVec x, ← a.inv_mul, ← Matrix.mulVec_mulVec, ha]
  change _ *ᵥ (1 - A.modAct ℓ n g) *ᵥ x = _
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, hx, sub_self, Matrix.mulVec_zero]

end BSD.P4.Coeff

namespace BSD.P6.SampleSeed

open Common Hodge P4 Coeff

variable (Y : SampleSeed) (n : ℕ)

lemma uniformResidual (hm : Y.major (n+1)) : (Y.obj n).UniformResidual where
  weil p d hd := (Y.residual_all n hm p d hd).mono fun _ h w hw => modAct_fixed (h w hw)

lemma lucid : (Y.obj n).Lucid := by
  by_cases hm : Y.major (n + 1)
  · constructor
    · exact fun K _ => (Y.windy n hm _).fixed_zero K
    · exact fun K => (Y.windy n hm _).here K
    · intro p K
      exact ((Y.uniformResidual n hm).bounded p _).mono (fun _ h => h K le_rfl)
  cases Y <;> cases n <;> simp [major] at hm
  exact Coeff.Lucid.cof _

end BSD.P6.SampleSeed

end OAI.NumberTheory.BirchSwinnertonDyer
