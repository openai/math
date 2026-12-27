module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.OneMotive.Endpoint

/-!
# Construction of the action

Here we prove existence of a coefficient satisfying the specifications
for the endpoints. This part is purely the passage from integral
representatives of the actions to the actual ℤp matrices, and
continuity. We work under geometric hypotheses to be verified
separately (including a single conjugation matrix working at all levels).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.OneMotive.Coefficient

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.Matrix Matrix Filter Topology

variable {Y : GS ℚ} {a : Shape} (M : OneMotive Y a) [HasEndpoints Y]
variable [Module.Free ℤ Y.betti] [Module.Finite ℤ Y.betti]
variable (p : Nat.Primes)

def Lifts (σ : GalAbs ℚ) (A : Matrix M.shape M.shape ℤ_[p]) : Prop :=
  ∀ (k : ℕ) (X : Matrix M.shape M.shape ℤ),
    M.TransformMat σ ((p : ℕ) ^ k) X →
      A.map (PadicInt.toZModPow k) = X.castInt _

private lemma int_seq (f : ℕ → ℤ)
    (h : ∀ k, (f k : ZMod ((p : ℕ) ^ k)) = (f (k+1) : ZMod ((p : ℕ) ^ k))) :
    ∃ z : ℤ_[p], ∀ k, PadicInt.toZModPow k z = f k := by
  simp only [ZMod.intCast_eq_intCast_iff_dvd_sub, Nat.cast_pow] at h
  exact ⟨_, PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub f p h⟩

lemma exists_lifts (σ : GalAbs ℚ) : ∃ A, Lifts M p σ A := by
  have hne (k : ℕ) : (p : ℕ) ^ k ≠ 0 := pow_ne_zero _ p.prop.ne_zero
  choose X hX using (fun k => M.exists_transformMat σ (hne k))
  have hij (i j : M.shape) : ∃ z : ℤ_[p], ∀ k, PadicInt.toZModPow k z = X k i j := by
    apply int_seq p (fun k => X k i j)
    intro k
    have h := (hX k).mod_eq
      ((hX (k+1)).weaken (pow_dvd_pow _ (Nat.le_succ _)) (hne _)) (hne k)
    exact congrArg (fun A => A i j) h
  choose A hA using hij
  refine ⟨.of A, fun k Z h => Eq.trans ?_ ((hX k).mod_eq h (hne k))⟩
  exact Matrix.ext fun i j => hA i j k

section monoid

variable (A : GalAbs ℚ → Matrix M.shape M.shape ℤ_[p])
variable (hA : ∀ σ, Lifts M p σ (A σ))
include hA

omit [HasEndpoints Y] [Module.Free ℤ Y.betti] [Module.Finite ℤ Y.betti] in
lemma lifts_of_transform (σ : GalAbs ℚ) (C : Matrix M.shape M.shape ℤ)
    (h : ∀ k : ℕ, M.TransformMat σ ((p : ℕ) ^ k) C) :
    A σ = C.castInt _ := by
  ext i j
  rw [castInt_apply]
  refine PadicInt.ext_of_toZModPow.mp fun k => ?_
  rw [map_intCast]
  exact congrArg (fun X => X i j) (hA σ k C (h k))

omit [HasEndpoints Y] [Module.Free ℤ Y.betti] [Module.Finite ℤ Y.betti] in
lemma lifts_one : A 1 = 1 := by
  rw [lifts_of_transform M p A hA 1 1 (fun _ => .one), castInt_one]

lemma lifts_mul (σ τ : GalAbs ℚ) : A (σ * τ) = A σ * A τ := by
  ext i j
  refine PadicInt.ext_of_toZModPow.mp fun k => ?_
  have hn : (p : ℕ) ^ k ≠ 0 := pow_ne_zero _ p.prop.ne_zero
  obtain ⟨X, hX⟩ := M.exists_transformMat σ hn
  obtain ⟨Z, hZ⟩ := M.exists_transformMat τ hn
  suffices (A (σ * τ)).map (PadicInt.toZModPow k) =
      (A σ * A τ).map (PadicInt.toZModPow k) from
    congrArg (fun U => U i j) this
  rw [hA _ _ _ (hX.mul hZ), Matrix.map_mul, hA _ _ _ hX, hA _ _ _ hZ, castInt_mul]

end monoid

private lemma continuous_padic {S : Type*} [TopologicalSpace S] (f : S → ℤ_[p])
    (h : ∀ x k, ∀ᶠ y in 𝓝 x,
      PadicInt.toZModPow k (f y) = PadicInt.toZModPow k (f x)) :
    Continuous f := by
  refine continuous_iff_continuousAt.mpr fun x => Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hp : 1 < ((p : ℕ) : ℝ) := by exact_mod_cast p.prop.one_lt
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (inv_lt_one_of_one_lt₀ hp)
  rw [inv_pow, ← zpow_natCast, ← zpow_neg] at hk
  filter_upwards [h x k] with y hy
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ?_ hk
  rw [PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow,
      RingHom.mem_ker, map_sub, hy, sub_self]

variable (hc : ∀ (σ : GalAbs ℚ) (x : Y.pts (AlgebraicClosure ℚ)),
  ∀ᶠ τ in 𝓝 σ, τ • x = σ • x)
include hc

lemma continuous_lifts (A : GalAbs ℚ → Matrix M.shape M.shape ℤ_[p])
    (hA : ∀ σ, Lifts M p σ (A σ)) :
    Continuous A := by
  refine continuous_matrix fun i j => continuous_padic p _ fun σ k => ?_
  have hn : (p : ℕ) ^ k ≠ 0 := pow_ne_zero _ p.prop.ne_zero
  obtain ⟨X, hX⟩ := M.exists_transformMat σ hn
  have hcol : ∀ᶠ τ in 𝓝 σ, ∀ b, M.Transform τ ((p : ℕ)^k) (Pi.single b 1) (X.col b) := by
    refine eventually_all.mpr fun b => ?_
    filter_upwards [hc σ (M.endpoint ((p : ℕ)^k) (Pi.single b 1))] with τ hτ
    exact ⟨(hX.col b).1, (hX.col b).2.trans hτ.symm⟩
  filter_upwards [hcol] with τ hτ
  exact congrArg (fun U => U i j)
    ((hA τ k X (.of_col hτ)).trans (hA σ k X hX).symm)

variable (C : Matrix M.shape M.shape ℤ)
variable (hC : ∀ n, n ≠ 0 → M.TransformMat qbarConj n C)
include hC

lemma exists_spec : ∃ d, Spec M d := by
  choose A hA using (fun p σ => exists_lifts M p σ)
  exact ⟨{
    conj := C
    act := fun p => {
      toFun := A p
      map_one' := lifts_one M p _ (hA p)
      map_mul' := lifts_mul M p _ (hA p) }
    continuous_act := fun p => continuous_lifts M p hc _ (hA p)
    act_conj := fun p => lifts_of_transform M p _ (hA p) _ C
      (fun _ => hC _ (pow_ne_zero _ p.prop.ne_zero)) }, hA⟩

lemma chosen_spec : Spec M (chosen M) :=
  Classical.epsilon_spec (exists_spec M hc C hC)

lemma chosen_conj : M.cof.conj = C := by
  let p : Nat.Primes := ⟨2, Nat.prime_two⟩
  apply castInt_injective ℤ_[p]
  rw [← M.cof.act_conj]
  exact lifts_of_transform M p _ (chosen_spec M hc C hC p) _ C
    (fun _ => hC _ (pow_ne_zero _ p.prop.ne_zero))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.OneMotive.Coefficient
