module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.HOne
public import OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.Purity
import OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.PicTate
import OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.AdicCoord
import OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.Absolute
import OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.EtAbsolute

/-!
# No fixed vectors via purity at high Frobenius
-/

noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Mu

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Function

open OAI.NumberTheory.Transcendence.PeriodRelations.EffectivePlaces OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass Filter Deep

section

lemma one_decl {K : Type*} [Field K] [CharZero K] {q a : ℕ} (hq : 1 < q)
    (ha : a = 1 ∨ a = q) : ¬ Weighs q 1 (a : K) := by
  intro h
  rcases ha with rfl|rfl
  · rw [Nat.cast_one] at h
    exact one_ne_zero (h.unique Weighs.one hq)
  · have : Weighs a 2 (a : K) := by
      refine ⟨natCast_mem _ _, fun σ => ?_⟩
      change ‖σ (a : (algebraicClosure ℚ K))‖ ^ 2 = _
      simp
    exact absurd (h.unique this hq) (by norm_num)

variable {k : Type} [Field k] [IsAlgClosed k] (X : SchFT k)
  [IsProjective X.π] {ℓ : ℕ} [Fact ℓ.Prime]

lemma toRat_one_inj (hℓ : (ℓ : k) ≠ 0) :
    Injective (Et.tower X.X ℓ 1).toRat := by
  have := IsProjective.isProper X.π
  obtain ⟨z⟩ := EtBasis.nonempty hℓ
  intro x y h
  apply (expZ z X.π 1).injective
  apply (toPicZ_bijective X.π (.of_field X.π hℓ)).1
  apply Tate.toRat_injective
  rw [← toPicQ_toQ, ← toPicQ_toQ, ← expQ_toRat, ← expQ_toRat, h]

variable [FFAlg k] [Smooth X.π] [Purity]

lemma no_eigen (p : ℕ) [Fact p.Prime] [CharP k p]
    (hℓ : (ℓ : k) ≠ 0) {n : ℕ} (hn : 0 < n)
    (f : X ⟶ X) (hf : IsFrob p n f) {a : ℕ} (ha : a = 1 ∨ a = p ^ n)
    (x : Et.cohomZ X.X ℓ 1) (hx : Et.pullZ ℓ 1 f.hom x = a • x) : x = 0 := by
  apply toRat_one_inj X hℓ
  rw [map_zero]
  by_contra ne
  apply one_decl (K := ℚ_[ℓ]) (one_lt_pow₀ (Fact.out (p:=p.Prime)).one_lt hn.ne') ha
  refine (Purity.pure k p hℓ).eigen ⟨inferInstance,inferInstance⟩ hn hf ?_
  refine Module.End.hasEigenvalue_of_hasEigenvector ⟨?_,ne⟩
  rw [Module.End.mem_eigenspace_iff]
  rw [Nat.cast_smul_eq_nsmul, ← map_nsmul, ← hx]
  exact (Et.pullTower ℓ 1 f.hom).rat_toRat x

end

public instance [Purity] : HOne where
  fixed {k} _ _ _ p _ _ X _ _ {ℓ} _ hℓ := by
    filter_upwards [highly_pos, highFrob_isFrob p X, highFrob_absPower p X]
      with n hn hf eq x hx
    apply no_eigen X p hℓ hn _ hf (.inl rfl)
    have : Et.pullZ ℓ 1 (absPower p X n) x = x := by rw [absPower, etZ_absolute]; rfl
    rw [one_smul]
    rwa [← eq, etZ_comp, LinearMap.comp_apply, hx] at this
  fixed_mu {k} _ _ _ p _ _ X _ _ {ℓ} _ hℓ := by
    filter_upwards [highly_pos, highFrob_isFrob p X, highFrob_absPower p X]
      with n hn hf eq x hx
    obtain ⟨z⟩ := EtBasis.nonempty hℓ
    obtain ⟨y,rfl⟩ := (expZ z X.π 1).surjective x
    rw [map_eq_zero_iff _ (expZ z X.π 1).injective]
    apply no_eigen X p hℓ hn _ hf (.inr rfl)
    apply (expZ z X.π 1).injective
    have h := pullZ_expZ z X.π (highFrob p X n).hom y
    rw [SFT.Hom.over] at h
    rw [map_nsmul, ← h]
    exact (congrArg _ hx.symm).trans (by rw [← pullZ_comp_apply, eq, absPower, pullZ_absolute])

end OAI.AlgebraicGeometry.FunctionFieldBSD.Mu
