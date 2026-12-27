module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GraphPair
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cord.Honest
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Hodge.Stable

/-! # Duality on geometric meshes -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open scoped TensorProduct
open ExtQ Mesh Function

namespace ExtQ

variable {k K : Type} [Field k] [CharZero k] [Field K] [CharZero K]
  (σ : k →+* K)
  {V W Z : Type} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
  [AddCommGroup W] [Module ℚ W] [Module.Finite ℚ W]
  [AddCommGroup Z] [Module ℚ Z] [Module.Finite ℚ Z]

theorem covectors_changeV (y x) :
    covectors K V (changeV σ y) (changeV σ x) = σ (covectors k V y x) := by
  induction y using induction_emb <;> simp [*, covectors_emb]

theorem covectors_dualMap (f : V →ₗ[ℚ] W) (y x) :
    covectors k V (f.dualMap.baseChange k y) x =
      covectors k W y (f.baseChange k x) := by
  induction y using induction_emb with
  | add | smul => simp [*]
  | emb =>
    rw [baseChange_emb, covectors_emb, covectors_emb]
    induction x using induction_emb <;> simp [*]

variable (f : k ⊗[ℚ] V →ₗ[k] k ⊗[ℚ] W)

/-- Transpose using the covectors equivalence. -/
@[no_expose] def transpose :
    k ⊗[ℚ] Module.Dual ℚ W →ₗ[k] k ⊗[ℚ] Module.Dual ℚ V :=
  (covectors k V).symm.toLinearMap ∘ₗ f.dualMap ∘ₗ (covectors k W).toLinearMap

theorem covectors_transpose (y x) :
    covectors k V (transpose f y) x = covectors k W y (f x) := by
  simp [transpose]

theorem transpose_comp (g : k ⊗[ℚ] Z →ₗ[k] k ⊗[ℚ] V) :
    transpose (f ∘ₗ g) = transpose g ∘ₗ transpose f := by
  refine LinearMap.ext fun y => (covectors k Z).injective (LinearMap.ext fun x => ?_)
  rw [covectors_transpose, LinearMap.comp_apply, LinearMap.comp_apply,
    covectors_transpose, covectors_transpose]

theorem transpose_id :
    transpose (LinearMap.id (R := k) (M := k ⊗[ℚ] V)) = LinearMap.id := by
  refine LinearMap.ext fun y => (covectors k V).injective (LinearMap.ext fun x => ?_)
  rw [covectors_transpose]; rfl

theorem transpose_baseChange (a : V →ₗ[ℚ] W) :
    transpose (a.baseChange k) = a.dualMap.baseChange k := by
  refine LinearMap.ext fun y => (covectors k V).injective (LinearMap.ext fun x => ?_)
  rw [covectors_transpose, covectors_dualMap]

theorem changeL_transpose : changeL σ (transpose f) = transpose (changeL σ f) := by
  refine changeV_ext σ fun y => (covectors K V).injective (changeV_ext σ fun x => ?_)
  rw [changeL_changeV, covectors_changeV, covectors_transpose, covectors_transpose,
      changeL_changeV, covectors_changeV]

theorem exists_eval_covectors (e : Module.Dual k (k ⊗[ℚ] Module.Dual ℚ V)) :
    ∃ x, ∀ y, e y = covectors k V y x := by
  obtain ⟨x,h⟩ := (Module.evalEquiv k (k ⊗[ℚ] V)).surjective
      (e ∘ₗ (covectors k V).symm.toLinearMap)
  exact ⟨x, fun y => by simpa using (DFunLike.congr_fun h (covectors k V y)).symm⟩

end ExtQ

namespace Hodge

variable {V : Type} [AddCommGroup V] [Module ℂ V] {H : Hodge V}

private theorem dual_op_op (h : H.Good) {a : ℤ → ℤ → ℂ}
    (ha : ∀ n p m q, a (n+m) (p+q) = a n p * a m q)
    (h1 : a 0 0 = 1) (y x) :
    H.dual.op a y (H.op a x) = y x := by
  rw [h.op_dual]
  congr 1
  have hm : ∀ n p, a (-n) (-p) * a n p = 1 := by
    intro n p; rw [← ha, neg_add_cancel, neg_add_cancel, h1]
  exact DFunLike.congr_fun (h.op_comp_id (a := fun n p => a (-n) (-p)) hm) x

theorem Good.pulse_dual (h : H.Good) (p y x) :
    H.dual.pulse p y (H.pulse p x) = y x := by
  cases p
  · exact dual_op_op h signal_add (by simp [signal]) y x
  · exact dual_op_op h.swap signal_add (by simp [signal]) y x
  · exact dual_op_op h parity_add (by simp [parity]) y x

end Hodge

namespace Cord

section
variable {R V : Type} [CommRing R] {b : V → R →+* Qbar}
  {X : Cord (geo b)} {v w : V}

theorem MH.dual {H} (hx : X.MH v H) :
    X.dual.MH v (H.dual.comap (covectors ℂ (X v)).toLinearMap) := by
  have hg := hx.good.dual.comap (covectors ℂ (X v)).toLinearMap
    (covectors ℂ (X v)).bijective
  refine ⟨hg, fun p => LinearMap.ext fun y => (covectors ℂ (X v)).injective ?_⟩
  erw [show ⇑(covectors ℂ (X v)) = ⇑(covectors ℂ (X v)).toLinearMap from rfl,
    (H.dual.filtered_comap _).pulse hg hx.good.dual]
  refine LinearMap.ext fun x => ?_
  obtain ⟨x,rfl⟩ := (X.fly (.loop p)).surjective x
  erw [LinearEquiv.coe_coe, LinearEquiv.coe_coe, X.dual_fly_apply,
    hx.loop_apply, hx.good.pulse_dual]

theorem Flight.dual {ℓ g a} (hx : X.Flight v w ℓ g a) {d} (hd : d ∘ₗ a = .id) :
    X.dual.Flight v w ℓ g (transpose d) where
  joins := hx.joins
  gal := by
    rw [changeL_transpose]
    refine LinearMap.ext fun y => (covectors ℂ (X w)).injective (LinearMap.ext fun x => ?_)
    obtain ⟨x,rfl⟩ := (X.fly (.gal ℓ g hx.joins)).surjective x
    erw [LinearEquiv.coe_coe, X.dual_fly_apply, covectors_transpose, hx.gal_apply,
      ← LinearMap.comp_apply _ _ x, ← changeL_comp, hd, changeL_id]
    rfl

end

variable {X : Cord meshQ}

theorem star_star_changeV {W : Type} [AddCommGroup W] [Module ℚ W] (x : ℂ ⊗[ℚ] W) :
    changeV (starRingEnd ℂ) (changeV (starRingEnd ℂ) x) = x := by
  induction x <;> simp [*]

private theorem bar_dual {S T : Submodule ℂ (ℂ ⊗[ℚ] X.space)}
    (h : ∀ ⦃x⦄, x ∈ T → changeV (starRingEnd ℂ) x ∈ S) {y}
    (hy : covectors ℂ X.space y ∈ S.dualAnnihilator) :
    covectors ℂ X.space (changeV (starRingEnd ℂ) y) ∈ T.dualAnnihilator := by
  rw [Submodule.mem_dualAnnihilator] at hy ⊢
  intro x hx
  rw [← star_star_changeV x, covectors_changeV, hy _ (h hx), map_zero]

theorem Honest.flight_dual (hx : X.Honest) (ℓ g) :
    X.dual.Flight () () ℓ g (transpose (X.gal ℓ g⁻¹)) :=
  (hx.flight ℓ g).dual (LinearMap.ext (hx.inv_gal ℓ g))

theorem Honest.dual (hx : X.Honest) : X.dual.Honest := by
  refine honest_mk hx.mh.dual hx.flight_dual X.real.dualMap ?_ ?_ ?_ ?_ ?_ ?_
  · exact ⟨fun _ _ => bar_dual (hx.bar.w _),
      fun _ _ => bar_dual (hx.bar.g _), fun _ _ => bar_dual (hx.bar.f _)⟩
  · intro ℓ
    rw [inv_one, hx.one]
    exact transpose_id
  · intro ℓ g h
    rw [mul_inv_rev, hx.mul]
    exact transpose_comp _ _
  · intro ℓ y e
    obtain ⟨x,he⟩ := exists_eval_covectors e
    refine ((hx.cont ℓ x (covectors _ X.space y)).comp continuous_inv).congr fun g => ?_
    exact ((he _).trans (covectors_transpose ..)).symm
  · intro ℓ
    rw [← transpose_baseChange, hx.real.gal,
      inv_eq_of_mul_eq_one_right qbarConj_mul_qbarConj]
  · intro i y hy
    change covectors ℂ X.space y ∈ (X.hodge.F (1-i)).dualAnnihilator at hy
    change covectors ℂ X.space ((X.real.dualMap).baseChange ℂ (changeV (starRingEnd ℂ) y)) ∈
      (X.hodge.F (1-i)).dualAnnihilator
    rw [Submodule.mem_dualAnnihilator] at hy ⊢
    intro x hm
    rw [covectors_dualMap, ← star_star_changeV x, ← changeV_baseChange, covectors_changeV,
      hy _ (hx.real.filtration _ hm), map_zero]

theorem Honest.real_dual (hx : X.Honest) :
    X.dual.real = X.real.dualMap := by
  let ℓ : Nat.Primes := default
  apply inj_bc ℚ_[ℓ.val]
  dsimp only
  rw [hx.dual.real.gal, (hx.flight_dual _ _).eq, ← transpose_baseChange, hx.real.gal,
    inv_eq_of_mul_eq_one_right qbarConj_mul_qbarConj]

theorem honest_dual_iff : X.dual.Honest ↔ X.Honest :=
  ⟨fun h => h.dual.of_injective (over_evalEquiv X) (Module.evalEquiv ..).injective,
    Honest.dual⟩

end Cord
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
