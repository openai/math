module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.EvalDisc
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.ReductionLength
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.InfRank
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.GroupTheory.FiniteAbelian.Basic

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

/-!
# Finite test estimates

On cyclic coefficients use the exact rank formula
including the torsion loss. The upper bounds extend
immediately through direct sums.
-/

namespace BSD.P2.Realization
open Log P3 Vol SharedCat CoeffMod

variable (R : Realization) {X Y : Raw R.A}
variable (m : ℕ)

lemma elen_cyc_impl (hm : 0 < m) (X : Raw R.A) :
    elen ((R.eval.obj (cyc m)).obj X) =
      ENNReal.ofReal (R.rankA.raw (𝟙 X) * Real.log m) := by
  rw [← elen_iso (R.redIso m X), Lat.elen_red _ _ hm,
    R.rankA_raw, R.evalLat.map_id, Lat.rank_id]

lemma erk_cyc_impl (hm : 0 < m) (f : X ⟶ Y) :
    erk ((R.eval.obj (cyc m)).map f) ≤
      ENNReal.ofReal (R.rankA.raw f * Real.log m) := by
  rw [← erk_epi_comp (R.redIso m X).hom, ← R.redIso_natural, erk_comp_mono,R.rankA_raw]
  exact Lat.Hom.erk_red_map_le _ _ _ hm

abbrev backlash (f : X ⟶ Y) :=
  (R.evalLat.map f).backlash (R.integral_evalLat f)

lemma backlash_finite (f : X ⟶ Y) : elen (R.backlash f) ≠ ⊤ :=
  Lat.Hom.backlash_finite _ _

lemma reduction_length (hm : 0 < m) (f : X ⟶ Y) :
    (erk ((R.eval.obj (cyc m)).map f)).toReal =
      R.rankA.raw f * Real.log m - torsLen (R.backlash f) m := by
  rw [← erk_epi_comp (R.redIso m X).hom, ← R.redIso_natural, erk_comp_mono, R.rankA_raw]
  exact Lat.Hom.reduction_length _ _ _ hm

lemma erk_eval_lower_impl (f : X ⟶ Y) :
    ∃ C : ℝ, ∀ m : ℕ, 1 < m →
      ENNReal.ofReal (R.rankA.raw f * Real.log m - C) ≤
        erk ((R.eval.obj (cyc m)).map f) := by
  refine ⟨(elen (R.backlash f)).toReal, fun m hm => ENNReal.ofReal_le_of_le_toReal ?_⟩
  rw [reduction_length R m (by omega)]
  exact sub_le_sub le_rfl (torsLen_bound (R.backlash_finite f) _)

lemma sum_cyc (M : ModuleCat ℤ) [Finite M] :
    ∃ (I : Type) (_ : Fintype I) (m : I → ℕ), (∀ i, 0 < m i) ∧
      Nonempty (M ≅ ⨁ fun i => cyc (m i)) ∧
      Real.log (Nat.card M) = ∑ i, Real.log (m i) := by
  obtain ⟨I,inst,m,h,⟨e⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' M
  have p (i) := zero_lt_one.trans (h i)
  let g : M ≃+ ∀ i, ZMod (m i) := e.trans (DirectSum.addEquivProd _)
  refine ⟨I,inst,m,p,⟨g.toIntLinearEquiv.toModuleIso ≪≫ (ModuleCat.biproductIsoPi (fun i => cyc (m i))).symm⟩,?_⟩
  rw [Nat.card_congr g.toEquiv,Nat.card_pi]
  simp only [Nat.card_zmod,Nat.cast_prod]
  exact Real.log_prod (fun i _ => Nat.cast_ne_zero.mpr (p i).ne')

lemma elen_eval_obj_impl (M : ModuleCat ℤ) [Finite M] (X : Raw R.A) :
    elen ((R.eval.obj M).obj X) =
      ENNReal.ofReal (R.rankA.raw (𝟙 X) * Real.log (Nat.card M)) := by
  obtain ⟨I,_,m,p,⟨e⟩,g⟩ := sum_cyc M
  let F := R.eval.flip.obj X
  change elen (F.obj M) = _
  rw [elen_iso (F.mapIso e ≪≫ F.mapBiproduct _),elen_biproduct,
    g, Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg]
  · exact Finset.sum_congr rfl fun i _ => R.elen_cyc_impl _ (p i) _
  · exact fun i _ => mul_nonneg (R.rankA.raw_nonneg _)
      (Real.log_nonneg (by exact_mod_cast Nat.succ_le_of_lt (p i)))

private lemma erk_app_sum {C D : Type*} [Category* C] [Abelian C]
    [Category* D] [Abelian D] [LengthInf D] {F G : C ⥤ D} [F.Additive]
    (τ : F ⟶ G) {I : Type} [Fintype I] (N : I → C) {M : C} (e : M ≅ ⨁ N) :
    erk (τ.app M) ≤ ∑ i, erk (τ.app (N i)) := by
  rw [← erk_comp_mono _ (G.map e.hom), ← τ.naturality,erk_epi_comp,
    ← Category.id_comp (τ.app _), ← F.map_id, ← biproduct.total,
    F.map_sum, Preadditive.sum_comp]
  refine (erk_sum_le ..).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [F.map_comp, Category.assoc, τ.naturality]
  exact (erk_comp_le_right ..).trans (erk_comp_le_left ..)

lemma erk_eval_le_impl (M : ModuleCat ℤ) [Finite M] (f : X ⟶ Y) :
    erk ((R.eval.obj M).map f) ≤
      ENNReal.ofReal (R.rankA.raw f * Real.log (Nat.card M)) := by
  obtain ⟨I,_,m,p,⟨e⟩,g⟩ := sum_cyc M
  rw [g, Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg]
  · exact (erk_app_sum (R.eval.flip.map f) _ e).trans
      (Finset.sum_le_sum fun i _ => R.erk_cyc_impl _ (p i) _)
  · exact fun i _ => mul_nonneg (R.rankA.raw_nonneg _)
      (Real.log_nonneg (by exact_mod_cast Nat.succ_le_of_lt (p i)))

end BSD.P2.Realization

end OAI.NumberTheory.BirchSwinnertonDyer
