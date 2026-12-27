module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Scale.Change
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Res
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Special
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron.Impl.ResPeriodImpl


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Scale
open Common CategoryTheory Module BSDSpec.Abelian

variable {K : Type} [Field K] [NumberField K] [Places K] {d : ℕ}
  (A : AV K) (b : A.spec.LieBasis d) (p : Nat.Primes)

local notation "X" => A.res ℚ
local notation "I" => Volume.Fiber K p
local notation "v" => ratPlace p

attribute [local instance] Volume.fiberAlg Volume.fiberAlg' LocalFld.finiteDimensional

section determinant

lemma lattice_res (x) :
    x ∈ lattice X v ↔ ∀ w : I, tangent A p x w ∈ lattice A w.val := by
  exact ((Neron.Impl.product ((X).locAV v) _ (split A p)).1 x).trans (forall_congr' fun w =>
    ((Neron.Impl.model_outputs ℚ_[p] (A.locAV w.val)).1 _).symm)

open LocalVolume

variable (D : Family A b) (D' : Family (A.res ℚ) (carried A b))

private lemma det_mapped_bases {k V W J : Type} [Field k]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    [Fintype J] [DecidableEq J] (u : Basis J k V) (e : V ≃ₗ[k] V) (c : V ≃ₗ[k] W) :
    (u.map c).det ((u.map e).map c) = e.toLinearMap.det := by
  have id : c.symm ∘ ((u.map e).map c) = e.toLinearMap ∘ u :=
    funext fun i => by simp
  rw [Basis.det_map, id, Basis.det_comp, Basis.det_self, mul_one]

lemma correction_det :
    ‖(Volume.changeFrame p (frame A b D)).toLinearMap.det‖ =
      term X (carried A b) D' v := by
  let P := Volume.Space K d p
  let c : (Fin _ → ℚ_[p]) ≃ₗ[ℚ_[p]] P :=
    (coords X (carried A b) v).symm.trans (columns A b p)
  let f := Volume.changeFrame p (frame A b D)
  let e := change X _ _ (D' v)
  let u := Pi.basisFun ℚ_[p] (Fin (Fintype.card (Volume.Index K d)))
  let z := u.map c
  let y := (u.map e).map c
  rw [Volume.transfer z y f]
  · have hdet : z.det y = e.toLinearMap.det := det_mapped_bases u e c
    rw [hdet, term, ← det, FPlace.localDegree_rat, pow_one]
  intro x
  have hy : (∀ i, ‖y.repr x i‖ ≤ 1) ↔
      (columns A b p).symm x ∈ lattice X v := by
    refine Iff.trans ?_ (mem X _ _ (D' v) _).symm
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    rfl
  have hz (z') : (∀ i, ‖z.repr z' i‖ ≤ 1) ↔ ∀ w, ‖z' w‖ ≤ 1 := by
    obtain ⟨t, rfl⟩ := (columns A b p).surjective z'
    have := mem_box_res A b p t
    simp only [mem_box, pi_norm_le_iff_of_nonneg zero_le_one] at this ⊢
    simp only [z, c, Basis.map_repr, LinearEquiv.trans_apply, LinearEquiv.symm_trans_apply]
    erw [(columns A b p).symm_apply_apply t]
    exact this
  rw [hy, hz, lattice_res]
  obtain ⟨t, rfl⟩ := (columns A b p).surjective x
  rw [LinearEquiv.symm_apply_apply]
  exact forall_congr' fun w => mem A b _ (D w.val) _

lemma correction :
    term X (carried A b) D' v = ∏ w : I, term A b D w.val := by
  rw [← correction_det A b p D, ← Volume.prod_mass, ← term_eq]

theorem period_res : (A.res ℚ).period = A.period := by
  obtain ⟨b⟩ := (lieBasis_iff A _).mpr rfl
  simpa using assemble A b (c := 1) (c' := 1)
    (by simp [Function.HasFiniteMulSupport]) (by simp [Function.HasFiniteMulSupport])
    (fun D D' n => by simpa only [Pi.one_apply, mul_one] using correction A b n D D')

end determinant

section layers
open IsLocalRing GS Function
open scoped LocalIntAlgebra

variable {F : Type} [NontriviallyNormedField F] [LocalFld F]

/-- Total special-fibre point count. -/
abbrev tot (Y : AV F) := Nat.card (Y.special.pts (LocalRes F))

lemma push_quot {R S : Type} [CommRing R] [CommRing S] (i : R →+* S)
    (m : Ideal R) (n : Ideal S) (h : m.map i = n) :
    ∃ g, RingPushout i (Ideal.Quotient.mk m) (Ideal.Quotient.mk n) g := by
  refine ⟨Ideal.quotientMap n i (Ideal.map_le_iff_le_comap.mp h.le), .mk rfl ?_⟩
  intro D _ a b eq
  have ker : n ≤ RingHom.ker a := by
    rw [← h, Ideal.map_le_iff_le_comap]
    change m ≤ RingHom.ker (a.comp i)
    rw [eq]
    exact fun x hx => (congrArg b (Ideal.Quotient.eq_zero_iff_mem.mpr hx)).trans (map_zero b)
  exact ⟨_, ⟨Ideal.Quotient.lift_comp_mk _ a ker,
    (RingHom.cancel_right Ideal.Quotient.mk_surjective).mp eq⟩,
    fun _ hu => (RingHom.cancel_right Ideal.Quotient.mk_surjective).mp hu.1⟩

lemma tot_res [NormedAlgebra ℚ_[p] F] (Y : AV F) (hd : finrank F Y.Lie = d) :
    tot (Y.res ℚ_[p]) = tot Y *
      ((Nat.card (LocalRes F)) ^ d) ^ (localRam ℚ_[p] F - 1) := by
  let R := LocalInt ℚ_[p]
  let S := LocalInt F
  obtain ⟨u, hu⟩ : ∃ u : (Y.res ℚ_[p]).localNeron.scheme.bc (algebraMap R S) ⟶ Y.localNeron.scheme,
      IsResEval u := (Neron.Impl.model_outputs ..).2.2
  obtain ⟨g, h⟩ := push_quot (algebraMap R S) (maximalIdeal R) _ (LocalFld.map_maximalIdeal ℚ_[p] F)
  have e : finrank S Y.localNeron.scheme.Lie = d :=
    Y.localNeron.isBaseChange_lie.finrank_eq.symm.trans hd
  exact (Nat.card_congr (Equiv.ofBijective _ (hu.bijective h))).trans
    (layers Y.localNeron.scheme (Module.finBasisOfFinrankEq _ _ e) _ (NeZero.pos (localRam ℚ_[p] F)))

lemma tot_product (Y : AV F) {ι : Type} [Fintype ι] (Z : ι → AV F)
    (e : Y.toGS ≅ GS.pi (fun i => (Z i).toGS)) : tot Y = ∏ i, tot (Z i) := by
  have sp : Y.special ≅ GS.pi (fun i => (Z i).special) := by
    refine ⟨piLift (fun i => Y.specialMap (Z i) (e.hom ≫ piπ _ i)),
      ∑ i, piπ (fun i => (Z i).special) i ≫ (Z i).specialMap Y (piι (fun i => (Z i).toGS) i ≫ e.inv),
      ?_, pi_ext fun i => ?_⟩
    · simp_rw [Preadditive.comp_sum, ← Category.assoc (piLift _), piLift_π, ← AV.specialMap_comp,
        Category.assoc, ← Category.assoc (piπ ..)]
      rw [← map_sum, ← Preadditive.comp_sum, ← Preadditive.sum_comp, pi_total]
      simp
    · rw [Category.assoc, piLift_π, Preadditive.sum_comp]
      simp_rw [Category.assoc, ← AV.specialMap_comp, Category.assoc, e.inv_hom_id_assoc]
      rw [Finset.sum_eq_single i]
      · simp [piι_π_same]
      · intro j _ hj
        rw [piι_π_ne _ hj, map_zero, Limits.comp_zero]
      · simp
  unfold tot
  rw [← Nat.card_pi]
  exact Nat.card_congr (GS.isoPt sp _).toEquiv

end layers

/-- Neutral component point count. -/
abbrev n (w : FPlace K) :=
  Nat.card ((A.locAV w).special.neutral.pts (LocalRes w.Completion))

lemma tot_eq (w : FPlace K) : tot (A.locAV w) = A.tamagawa w * n A w :=
  (A.locAV w).card_special

lemma neutral_res :
    n X v = ∏ w : I, w.val.q ^ ((localRam ℚ_[p] w.val.Completion - 1)*A.dim) * n A w.val := by
  apply Nat.eq_of_mul_eq_mul_left ((X).tamagawa_pos v)
  rw [← tot_eq, tot_product _ _ (split A p), AV.tamagawa_res, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun w _ => ?_
  have hd : finrank w.val.Completion (A.locAV w.val).Lie = A.dim :=
    A.toGS.finrank_lieOver_eq
  refine (tot_res p _ hd).trans ?_
  rw [tot_eq, w.val.card_localRes, ← pow_mul, Nat.mul_comm A.dim]
  ac_rfl

lemma denominator :
    p.val ^ (X).dim = ∏ w : I, w.val.q ^ (localRam ℚ_[p] w.val.Completion*A.dim) := by
  have d' : (X).dim = (∑ w : I, w.val.localDegree) * A.dim := by
    rw [FPlace.sum_localDegree, FPlace.localDegree_rat, one_mul, ← GS.finrank_lie, ← GS.finrank_lie,
      finrank_mul_finrank]
    exact (A.toGS.resLie ℚ).finrank_eq
  rw [d', Finset.sum_mul, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [← w.val.card_localRes, card_localRes_eq_pow ℚ_[p], card_localRes_padic,
    ← pow_mul, ← Nat.mul_assoc, Nat.mul_comm (localDeg ..), localRam_mul_localDeg,
    ← w.val.relDegree_rat, ← (Volume.tower p w).finrank_fin]
  rfl

lemma normalized :
    n X v / ((p.val ^ (X).dim : ℕ) : ℚ) = ∏ w : I, n A w.val / (w.val.q : ℚ)^A.dim := by
  rw [neutral_res, denominator, Nat.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun w _ => ?_
  let e := localRam ℚ_[p] w.val.Completion
  have : e * A.dim = (e-1)*A.dim + A.dim :=
    by rw [← Nat.succ_mul, ← Nat.pred_eq_sub_one, Nat.succ_pred_eq_of_pos (NeZero.pos e)]
  push_cast
  rw [this, pow_add, mul_div_mul_left _ _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr w.val.q_pos.ne'))]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Scale
