module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Scale.Haar
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.ArchRes
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.WeilBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LieProduct
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.EulerAV
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Special


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Scale

open Common Module Function CategoryTheory BSDSpec.Abelian

variable {K : Type} [Field K] [NumberField K] [Places K] {d : ℕ}
  (A : AV K) (b : A.spec.LieBasis d)

local notation "X" => A.res ℚ

def carried : (X).spec.LieBasis (Fintype.card (Volume.Index K d)) :=
  Lie.ofBasis _ (((ArchVolume.reference A b).map
    (A.toGS.resLie ℚ).symm).reindex (Fintype.equivFin _))

section arch

open ArchVolume

def ref := Submodule.span ℤ (Set.range (reference A b))

lemma ref_rat (Y : AV ℚ) (c : Y.spec.LieBasis d) :
    ref Y c = Submodule.span ℤ (Set.range (Lie.basis Y.toGS c)) := by
  let f := (ArchVolume.coords Y c).symm.restrictScalars ℤ
  ext x
  rw [ref, reference, Basis.coe_map]
  change x ∈ Submodule.span ℤ (Set.range (f.toLinearMap ∘ _)) ↔ _
  rw [Set.range_comp, ← Submodule.map_span, Submodule.mem_map_equiv, Volume.refBasis,
    Volume.mem_pi, Basis.mem_span_iff_repr_mem]
  refine forall_congr' fun i => ?_
  rw [NumberField.mem_span_integralBasis]
  change _ ↔ ∃ z, algebraMap ℤ ℚ z = f.symm x i
  rw [← IsIntegrallyClosed.isIntegral_iff]
  exact ⟨fun ⟨z, h⟩ => h ▸ z.2, fun h => ⟨⟨_, h⟩, rfl⟩⟩

omit [Places K] in
lemma map_ref :
    (ref X (carried A b)).map ((A.toGS.resLie ℚ).restrictScalars ℤ).toLinearMap = ref A b := by
  erw [ref_rat, carried, Lie.basis_ofBasis, Basis.coe_reindex, EquivLike.range_comp, Submodule.map_span,
    ← Set.range_comp, ref]
  congr 2
  funext i
  erw [comp_apply, Basis.map_apply]
  exact (A.toGS.resLie ℚ).apply_symm_apply _

lemma arch_reference (U : Family A b) :
    (Real.sqrt |(NumberField.discr K : ℝ)| ^ d)⁻¹ * (∏ᶠ v, term A b U v) =
      Neron.volumeRatio A.archLattice ((ref A b).map (A.archDiagonal.restrictScalars ℤ)) *
        A.archComponents := by
  let := Fintype.ofFinite (IPlace K)
  obtain ⟨p, hp, eq⟩ := periods A b U
  let y := A.isBaseChange_archDiagonal.basis (reference A b)
  have id : (ref A b).map (A.archDiagonal.restrictScalars ℤ) =
      Submodule.span ℤ (Set.range y) := by
    rw [ref, Submodule.map_span, ← Set.range_comp]
    congr 2
    funext i
    exact (A.isBaseChange_archDiagonal.basis_apply (reference A b) _).symm
  rw [id, Neron.volumeRatio_spec _ _ p y hp rfl, finprod_eq_prod_of_fintype, eq,
    Volume.vol_eq _ y p, reference_vol, mul_assoc]
  have := NumberField.discr_ne_zero K
  exact inv_mul_cancel_left₀ (by positivity) _

lemma arch (U : Family A b) (U' : Family (A.res ℚ) (carried A b)) :
    (∏ᶠ v, term X (carried A b) U' v) =
      (Real.sqrt |(NumberField.discr K : ℝ)| ^ d)⁻¹ * (∏ᶠ v, term A b U v) := by
  have := arch_reference X (carried A b) U'
  simp only [Rat.numberField_discr, Int.cast_one, abs_one, Real.sqrt_one,
    one_pow, inv_one, one_mul] at this
  rw [this, arch_reference, ← A.toGS.archComponents_res]
  congr 1
  refine Neron.volumeRatio_equiv _ A.toGS.map_resArchLie_archLattice ?_
  rw [← map_ref A b, ← Submodule.map_comp, ← Submodule.map_comp]
  congr 1
  exact LinearMap.ext A.toGS.resArchLie_archDiagonal

end arch

section finiteChange
variable (p : Nat.Primes)

local notation "v" => ratPlace p
local notation "I" => Volume.Fiber K p
attribute [local instance] Volume.fiberAlg Volume.fiberAlg' LocalFld.finiteDimensional

variable (K) in
lemma pushout :
    RingPushout (algebraMap ℚ K) (algebraMap ℚ ℚ_[p])
      (.pi fun w : I => algebraMap K w.val.Completion)
      (.pi fun w : I => algebraMap ℚ_[p] w.val.Completion) := by
  let e := FPlace.tensorEquiv (fun w : I => w.val) (Volume.tower p)
    Subtype.val_injective (fun w h => ⟨⟨w, h⟩, rfl⟩)
  refine (RingPushout.tensorProduct ℚ ℚ_[p] K).flip.ofEquiv e.toRingEquiv
    (RingHom.ext fun y => funext fun w => ?_) (RingHom.ext fun x => e.commutes x)
  exact (FPlace.tensorEquiv_tmul _ (Volume.tower p) Subtype.val_injective
    (fun w h => ⟨⟨w, h⟩, rfl⟩) 1 y w).trans
    (by rw [map_one, one_mul]; rfl)

abbrev localFactor (w : I) := (A.locAV w.val).res ℚ_[p]

def split : ((X).locAV v).toGS ≅ GS.pi (fun w => (localFactor A p w).toGS) :=
  A.toGS.resPiBC (pushout K p)

def tangent : ((X).locAV v).Lie ≃ₗ[ℚ_[p]] (∀ w : I, (A.locAV w.val).Lie) :=
  ((GS.lieEquiv (split A p)).trans (GS.liePi _)).trans
    (LinearEquiv.piCongrRight fun w => (A.locAV w.val).toGS.resLie ℚ_[p])

abbrev proj (w : I) := (split A p).hom ≫ GS.piπ _ w

lemma tangent_apply (x) (w : I) :
    tangent A p x w =
      (A.locAV w.val).toGS.resLie ℚ_[p] ((proj A p w).lie x) := rfl

lemma tangent_extend (x) (w : I) :
    tangent A p ((X).lieExtend ℚ_[p] x) w =
      A.lieExtend w.val.Completion (A.toGS.resLie ℚ x) :=
  GS.resLie_resBCMap _ _ ((pushout K p).pi_comm w) x

def columns : ((X).locAV v).Lie ≃ₗ[ℚ_[p]] Volume.Space K d p :=
  (tangent A p).trans
    (LinearEquiv.piCongrRight fun w => (coords A b w.val).restrictScalars ℚ_[p])

lemma columns_extend (x) :
    columns A b p ((X).lieExtend ℚ_[p] x) =
      Volume.diagonal p (ArchVolume.coords A b (A.toGS.resLie ℚ x)) := by
  funext w i
  change coords A b w.val (tangent A p _ w) i = _
  rw [tangent_extend]
  exact Lie.chart_lieExtend A.toGS b _ _

omit [Places K] in
private lemma carried_coords (i : Fin (Fintype.card (Volume.Index K d))) :
    ArchVolume.coords A b (A.toGS.resLie ℚ (Lie.basis (X).toGS (carried A b) i)) =
      Volume.refBasis K d ((Fintype.equivFin _).symm i) := by
  erw [carried, Lie.basis_ofBasis, Basis.reindex_apply, Basis.map_apply,
    LinearEquiv.apply_symm_apply, ArchVolume.reference, Basis.map_apply,
    LinearEquiv.apply_symm_apply]

lemma mem_box_res (x) :
    x ∈ box X (carried A b) v ↔
      ∀ w : I, tangent A p x w ∈ box A b w.val := by
  let L := ((X).isBaseChange_lieExtend ℚ_[p]).basis (Lie.basis (X).toGS (carried A b))
  let R := Volume.basis p (Volume.refBasis K d)
  let C := columns A b p
  let e := Fintype.equivFin (Volume.Index K d)
  have eq : L = ((R.reindex e).map C.symm) := by
    ext1 i
    refine Eq.trans ?_ ((R.reindex e).map_apply C.symm i).symm
    refine C.toEquiv.eq_symm_apply.mpr ?_
    change C (L i) = (R.reindex e) i
    unfold L R C
    rw [IsBaseChange.basis_apply, columns_extend, carried_coords, Basis.reindex_apply,
      Volume.basis, IsBaseChange.basis_apply]
  simp only [mem_box]
  change ‖L.equivFun x‖ ≤ 1 ↔ ∀ w, ‖C x w‖ ≤ 1
  rw [← pi_norm_le_iff_of_nonneg zero_le_one (x := C x), ← Volume.adapted_std,
    pi_norm_le_iff_of_nonneg zero_le_one, eq, Basis.equivFun_apply]
  change (∀ i, ‖(R.reindex e).repr (C x) i‖ ≤ 1) ↔ _
  simp only [Basis.repr_reindex_apply]
  symm
  exact e.symm.surjective.forall

lemma map_tangent {Y : AddSubgroup (((A.res ℚ).locAV (ratPlace p)).Lie)}
    {Z : ∀ w : I, AddSubgroup (A.locAV w.val).Lie}
    (h : ∀ x, x ∈ Y ↔ ∀ w, tangent A p x w ∈ Z w) :
    Y.map (tangent A p).toAddEquiv.toAddMonoidHom = AddSubgroup.pi Set.univ Z := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩ w _; exact (h x).mp hx w
  · intro hy
    obtain ⟨x, rfl⟩ := (tangent A p).surjective y
    exact ⟨x, (h x).mpr (fun w => hy w trivial), rfl⟩

lemma map_box :
    (box X (carried A b) v).map (tangent A p).toAddEquiv.toAddMonoidHom =
      AddSubgroup.pi Set.univ (fun w : I => box A b w.val) := by
  exact map_tangent _ _ (mem_box_res A b p)

lemma log_nat {F : Type} [NontriviallyNormedField F] [LocalFld F]
    (Y Z : AV F) (f : Y.toGS ⟶ Z.toGS) (x) :
    log Z (f.onPts _ x) = f.lie (log Y x) :=
  f.padicLog_bounded (includeBounded Y x)

lemma log_res (F : Type) [NontriviallyNormedField F] [LocalFld F]
    {L : Type} [NontriviallyNormedField L] [LocalFld L] [NormedAlgebra F L] (Y : AV L) (x) :
    log Y (Y.toGS.resPts F x) = Y.toGS.resLie F (log (Y.res F) x) := by
  let h := continuous_algebraMap F L
  let y := includeBounded (Y.res F) x
  let z := (Y.res F).boundedBaseChange (algebraMap F L) h y
  refine ((Y.toGS.resEval F).padicLog_bounded z).trans ?_
  exact congrArg _ ((Y.res F).padicLog_boundedBaseChange _ h y)

def pts : ((X).locAV v).pts ℚ_[p] ≃+
    (∀ w : I, (A.locAV w.val).pts w.val.Completion) :=
  (GS.isoPt (split A p) (algebraMap _ _)).trans
    (AddEquiv.piCongrRight fun w => (A.locAV w.val).toGS.resPts ℚ_[p])

lemma mass_res :
    mass X (carried A b) v = ∏ w : I, mass A b w.val := by
  unfold mass
  rw [← content_pi]
  refine content_congr (pts A p) (tangent A p).toAddEquiv (fun x => funext fun w => ?_)
    (map_box A b p)
  exact (log_res ℚ_[p] (A.locAV w.val) ((proj A p w).onPts _ x)).trans
    (congrArg _ (log_nat ((X).locAV v) (localFactor A p w) (proj A p w) x))

lemma eval_res :
    ((X).euler v).eval 1 = ∏ w : I, (A.euler w.val).eval 1 := by
  rw [A.res_euler ℚ, Euler.induce, Polynomial.eval_prod]
  simp [Polynomial.expand_eq_comp_X_pow, Polynomial.eval_comp]

open LocalVolume

lemma local_volume
    (D : Family A b)
    (D' : Family (A.res ℚ) (carried A b)) :
    term X (carried A b) D' v * (X).tamagawa v =
      ∏ w : I, term A b D w.val * A.tamagawa w.val := by
  apply Complex.ofReal_injective
  rw [← haar, mass_res, eval_res, Complex.ofReal_prod, ← Finset.prod_div_distrib, Complex.ofReal_prod]
  exact Finset.prod_congr rfl fun w _ => haar A b D w.val

end finiteChange

open LocalVolume

lemma has_prod {T : Type} {f : T → ℝ} (h : HasFiniteMulSupport f) :
    HasProd f (∏ᶠ t, f t) := by
  rw [finprod_eq_prod _ h]
  apply hasProd_prod_of_ne_finset_one
  simp

lemma arch_ex : Nonempty (ArchVolume.Family A b) := by
  constructor
  intro v
  letI := v.rclike
  exact (ArchVolume.ex A b v.Completion).some

lemma assemble {c : FPlace K → ℝ} {c' : FPlace ℚ → ℝ}
    (hc : HasFiniteMulSupport c) (hc' : HasFiniteMulSupport c')
    (loc : ∀ (D : Family A b) (D' : Family X (carried A b)) (v : FPlace ℚ),
      term X (carried A b) D' v * c' v =
        ∏ w : {w : FPlace K // w.below ℚ = v}, term A b D w.val * c w.val) :
    (X).period * (∏ᶠ v, c' v) = A.period * (∏ᶠ w, c w) := by
  let D : Family A b := fun _ => (ex ..).some
  let D' : Family X (carried A b) := fun _ => (ex ..).some
  obtain ⟨U⟩ := arch_ex A b
  obtain ⟨U'⟩ := arch_ex X (carried A b)
  rw [← period _ _ D U, ← period _ _ D' U', Rat.numberField_discr, Int.cast_one, abs_one,
    Real.sqrt_one, one_pow, inv_one, one_mul, arch A b U U', mul_assoc, mul_assoc _ _ (∏ᶠ w, c w)]
  congr 1
  apply ((has_prod (term_support _ _ D')).mul (has_prod hc')).unique
  have hi := ((Equiv.sigmaFiberEquiv (FPlace.below ℚ)).hasProd_iff).mpr
    ((has_prod (term_support _ _ D)).mul (has_prod hc))
  refine hi.sigma (fun v => ?_)
  change HasProd (fun w : {w : FPlace K // w.below ℚ = v} =>
    term A b D w.val * c w.val) (term X (carried A b) D' v * c' v)
  rw [loc D]
  exact hasProd_fintype _

lemma tam_support : HasFiniteMulSupport (fun w => (A.tamagawa w : ℝ)) :=
  A.finite_mulSupport_tamagawa.subset (fun w h e => h (by simp [e]))

/-- End of the measure proof. -/
theorem period_times_tam :
    (X).period * (∏ᶠ v, (X).tamagawa v : ℕ) =
      A.period * (∏ᶠ w, A.tamagawa w : ℕ) := by
  obtain ⟨b⟩ := (lieBasis_iff A _).mpr rfl
  change _ * Nat.castRingHom ℝ _ = _ * Nat.castRingHom ℝ _
  rw [map_finprod _ (X).finite_mulSupport_tamagawa, map_finprod _ A.finite_mulSupport_tamagawa]
  exact assemble A b (tam_support _) (tam_support _) fun D D' v => local_volume A b v D D'

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Scale
