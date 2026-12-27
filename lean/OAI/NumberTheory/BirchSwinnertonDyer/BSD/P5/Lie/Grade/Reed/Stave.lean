module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Grade.Reed.Reed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.FrameModel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LatticeRank
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Dim
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LieBC

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Grade

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open CategoryTheory Module Common P4
open scoped _root_.Matrix

namespace Reed
open Hodge
variable (A : AV ℚ) (p : Nat.Primes)

/-! ## Perfection of chord -/

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def strings (x : Basis ι ℚ_[p] (D A p)) : MIso A.cof.ι ι (BDR p) :=
  (A.cof.localRep p).colIso .dr (base p) x (A.cof_isDR p)

lemma strings_col (x : Basis ι ℚ_[p] (D A p)) (i j) :
    (strings A p x).val i j = col A p (x j) i := by
  rw [strings,MatRep.val_colIso]
  rfl

lemma rank_D : finrank ℚ_[p] (D A p) = Fintype.card A.cof.ι := by
  simpa using (strings A p (finBasis ℚ_[p] (D A p))).toLinearEquiv.finrank_eq

lemma dual_card : Fintype.card A.dual.cof.ι = Fintype.card A.cof.ι := by
  simpa using (chain A).toLinearEquiv.finrank_eq

lemma twice : Fintype.card A.cof.ι = 2 * finrank ℚ A.Lie := by
  rw [GS.finrank_lie, ← GS.finrank_betti_av, finrank_eq_card_basis A.cofBasis]
  rfl

lemma dimension : Fintype.card A.cof.ι = finrank ℚ A.Lie + finrank ℚ A.dual.Lie := by
  have h := dual_card A
  rw [twice,twice] at h
  rw [twice]
  omega

lemma rank_F :
    finrank ℚ_[p] (F A p) = finrank ℚ_[p] (A.dual.LieOver ℚ_[p]) := by
  have h := (pitch A.toGS p).finrank_range_add_finrank_ker
  have ke : LinearMap.ker (pitch A.toGS p) = F A p :=
    Submodule.ext fun _ => pitch_zero ..
  rw [ke, LinearMap.range_eq_top.mpr (pitch_surj _ _), finrank_top, GS.finrank_lieOver] at h
  have h' := h.trans ((rank_D A p).trans (dimension A))
  rw [GS.finrank_lieOver]
  exact add_left_cancel h'

open _root_.Matrix Matrix in
private lemma cancel {R μ ν : Type} [CommRing R] [Fintype μ] [Fintype ν]
    [DecidableEq μ] [DecidableEq ν]
    (M : MIso μ ν R) {v : μ → R} (h : v ᵥ* M.val = 0) : v = 0 := by
  simpa only [vecMul_vecMul,M.val_inv,vecMul_one,zero_vecMul] using congrArg (· ᵥ* M.inv) h

lemma nondeg (x : D A p) (hx : ∀ y, chord A p y x = 0) : x = 0 := by
  suffices h : col A p x = 0 by
    apply Hodge.D.ext
    apply Periods.col_injective _ _
    exact h
  let y := finBasis ℚ_[p] (D A.dual p)
  apply cancel ((chain A).map (Int.castRingHom (BDR p)))
  apply cancel (strings _ _ y)
  funext j
  have h := chord_pluck A p (y j) x
  rw [hx,map_zero,zero_mul,pluck_apply,Matrix.dotProduct_mulVec] at h
  unfold Matrix.vecMul
  simp only [strings_col]
  exact h

def perfect : D A p ≃ₗ[ℚ_[p]] Dual ℚ_[p] (D A.dual p) :=
  (chord A p).flip.linearEquivOfInjective
    (injective_iff_map_eq_zero _ |>.mpr fun x e => nondeg A p x (LinearMap.congr_fun e))
    (by rw [Subspace.dual_finrank_eq,rank_D,rank_D,dual_card])

lemma perfect_chord (x y) : perfect A p x y = chord A p y x := by rfl

/-! ## Perfect pairing on one graded piece -/

@[no_expose] def noteRow : F A p →ₗ[ℚ_[p]] Dual ℚ_[p] (A.dual.LieOver ℚ_[p]) :=
  (((pitch A.dual.toGS p).ker.liftQ
    ((chord A p).flip.comp (F A p).subtype).flip
    (fun y hy => LinearMap.mem_ker.mpr (LinearMap.ext fun x =>
      chord_zero A p ⟨y,(pitch_zero ..).mp hy⟩ x))).comp
    ((pitch _ _).quotKerEquivOfSurjective (pitch_surj _ _)).symm.toLinearMap).flip

lemma noteRow_pitch (x : F A p) (y) :
    noteRow A p x (pitch _ p y) = chord A p y x := by
  rw [noteRow, LinearMap.flip_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearMap.quotKerEquivOfSurjective_symm_apply]
  rfl

lemma row_injective : Function.Injective (noteRow A p) := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx => Subtype.ext ?_
  exact nondeg A p x (fun y => by rw [← noteRow_pitch,hx]; rfl)

def harmony : F A p ≃ₗ[ℚ_[p]] Dual ℚ_[p] (A.dual.LieOver ℚ_[p]) :=
  (noteRow A p).linearEquivOfInjective (row_injective A p)
    (by rw [Subspace.dual_finrank_eq, rank_F])

lemma harmony_chord (x : F A p) (y) :
    harmony A p x (pitch _ p y) = chord A p y x :=
  noteRow_pitch A p x y

/-! ## Inverse tensor -/

variable (y : Basis ι ℚ_[p] (D A.dual p))

def mate : Basis ι ℚ_[p] (D A p) :=
  y.dualBasis.map (perfect A p).symm

lemma chord_mate (i j) :
    chord A p (y j) (mate A p y i) = if i = j then 1 else 0 := by
  rw [← perfect_chord,mate,Basis.map_apply,LinearEquiv.apply_symm_apply]
  simp only [Basis.dualBasis_apply_self,eq_comm]

lemma mate_repr (x i) :
    (mate A p y).repr x i = chord A p (y i) x := by
  rw [mate,Basis.map_repr, LinearEquiv.symm_symm,LinearEquiv.trans_apply,
    y.dualBasis_repr,perfect_chord]

lemma harmony_sum (w) :
    ((harmony A p).symm w).val = ∑ i, w (pitch _ p (y i)) • mate A p y i := by
  conv_lhs => rw [← (mate A p y).sum_repr (((harmony A p).symm w).val)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mate_repr,← harmony_chord,LinearEquiv.apply_symm_apply]

lemma chord_gram :
    (strings A p (mate A p y)).valᵀ * (chain A).val.castInt (BDR p) *
      (strings _ _ y).val = (-(BDR.t p)⁻¹) • (1 : Matrix ι ι (BDR p)) := by
  ext i j
  rw [Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
  calc
    _ = pluck A (BDR p) (col _ _ (y j)) (col _ _ (mate A p y i)) := by
      rw [Matrix.mul_assoc,pluck_apply,Matrix.mul_apply]
      simp_rw [Matrix.transpose_apply, Matrix.mul_apply, strings_col]
      rfl
    _ = _ := by
      rw [chord_pluck,chord_mate]
      split <;> simp

lemma coil_gram :
    (strings _ _ y).val * (strings A p (mate A p y)).valᵀ =
      (-(BDR.t p)⁻¹) • (chain A).inv.castInt (BDR p) := by
  have e := turnPair ((chain A).map (Int.castRingHom (BDR p))) (1 : MIso ι ι (BDR p))
    _ _ _ (strings A p (mate A p y)).invᵀ
    (by rw [← Matrix.transpose_mul,MIso.val_inv,Matrix.transpose_one])
    (chord_gram A p y)
  rw [MIso.inv_one, Matrix.mul_one] at e
  exact e

lemma coil_disperses :
    Polar.Disperses _ _ .tate p (coil A) (note p) y (mate A p y) := by
  unfold Polar.Disperses
  funext ⟨i,j⟩
  change (∑ u : Unit, ((coil A).matrix (i,j) u : BDR p) * Periods.col p (note p).val u) = _
  rw [Fintype.sum_unique]
  change (((coil A).matrix (i,j) () : BDR p) * Periods.col p (note p).val ()) = _
  rw [coil_entry, col_note, mul_comm, Finset.sum_apply]
  change ((-(BDR.t p)⁻¹) • (chain A).inv.castInt (BDR p)) i j = _
  rw [← coil_gram A p y,Matrix.mul_apply]
  simp_rw [Matrix.transpose_apply,strings_col]
  rfl

lemma harmony_dispersion :
    ∃ (ι : Type) (_ : Fintype ι) (y : ι → A.dual.primary.dR p) (x : ι → A.primary.dR p),
      Polar.Disperses _ _ .tate p (coil A) (note p) y x ∧
      ∀ w, ((harmony A p).symm w).val = ∑ i, w (pitch _ p (y i)) • x i :=
  let b := finBasis ℚ_[p] (D A.dual p)
  ⟨_,_,_,_,coil_disperses A p b,harmony_sum A p b⟩

end Reed
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Grade
