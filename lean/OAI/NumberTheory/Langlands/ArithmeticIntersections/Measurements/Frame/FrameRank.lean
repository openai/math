module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Frame.Valid.MeasuredFrame
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Frame.FrameUnits
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Frame.FramePush
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-! # Frame validity from lengths -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Frame

open Filter
open scoped Ac

private theorem factor {m n k : Type} [Fintype m] [Fintype n] [Fintype k] [DecidableEq k]
    (A : Matrix m n ℚ) (h : Fintype.card k = A.rank) :
    ∃ (p : Matrix k n ℚ) (p' : Matrix n k ℚ) (q : Matrix m k ℚ) (q' : Matrix k m ℚ),
      q*p=A ∧ p*p'=1 ∧ q'*q=1 := by
  classical
  let f := Matrix.toLin' A
  let e : f.range ≃ₗ[ℚ] (k → ℚ) := LinearEquiv.ofFinrankEq _ _ (by
    rw [Module.finrank_fintype_fun_eq_card, h]; rfl)
  let p := e.toLinearMap ∘ₗ f.rangeRestrict
  let q := f.range.subtype ∘ₗ e.symm.toLinearMap
  obtain ⟨p', hp⟩ := p.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (e.surjective.comp (LinearMap.range_eq_top.mp f.range_rangeRestrict)))
  obtain ⟨q', hq⟩ := q.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (Subtype.val_injective.comp e.symm.injective))
  refine ⟨Matrix.toLin'.symm p, Matrix.toLin'.symm p', Matrix.toLin'.symm q,
    Matrix.toLin'.symm q', ?_, ?_, ?_⟩
  all_goals
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  · apply LinearMap.ext
    intro x
    change (e.symm (e (f.rangeRestrict x))).val = _
    rw [e.symm_apply_apply]
    rfl
  · rw [hp, Matrix.toLin'_one]
  · rw [hq, Matrix.toLin'_one]

variable {I : Type} {c : Clock I} {K : Ac} [Tensor K] [Abel K] [Measured K]
  {F : Frame c K}

/-- The length rule already implies validity: rank follows from split factorization
through a wire of the appropriate size. -/
public theorem Law.valid (h : F.Law) (len_eq : ∀ X, len K (F X) = X.mass) : F.Valid where
  toLaw := h
  len_obj := len_eq
  tendsto_rank {X Y} _ eq f := by
    classical
    let Z : PureWire c := {
      idx i := Fin (f i).rank
      energy := X.energy
      bounded_energy := X.bounded_energy
      bounded_mass := by
        obtain ⟨M, hM⟩ := X.bounded_mass
        refine ⟨M, hM.mono fun i hi => LE.le.trans ?_ hi⟩
        rw [Nat.card_fin, Nat.card_eq_fintype_card]
        exact mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr (f i).rank_le_card_width) (Real.exp_pos _).le
    }
    have hz (i) : Nat.card (Z.idx i) = (f i).rank := Nat.card_fin _
    have ez : X.Matches Z := EventuallyEq.rfl
    have ey := ez.symm.trans eq
    let (i : I) := Fintype.ofFinite (Z.idx i)
    let (i : I) := Fintype.ofFinite (Y.idx i)
    choose p p' q q' eq hp hq using fun i => factor (k := Z.idx i) (f i)
      (by rw [← Nat.card_eq_fintype_card, hz])
    have e : F.map X Z p ≫ₐ F.map Z Y q = F.map X Y f := by
      rw [← h.map_seq ez ey]
      exact h.map_congr (.of_forall fun i => (seq_apply ..).trans (eq i))
    have epi : (F.map X Z p).Epic := by
      apply Mor.Epic.of_seq (f := F.map Z X p')
      rw [h.map_seq_of_leftInverse ez.symm
        (.of_forall fun i => by rw [seq_apply, PureWire.idMat, hp, moveMatrix_id])]
      exact (IsoA.refl _).hom_epic
    have mono : (F.map Z Y q).Monic := by
      apply Mor.Monic.of_seq (g := F.map Y Z q')
      rw [h.map_seq_of_leftInverse ey
        (.of_forall fun i => by rw [seq_apply, PureWire.idMat, hq, moveMatrix_id])]
      exact (IsoA.refl _).hom_monic
    rw [← e, Length.rk_seq_monic _ _ mono, Length.rk_epic _ epi, len_eq]
    exact Z.tendsto_mass.congr fun i => by rw [PureWire.massAt, PureWire.size, hz]

public theorem Valid.push {D : Ac} [Tensor D] [Abel D] [Measured D] (h : F.Valid)
    (G : TFun K D) (len_eq : ∀ X, len D (G X) = len K X) :
    (F.push G).Valid :=
  (h.toLaw.push G).valid fun X => (len_eq _).trans (h.len_obj X)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Frame
