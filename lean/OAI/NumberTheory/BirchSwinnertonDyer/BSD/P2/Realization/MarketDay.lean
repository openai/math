module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ScalarPrice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Framem
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Defs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Entropy
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Entropy

/-!
# Numerical RR conclusion over finite coefficient levels

The frames here are scalar-transfer frames over palette subrings
of the endomorphisms of the reference wire at modulus m.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open scoped ENNReal

namespace BSD.P2.Realization
open SharedCat Log

variable (R : Realization) (m : ℕ)

theorem apply_unit
    (S : Subring (End (R.Wmod m))) :
    Nonempty ((R.apply m S).obj ((reps _).obj (vunit _)) ≅ R.Wmod m) :=
  ⟨(R.applyReps m S).app (vunit _) ≪≫ (Raw.evaluateFrame (Raw.unit _)).unitIso⟩

variable [NeZero m]

theorem elen_apply_unit (S : Subring (End (R.Wmod m))) :
    elen ((R.apply m S).obj ((reps _).obj (vunit _))) =
      ENNReal.ofReal (Real.log m) :=
  (elen_iso (R.apply_unit m S).some).trans (R.entropy_Wmod m)

theorem weigh_ok_apply_rep
    (S : Subring (End (R.Wmod m))) {X : Obj (RawOver S)}
    (hX : (reps _).essImage X) :
    (LocalLen.weigh (R.apply m S)).ok X := by
  obtain ⟨Y,⟨e⟩⟩ := hX
  refine (LocalLen.weigh (R.apply m S)).ok.prop_of_iso e
    ((LocalLen.weigh (R.apply m S)).ok_raw _ ?_ Y)
  exact (R.elen_apply_unit m S).trans_ne ENNReal.ofReal_ne_top

theorem weigh_apply_rep_eq_zero
    (S : Subring (End (R.Wmod m))) {X : Obj (RawOver S)}
    (hX : (reps _).essImage X) :
    (LocalLen.weigh (R.apply m S)).len X = 0 ↔ IsZero X := by
  refine ⟨fun h => ?_, (LocalLen.weigh _).zero⟩
  have hx : IsZero ((R.apply m S).obj X) :=
    LocalLen.gauge_faithful (R.weigh_ok_apply_rep m S hX) h
  obtain ⟨Y,⟨e⟩⟩ := hX
  have hy : IsZero ((R.read m S).obj Y) :=
    hx.of_iso (((R.applyReps m S).app Y).symm ≪≫ (R.apply m S).mapIso e)
  have : IsZero Y := by
    rw [IsZero.iff_id_eq_zero]
    exact (R.read m S).map_injective (hy.eq_of_src _ _)
  exact ((reps _).map_isZero this).of_iso e.symm

variable {I : Type} [Fintype I] [LinearOrder I]

theorem priced_apply
    {A : Type} {P : Type*} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [Apart P] [Mass P ℝ] [Controls P] [HasOrdinary P] [RefinesPole P]
    [ControlsMass P] [AtlasOf P]
    {r : P} {hr : 0 ≤ mass r}
    {L : Plot (End (R.Wmod m))} {M : Support A (End (R.Wmod m))}
    (W : Scalar (WideLayout A Seam hr) L M) [W.GoodFrame]
    (hr' : 0 < mass r) (B : AxBlock A I) :
    Priced (W.mat B)
      (LocalLen.weigh (R.apply m (M B.s)))
      (Real.log m / mass r ^ Fintype.card I) :=
  W.priced_weigh B hr' _ _
    (Real.log_nonneg (by exact_mod_cast (NeZero.one_le : 1 ≤ m)))
    (R.elen_apply_unit m _)

theorem framem_priced [R.World] (B : AxBlock ℝ I) :
    Priced ((R.framem m).mat B)
      (LocalLen.weigh (R.apply m (R.paletteMod m B.s)))
      (Real.log m / R.b ^ Fintype.card I) := by
  rw [← R.mass_ref]
  exact R.priced_apply m _ R.ref_pos _

end BSD.P2.Realization

end OAI.NumberTheory.BirchSwinnertonDyer
