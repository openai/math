module

public import OAI.NumberTheory.Langlands.BlochKato.Mixed.WD
public import OAI.NumberTheory.Langlands.BlochKato.LocalZero.LocalZeroAPI
public import OAI.NumberTheory.Langlands.CentralLocalAPI
public import OAI.NumberTheory.Langlands.BlochKato.Mixed.Pole
public import OAI.NumberTheory.Langlands.GlobalMap
import OAI.NumberTheory.Langlands.FRep.Geo
import OAI.NumberTheory.Langlands.FRep.GeomBasic
import OAI.NumberTheory.Langlands.FRep.FRepHom

/-!
# No local invariants for negative weights

And hence coincidence of e, f and g in weight −1 by the local dimension formulas.
-/

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.Mixed

open ArithmeticGeometry.Langlands

open FRep

private theorem no_inv {k W : Type} [Field k] [CharZero k]
    [Group W] [TopologicalSpace W] [WeilDegree W]
    {I D : WD k W} (i : I.Iso 1) (van : Subsingleton (I.Hom D)) :
    D.eulerPart.h0 = 0 := by
  rw [euler_dim, Submodule.finrank_eq_zero]
  apply le_bot_iff.mp
  intro x hx
  have n : D.N x = 0 := hx.2
  let f : WD.Hom 1 D := {
    r := D.r.homOne.symm ⟨x,hx.1⟩
    map_N' := by
      intro a
      rw [show WD.N _ a = 0 from rfl, map_zero]
      change 0 = D.N ((a : k) • x)
      rw [map_smul, n, smul_zero]
  }
  obtain ⟨e⟩ := i
  have z (b) : f (e b) = 0 :=
    congrArg (· b) (van.allEq (f.comp e.toHom) 0)
  obtain ⟨b,hb⟩ := e.surjective (1 : k)
  have := z b
  rw [hb] at this
  exact (one_smul k x).symm.trans this

variable [PeriodRings] [GeoAPI]

public theorem zero [LocalWDData] [PeriodRingFacts] [LocalWDTheory] [LocalWDCrisAPI]
    [GeoWeightPurity] [_root_.OAI.NumberTheory.Langlands.WeightMonodromy.GlobalWeightMonodromy] [WD.PureTheory] :
    LocalZero where
  neg := by
    intro F _ _ p _ X ι h w v
    have van := wd_vanish geometric_one h (j := -1)
      (hasWeight_one.weightsIn (show (-1 : ℤ) < 0 by decide))
      (w.mono (by
        intro j hj
        rw [Set.mem_Iio] at hj
        rw [Set.mem_Iic]
        omega)) v
    constructor
    · apply (homDim_eq_zero ..).mpr
      intro f
      apply (localGeometric_one.localWDMap_eq_zero (h.loc v) f).mp
      exact van.allEq _ _
    · intro hp
      obtain ⟨e⟩ := ((h.loc v).localWDCris _ (isometry_pClosure _ p hp)).fixed
      have z := no_inv (wd_one v) van
      rw [h0, homDim_one, ← euler_fixed] at z
      have s := Module.finrank_zero_iff.mp z
      apply le_bot_iff.mp
      intro x hx
      exact congrArg Subtype.val (e.injective (s.allEq (e ⟨x,hx⟩) (e 0)))

variable [LocalZero]
  {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
  {X : FRep (QpBar p) (AbsGal F)} {ι : QpBar p ≃+* ℂ}

omit [GeoAPI] in
private theorem pole_zero (h : X.Geometric) (w : X.HasWeight ι (-1)) (v : FinPlace F) :
    (X.loc v).poleDim = 0 := by
  by_cases hp : (resChar v.Comp).val = p
  · rw [poleDim_at _ hp, LocalZero.fixed_bot h w (by decide)]
    simp
  · rw [poleDim_away _ hp]
    exact LocalZero.h0_zero h w (by decide) v

variable [LocalBK] [BK.Mono]

private theorem local_eq (h : X.Geometric) (w : X.HasWeight ι (-1)) (v : FinPlace F) :
    (X.loc v).localCondition p .e = (X.loc v).localCondition p .g := by
  have := LocalBK.finite_H1 (h.loc v)
  refine Submodule.eq_of_le_of_finrank_eq ((X.loc v).localCondition_mono p (by decide)) ?_
  change (X.loc v).hCondition .e = (X.loc v).hCondition .g
  have d : X.dagger.loc v = (X.loc v).dagger := X.galRes_dagger v.loc
  have g : X.dagger.Geometric := h.dual.tate 1
  have t : X.dagger.HasWeight ι (-1) := w.dual.tate 1
  rw [LocalBK.dim_g (h.loc v), LocalBK.dim_e (h.loc v), ← d,
    pole_zero h w, pole_zero g t, add_zero, add_zero]

public theorem central : CentralLocal where
  local_central := local_eq
  geomExt_eq_selmer h w := by
    refine le_antisymm (iSup_le fun T c hc => ?_) (selmer_le_geomExt ..)
    rw [mem_selmer_empty]
    intro v
    apply localCondition_e_le_f
    rw [local_eq h w]
    rw [mem_selmer] at hc
    refine localCondition_mono _ _ ?_ (hc v)
    unfold BK.gOn
    split <;> decide

end OAI.NumberTheory.Langlands.BlochKato.Mixed
