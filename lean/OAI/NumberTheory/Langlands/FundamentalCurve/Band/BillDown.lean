module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Contact

import OAI.NumberTheory.Langlands.FundamentalCurve.Band.Burn
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.ExchangeSum
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DarkOps
import OAI.NumberTheory.Langlands.ShutterProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleMap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormTransport
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Faithful
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SubSat
import OAI.NumberTheory.Langlands.AF.SubVia

/-! # Descending a budget -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Band

open ArithmeticIntersections Arith Tower Vertical _root_.MeasureTheory TimeGroup Filter
open scoped Ac


variable {R S : Arith}

section
variable {C : Ac} [Tensor C] {F : TFun C R.B} {G : TFun C S.B}
    (m : BasedMap F G) {X Y : C}

private theorem carries (r : Mor X Y) :
    m.c.Carries (m.ciso _) (m.ciso _) (R.obj.map (F.map r)) (S.obj.map (G.map r)) :=
  congrArg S.obj.map (m.iso.natural r)

private theorem reflects (hm : m.CutExact) {x : (F.bundle X).Cut}
    (hx : (G.bundle X).Rational (m.cut x)) : (F.bundle X).Rational x := by
  have h : (G.bundle X).d (m.cut x) = (F.bundle X).d x :=
    ((m.bundle (F.bundle X)).d_map_iso _ (m.ciso X) (m.g.sub x)).trans (hm ..)
  rwa [← Bundle.d_ne_bot, ← h, Bundle.d_ne_bot]

end

public theorem Budget.down {B : Base} [B.R.NeutralTensor] {T : Tower B}
    {A : T.Atlas} [A.Valid] {F : TFun B.R.N R.B} {G : TFun B.R.N S.B}
    (m : BasedMap F G) (hm : m.CutExact)
    {x a : ∀ w, (F.bundle (A.tapeWire w)).Cut}
    {u : Scalar → R.UnitForm} (hu : ∀ f, u f ≤ 0) {P Q : Scalar}
    (h : Budget A G (fun w => m.cut (x w)) (fun w => m.cut (a w))
      (fun f => m.unitForm (u f)) P Q) :
    Budget A F x a u P Q := by
  have mv {w : NNReal} (hw : P.mass + Q.mass < w) :
      m.c.subVia (m.ciso _) (walls A F x a w) =
        walls A G (fun w => m.cut (x w)) (fun w => m.cut (a w)) w := by
    unfold walls
    obtain ⟨hx,ha,_⟩ := h.budget hw
    exact (m.exactC.subVia_sup ..).trans (congrArg₂ (· ⊔ ·)
      (m.sub_sat (reflects m hm hx)) (m.sub_sat (reflects m hm ha)))
  constructor
  · intro w hw
    obtain ⟨hx,ha,t,d⟩ := h.budget hw
    rw [← mv hw] at t d
    have e := m.quotMapIso (walls A F x a w)
    exact ⟨reflects m hm hx, reflects m hm ha,
      (m.rank_eq _).symm.trans ((S.rank_iso (m.fiber.app _)).symm.trans ((S.rk_iso e).trans t)),
      (m.deg_eq _).symm.trans ((S.deg_iso e).trans d)⟩
  · intro p w v hw le
    have g := carries m (A.rad p w.property v.property)
    obtain ⟨i,j⟩ := h.radix p hw le
    dsimp only
    constructor
    · apply m.faithfulC.subVia_injective (m.ciso _)
      rw [g.subVia_pull m.exactC,mv hw,mv (hw.trans_le (NNReal.coe_le_coe.mpr le))]
      exact i
    · apply m.faithfulC.subVia_injective (m.ciso _)
      rw [m.exactC.subVia_sup,g.subVia_push m.exactC,AF.subVia_top,AF.subVia_top,
          mv (hw.trans_le (NNReal.coe_le_coe.mpr le))]
      exact j
  · intro w U d hw k c
    obtain ⟨l,g⟩ := h.kill hw k c
    refine ⟨hu _, (burn _ _ (hu _)).mpr ?_⟩
    apply (m.faithfulC.subVia_le_iff (m.ciso _)).mp
    rw [m.umbra (hu _), mv hw]
    exact (burn _ _ l).mp g

end OAI.NumberTheory.Langlands.FundamentalCurve.Band
