module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.RealizationSecondPrices
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.CoreCrop
public import OAI.NumberTheory.Langlands.OC.BaseAPI
public import OAI.NumberTheory.Langlands.OCTransport
import OAI.NumberTheory.Langlands.Base.Good

/-!
# Active tape theorem at fixed restriction
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Price

open Geometry.Langlands
open First Arith

set_option autoImplicit false

/-- Apply pricing to any valid fixed-restriction register
(with ratio chosen for unit multiplier). -/
public theorem register_prices (h : SecondPrices) [OC.Transport] [OC.BaseAPI]
    [HaveSun] [Fire] [RecognitionAPI.{0}]
    {o : OrdFrame} {T : PlaceTower} {B : Base} [B.Valid]
    {C : GField → ℝ} {N : Sky o.kit B.R} [N.Good]
    {P : Plate N T C} {G : GLift N}
    {D : Base} [Full D.R] {r : Base.Relay dockU (fun _ => B) D}
    {k : ℕ} {m : o.Axes} {W : o.Width}
    (hf : P.machine.Full) (hm : 0 < m.ρ) (hw : 0 < W.w) :
    0 < (m.r (T.K k))⁻¹ ∧
      ∀ A : Register P G r k m W, A.Valid (m.r (T.K k))⁻¹ →
        D.Regular ∧ D.R.Ambient ∧ (D.pal (T.K k)).Good ∧
          ∃ E : Reed (T.K k) A.Y.Cut,
            (P.machine.reed (T.K k) m W).Sync E A.pair ∧ E.Full 1 W.w ∧
            IsActive (D.pal (T.K k)) A.Y 1 W.w E.slot ∧
            TapeLaws (D.pal (T.K k)) A.Y 1 W.w E.slot := by
  have hr := m.r_pos hm (T.K k)
  refine ⟨inv_pos.mpr hr, ?_⟩
  intro A hA
  have reg : D.Regular := OC.BaseAPI.regular (r.ordinary fun _ => B.ordinary)
  have ha := hA.returns
  obtain ⟨hamb, hgood, E, hs, hfull, hact⟩ :=
    h.second hf hm hw ha.neutral ha.admits (ha.resonant k)
  rw [ha.ratio, inv_mul_cancel₀ hr.ne'] at hfull hact
  exact ⟨reg, hamb, hgood, E, hs, hfull, hact, h.active hgood hact⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Price
