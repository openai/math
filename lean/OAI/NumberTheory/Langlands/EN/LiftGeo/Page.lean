module

public import OAI.NumberTheory.Langlands.EN.LiftGeo
public import OAI.NumberTheory.Langlands.EN.Geo.GeoPageInduct
public import OAI.NumberTheory.Langlands.LMS.LMSHeightDefs

/-!
# Book points lifted at a stage
-/

public section

namespace OAI.NumberTheory.Langlands.EN.LiftGeo

variable {C : Ac.{0}} [Tensor C] [Rows C]
  {V : Type} {n : V → ℝ} {S : LMS.Stage C n}
  {G G' : Geo finiteKit} {F : SGFun finiteKit.groupoid (Row.core C)}
  (L : LiftGeo G S.G F)

theorem d_map_page (h : ∀ A t, S.ht.d (L.map (anchor G A t)) = 0)
    (A : Lab finiteKit) (z : BookPoint A) :
    S.ht.d (L.map (G.page A z)) = 0 := by
  refine Geo.page_induct (fun x => S.ht.d (L.map x) = 0) h ?_ ?_ A z
  · intro _ _ x y hx hy
    rw [map_tens, S.ht.d_act]
    refine (S.neutral.nonpos _).antisymm ?_
    simpa [hx, hy, S.neutral.top_zero] using S.ht.le_d_mul (L.map x) (L.map y)
  · intro _ _ e x hx
    rw [map_push, S.ht.d_act, hx]

theorem sun_page {v : V} (L' : LiftGeo G' (S.L v) F)
    (h : ∀ A t, S.R v (L.map (anchor G A t)) = L'.map (anchor G' A t))
    (A : Lab finiteKit) (z : BookPoint A) :
    S.R v (L.map (G.page A z)) = L'.map (G'.page A z) := by
  refine Geo.page_rel (fun x y => S.R v (L.map x) = L'.map y) h ?_ ?_ A z
  · intro _ _ x y x' y' hx hy
    rw [map_tens, map_tens, (S.R v).map_act, (S.R v).map_mul, hx, hy]
  · intro _ _ e x x' hx
    rw [map_push, map_push, (S.R v).map_act, hx]

end OAI.NumberTheory.Langlands.EN.LiftGeo
