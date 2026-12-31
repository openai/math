module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Solar
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.GenericLMS
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.LocalLMS
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.ExtensionSpec
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.GrowMap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SpecVisible
import OAI.NumberTheory.Langlands.LMS.Embedding
import OAI.NumberTheory.Langlands.PrismStrip

/-!
# Extension of solar maps
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map

variable {R S : Arith} (m : Map R S) [LengthComplete R.G] [LengthComplete S.G]
    [LMS.CompletionTheory.{0}]
    {v : R.Place} {w : S.Place} (h : m.place v = w)
    (s : Specialization v) (t : Specialization w) [s.Good] [t.Good]
    {A : Row R.B}

theorem loc_solar_of_carriesSpec (hs : m.CarriesSpec s t) (x : R.generic A) :
    m.loc h (s.solar x) = t.solar (A := m.bundleR.row A) (m.generic x) := by
  let B := m.bundleR.row A
  symm
  change t.app (A := B) (m.generic x) = m.loc h (s.app x)
  apply eq_of_le_of_rk_ge
  swap
  · apply le_of_eq
    rw [t.rk_app]
    exact ((m.loc h).rk_map _).trans ((s.rk_app x).trans (m.generic.rk_map x).symm)
  refine (t.sends_app (A := B) (m.generic x)).le (y := ⟨m.loc h (s.app x)⟩) ?_
  intro a b
  rcases le_total b a with hab|hab
  · rw [Prism.strip_le_case _ hab]
    exact le_sup_right
  · let X := (A.toScore x).toScore.ge b
    have hx : ((s.prismSystem A).strip a b X).val ≤ s.app x ⊔ BT.shift 0 a :=
      (s.sends_app x).strip_le a b
    rw [s.strip_prismSystem _ hab] at hx
    have hm := (m.loc h).monotone A hx
    erw [m.loc_pt, m.lat_strip h hs a b A.bdl X, LMS.Embedding.map_sup, LMS.Embedding.map_shift,
      LMS.Embedding.map_zero] at hm
    rw [m.generic_toScore]
    change ((t.prismSystem B).strip a b (m.g.sub X)).val ≤
      (m.loc h (s.app x) : w.system B) ⊔ BT.shift 0 a
    rw [t.strip_prismSystem _ hab]
    exact hm

theorem loc_solar [IsDense R] (x : R.generic A) :
    m.loc h (s.solar x) = t.solar (A := m.bundleR.row A) (m.generic x) :=
  m.loc_solar_of_carriesSpec h s t (m.carriesSpec_of_dense h s t) x

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map
