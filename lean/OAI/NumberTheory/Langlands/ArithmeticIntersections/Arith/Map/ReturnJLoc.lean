module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.ReturnJ
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.LocalLMS
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.ExtensionSpec
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.GrowMap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SpecVisible
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.StrongCuts
import OAI.NumberTheory.Langlands.LMS.Embedding

/-!
# Extension and local price
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map

variable {R S : Arith} (m : Map R S) [LengthComplete R.G] [LengthComplete S.G]
    [LMS.CompletionTheory.{0}] [LMS.JTheory.{0}]
    {v : R.Place} {w : S.Place} (h : m.place v = w)
    (s : Specialization v) (t : Specialization w) [s.Good] [t.Good]
    {A : Row R.B}

theorem returnJ_loc_of_carriesSpec (hs : m.CarriesSpec s t)
    (z : v.system A) (X : A.bdl.Cut) :
    t.returnJ (m.bundleR.row A) (m.loc h z) (m.g.sub X) = s.returnJ A z X := by
  induction z using (v.denseRange_pt A).induction_on with
  | hp =>
    exact isClosed_eq ((t.continuous_returnJ _ _).comp ((m.loc h).isometry A).continuous)
      (s.continuous_returnJ A _)
  | ih x =>
    obtain ⟨a,b,hx⟩ := x.exists_between
    have hd : (m.bundleR.row A).dim = A.dim := m.rank_eq _
    rw [m.loc_pt, t.returnJ_pt _ (m.lat_between h hx), s.returnJ_pt _ hx]
    erw [← m.lat_strip h hs a b A.bdl X, ← m.lat_inf, rank_lat, hd, m.rk_g_sub]

theorem returnJ_loc [IsDense R] (z : v.system A) (X : A.bdl.Cut) :
    t.returnJ (m.bundleR.row A) (m.loc h z) (m.g.sub X) = s.returnJ A z X :=
  m.returnJ_loc_of_carriesSpec h s t (m.carriesSpec_of_dense h s t) z X

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map
