module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gloss
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay.Approved
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Workshop.Prize
import OAI.NumberTheory.Langlands.ArithmeticShtukas.GlossPalace
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Olympus.Spine
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reservoir.Reservoir
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger.Exists
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Large
import OAI.NumberTheory.Langlands.ArithmeticShtukas.ConfigExist
import OAI.NumberTheory.Langlands.PlaceTower.Enlarge
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Finish.Stock

/-!
# Enacting the Workshop on glossy dates

See P4, start.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas
open ArithmeticIntersections Arith Mixed BX Suite FundamentalCurve LatticeModifications _root_.Filter HalfDay
open scoped AG.Concrete Concrete

public theorem glossRequest_out [HaveSun] :
    ∃ C, ∀ u, ∃ a : GlossRequest, a.C = C ∧ a.u = u := by
  obtain ⟨C, hc, out⟩ := Finish.jointStock
  refine ⟨C, fun u => ⟨⟨C, hc, u, fun _ _ => True, ?_⟩, rfl, rfl⟩⟩
  intro B _ P
  obtain ⟨D, x, h⟩ := out B P u
  exact ⟨D, x, h, trivial⟩

public theorem exists_glossRequest [HaveSun] : Nonempty GlossRequest := by
  obtain ⟨u⟩ := (inferInstance : Nonempty BX.Basis)
  obtain ⟨_, h⟩ := glossRequest_out
  obtain ⟨a, _⟩ := h u
  exact ⟨a⟩

variable [Zenith]

/-- You can use dates meeting these criteria only,
and still secure the Workshop as in `Workshop.earning`. -/
public theorem raised_noon (a : GlossRequest) (w : Workshop)
    (h : Approved {t | t ∈ glossy a → w.WorksAt t.g t.W.T}) :
    w.Initiated := by
  refine @Workshop.initiate _ w configsExist ?_
  have := Wall.Reservoir.wellspring_neBot
  obtain ⟨Q, hQ, h⟩ := h
  obtain ⟨r, hr⟩ := (HalfDay.eventually_iff.mp h).exists
  -- As in Workshop.earning: invoke season with
  -- *its* choices of r and common config predicate Q,
  -- tower still free.
  intro B _ T _ F _ _
  refine ((validBig_common F).and (hQ F)).mono fun g ⟨_, u⟩ => ?_
  -- Difference: realize with glossy deployment.
  obtain ⟨P, first⟩ := PlaceTower.exists_starting g.split
  obtain ⟨D, x, joint, want⟩ := a.ask B P
  obtain ⟨W, _, D', x', rfl, rfl, hd, hx, eq, center, suit⟩ :=
    palace_inked g.setup joint.1 joint.2.2.1 joint.2.2.2.2.2
  cases hd; cases hx
  -- Retain this particular ink for all mixers while going upstairs.
  let R (V : Palace g.setup) (T : Tower V.B) (m : Marking V.B) :=
    ∃ (H : Hanger g) (_ : H.toOlympus.Remarkable) (i : Marking H.B),
      H.toPalace = V ∧ HEq H.T T ∧ HEq i m ∧ H.toOlympus.MixesWith i
  obtain ⟨H, _, _, rfl, ht, hi, music⟩ :=
    Olympus.upstairs_inked g (P := fun V _ T _ => R V T) (by
      intro O _ m plays
      obtain ⟨H, rfl⟩ := Hanger.available O
      exact ⟨H, inferInstance, m, rfl, HEq.rfl, HEq.rfl, plays⟩) W T ⟨0, first.symm⟩ _ suit
  cases ht
  cases hi
  obtain ⟨d, hd⟩ := (hr _ g H).exists
  exact hd u ⟨_, _, joint, want, eq, center, suit, music⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas
