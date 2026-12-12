module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Routes.BaseChange
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.MarkedSpreads

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi.Route

open OAI.NumberTheory.Transcendence Curves _root_.AlgebraicGeometry CategoryTheory PeriodBounds.MarkedSystems AG

variable (H : Hall)

abbrev fieldlet : Fieldlet := ⟨H.E,inferInstance⟩

abbrev hallModel : Model (qmodel H.Pt) (fieldlet H) :=
  ⟨_,hallQCart H⟩

lemma spot : (hallModel H).spot = H.seat :=
  ContinuousMap.ext fun x => hall_qpoints H x

abbrev base : Sp H.A ⟶ Sp ℚ := Sp.map (algebraMap ..)

lemma exact_hall : Exact H.seat (base H) := by
  have e : base H = (hallModel H).base := Subsingleton.elim ..
  rw [← spot,e]
  exact (hallModel H).exact_spot

variable {x y z : H.Pt}

/-- Profinite extension of `Hall.sail`. -/
def sail (p : ProPath x y) : H.Route x y := cross H.seat p

lemma sail_of (p : πpath x y) : sail H (.of p) = H.sail p :=
  cross_of ..

lemma sail_trans (p : ProPath x y) (q : ProPath y z) :
    sail H (p.trans q) = (sail H p).trans (sail H q) :=
  cross_trans ..

lemma continuous_sail : Continuous (sail H (x := x) (y := y)) :=
  continuous_cross _

lemma sail_injective : Function.Injective (sail H (x := x) (y := y)) :=
  (exact_hall H).inj

lemma mem_range_sail (r : H.Route x y) :
    r ∈ Set.range (sail H) ↔ color (base H) r = 1 :=
  (exact_hall H).mem_range _

end OAI.AlgebraicGeometry.ZilberPink.Jacobi.Route
