module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Marker


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context

open P2 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Time

def tateMarkPole (C : Context) : Pole :=
  C.R.b • Pole.band 0 1

variable (C : Context)

lemma tateMarkPole_width : C.tateMarkPole.width = C.R.b := by
  simp [tateMarkPole]

variable {I : Type}

/-- Anchor with reference mass, scaled unit time band. -/
def tateMarker (u : I → ℝ) : Marker u :=
  (Marker.band (.const u 0) (.const u 1)).scale (.const _ C.R.b) (fun _ => C.R.b_pos.le)

lemma tateMarker_apply {u : I → ℝ} (i : I) :
    C.tateMarker u i = C.tateMarkPole := rfl

lemma tateMarkPole_nonneg : 0 ≤ C.tateMarkPole :=
  (C.tateMarker 0).nonneg ()

lemma tateMarkPole_anchor : C.tateMarkPole.IsAnchor :=
  (C.tateMarker 0).anchor ()

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context
