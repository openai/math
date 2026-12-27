module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Solid
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Chamber
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.JetPuff

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX

open _root_.CategoryTheory CategoryTheory P2 SharedCat LegTwist

variable {C : Context} {W : WX C}
variable {ps : List (Cut W.T)} {x : W.I} {a b : ℝ} {τ : ℕ}

namespace Chamber

variable (h : W.Chamber ps x a b τ)



lemma killed (s : W.Probe) :
    s.sense.Killed (s.cuts W.dial ps) (legCut x (τ • Leg.strip h.le)) := by
  apply (h.restricts s).killed
  simp only [Sonde.cuts, List.map_cons, List.map_nil, List.mem_singleton, map_nsmul, bandCut,
    tw_legCut]
  apply Subtype.ext
  exact map_nsmul (oneLeg x) τ (Leg.strip h.le).val


include h in
lemma moored (s : W.Probe) :
    s.sense.Moored (s.cuts W.dial ps) x :=
  (h.killed s).moored_leg

end Chamber
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
