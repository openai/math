module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Offering
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Total

/-! From experiments for the issued editions, initiate the workshop. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications SatakeEq
open scoped AG.Concrete Concrete

variable [Zenith]

namespace HalfDay

lemma launch {s} (t : HalfDay) (hs : t ∈ s)
    (p : Townhall t.W.toAgora t.c)
    (total : Spiral.Total t.g t.W.P t.W.T)
    (h : ∀ (b : Basic t.F t.g.n t.g.b) (e : Spiral t.g t.W.P t.W.T b),
      ∃ r : Premiere t.W.street, (r.triple (e.estate t.W p)).Experiments
        motionWeight (motionPlacements t.W.T.K t.g.ι) b.roots) :
    (Workshop.showing (builtOn s)).WorksAt t.g t.W.T := by
  intro b
  obtain ⟨e⟩ := total.spiral b
  obtain ⟨r,hr⟩ := h b e
  exact ⟨_, ⟨t,hs,(⟨p,b,e,r⟩ : Offering t),rfl⟩, hr⟩

end HalfDay
end OAI.NumberTheory.Langlands.ArithmeticShtukas
