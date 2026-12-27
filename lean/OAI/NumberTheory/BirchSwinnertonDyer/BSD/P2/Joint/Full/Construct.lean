module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Accessor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SensorAtlas.Marked.Assembly


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

/-- Existence of a linked realization on any full joint wire. -/
public theorem Joint.Full.exists_realization {u : Factorial} {J : Joint u}
    (h : J.Full) (b : ℝ) (hb : 0 < b) :
    ∃ R : Realization, R.World ∧ R.b = b ∧ R.jetFilter = u.u ∧ Nonempty (R.Link J.W J.j) := by
  let A : SensorAtlas.Marked := ⟨⟨u,J,b,hb⟩,1⟩
  obtain ⟨_,d⟩ := A.exists_best
  let N : A.Model := d.model
  exact ⟨_,A.world d h,rfl,rfl,⟨A.link N⟩⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
