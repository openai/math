module

public import OAI.NumberTheory.BSD.C12.Advance
public import OAI.NumberTheory.BSD.C12.Spine.Joint
public import OAI.NumberTheory.BSD.C12.Spine.Engage
public import OAI.NumberTheory.BSD.C10.Top.Spec
public import OAI.NumberTheory.BSD.C11.Advance
public import OAI.NumberTheory.BSD.C12.Assembly
import OAI.NumberTheory.BSD.C11.H.Dimension.RotUnitary

namespace OAI.NumberTheory.BSD.C12

public theorem advance [RFClosed] [Play] [Engage] [C10.VariationTheorem]
    [C11.Advance] [AssemblyAPI] :
    Advance where
  step X ha h7 := by
    -- Upgraded system with mask and wave data
    obtain ⟨A, G, p, h, w, tests, _, _, _, he⟩ := Play.step X ha h7
    -- Prepare the system P for variation and universal splitting
    obtain ⟨P, q, g, t, tests', sp, pad⟩ :=
      Engage.plot p h tests (C11.Rot X.a) (C11.Rot.isUnitary _)
    have hv : C10.Available t.story X.a := by rw [← he]; exact C10.VariationTheorem.thm _ _ t w
    obtain ⟨_, _, ⟨r⟩⟩ := C11.Advance.step X.a X.pos t.story hv tests.sep pad sp
    obtain ⟨J, s, goal⟩ := AssemblyAPI.goal r X.E q.standard X.pos
    -- Keep P for the milestone
    exact ⟨P, G, q, g, J, s, tests', goal⟩

end OAI.NumberTheory.BSD.C12
