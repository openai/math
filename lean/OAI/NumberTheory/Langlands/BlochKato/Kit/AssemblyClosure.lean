module

public import OAI.NumberTheory.Langlands.BlochKato.Kit.FlowAPI
public import OAI.NumberTheory.Langlands.BlochKato.AssemblyAPI
import OAI.NumberTheory.Langlands.BlochKato.Assembly.Here

public section

namespace OAI.NumberTheory.Langlands.BlochKato.Kit

theorem flowAPI : FlowAPI := by
  exact Assembly.flow

theorem assemblyAPI : AssemblyAPI := by
  exact Assembly.assemble

end OAI.NumberTheory.Langlands.BlochKato.Kit
