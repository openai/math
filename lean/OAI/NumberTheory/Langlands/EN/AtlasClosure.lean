module

public import OAI.NumberTheory.Langlands.EN.Atlas
public import OAI.NumberTheory.Langlands.Arrows.AtlasClosure
import OAI.NumberTheory.Langlands.EN.AtlasProof
import OAI.NumberTheory.Langlands.EN.EmitterClosure
import OAI.NumberTheory.Langlands.EN.JointClosure

public section
namespace OAI.NumberTheory.Langlands.EN

theorem emAtlasTheorem : EmAtlasTheorem := @emAtlasProof emSceneTheorem emJointTheorem

end OAI.NumberTheory.Langlands.EN
