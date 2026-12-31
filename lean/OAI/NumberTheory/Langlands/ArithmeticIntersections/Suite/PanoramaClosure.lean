module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Suite.Panorama
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Suite.PanoramaProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Finish.Average
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveSunClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Amplify.Close
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Marking.HullProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Finish.Quotients
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.PaintClosure
import OAI.ArithmeticGeometry.Langlands.BranchClosure
import OAI.NumberTheory.Langlands.Digit.ShellClosure

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Suite

open ArithmeticGeometry.Langlands

public theorem panoramaAPI : PanoramaAPI := by
  have := Mixed.Finish.avgHubAPI
  have := Arith.haveSun
  have := Mixed.Amplify.Close.zoomAPI
  have := Marking.hullAPI
  have := Mixed.Finish.quotientsAPI
  have := Reel.paintAPI
  have := boxBranchAPI
  have := Digit.shellAPI
  exact panorama_proof

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Suite
