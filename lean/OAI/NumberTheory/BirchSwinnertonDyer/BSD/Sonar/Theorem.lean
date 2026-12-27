module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Window
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Early
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Echo
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Window.Power
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Window.Reading.Trace
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.CutAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.API


namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar

open BSDSpec Abelian BSDSpec.Sonar Window

public theorem windows : Windows where
  toElliptic := @ellipticWindows Common.EC.halfPlane
  observations _ h := by
    obtain ⟨_,hm⟩ := window_marks h
    have t := early_ready h hm
    exact t.observation t.tail
  joint A h := EarlyReady.joint A (fun i => (A i).res ℚ) (fun i _ => early_ready (h i))
  trace _ h := by
    obtain ⟨_,hm⟩ := window_marks h
    exact (early_ready h hm).reading.trace_result h
  strip _ h _ hm := by
    obtain ⟨b,k,e⟩ := sound h hm
    have t := early_ready h hm
    exact ((t.cutting b k).transfer e).strip t.shoal t.taut t.reading
  reflected_strip _ h r _ hm := by
    obtain ⟨b,k,e⟩ := sound h hm
    have t := early_ready h hm
    exact ((t.axis r b k).transfer e).axis t.shoal
  res_L _ h := restriction_L h
  res_marks _ h _ := res_marks h
  signed _ _ _ _ _ ha hb fa fb k := by
    obtain ⟨_,hm⟩ := window_marks ha
    obtain ⟨_,hn⟩ := window_marks hb
    have h := early_ready ha hm
    have g := early_ready hb hn
    exact echo_res ha hb fa fb hm hn h.left g.left
      (identify_axis (from_window h.statistics g.statistics k))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar
