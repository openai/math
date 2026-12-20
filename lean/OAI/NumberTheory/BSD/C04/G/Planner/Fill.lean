module
public import OAI.NumberTheory.BSD.C04.G.S.Cert
public import OAI.NumberTheory.BSD.C04.G.P.Plan
import OAI.NumberTheory.BSD.C04.G.Planner.Core
import OAI.NumberTheory.BSD.C04.G.P.BinFacts

namespace OAI.NumberTheory.BSD.C04.G.Round

public theorem planner_fill [Adaptive] : Planner where
  plan r mom w z hz := by
    have := r.room_for_planner
    refine r.planner_aux mom (fun j ↦ r.course_stats j (mom j))
      r.spark_for_planner w z hz ?_
    money only [hz, r.pz_error hz]

end OAI.NumberTheory.BSD.C04.G.Round
