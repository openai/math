module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Atmosphere.Rel
import OAI.NumberTheory.Langlands.Obs.OnArrow

/-!
# Graph-specialization calculus from observations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Atmosphere

open scoped Ac

theorem closed {K C D : Ac.{0}} [Tensor K]
    [Abel C] [Abel D] [Measured C] [Measured D]
    {F : AF K C} {G : AF K D} {p : Porthole F} {q : Porthole G}
    (s : p.Spec q) : Closed s where
  map f := s.watch.rel_map f
  seq h k := Obs.Rel.seq (o := s.watch) h k
  add h k := Obs.Rel.add (o := s.watch) h k
  wr Z h := s.watch.wr_of_cyl p.ten q.ten (fun Y r => s.cyl r Y) Z h

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Atmosphere
