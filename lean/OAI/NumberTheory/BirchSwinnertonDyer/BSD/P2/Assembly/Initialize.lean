module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Problem.Initialize
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Specialist
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Assembly.Station
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.Line
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Assembly.Lab.Outpost

/-! # From the primary package to fixed-width stations -/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Assembly
open Primary

public theorem stations_reference (pkg : specialist.Package)
    (u : Factorial) :
    ∃ t, ∀ {ι : Type} [Finite ι]
      (P : ι → Pencil) [∀ i, (P i).IsArith] (_ : ∀ i, (P i).Fit)
      (a : ι → ℚ), (∀ i, 0 < a i) →
      ∀ j : ι, P j = Pencil.line → ∀ N : ℕ, 0 < N →
      Nonempty (Station (reference u P a) t N) := by
  obtain ⟨r,hr,h⟩ := pkg
  refine ⟨tariff r, ?_⟩
  intro ι _ P _ fit a ha j hj N hN
  classical
  let := Fintype.ofFinite ι
  let : Nonempty ι := ⟨j⟩
  let p : Problem ι := ⟨P,a,u,N,ha,by positivity⟩
  let : ∀ i, (p.P i).IsArith := fun i => inferInstanceAs ((P i).IsArith)
  obtain ⟨s⟩ := p.start fit specialist r hr (h N hN)
  let l : Lab p r := {
    j := j, line := hj.symm
    receives := s.support.1
    reg := s.reg, tests := s.tests, u := s.u, grows := s.grows.mono_left s.le
    Y := s.Y, tr := s.tr, jet := s.jet, anchor := s.anchor
  }
  obtain ⟨A,sh,hA,T,⟨S⟩⟩ := s.support.2
  exact l.outpost hA S

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Assembly
