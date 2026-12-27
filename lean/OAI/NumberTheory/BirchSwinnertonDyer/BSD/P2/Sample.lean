module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.System
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Geo
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Screen.Reel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.TapeResult
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.FitGeo
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.RadicalArith
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Screen.Sync.Sharp


namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H SharedCat Gauss

attribute [local instance 2000] Preorder.smallCategory

public theorem jets_available {ι : Type}
    (u : Factorial) (P : ι → Pencil) (hgeom : ∀ i, (P i).IsGeom)
    (a : ι → ℚ) (ha : ∀ i, 0 < a i) :
    Nonempty (JetSystem u P a) := by
  have : ∀ i, (P i).IsArith := fun i => (hgeom i).radical.isArith
  obtain ⟨A,_,_,_,T,_,_,J,h,clones⟩ :=
    tape_reference u P (fun i => (hgeom i).fit) a ha
  obtain ⟨s,g,sync⟩ := Screen.clone_wire h clones
  obtain ⟨j,c,-,d⟩ := s.reach
  exact ⟨⟨TensorCat.of s.last.UL, g,
    s.wire, j, s.hasLengths, c, d, sync.sharp (Screen.sharp_gap h)⟩⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
