module

public import OAI.GroupTheory.Langlands.GC.Local
public import OAI.GroupTheory.Langlands.GC.LocalProof.LocalEuler
import OAI.GroupTheory.Langlands.GC.RealProof.Arch

/-!
# Local duality and Euler
-/

public section
noncomputable section

namespace OAI.GroupTheory.Langlands.GC

namespace LocalProof

open NumberTheory.Langlands

variable (K : Type) [NontriviallyNormedField K] [LocalFld K]
    [CFT.LocalFormation] [Duality.LocalEuler] [Duality.ProjectiveDevissage]
    (p : ℕ) [Fact p.Prime]

def theory : LocalTheory p K where
  inv := inv K p
  finite := finite p
  dual_one e a b h := by
    let X : DM p (roots K p) := ⟨_,_,e,a,b,h,dualMu K p⟩
    exact (quality p X).nondegenerate (quality p X.flip)
  dual_two e a b h :=
    (quality (K := K) p ⟨_,_,e,a,b,h,dualMu K p⟩).first
  euler e a b h :=
    euler (K := K) p ⟨_,_,e,a,b,h,dualMu K p⟩
  euler_arch e a b h :=
    RealProof.euler (K := K) (p := p) ⟨_,_,e,a,b,h,dualMu K p⟩

theorem theory_inv : (theory K p).inv = inv K p := by unfold theory; rfl

end LocalProof

end OAI.GroupTheory.Langlands.GC
