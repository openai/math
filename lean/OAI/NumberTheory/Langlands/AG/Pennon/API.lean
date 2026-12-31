module

public import OAI.NumberTheory.Langlands.AG.Pennon.Dual
public import OAI.NumberTheory.Langlands.AG.Grass.API
public import OAI.NumberTheory.Langlands.RelativeLocal
import OAI.NumberTheory.Langlands.AG.MorphismsBasic
import OAI.NumberTheory.Langlands.AG.Space.Lift

/-!
# Representability and perfect locality
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.AG
open _root_.CategoryTheory Space

variable {k : Type} [CommRing k] {X Y : Space k} {A B : CommAlgCat.{0} k}

namespace Pennon
variable [Grass.API] {M : QC X}

lemma representable (h : M.IsBundle) : Representable (π M) := by
  rw [← toProj_π ⟨M,h⟩]
  exact (OpenImm.of_isIso _).representable.comp (Grass.representable_π ..)

lemma zariski [Zariski X] (h : M.IsBundle) : Zariski (Pennon M) :=
  (representable h).relZariski.dom

lemma perfectLocal (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
    [Zariski X] [PerfectLocal p X] (h : M.IsBundle) :
    PerfectLocal p ((Pennon M).perfection p) := by
  have : IsPerfect p X := PerfectLocal.isPerfect p
  have : PerfectLocal p (X.perfection p) :=
    PerfectLocal.of_iso p (asIso (perfection.proj ..)).symm
  exact perfectLocal_perfection p (representable h)

end OAI.NumberTheory.Langlands.AG.Pennon
