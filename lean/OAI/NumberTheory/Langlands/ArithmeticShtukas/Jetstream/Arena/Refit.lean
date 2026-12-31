module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream.Arena
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream.Arena.Taxi
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fuse.Bipro
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Transport within an ambient
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream
open Cube
open scoped Ac

variable {n : ℕ}

namespace Arena
variable {C : Ac.{0}} [Abel C]

structure Refit (x y : Arena C n) where
  via (v) : IsoA (x.obj v) (y.obj v)
  high (v) : (via v).hom.push (x.hi v) = y.hi v
  low (v) : (via v).hom.push (x.lo v) = y.lo v
  edge (v w) (g : Edge v w) :
    x.edge v w g ≫ₐ (via w).hom = (via v).hom ≫ₐ y.edge v w g

variable {x y : Arena C n}
open LatticeModifications PIT

theorem Refit.transport (h : Refit x y) (k) :
    Nonempty (IsoA (x.hole k) (y.hole k)) ∧
    ∀ t, Nonempty (IsoA (x.gauge k t) (y.gauge k t)) := by
  let F : Fuse (fun _ : Unit => C) C := ⟨Ac.eval _ (), Ac.eval_exact _ ()⟩
  let st (v) : F.Seam (fun _ => x.obj v) (y.obj v) := ⟨h.via v⟩
  have cp {v S T} (e : (h.via v).hom.push S = T) :
      (st v).Cut (fun _ => S) T := by
    unfold Fuse.Seam.Cut Fuse.Seam.cut Fuse.cut
    simp only [F,Fuse.eval_pack]
    exact e
  let c : Taxi F (fun _ => x) y := {
    seat := st
    edges v w g := by
      change (h.via v).inv ≫ₐ x.edge v w g ≫ₐ (h.via w).hom = _
      rw [h.edge]
      simp
    roof _ := cp (h.high _)
    floor _ := cp (h.low _) }
  exact ⟨Fuse.Seam.gap_iso c.seat c.edges c.roof c.floor k,
    c.gauge_iso k⟩

theorem Refit.cost (h : Refit x y) (ℓ : Length C ℝ) (k) :
    x.cost ℓ k = y.cost ℓ k :=
  congrArg shortage (funext fun t => ℓ.iso ((h.transport k).2 t).some)

end Arena
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream
