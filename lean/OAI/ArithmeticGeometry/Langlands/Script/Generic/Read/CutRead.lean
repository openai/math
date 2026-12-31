module

public import OAI.NumberTheory.Langlands.ED.Torsion.TorsionBasic
public import OAI.ArithmeticGeometry.Langlands.Script.Generic.TPAPI
public import OAI.NumberTheory.Langlands.ED.Code.Infinite
import OAI.ArithmeticGeometry.Langlands.Script.Generic.Fan.Cord
import OAI.ArithmeticGeometry.Langlands.Script.Generic.BasedPoly
import OAI.ArithmeticGeometry.Langlands.Script.Generic.SeedGrow
import OAI.NumberTheory.Langlands.AbelSbBasic
import OAI.NumberTheory.Langlands.ED.Width.WidthCone

/-!
# Read tests cut polynomial kernels
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Script.Generic

open NumberTheory.Langlands

open ED
open scoped Ac Scalar

variable {C : Ac.{0}} [Scalar C] {X Y Z : C}
variable {R : Type} [CommRing R] [Algebra K0 R]
variable [Division] [TorsionData] {d : Type} [Fintype d]
open Torsion

open Code

variable [Abel C] [TorsionLaws] [Division.Laws] [Phases] [PhaseLaws] [UnaryLaws] [InfiniteLaws]

theorem Read.cut (x : Read d Y) {I : Type} [Fintype I]
    (r : Row d I) (p : I → Mor X Y) :
    Cut (fun c => (x.eqn r p c).ker) := by
  obtain ⟨s⟩ := seed_exists r.W r.nonneg
  obtain ⟨F⟩ := exists_fan r.nonneg r.mem s.mem
  let q (t : Param d) := bipro.lift (fun j => F.cord x.op x.seat p j t)
  have e (t) : (x.eqn r p t).ker = (q t).ker := by
    obtain ⟨u,h⟩ := F.cord_single x.op x.seat p t
    let v j := ↑u * (x.seat.translate (-t)).read r.W (s.f j)
    have proj (j) : q t ≫ₐ bipro.proj _ j = x.eqn r p t ≫ₐ x.op (v j) := by
      dsimp only [q]
      rw [bipro.lift_proj, h]
      simp only [Seat.translate_read, v]
      rfl
    refine eq_of_forall_le_iff (fun _ => ?_)
    rw [Mor.le_ker_iff, Mor.le_ker_iff]
    constructor
    · intro e
      apply bipro.ext_in
      intro j
      rw [Mor.seq_assoc, proj, ← Mor.seq_assoc, e, Mor.zero_seq, Mor.zero_seq]
    · intro e
      refine Rep.cancel x.op (show Unimod v from (s.unimod _).scale u) _ (fun j => ?_)
      rw [Mor.seq_assoc, ← proj, ← Mor.seq_assoc, e, Mor.zero_seq]
  rw [funext e]
  exact Cut.ker (r.nonneg.add r.nonneg)
    (poly_iff.mpr (Based.lift (fun j => (F.based_cord ..).mono F.cloud_le)))

end OAI.ArithmeticGeometry.Langlands.Script.Generic
