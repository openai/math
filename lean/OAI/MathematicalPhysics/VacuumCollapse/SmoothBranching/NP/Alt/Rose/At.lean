module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Alt.ModelCore
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.G.Proof.Sphere

/-!
# Completeness of the leading-cut frame
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Alt.Rose.At

set_option autoImplicit false

open News
open scoped Matrix

variable {o : Rose} {n : V 3}
local notation "p" => tx 0 n
local notation "g" => eta 4

public lemma tangent (o : Rose) (hn : n ∈ sky) :
    ∑ i, n i • o.e n i = 0 := by
  have hz : ∑ i, n i • (proj n).col i = 0 := by
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      proj, Matrix.col_apply, Pi.zero_apply]
    simp_rw [mul_comm (n _)]
    simpa only [sp_tx] using q_sp (show p ∈ cyl from tx_mem_cyl.mpr hn) j
  simp_rw [Rose.e, da3, ← map_smul, ← map_sum, hz, map_zero]

private lemma screen (h : o.At n) (hn : n ∈ sky) :
    G.Screen p g (o.U n) (o.e n) :=
  ⟨tx_mem_cyl.mpr hn, isSymm_eta _, h.uu, h.ue, h.ee,
    by rw [sp_tx]; exact tangent o hn⟩

private lemma last (h : o.At n) :
    G.LastSlot g (o.U n) (o.e n) (o.N n) :=
  ⟨by rw [bil_comm (isSymm_eta _), h.un],
    fun _ => by rw [bil_comm (isSymm_eta _), h.en], h.nn⟩

public lemma expand (h : o.At n) (hn : n ∈ sky) (v : V 4) :
    v = bil g (o.U n) v • o.N n + bil g (o.N n) v • o.U n +
      ∑ i, bil g (o.e n i) v • o.e n i := by
  rw [add_comm (_ • o.N n)]
  exact (G.Proof.spacetime_expand (screen h hn) (last h) v).symm

public lemma complete (h : o.At n) (hn : n ∈ sky) (a b : Fin 4) :
    g a b = o.U n a * o.N n b + o.N n a * o.U n b +
      ∑ i, o.e n i a * o.e n i b := by
  have e := congrArg (· * g)
    (G.Proof.spacetime_complete (screen h hn) (last h))
  rw [mul_assoc, eta_mul_eta, one_mul, mul_one] at e
  have := congrArg (fun M : Mat 4 4 => M a b) e.symm
  simpa only [Matrix.add_apply, Matrix.sum_apply, Matrix.vecMulVec_apply] using this

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Alt.Rose.At
