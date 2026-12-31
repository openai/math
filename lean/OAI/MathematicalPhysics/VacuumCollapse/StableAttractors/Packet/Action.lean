module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.BranchDefs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.Glass.GlassAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.PolyRel.WaveEinsteinPolyTools

-- internal

/-!
# Action of a change of chart and scale on a metric-like tensor

Some useful identities for the branch and polarization calculations.
`act_eq`: split into transport and the pointwise matrix `action0`.
`action0_eq`: the latter is the tensorial action (linear in scalar and gradient).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet

set_option autoImplicit false

public section
noncomputable section

open ER
open scoped Matrix Matrix.Norms.Elementwise

namespace Glass
open scoped ER.PolyRel.Tactic

variable (G : Glass) (W : Change)

lemma action0_mulVec (x : X 4) (h : Ten ℝ) :
    G.action0 W x *ᵥ h =
      Raw.J h 0 (Raw.z (G.fr.a x)) (W.v x) (grad4 W.v x) + W.l x • h := /-impl-/
  columns_mulVec (by polylinear) _

lemma act_eq (u : TenF) (x : X 4) :
    G.act W u x = G.action0 W x *ᵥ u x + ∑ i, W.v x i • pd i u x := /-impl-/ by
  rw [action0_mulVec]
  simp only [act, Frozen.J, Raw.J, Raw.physD, grad4, Pi.zero_apply, zero_add, smul_add,
    Finset.sum_add_distrib]
  abel

@[expose] def actionScale (x : X 4) : ℝ :=
  W.v x ⬝ᵥ ((2 : ℝ) • Raw.z (G.fr.a x)) + W.l x

-- begin internal

private def tensor (s : ℝ × Four (X 4)) (h : Ten ℝ) :=
  s.1 • h + (2 : ℝ) • pack (fun i => Raw.mv h (s.2 i))

-- end internal

/-- Scaling plus acting on both indices (in the derivative convention of `Raw.J`). -/
def tensorAction : (ℝ × Four (X 4)) →L[ℝ] Matrix IdS IdS ℝ := /-impl-/ by
  have h (u : Ten ℝ) : IsLinearMap ℝ (fun s => tensor s u) := by unfold tensor; polylinear
  have hl : IsLinearMap ℝ (fun s => columns (tensor s)) :=
    ⟨fun _ _ => Matrix.ext fun i _ => congrFun ((h _).map_add ..) i,
     fun _ _ => Matrix.ext fun i _ => congrFun ((h _).map_smul ..) i⟩
  exact (hl.mk' _).toContinuousLinearMap

lemma action0_eq (x : X 4) :
    G.action0 W x = tensorAction (G.actionScale W x, grad4 W.v x) := /-impl-/ by
  change _ = columns (tensor (G.actionScale W x, grad4 W.v x))
  unfold action0 tensor
  congr 1; funext h
  simp only [actionScale, dotProduct, Pi.smul_apply, smul_eq_mul, Raw.J, Raw.physD,
    Pi.zero_apply, zero_add, smul_smul, ← Finset.sum_smul, add_smul]
  abel

end Glass

/-! ## Mixing two changes -/

variable {x : X 4}

lemma grad_mix {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : X 4 → E} (ha : CAt 1 a x) (hb : CAt 1 b x) (r s : ℝ) :
    grad4 (r • a + s • b) x = r • grad4 a x + s • grad4 b x := /-impl-/ by
  rw [grad4_add, grad4_smul, grad4_smul]
  · rfl
  · exact ha.const_smul r
  · exact hb.const_smul s

lemma Change.v_mix (A B : Change) (r s : ℝ) :
    v (r • A + s • B) = r • A.v + s • B.v := rfl

lemma Change.l_mix (A B : Change) (r s : ℝ) :
    l (r • A + s • B) = r • A.l + s • B.l := rfl

namespace Glass

variable (G : Glass) {A B : Change}

lemma action0_mix (ha : CAt 1 A.v x) (hb : CAt 1 B.v x) (r s : ℝ) :
    G.action0 (r • A + s • B) x = r • G.action0 A x + s • G.action0 B x := /-impl-/ by
  simp only [action0_eq, ← map_smul, ← map_add]
  congr 1
  refine Prod.ext ?_ (grad_mix ha hb r s)
  simp only [actionScale, Change.v_mix, Change.l_mix, Pi.add_apply, Pi.smul_apply,
    add_dotProduct, smul_dotProduct, Prod.fst_add, Prod.smul_fst, smul_add]
  abel

lemma act_mix (ha : CAt 1 A.v x) (hb : CAt 1 B.v x) (r s : ℝ) (u : TenF) :
    G.act (r • A + s • B) u x = r • G.act A u x + s • G.act B u x := /-impl-/ by
  simp only [act_eq, action0_mix G ha hb, Matrix.add_mulVec, Matrix.smul_mulVec,
    Change.v_mix, Pi.add_apply, Pi.smul_apply, add_smul, smul_assoc, Finset.sum_add_distrib,
    smul_add, Finset.smul_sum]
  abel

end Glass

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet
