module

public import OAI.MathematicalPhysics.VacuumCollapse.IVDualMachine
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GaugeBox
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse

open scoped Stabilization.Names

open_stabilization_methods

open Stabilization

/-!
# Reversing the time coordinate

No chain rules at a boundary are needed: as usual with chambers, all
derivatives are of fields defined in whole neighborhoods. We record literal
coordinate formulas also for nonsmooth representatives (using Lean's zero
defaults).
-/

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix
open Stabilization.Branching

open Set SmoothBranching.WJ Stabilization.Branching.WJ
open scoped Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

namespace Stabilization
open SmoothBranching

/-- Defeq `Damping.reverseTime`. -/
def reversal (z : V 4) := tx (-z 0) (sp z)

@[simp] lemma reversal_tx (t : ℝ) (x : V 3) : reversal (tx t x) = tx (-t) x := by
  simp [reversal]

@[simp] lemma reversal_invol (z : V 4) : reversal (reversal z) = z := by
  simp [reversal]

@[simp] lemma revSign_zero : revSign 0 = -1 := rfl
@[simp] lemma revSign_succ (i : Fin 3) : revSign i.succ = 1 := by
  simp [revSign]

@[simp] lemma revSign_mul (i : Fin 4) : revSign i * revSign i = 1 := by
  simp [revSign]; split <;> simp

lemma reversal_apply (z : V 4) (i) : reversal z i = revSign i * z i := by
  cases i using Fin.cases <;> simp [reversal]
  rfl

lemma reversal_single (i) : reversal (Pi.single i 1) = revSign i • (Pi.single i 1 : V 4) := by
  funext j
  rw [reversal_apply, Pi.smul_apply, smul_eq_mul]
  by_cases h : j = i
  · exact h ▸ rfl
  simp [h]

def reversalCLE : V 4 ≃L[ℝ] V 4 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := reversal
      invFun := reversal
      left_inv := reversal_invol
      right_inv := reversal_invol
      map_add' := fun _ _ => funext fun _ => by simp [reversal_apply, mul_add]
      map_smul' := fun _ _ => funext fun _ => by simp [reversal_apply, mul_left_comm] }

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma pd_reversal (f : V 4 → E) (x : V 4) (i) :
    pd i (f ∘ reversal) x = revSign i • pd i f (reversal x) := by
  change fderiv ℝ (f ∘ reversalCLE) x _ = _
  rw [reversalCLE.comp_right_fderiv]
  change fderiv ℝ f _ (reversal _) = _
  rw [reversal_single, map_smul]
  rfl

lemma hess_reversal (f : V 4 → E) (x : V 4) (i j) :
    hess (f ∘ reversal) x i j =
      (revSign i * revSign j) • hess f (reversal x) i j := by
  rw [hess, show pd j (f ∘ reversal) = revSign j • ((pd j f) ∘ reversal) from
    funext fun _ => pd_reversal .., pd, fderiv_const_smul_field]
  change revSign j • pd i ((pd j f) ∘ reversal) x = _
  rw [pd_reversal, smul_smul, mul_comm]
  rfl

end Stabilization

open Stabilization

namespace SmoothBranching.Ground
open Stabilization.Branching.Ground

variable {E : Type*} {T T' : Set ℝ} {k : ℕ}

lemma uncurry_rev (u : Ground E) : u.rev.uncurry = u.uncurry ∘ reversal :=
  funext fun z => by simp [rev, reversal, uncurry]

lemma rev_periodic {u : Ground E} {P : ℝ} (h : Function.Periodic u P) :
    Function.Periodic u.rev P :=
  fun t => by rw [rev_apply, neg_add]; exact h.neg _

lemma Per.rev {u : Ground E} (h : u.Per T) (hT : ∀ t ∈ T', -t ∈ T) :
    u.rev.Per T' :=
  fun t ht => h _ (hT t ht)

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma Class.rev {u : Ground E} (h : u.Class k T) (hT : ∀ t ∈ T', -t ∈ T) :
    u.rev.Class k T' :=
  fun t ht x => by
    rw [uncurry_rev]
    refine ContDiffAt.comp _ ?_ reversalCLE.contDiff.contDiffAt
    rw [reversal_tx]
    exact h _ (hT t ht) _

lemma dt_rev (u : Ground E) (t) : u.rev.dt t = -u.dt (-t) :=
  funext fun x => deriv_comp_neg (fun t => u t x) t

lemma pair_rev (u : Ground E) (t) : u.rev.pair t = (u (-t), -u.dt (-t)) :=
  Prod.ext rfl (dt_rev ..)

lemma j1_rev (u : Ground E) (t x) :
    u.rev.j1 t x = (u (-t) x, fun i => revSign i • (u.j1 (-t) x).2 i) := by
  refine Prod.ext rfl (funext fun i => ?_)
  change pd i u.rev.uncurry (tx t x) = _
  rw [uncurry_rev, pd_reversal, reversal_tx]
  rfl

lemma j2_rev (u : Ground E) (t x) :
    u.rev.j2 t x = (u.rev.j1 t x,
      fun i j => (revSign i * revSign j) • (u.j2 (-t) x).2 i j) := by
  refine Prod.ext rfl (funext fun i => funext fun j => ?_)
  change hess u.rev.uncurry (tx t x) i j = _
  rw [uncurry_rev, hess_reversal, reversal_tx]
  rfl

end SmoothBranching.Ground

namespace SmoothBranching.Ha.Profile
open Stabilization.Branching.Ha Stabilization.Branching.Ha.Profile

lemma rev {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k} {u : Ground E} (h : Profile k u) : Profile k u.rev :=
  ⟨by rw [Ground.uncurry_rev]; exact h.cd.comp reversalCLE.contDiff, fun _ => h.per _⟩

end SmoothBranching.Ha.Profile

open SmoothBranching.Ultra Stabilization.Branching.Ultra

namespace SmoothBranching.Ground
open Stabilization.Branching.Ground

variable {E : Type} [NormedAddCommGroup E]

lemma Iso_rev {k T T' r} {u : Ground E}
    (h : Iso k T u r) (ht : ∀ t ∈ T', -t ∈ T) : Iso k T' u.rev r := by
  change Gauge.ofNorm.cube k {z : V 4 | z 0 ∈ T'} u.rev.uncurry r
  rw [uncurry_rev]
  refine Gauge.cube_comp (L := reversal) (f := u.uncurry)
    (s := {z : V 4 | z 0 ∈ T}) h ?_ (fun z hz => ht _ hz)
  intro b y hy
  have hnorm (z) : ‖reversalCLE z‖ ≤ 1 * ‖z‖ := by
    rw [one_mul]
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg z)).mpr fun i => ?_
    change ‖reversal z i‖ ≤ _
    cases i using Fin.cases <;> simpa [reversal_apply] using norm_le_pi_norm z _
  simpa only [one_mul] using! hy.map reversalCLE zero_le_one hnorm

lemma box_Iso_rev [NormedSpace ℝ E] {k T T' r} {b : Box} {u : Cu (Ground E)}
    (h : (Iso k T).box b u r) (ht : ∀ t ∈ T', -t ∈ T) : (Iso k T').box b u.rev r :=
  Gauge.box_map h ⟨⟨rev, fun _ _ => rfl⟩, fun _ _ => rfl⟩ fun _ h => Iso_rev h ht

end SmoothBranching.Ground

end
end

end OAI.MathematicalPhysics.VacuumCollapse
