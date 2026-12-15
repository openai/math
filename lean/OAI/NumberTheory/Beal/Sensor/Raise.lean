module

public import OAI.NumberTheory.Beal.ProbeCalculus.Raise
public import OAI.NumberTheory.Beal.Cone.Costs
import OAI.NumberTheory.Beal.ProbeCalculus.TensorAction

/-! Further rules for raising readings. -/

public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.ProbeCalculus

open Cone Filter

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {X Y : ι → Type} {I : Sector} {A : ∀ i, Env (X i)}

section

variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]

theorem World.has_shift_neg {W : World L} {P : Probe L I Y} {a : Plane} {y : W.Val Y} :
    (W.shift (-a)).Has P y ↔ W.Has (P.shift a) y := by
  rw [← has_shift (a := a), shift_shift, neg_add_cancel, shift_zero]

variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
    {f : ∀ i, X i → Y i} {t : ℝ}

theorem Probe.raise_read (P : Probe L I Y) (hf : ∀ᶠ i in u, (A i).Typed I (f i)) (ht : 0 ≤ t) :
    (P.read f : Read L A).raise t = Read.raise ⊥ t ⊔ (P.shift (up t)).read f := by
  refine Read.ext fun W x hx => ?_
  rw [World.sees_raise ht, World.sees_read hf, World.has_shift_neg, World.sees_sup,
    World.sees_raise ht, World.sees_bot, World.sees_read hf, and_iff_right hx]

theorem Probe.ub_raise_read (P Q : Probe L I Y)
    (hf : ∀ᶠ i in u, (A i).Typed I (f i)) (ht : 0 ≤ t) :
    ((P.read f : Read L A).raise t).UB ((Q.read f).raise t) (P.defect Q) := by
  rw [P.raise_read hf ht, Q.raise_read hf ht, ← defect_shift _ _ (up t)]
  exact (read_ub hf _ _).sup_left _

end

variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)] {t : ℝ}

theorem Read.cost_tap_drift [Costs] (ht : 0 ≤ t) :
    (tap (up t) (fun _ => id) : Read L A).cost =
      Asymptotic.mk u (fun i => (A i).drift (up t)) := by
  have hz : (tap (-up t) (fun _ => id) : Read L A) = ⊥ := by
    refine le_bot_iff.mp (le_iff.mpr (fun W x hx => ?_))
    exact W.sees_tap.mpr ⟨hx.assigns, hx.assigns.zero.cool (by simp [ht])⟩
  rw [← zero_add (Asymptotic.mk _ _), ← cost_bot (L := L) (A := A), ← hz,
    (realizes_tap ..).cost, (realizes_tap ..).cost, ← Asymptotic.mk_add]
  congr 1
  funext i
  rw [← Costs.cost_shift _ ((Body.sep_tap _).add_right _)]
  simp [add_comm]

end OAI.NumberTheory.Beal.ProbeCalculus
