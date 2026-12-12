module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Pad.Simultaneous

/-!
This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid.PadCalculus
open OAI.NumberTheory.Transcendence.PeriodBounds

open Nonstandard ValuedLattice
variable [M : World] [Arith M] [BandRules M]
variable {k : ★ ℝ} {a : ★ Arena} {t : Temp} {b : PadCalculus k a t}
variable {I : Type} [FrameIx I] [Finite I]

/-- Nonzero contraction (downward in every lattice). -/
structure Soft (k : ★ ℝ) (z : ★ ℂ) : Prop where
  ne : z ≠ 0
  small : Subpower k (cnorm z)

/-- Image and kernel under a contraction z, relative to A. -/
def active (z : ★ ℂ) (A X : b.Orb I) := A ⊔ scale z X
def dormant (z : ★ ℂ) (A X : b.Orb I) := X ⊓ scale z⁻¹ A

variable {A B X Y : b.Orb I} {z : ★ ℂ}

theorem le_active (z : ★ ℂ) (A X : b.Orb I) : A ≤ active z A X := le_sup_left
theorem dormant_le (z : ★ ℂ) (A X : b.Orb I) : dormant z A X ≤ X := inf_le_left

namespace Soft
variable (h : Soft k z)
include h

theorem le (X : b.Orb I) : scale z X ≤ X := scale_le h.ne h.small X

theorem active_le (g : A ≤ X) : active z A X ≤ X := sup_le g (h.le X)

theorem le_dormant (g : A ≤ X) : A ≤ dormant z A X :=
  le_inf g ((le_scale_inv h.ne).mpr (h.le A))

theorem active_mono (ab : A ≤ B) (xy : X ≤ Y) :
    active z A X ≤ active z B Y :=
  sup_le_sup ab (scale_mono h.ne xy)

theorem dormant_mono (ab : A ≤ B) (xy : X ≤ Y) :
    dormant z A X ≤ dormant z B Y :=
  inf_le_inf xy (scale_mono (inv_ne_zero h.ne) ab)

theorem active_self (A : b.Orb I) : active z A A = A := sup_eq_left.mpr (h.le A)

theorem dormant_self (A : b.Orb I) : dormant z A A = A :=
  le_antisymm (dormant_le ..) (h.le_dormant le_rfl)

theorem kill (A X : b.Orb I) : scale z (dormant z A X) ≤ A :=
  (le_scale_inv h.ne).mp inf_le_right

theorem rank (A X : b.Orb I) :
    tally (active z A X) + tally (dormant z A X) = tally X + tally A := by
  have e := ht_scale h.ne (dormant z A X)
  rw [dormant,scale_inf h.ne,scale_scale_inv h.ne] at e
  rw [active,sup_comm,dormant]
  linarith only [e, ValuedOrder.balance (M:=M) (scale z X) A, ht_scale h.ne X]

theorem full (ax : A ≤ X) : active z A X = X ↔ dormant z A X = A := by
  have r := h.rank A X
  constructor
  · intro e
    rw [e] at r
    exact (eq_of_ht_le (h.le_dormant ax) (by linarith only [r])).symm
  intro e
  rw [e] at r
  exact eq_of_ht_le (h.active_le ax) (by linarith only [r])

theorem sub (full : active z A B = B) (ax : A ≤ X) (xy : X ≤ Y) (yb : Y ≤ B) :
    active z X Y = Y := by
  have ay := ax.trans xy
  have d := (h.full (ay.trans yb)).mp full
  have e : dormant z A Y = A := le_antisymm
    ((h.dormant_mono le_rfl yb).trans d.le) (h.le_dormant ay)
  exact le_antisymm (h.active_le xy) (((h.full ay).mpr e).ge.trans (h.active_mono ax le_rfl))

theorem trans (ax : A ≤ X) (xb : X ≤ B)
    (p : active z A X = X) (q : active z X B = B) :
    active z A B = B :=
  le_antisymm (h.active_le (ax.trans xb)) (q.ge.trans (sup_le
    (p.ge.trans (h.active_mono le_rfl xb)) le_sup_right))

theorem active_sup (A X Y : b.Orb I) :
    active z A (X ⊔ Y) = active z A X ⊔ active z A Y := by
  unfold active
  rw [scale_sup h.ne, sup_sup_sup_comm A (scale z X),sup_idem]

end Soft

theorem dormant_inf (z : ★ ℂ) (A X Y : b.Orb I) :
    dormant z A (X ⊓ Y) = dormant z A X ⊓ dormant z A Y := by
  unfold dormant
  rw [inf_inf_inf_comm X (scale z⁻¹ A),inf_idem]

theorem active_sub (z : ★ ℂ) (ax : A ≤ X) (Y : b.Orb I) :
    active z X Y = X ⊔ active z A Y := by
  simp [active,←sup_assoc,sup_eq_left.mpr ax]

theorem dormant_sub (z : ★ ℂ) (xb : X ≤ B) (A : b.Orb I) :
    dormant z A X = X ⊓ dormant z A B := by
  simp [dormant,←inf_assoc,inf_eq_left.mpr xb]

theorem ht_active (z : ★ ℂ) (A X : b.Orb I) :
    tally (active z A X) = tally A + gap (scale z X) A := by
  rw [active,sup_comm,ht_sup,add_comm]

variable {J : Type} [FrameIx J] [Finite J]

theorem Maps.active {A' X' : b.Orb J} {f : Matrix J I (★ ℂ)} (ne : z ≠ 0)
    (hx : Maps f X X') (ha : Maps f A A') :
    Maps f (active z A X) (active z A' X') :=
  ha.sup (hx.scale ne)

theorem Maps.dormant {A' X' : b.Orb J} {f : Matrix J I (★ ℂ)} (ne : z ≠ 0)
    (hx : Maps f X X') (ha : Maps f A A') :
    Maps f (dormant z A X) (dormant z A' X') :=
  hx.inf (ha.scale (inv_ne_zero ne))

theorem active_tensor (ne : z ≠ 0) (A X : b.Orb I) (B Y : b.Orb J) :
    active z (tensor A B) (tensor X Y) = tensor (active z A X) (active z B Y) := by
  rw [active,scale_tensor ne,←tensor_sup]; rfl

theorem dormant_tensor (ne : z ≠ 0) (A X : b.Orb I) (B Y : b.Orb J) :
    dormant z (tensor A B) (tensor X Y) = tensor (dormant z A X) (dormant z B Y) := by
  rw [dormant,scale_tensor (inv_ne_zero ne),←tensor_inf]; rfl

theorem active_stack (ne : z ≠ 0) (A X : I → b.Orb Unit) :
    active z (stack A) (stack X) = stack (fun i => active z (A i) (X i)) := by
  rw [active,scale_stack ne,←stack_sup]; rfl

theorem dormant_stack (ne : z ≠ 0) (A X : I → b.Orb Unit) :
    dormant z (stack A) (stack X) = stack (fun i => dormant z (A i) (X i)) := by
  rw [dormant,scale_stack (inv_ne_zero ne),←stack_inf]; rfl

theorem active_tutti (ne : z ≠ 0) (A X : b.Orb Unit) :
    active z (padSections I A) (padSections I X) = padSections I (active z A X) :=
  active_stack ne _ _

theorem dormant_tutti (ne : z ≠ 0) (A X : b.Orb Unit) :
    dormant z (padSections I A) (padSections I X) = padSections I (dormant z A X) :=
  dormant_stack ne _ _

theorem conj_active (ne : z ≠ 0) (A X : b.Orb I) :
    conj (active z A X) = active z (conj A) (conj X) := by
  rw [active,conj_sup,conj_scale ne]; rfl

theorem conj_dormant (ne : z ≠ 0) (A X : b.Orb I) :
    conj (dormant z A X) = dormant z (conj A) (conj X) := by
  rw [dormant,conj_inf,conj_scale (inv_ne_zero ne)]; rfl

end OAI.AlgebraicGeometry.ZilberPink.Grid.PadCalculus
