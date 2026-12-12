module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Pad.Active
public import OAI.AlgebraicGeometry.ZilberPink.Grid.Pair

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

open Set

/-- Splitting at a single contraction (§L3). -/
structure Cuts (z : ★ ℂ) (A B : b.Orb I) : Prop extends Soft k z where
  bound : A ≤ B
  full_image : active z A (active z A B) = active z A B

namespace Cuts
variable {z : ★ ℂ} {A B X Y : b.Orb I} (h : Cuts z A B)
include h

theorem duo : Duo A (active z A B) (dormant z A B) := by
  rw [Duo, ← dormant_sub _ (h.active_le h.bound)]
  exact (h.full (le_active ..)).mp h.full_image

theorem active_mem (hx : X ∈ Icc A B) :
    active z A X ∈ Icc A (active z A B) :=
  ⟨le_active ..,h.active_mono le_rfl hx.2⟩

theorem dormant_mem (hx : X ∈ Icc A B) :
    dormant z A X ∈ Icc A (dormant z A B) :=
  ⟨h.le_dormant hx.1,h.dormant_mono le_rfl hx.2⟩

theorem recombine (hx : X ∈ Icc A B) :
    active z A X ⊔ dormant z A X = X := by
  refine eq_of_ht_le (sup_le (h.active_le hx.1) (dormant_le ..)) ?_
  rw [(h.duo.sub (h.active_mem hx) (h.dormant_mem hx)).cost, h.rank, add_sub_cancel_right]

theorem active_eq (hx : X ∈ Icc A B) :
    active z A X = X ⊓ active z A B := by
  rw [← h.recombine hx, h.duo.first (h.active_mem hx) (h.dormant_mem hx), h.recombine hx]

theorem mem (hx : X ∈ Icc A (active z A B)) (hy : Y ∈ Icc A (dormant z A B)) :
    X ⊔ Y ∈ Icc A B :=
  ⟨hx.1.trans le_sup_left,
   sup_le (hx.2.trans (h.active_le h.bound)) (hy.2.trans (dormant_le ..))⟩

theorem first (hx : X ∈ Icc A (active z A B)) (hy : Y ∈ Icc A (dormant z A B)) :
    active z A (X ⊔ Y) = X := by
  rw [h.active_eq (h.mem hx hy), h.duo.first hx hy]

theorem second (hx : X ∈ Icc A (active z A B)) (hy : Y ∈ Icc A (dormant z A B)) :
    dormant z A (X ⊔ Y) = Y := by
  rw [dormant_sub _ (h.mem hx hy).2, h.duo.second hx hy]

theorem active_inf (hx : X ∈ Icc A B) (hy : Y ∈ Icc A B) :
    active z A (X ⊓ Y) = active z A X ⊓ active z A Y := by
  rw [h.active_eq hx,h.active_eq hy,h.active_eq ⟨le_inf hx.1 hy.1,inf_le_left.trans hx.2⟩,
    inf_inf_inf_comm X (active z A B),inf_idem]

theorem dormant_sup (hx : X ∈ Icc A B) (hy : Y ∈ Icc A B) :
    dormant z A (X ⊔ Y) = dormant z A X ⊔ dormant z A Y := by
  conv => lhs; rw [← h.recombine hx,← h.recombine hy,sup_sup_sup_comm]
  exact h.second ⟨(h.active_mem hx).1.trans le_sup_left,
      sup_le (h.active_mem hx).2 (h.active_mem hy).2⟩
    ⟨(h.dormant_mem hx).1.trans le_sup_left,
      sup_le (h.dormant_mem hx).2 (h.dormant_mem hy).2⟩

theorem gain (ax : A ≤ X) (xy : X ≤ Y) (yb : Y ≤ B) :
    gap (scale z Y) X = tally (active z A Y) - tally (active z A X) := by
  have hx : X ∈ Icc A B := ⟨ax,xy.trans yb⟩
  have hy : Y ∈ Icc A B := ⟨ax.trans xy,yb⟩
  rw [gap,sup_comm,← active,active_sub z ax]
  have e : X ⊓ active z A Y = active z A X := by
    rw [h.active_eq hx, h.active_eq hy,←inf_assoc,inf_eq_left.mpr xy]
  have t := ValuedOrder.balance (M:=M) X (active z A Y)
  rw [e] at t
  linarith only [t]

theorem dormant_base (ax : A ≤ X) (xy : X ≤ Y) (yb : Y ≤ B) :
    dormant z X Y = X ⊔ dormant z A Y := by
  symm

  refine eq_of_ht_le (sup_le (h.le_dormant xy) (h.dormant_mono ax le_rfl)) ?_
  have t := ValuedOrder.balance (M:=M) X (dormant z A Y)
  rw [← dormant_sub _ xy] at t
  have g := h.rank X Y
  rw [ht_active,h.gain ax xy yb] at g
  linarith only [g,t,h.rank A X,h.rank A Y]

theorem shrink (ax : A ≤ X) (xy : X ≤ Y) (yb : Y ≤ B) :
    Cuts z X Y := by
  refine ⟨h.toSoft,xy,?_⟩
  have sub := h.toSoft.sub h.full_image le_rfl (le_active z A Y)
    (h.active_mono le_rfl yb)
  rw [active_sub z ax Y, h.active_sup, h.active_self, active_sub z ax, sub,
    ← sup_assoc, sup_idem]

end Cuts

theorem active_compare {z w : ★ ℂ} (hz : z ≠ 0) (hw : w ≠ 0)
    (p : cnorm z ≤ cnorm w) (A X : b.Orb I) :
    active z A X ≤ active w A X :=
  sup_le_sup le_rfl (scale_compare hz hw (stamp_mono b.huge_k (cnorm_pos hz) p) X)

theorem dormant_compare {z w : ★ ℂ} (hz : z ≠ 0) (hw : w ≠ 0)
    (p : cnorm z ≤ cnorm w) (A X : b.Orb I) :
    dormant w A X ≤ dormant z A X :=
  inf_le_inf le_rfl (scale_compare (inv_ne_zero hw) (inv_ne_zero hz)
    (by simpa [ComplexAPI.cnorm_inv] using stamp_mono b.huge_k (cnorm_pos hz) p) A)

namespace Soft
variable {z w : ★ ℂ} {A B X : b.Orb I}

theorem full_of (hz : Soft k z) (hw : w ≠ 0) (p : cnorm w ≤ cnorm z) (le : A ≤ B)
    (h : active w A B = B) :
    active z A B = B :=
  le_antisymm (hz.active_le le) (h.ge.trans (active_compare hw hz.ne p A B))

theorem cuts (hz : Soft k z) (le : A ≤ B)
    (e : active (z*z) A B = active z A B) :
    Cuts z A B := by
  refine ⟨hz,le,?_⟩
  change active z A (A ⊔ scale z B) = active z A B
  rw [hz.active_sup,hz.active_self,active,←scale_mul hz.ne hz.ne,←active,e]
  exact sup_eq_right.mpr (le_active ..)

theorem stable (hz : Soft k z) (hw : Soft k w)
    (e : active z A B = active w A B) (xb : X ≤ B) :
    active z A X = active w A X ∧ dormant z A X = dormant w A X := by
  have c : tally (dormant z A B) = tally (dormant w A B) := by
    have g := hz.rank A B; rw [e] at g
    linarith only [g,hw.rank A B]
  have g : dormant z A B = dormant w A B := by
    rcases le_total (cnorm z) (cnorm w) with p|p
    · exact (eq_of_ht_le (dormant_compare hz.ne hw.ne p A B) c.le).symm
    exact eq_of_ht_le (dormant_compare hw.ne hz.ne p A B) c.ge
  have d : dormant z A X = dormant w A X := by
    rw [dormant_sub z xb,g,←dormant_sub _ xb]
  have s : tally (active z A X) = tally (active w A X) := by
    have r := hz.rank A X; rw [d] at r
    linarith only [r,hw.rank A X]
  refine ⟨?_,d⟩
  rcases le_total (cnorm z) (cnorm w) with p|p
  · exact eq_of_ht_le (active_compare hz.ne hw.ne p A X) s.ge
  exact (eq_of_ht_le (active_compare hw.ne hz.ne p A X) s.le).symm

end Soft

end OAI.AlgebraicGeometry.ZilberPink.Grid.PadCalculus
