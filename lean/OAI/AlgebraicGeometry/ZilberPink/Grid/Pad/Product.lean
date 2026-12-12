module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Pad.Band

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

open Filter
variable {K : Band} {I J : Type} [FrameIx I] [FrameIx J]

section
variable [Finite I] [Finite J]
variable {X X' : b.Orb I} {Y Y' : b.Orb J}

@[simp] theorem tensor_le_tensor :
    tensor X Y ≤ tensor X' Y' ↔ X ≤ X' ∧ Y ≤ Y' := by
  rw [le_iff,le_iff (X := X),le_iff (X := Y),← forall_and]
  refine forall_congr' fun K => ?_
  rw [band_tensor,band_tensor]
  exact pair_le_pair ..

@[gcongr] theorem tensor_mono (h : X ≤ X') (g : Y ≤ Y') : tensor X Y ≤ tensor X' Y' :=
  tensor_le_tensor.mpr ⟨h,g⟩

theorem Resolved.tensor (h : Resolved K X X') (g : Resolved K Y Y') :
    Resolved K (tensor X Y) (tensor X' Y') :=
  ⟨tensor_mono h.le g.le,by simp; linarith only [h.eq, g.eq]⟩

variable (X X' Y Y')

theorem tensor_inf : tensor (X ⊓ X') (Y ⊓ Y') = tensor X Y ⊓ tensor X' Y' := by
  apply eq_of_frequently
  apply Eventually.frequently
  filter_upwards [eventually_band_inf X X',eventually_band_inf Y Y',
    eventually_band_inf (tensor X Y) (tensor X' Y')] with K p q r
  rw [band_tensor,p,q,r,band_tensor,band_tensor,pair_inf]

theorem tensor_sup : tensor (X ⊔ X') (Y ⊔ Y') = tensor X Y ⊔ tensor X' Y' := by
  apply eq_of_frequently
  apply Eventually.frequently
  filter_upwards [eventually_band_sup X X',eventually_band_sup Y Y',
    eventually_band_sup (tensor X Y) (tensor X' Y')] with K p q r
  rw [band_tensor,p,q,r,band_tensor,band_tensor,pair_sup]

theorem gap_tensor :
    gap (tensor X Y) (tensor X' Y') = gap X X' + gap Y Y' := by
  simp only [gap, ← tensor_sup, ht_tensor]; ring

end

section
variable [Finite I]

theorem stack_le_stack {X Y : I → b.Orb Unit} :
    stack X ≤ stack Y ↔ ∀ i, X i ≤ Y i := by
  let := Fintype.ofFinite I
  rw [le_iff]
  simp_rw [band_stack,rack_le_rack]
  rw [forall_comm]
  exact forall_congr' fun _ => le_iff.symm

@[gcongr] theorem stack_mono : Monotone (stack (b := b) (I := I)) :=
  fun _ _ h => stack_le_stack.mpr h

theorem Resolved.stack {X Y : I → b.Orb Unit} (h : ∀ i, Resolved K (X i) (Y i)) :
    Resolved K (stack X) (stack Y) := by
  refine ⟨stack_le_stack.mpr fun i => (h i).le,?_⟩
  let := Fintype.ofFinite I
  simp only [band_stack,size_rack,ht_stack, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => (h i).eq

theorem stack_inf (X Y : I → b.Orb Unit) :
    stack (fun i => X i ⊓ Y i) = stack X ⊓ stack Y := by
  let := Fintype.ofFinite I
  apply eq_of_frequently
  apply Eventually.frequently
  filter_upwards [eventually_all.mpr (fun i => eventually_band_inf (X i) (Y i)),
    eventually_band_inf (stack X) (stack Y)] with K p q
  simp_rw [q,band_stack,p, rack_inf]

theorem stack_sup (X Y : I → b.Orb Unit) :
    stack (fun i => X i ⊔ Y i) = stack X ⊔ stack Y := by
  let := Fintype.ofFinite I
  apply eq_of_frequently
  apply Eventually.frequently
  filter_upwards [eventually_all.mpr (fun i => eventually_band_sup (X i) (Y i)),
    eventually_band_sup (stack X) (stack Y)] with K p q
  simp_rw [q,band_stack,p, rack_sup]

end

theorem gap_stack [Fintype I] (X Y : I → b.Orb Unit) :
    gap (stack X) (stack Y) = ∑ i, gap (X i) (Y i) := by
  simp only [gap, ← stack_sup,ht_stack,Finset.sum_sub_distrib]

end OAI.AlgebraicGeometry.ZilberPink.Grid.PadCalculus
