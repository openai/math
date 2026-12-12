module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Refine.Glue
public import OAI.AlgebraicGeometry.ZilberPink.Grid.Refine.Interior
public import OAI.AlgebraicGeometry.ZilberPink.Grid.Refine.Width

/-!
This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid.GridRefinement
open OAI.NumberTheory.Transcendence.PeriodBounds

open Nonstandard PadCalculus ValuedLattice
variable [Nonempty Arena]

namespace Base
variable [M : World] [Arith M] [BandRules M] {e : ★ Engine}

structure Mid (b : Base e) : Prop extends RowEstimate b, Stitch b where
  z_eq : b.N 0 0 = b.Z
  zero_focus : Focused 0 (b.N 0 0)
  zero_ht : tally (b.N 0 0) = 0
  one_ht : tally (b.N 1 0) = 1
  one_turn : b.N 0 1 = conj (b.N 1 0)
  hot : ∃ K : Band, K.left (r e) = -1 ∧ K.right (r e) = 0 ∧
      band K (b.N 0 0) = ⊥ ∧ band K (b.N 1 1) = ⊤
  eta_lo {β} : Listen β → 1 - trim β ≤ b.eta β

end Base

theorem center : ∀ᵂ M, ∀ [BandRules M] {e} (b : Base e), b.Mid := by
  eventually M =>
  intro _ e b
  have core := ‡heart b
  have sus := ‡sustain b
  have recu := ‡stitch b
  obtain ⟨le,le',hi⟩ := ‡bracket b
  have soft := pulse_soft b.huge_k 0
  obtain ⟨K,left,right,cold,hot,t⟩ := ‡flood b (β:=0)
    ⟨le_rfl,.zero,by simp⟩ (b.V ⊔ conj b.V)
    (core.le.trans le_sup_left)
    ((soft.le _).trans le_sup_left)
    ((soft.le _).trans le_sup_right)
  simp only [map_zero,sub_zero,mul_one] at t left
  have bal : tally (b.V ⊓ conj b.V) + tally (b.V ⊔ conj b.V) = tally b.V + tally (conj b.V) :=
    ValuedOrder.balance ..
  rw [ht_conj] at bal
  have low := le_inf core.le core.conj_le
  have bot : 0 ≤ tally (b.V ⊓ conj b.V) := core.ht_z ▸ ht_mono low
  have htV : tally b.V = 1 := by
    linarith only [bal,bot,t,hi,show tally b.V ≤ tally (b.N 1 0) from ht_mono le]
  have plus : b.V = b.N 1 0 := eq_of_ht_le le (by linarith only [htV,hi])
  have same : tally (b.N 0 1) = tally (b.N 1 0) := sus.ht 0
  have minus : conj b.V = b.N 0 1 := eq_of_ht_le le' (by rw [same,ht_conj,plus])
  have z : b.Z = b.N 0 0 := by
    have eq : b.Z = b.V ⊓ conj b.V := eq_of_ht_le low (by linarith only [core.ht_z,htV,t,bal])
    rw [eq,minus,plus]
    exact recu.low 0 0 le_rfl
  rw [z] at cold
  rw [minus,plus,show b.N 1 0 ⊔ b.N 0 1 = b.N 1 1 from recu.high 0 0 le_rfl] at hot
  refine ⟨sus,recu,z.symm,z ▸ core.focus,z ▸ core.ht_z,plus ▸ htV,
    by rw [← plus,minus],⟨K,left,right,cold,hot⟩,?_⟩
  intro β g
  let f := pulse (engineK e) β
  let F := active f b.Z b.V
  have turn : conj F = active f b.Z (conj b.V) := by
    rw [show F = active f b.Z b.V from rfl,conj_active (pulse_ne _ _),core.conj_z]
  have η : tally F = b.eta β := by
    rw [show F = active f b.Z b.V from rfl, ht_active,core.ht_z,zero_add,plus,z]
    rfl
  have a : b.Z ≤ F := le_active ..
  obtain ⟨_,_,_,_,_,act⟩ := ‡flood b g (F ⊔ conj F)
    (a.trans le_sup_left)
    (le_trans (show scale f b.V ≤ F from le_sup_right) le_sup_left)
    ((show scale f (conj b.V) ≤ conj F by rw [turn]; exact le_sup_right).trans le_sup_right)
  have lower : tally b.Z ≤ tally (F ⊓ conj F) :=
    ht_mono (le_inf a (by rw [turn]; exact le_active ..))
  have c : tally (F ⊓ conj F) + tally (F ⊔ conj F) = tally F + tally (conj F) :=
    ValuedOrder.balance ..
  rw [ht_conj,η] at c
  linarith only [c,act,lower,core.ht_z]

end OAI.AlgebraicGeometry.ZilberPink.Grid.GridRefinement
