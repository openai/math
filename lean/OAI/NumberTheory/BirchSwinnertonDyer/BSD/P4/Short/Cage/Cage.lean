module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Accounting
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.LocalLen.LocalLenOf
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.SlotExact

/-!
# Boxing a sheaf for a length estimate

If pins have been chosen so that subtracting any subset of them moves
the cohomological degree by precisely their number, derived restriction
still gives concentration in degree zero, and detects sections.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Cage
open _root_.CategoryTheory CategoryTheory P2 SharedCat Sense

variable {T D J : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [Category* D] [Abelian D]
attribute [local instance] Abelian.hasFiniteBiproducts

abbrev Pure (K : CochainComplex D ℤ) (i : ℤ) := K.IsGE i ∧ K.IsLE i

open _root_.HomologicalComplex HomologicalComplex

def Corners (R : ChDiagram T D) (q : J → Cut T) (ps : List J)
    (d : T) (i : ℤ) : Prop :=
  ∀ vs : List J, vs.Sublist ps → Pure (R.obj (d - (vs.map (fun j => (q j).val)).sum)) (i + vs.length)

variable {R : ChDiagram T D} {q : J → Cut T} {ps : List J} {d : T} {i : ℤ}

private theorem boxed (h : Corners R q ps d i) :
    Pure (((slot (ps.map q)).obj R).obj d) i ∧
      Mono (homologyMap ((Slot.res (ps.map q) R).app d) i) := by
  induction ps generalizing d i with
  | nil =>
    obtain ⟨hl,hu⟩ : Pure (R.obj d) i := by simpa using h [] .slnil
    let e : (((slot []).obj R).obj d) ≅ R.obj d := ((Slot.nil.app R).app d)
    exact ⟨⟨CochainComplex.isGE_of_iso e.symm i, CochainComplex.isLE_of_iso e.symm i⟩, by
      change Mono (homologyMap ((Slot.res [] R).app d) i)
      infer_instance⟩
  | cons j ps ih =>
    obtain ⟨⟨xl,xu⟩,mx⟩ := ih (d := d) (i := i) (fun vs hv => h vs (hv.cons j))
    have y : Corners R q ps (d - q j) (i+1) := by
      intro vs hv
      simpa only [List.map_cons, List.sum_cons, List.length_cons,
        Nat.cast_add,Nat.cast_one,sub_sub,add_assoc,add_comm (1 : ℤ)]
        using h _ (hv.cons_cons j)
    obtain ⟨⟨yl,yu⟩,_⟩ := ih y
    let s := Slot.consLES (q j) (ps.map q) R d
    refine ⟨⟨s.isGE₃ i xl yl,s.isLE₃ i xu yu⟩,?_⟩
    have := (s.exact₂ i).mono_iff.mpr ((CochainComplex.exactAt_of_isGE _ (i+1) i
      (by omega)).isZero_homology.eq_of_src _ 0)
    rw [List.map_cons,← Slot.res_addCut,NatTrans.comp_app,homologyMap_comp]
    infer_instance

variable {I : Type} [Fintype I] [LinearOrder I] {L : Len D ENNReal} {X : Sh I T D}
variable [(LocalLen.finite L).ok.IsClosedUnderExtensions]

theorem cost {f : T → ℝ} (h : Corners (RΓ X) q ps d 0)
    (credit : Credit (.finite L) X f) :
    L ((Γ X).obj d) ≤ ENNReal.ofReal (diff (ps.map q) f d) := by
  obtain ⟨⟨lo,hi⟩,m⟩ := boxed h
  rw [← credit.slot,LocalLen.euler_slot, LocalLen.euler_supported _ 0, zpow_zero, one_mul]
  · rw [← L.len_iso (Γzero X d)]
    refine (L.len_le_of_mono (homologyMap ((Slot.res (ps.map q) (RΓ X)).app d) 0)).trans ?_
    exact le_of_eq (ENNReal.ofReal_toReal (credit.works (ps.map q) d 0)).symm
  · intro i hi'
    rcases hi'.lt_or_gt with lt|gt
    · exact CochainComplex.exactAt_of_isGE _ 0 _ lt
    · exact CochainComplex.exactAt_of_isLE _ 0 _ gt

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Cage
