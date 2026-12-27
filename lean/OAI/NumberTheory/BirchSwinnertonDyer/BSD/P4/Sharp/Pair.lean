module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Canvas.Sketch


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
namespace BSD.P4.Sharp
open SharedCat Canvas

open FaceBig

variable {I M : Type} [LinearOrder I] [Finite M] {C : Type*} [Category* C] [Abelian C]
  (X : Sketch I M C)

attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts

/-- The maps to a vertex given by the marking columns. -/
def tap (i : I) : X.pad ⟶ X.V.obj {i} :=
  biproduct.desc (fun m => X.mark m i)

@[reassoc] lemma slot_tap (i : I) (m : M) :
    X.slot m ≫ tap X i = X.mark m i :=
  biproduct.ι_desc (f := fun _ => X.base) _ _

variable [HasProducts.{0} C]

lemma tap_eq (s : Set I) (i : I) (hi : i ∈ s) :
    tap X i = (X.marked s).col ≫ ν s X.V i hi := by
  refine biproduct.hom_ext' _ _ fun m => (slot_tap X i m).trans ?_
  change _ = X.slot m ≫ _
  erw [X.slot_col_assoc, X.markLift_ν]

omit [HasProducts.{0} C] in
private lemma stem (U : Marked C) (h₀ : U.plus.ExactAt 0) (h₁ : U.plus.ExactAt 1) :
    Mono U.col ∧ ExactPair U.col (U.K.d 1 2) := by
  have e₀ := ((U.plus.exactAt_iff' (-1) 0 1 (by simp) (by simp)).mp h₀).pair
  change ExactPair (U.plus.d (-1) 0) (U.plus.d 0 1) at e₀
  have e₁ := ((U.plus.exactAt_iff' 0 1 2 (by simp) (by simp)).mp h₁).pair
  change ExactPair (U.plus.d 0 1) (U.plus.d 1 2) at e₁
  erw [U.start_d] at e₀ e₁
  erw [U.plus_d 1] at e₁
  exact ⟨e₀.mono_iff.mpr ((U.neg (-1) (by decide)).eq_of_src ..), e₁⟩

theorem recover {i j : I} (h : i < j)
    (h₀ : (X.chain {i, j}).ExactAt 0)
    (h₁ : (X.chain {i, j}).ExactAt 1) :
    IsPullback (tap X i) (tap X j) (X.V.map (@fst _ _ i j)) (X.V.map snd) := by
  let s : Set I := {i, j}
  obtain ⟨m,e⟩ := stem (X.marked s) h₀ h₁
  have hi : i ∈ s := Set.mem_insert _ _
  have hj : j ∈ s := Set.mem_insert_of_mem _ (Set.mem_singleton _)
  refine .mk' ?_ ?_ ?_
  · refine biproduct.hom_ext' _ _ fun l => ?_
    change X.slot l ≫ _ = X.slot l ≫ _
    erw [slot_tap_assoc, slot_tap_assoc]
    exact X.level _ _ _ h
  · intro T a b e₁ e₂
    erw [← cancel_mono (X.marked s).col]
    refine ν_ext s X.V fun z hz => ?_
    erw [Category.assoc, Category.assoc, ← tap_eq]
    rcases (show z = i ∨ z = j from hz) with rfl | rfl
    · exact e₁
    · exact e₂
  · intro T a b r
    let g (z : I) (hz : z ∈ s) : T ⟶ X.V.obj {z} :=
      if hz' : z = i then hz' ▸ a
      else (Or.resolve_left hz hz' : z = j) ▸ b
    have a' : g i hi = a := by simp [g]
    have b' : g j hj = b := by simp [g, h.ne']
    have w : vertexLift s X.V g ≫ (co s X.V).d 1 2 = 0 := by
      apply vertexLift_cycle
      intro u v hu hv huv
      have hl : u = i ∧ v = j := by
        rcases (show u = i ∨ u = j from hu) with rfl | rfl <;>
          rcases (show v = _ ∨ v = _ from hv) with rfl | rfl <;> grind
      obtain ⟨rfl, rfl⟩ := hl
      rw [a', b', r]
    refine ⟨e.lift _ w, ?_, ?_⟩
    · erw [tap_eq X s i hi, e.lift_f_assoc, vertexLift_ν]; exact a'
    · erw [tap_eq X s j hj, e.lift_f_assoc, vertexLift_ν]; exact b'

end BSD.P4.Sharp

end OAI.NumberTheory.BirchSwinnertonDyer
