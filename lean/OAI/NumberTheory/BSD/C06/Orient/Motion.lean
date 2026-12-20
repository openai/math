module

public import OAI.NumberTheory.BSD.C06.Orient.Shift
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Borel changes from frame Gram matrices
-/

public section
noncomputable section

namespace OAI.NumberTheory.BSD.C06.Orient

open scoped Quaternion RealInnerProductSpace
open Set Filter Topology

instance : MeasurableSpace Rot := borel _
instance : BorelSpace Rot := ⟨rfl⟩

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]

/-- The frame change is Borel even with possibly inadmissible data. -/
lemma measurable_shift {a b : X → ℍ} {m : X → Cross}
    (ha : Continuous a) (hb : Continuous b) (hm : Continuous m) :
    Measurable fun x => shift (a x) (b x) (m x) := by
  classical
  let S := {x | Admissible (a x) (b x) (m x)}
  have hS : MeasurableSet S := by
    let G := {p : X × Rot | IsShift (a p.1) (b p.1) (m p.1) p.2}
    have hG : IsClosed G := by
      simp only [G, IsShift, Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun j =>
        isClosed_eq (by fun_prop) (by fun_prop)
    have good (c : X → ℍ) (hc : Continuous c) : MeasurableSet {x | Good (c x)} := by
      rw [show {x | Good (c x)} = {x | 0 < (c x).imJ} ∩ {x | (c x).imK = 0} from rfl]
      exact (isOpen_lt continuous_const (Quaternion.continuous_imJ.comp hc)).measurableSet.inter
        (isClosed_eq (Quaternion.continuous_imK.comp hc) continuous_const).measurableSet
    have : S = {x | Good (a x)} ∩ ({x | Good (b x)} ∩ Prod.fst '' G) := by
      ext x
      constructor
      · rintro ⟨hx,hy,g,hg⟩
        exact ⟨hx,hy,(x,g),hg,rfl⟩
      · rintro ⟨hx,hy,⟨_,g⟩,hg,rfl⟩
        exact ⟨hx,hy,g,hg⟩
    rw [this]
    exact (good a ha).inter <| (good b hb).inter
      (isClosedMap_fst_of_compactSpace _ hG).measurableSet
  have on : Continuous fun x : S => shift (a x) (b x) (m x) :=
    continuous_shift (by fun_prop) (by fun_prop) (by fun_prop) fun x => x.property
  refine measurable_of_restrict_of_restrict_compl hS on.measurable ?_
  have : Sᶜ.domRestrict (fun x => shift (a x) (b x) (m x)) = fun _ => 1 := by
    funext x
    exact dite_eq_right x.property
  rw [this]
  exact measurable_const

end OAI.NumberTheory.BSD.C06.Orient
