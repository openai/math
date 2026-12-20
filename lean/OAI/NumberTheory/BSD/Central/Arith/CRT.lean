module

public import OAI.NumberTheory.BSD.C03.Place.Basic
import OAI.NumberTheory.BSD.C03.Place.Coprime

/-!
# Coprime surjectivity
-/

public section

open OAI.NumberTheory.ShaFiniteness Stage Obj Function

namespace OAI.NumberTheory.BSD.AC.BarePlace

variable {A : AC} {v w : A.BarePlace} {X : A.C.Obj}

/-- On objects local at another place, reduction here vanishes. -/
theorem ideal_of_coprime (h : v.coprime w) (hx : w.IsLocal X) (t : ℝ) :
    v.ideal t X = ⊤ := by
  have hsub := h.disjoint _ (v.isLocal_red t X) (hx.quot _)
  rw [← v.ker_proj]
  exact top_unique fun _ _ => hsub.elim _ _

variable {ι : Type} {Z : ι → A.C.Obj}

variable [Finite ι] (w : ι → A.BarePlace)
    (hw : Pairwise (fun i j => (w i).coprime (w j)))
    (hl : ∀ i, (w i).IsLocal (Z i))
include hw hl

theorem surjective_pi_subMap (f : ∀ i, X ⟶ₒ Z i) (U : X.Cut) :
    Surjective (Hom.pi fun i => (f i).subMap U ((f i).map U) le_rfl) := by
  apply surjective_pi_of_local w hw (fun i => (hl i).sub _)
  intro i a
  obtain ⟨x, hx, he⟩ := Hom.mem_map.mp a.2
  exact ⟨⟨x, hx⟩, Subtype.ext he⟩

theorem lift_pi_mem_map (f : ∀ i, X ⟶ₒ Z i) (U : X.Cut) (z : ∀ i, Z i)
    (h : ∀ i, z i ∈ (f i).map U) :
    ∃ x ∈ U, ∀ i, f i x = z i := by
  obtain ⟨a, ha⟩ := surjective_pi_subMap w hw hl f U (fun i => ⟨z i, h i⟩)
  exact ⟨a.1, a.2, fun i => congrArg Subtype.val (congrFun ha i)⟩

end OAI.NumberTheory.BSD.AC.BarePlace
