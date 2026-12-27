module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.FrameDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.LocalLen.Length
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.SlotExact

/-!
# A guard factors the map to the double slot
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.LocalLen

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat
attribute [local instance] Abelian.hasFiniteBiproducts

variable {C : Type*} [Category* C] [Abelian C] (L : LocalLen C)

/-- If k factors through image g then its target has length at
most length(image g) plus a term from the rest of the sequence. -/
lemma via_image {X Y Z U V : C} {f : X ⟶ Y} {g : Y ⟶ Z}
    {k : Y ⟶ U} {q : U ⟶ V}
    (he : ExactPair f g) (he' : ExactPair k q) (hz : f ≫ k = 0)
    (hy : L.ok Y) (hZ : L.ok Z) (hu : L.ok U) (hv : L.ok V) :
    L.len U ≤ L.len Z + L.len V := by
  have e : ExactPair f (factorThruImage g) := by
    rwa [← exactPair_comp_mono_iff (image.ι g),image.fac]
  have eq : ExactPair (e.desc k hz) q := by
    rw [← exactPair_epi_comp_iff (factorThruImage g)]
    rwa [ExactPair.g_desc]
  exact (L.len_le_of_exact_pair eq (L.ok_image g hy hZ) hu hv).trans
    (add_le_add_left (L.rk_le_target g hy hZ) _)

variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {R : ChDiagram T C} {L}

/-- Compare two ways of adding a cut. The map to the B-slot factors
through the image of the map to the G-slot: it kills the kernel (= image
from twist D-G), by naturality and guarding. No concentration assumed;
`k+1` error budgeted. -/
lemma WorksOn.guard_bound (hw : L.WorksOn R)
    {B G : Cut T} {ps} (h : IsGuard R (B :: ps) G) (D : T) (k : ℤ) :
    (L.slotStat R).betti (B :: ps) D k ≤
      (L.slotStat R).betti (G :: ps) D k + (L.slotStat R).betti ps (D - B) (k+1) := by
  refine L.via_image ((Slot.consLES G ps R D).exact₂ k) ((Slot.consLES B ps R D).exact₃ k)
    ?_ (hw ..) (hw ..) (hw ..) (hw ..)
  rw [← HomologicalComplex.homologyMap_comp, NatTrans.naturality,
    HomologicalComplex.homologyMap_comp]
  have zero {x y : T} (he : x + G.val = y) (f : x ⟶ y) :
      HomologicalComplex.homologyMap (((SharedCat.slot (B :: ps)).obj R).map f) k = 0 := by
    subst y
    exact h x k
  rw [zero (sub_add_cancel ..),comp_zero]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.LocalLen
