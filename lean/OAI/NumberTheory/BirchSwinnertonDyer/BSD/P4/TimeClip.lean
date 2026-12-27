module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Shrink
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Locality

/-!
# Sector clipping geometry
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.P4

open P2 P3.Stars Time

namespace Ribbon

/-- A shrink leaving all spoke thicknesses untouched on a sector
(over the original time support). -/
structure Clip (x y : Ribbon) (s : Set (ℝ → ℝ)) : Prop extends x.Shrink y where
  sector : IsSector x.star.face s
  plateau : ∀ t ∈ x.times ∩ s, ∀ i ∈ x.leaves, ∀ g,
    y.star.spoke i g (t i - t x.star.root) =
    x.star.spoke i g (t i - t x.star.root)

variable {x y z : Ribbon} {s t : Set (ℝ → ℝ)}

lemma Clip.refl (x : Ribbon) (hs : IsSector x.star.face s) : x.Clip x s :=
  ⟨.refl x, hs, fun _ _ _ _ _ => rfl⟩

lemma Clip.sector' (h : x.Clip y s) : IsSector y.star.face s :=
  h.face ▸ h.sector

lemma Clip.mask (h : x.Clip y s) {b} (hb : b ∈ x.star.mask) (hs : b.t ∈ s) :
    b ∈ y.star.mask := by
  have w := h.plateau _ ⟨x.star.mem_times_of_mem hb, hs⟩
  refine ⟨h.face ▸ hb.1, fun i hi => ?_⟩
  have i' := (h.leaf i).mpr hi
  rw [← h.root, w i (x.mem_leaves.mpr i')]
  exact hb.2 i i'

lemma Clip.mem_times (h : x.Clip y s) {r} (hr : r ∈ x.times ∩ s) : r ∈ y.times := by
  obtain ⟨b, hb, rfl⟩ : r ∈ Box.t '' x.star.mask := by
    rw [← x.star.times_image]; exact hr.1
  exact y.star.mem_times_of_mem (h.mask hb hr.2)

lemma Clip.trans (h : x.Clip y s) (k : y.Clip z s) : x.Clip z s := by
  refine ⟨h.toShrink.trans k.toShrink, h.sector, fun t ht i hi g => ?_⟩
  rw [← h.plateau t ht i hi, h.root]
  exact k.plateau t ⟨h.mem_times ht, ht.2⟩ i (h.leaves ▸ hi) g

lemma Clip.mono (h : x.Clip y s) (ht : IsSector x.star.face t) (e : x.times ∩ t ⊆ s) :
    x.Clip y t :=
  ⟨h.toShrink, ht, fun r hr => h.plateau r ⟨hr.1, e hr⟩⟩

lemma Clip.le_of_times (h : x.Clip y s) {Z : AStar} (k : x.star ≤ Z)
    (e : Z.times ⊆ s) :
    y.star ≤ Z :=
  ⟨h.face ▸ k.1, fun _ hb => h.mask (k.2 hb) (e (Z.mem_times_of_mem hb))⟩

lemma Clip.shrink (h : x.Clip y s) (k : x.Shrink z) (e : z.times ⊆ s) (ne : z.times.Nonempty) :
    y.Shrink z :=
  .of_le (h.le_of_times k.le e)
    (h.face.symm.trans k.face) (h.root.symm.trans k.root)
    (h.base.symm.trans k.base) (h.coeff.symm.trans k.coeff)
    (h.scale.symm.trans k.scale) ne

end Ribbon

namespace SectorProj

variable {C : Type*} [Category* C] [Preadditive C] {X : C} {ι G : Type}

lemma tight_star {A : Aster ι G} {P : SectorProj A.face X}
    (hp : P.SupportedOn A.times)
    (h : ∀ i, A.Leaf i → (Set.range (A.wind i)).Finite) :
    P.Tight := by
  refine tight_bounded hp A.root ?_
  intro i hi
  by_cases e : i = A.root
  · exact ⟨0, by simp [e]⟩
  have hk := (h i ⟨hi, e⟩).isCompact_biUnion (fun w _ => w.compact)
  obtain ⟨B, hB⟩ := hk.exists_bound_of_continuousOn continuousOn_id
  refine ⟨B, fun t ht => ?_⟩
  obtain ⟨g, pos⟩ := ht i ⟨hi, e⟩
  apply hB
  exact Set.mem_iUnion₂_of_mem (Set.mem_range_self g) (subset_closure pos.ne')

lemma tight_arithmetic {A : Aster ι GQ} {P : SectorProj A.face X}
    (hp : P.SupportedOn A.times) (h : A.Arithmetic) :
    P.Tight :=
  tight_star hp (fun i hi => (h i hi).finite)

lemma tight_ribbon {x : Ribbon} {P : SectorProj x.star.face X}
    (hp : P.SupportedOn x.times) (h : x.star.Arithmetic) :
    P.Tight :=
  tight_arithmetic hp h

end SectorProj
end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer
