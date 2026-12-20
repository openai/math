module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.Partition
public import OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.Strong
public import OAI.NumberTheory.Transcendence.Geo.Point.Sub
public import OAI.NumberTheory.Transcendence.Geo.Proj.Projective
public import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth

/-!
# Reduction to integral components
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Mu

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Function

variable {k : Type} [Field k] (X : SchFT k)

abbrev Parts := ↥(irreducibleComponents X.X)

lemma finite_parts : Finite (Parts X) :=
  TopologicalSpace.NoetherianSpace.finite_irreducibleComponents

variable [Smooth X.π]

-- Also used in OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.SP.parts_nonempty
abbrev pieceOpen (i : Parts X) : X.X.Opens :=
  ⟨i.1, (X.π.isClopen_component_of_smooth i.2).isOpen⟩

lemma piece_partition (x : X.X) : ∃! i : Parts X, x ∈ pieceOpen X i :=
  ⟨⟨_,irreducibleComponent_mem_irreducibleComponents x⟩, mem_irreducibleComponent,
    fun j hj => Subtype.ext ((Scheme.connectedComponent_eq X.π.isDomain_os j.2 hj).symm.trans
      (Scheme.connectedComponent_eq X.π.isDomain_os
        (irreducibleComponent_mem_irreducibleComponents x) mem_irreducibleComponent))⟩

def piece (i : Parts X) := X.openSub (pieceOpen X i)

def inc (i : Parts X) : piece X i ⟶ X := X.openImm (pieceOpen X i)

section
variable (i : Parts X)

instance : IsOpenImmersion (inc X i).hom :=
  inferInstanceAs (IsOpenImmersion (pieceOpen X i).ι)

instance : IsClosedImmersion (inc X i).hom := by
  refine .of_isPreimmersion _ ?_
  change IsClosed (Set.range (pieceOpen X i).ι)
  rw [Scheme.Opens.range_ι]
  exact (X.π.isClopen_component_of_smooth i.2).isClosed

instance : Smooth (piece X i).π := by rw [← (inc X i).over]; infer_instance
instance [IsProper X.π] : IsProper (piece X i).π := by rw [← (inc X i).over]; infer_instance
instance [IsProjective X.π] : IsProjective (piece X i).π := by
  rw [← (inc X i).over]
  have := IsProjective.of_isClosedImmersion (inc X i).hom
  exact IsProjective.comp _ _

instance : IsIntegral (piece X i).X :=
  letI : ConnectedSpace (piece X i).X :=
    isConnected_iff_connectedSpace.mp i.2.1.isConnected
  (piece X i).π.isIntegral_of_smooth

lemma piece_dim : Order.krullDim (piece X i).X ≤ Order.krullDim X.X := by
  refine Order.krullDim_le_of_strictMono (inc X i).hom ?_
  intro a b h
  have e := (inc X i).hom.isOpenEmbedding.isInducing
  exact lt_of_le_not_ge (Specializes.map h.le (inc X i).hom.continuous)
    (fun g => h.not_ge (e.specializes_iff.mp g))

end

lemma piece_pullU (j : ℤ) :
    Bijective (fun x i => pullU j (inc X i).hom x) :=
  pullU_partition (pieceOpen X) (piece_partition X) _

lemma piece_pull {n} (h : Good n X.X) (j : ℤ) :
    Bijective (fun x i => pull n j (inc X i).hom x) :=
  pull_partition (pieceOpen X) (piece_partition X) h _

variable {ℓ : ℕ} [Fact ℓ.Prime]

lemma piece_detect_Z (h : Good ℓ X.X) (j : ℤ) (x : HZ ℓ X.X j)
    (hx : ∀ i, pullZ ℓ j (inc X i).hom x = 0) : x = 0 :=
  Deep.ATower.Lim.ext fun n => (piece_pull X (h.pow n) j).1 (funext fun i => by
    beta_reduce
    rw [← pullZ_val, ← pullZ_val, hx, map_zero])

lemma piece_detect_brZ (x : brZ ℓ X.X)
    (hx : ∀ i, brPullZ ℓ (inc X i).hom x = 0) : x = 0 :=
  Deep.ATower.Lim.ext fun _ => Subtype.ext ((piece_pullU X 2).1 (funext fun i => by
    change brPull (inc X i).hom _ = brPull (inc X i).hom _
    rw [← brPullZ_val, ← brPullZ_val, hx, map_zero]))


lemma StrongTate.of_pieces [OAI.NumberTheory.Transcendence.PeriodRelations.EffectivePlaces.FFAlg k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (h : ∀ i, StrongTate p ℓ (piece X i)) : StrongTate p ℓ X :=
  have := finite_parts X
  StrongTate.detect (inc X) (piece_detect_brZ X) h

end OAI.AlgebraicGeometry.FunctionFieldBSD.Mu
