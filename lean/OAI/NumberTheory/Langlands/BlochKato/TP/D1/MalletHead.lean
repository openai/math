module

public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Pass
public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Floor

public import OAI.NumberTheory.Langlands.BlochKato.TP.DC.Cone

/-!
# Scalar comparison at fixed cuts
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.D1

open Function Filter
open scoped ENNReal

variable {I : Type} {src : I → Point} {u : Ultrafilter I} {s : I → ℝ≥0∞}
 {κ : I → Cardinal.{0}} (T : Point.Transfer src u s κ)

open Studio

variable {K : Type} [Group K] [TopologicalSpace K]
 [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

structure Mallet (L : Fabric T.target.R (Paint K))
    (P : ∀ i, Fabric (src i).R (Paint K)) where
  head (J d j) : ((L.slot J d).H j) →ₗ[T.target.R] Case T P J d j

/-- Admissible δ arrows for Mallet comparisons. -/
inductive Hits : Set (Paint K) → Paint K → Prop
  | forest {J a} : Forest (shortRoad K) (insert a J) → a ∉ J → Hits J a
  | apart {x y} {E F : Seam K} : x ≠ y → 0 < E → 0 < F →
      HasCompactSupport E → HasCompactSupport F → E.Apart 1 F →
      Hits {seam x y E} (seam x y F)

def Bits (J : Set (Paint K)) : Prop :=
  J.Finite ∧ ∀ a ∈ J, 0 ≤ a

namespace Mallet

variable {T} {L : Fabric T.target.R (Paint K)}
  {P : ∀ i, Fabric (src i).R (Paint K)}

/-- Naturality of the head maps. -/
structure Aligned (m : Mallet T L P) : Prop where
  grow {J} (bit : Bits J) {d e} (le : d ≤ e) (j v) :
    grow T P J le j (m.head J d j v) =
      m.head J e j (((L.up J le).H j) v)
  inlay {J N} (sub : J ⊆ N) (bit : Bits N) (d j v) :
    inlay T P sub d j (m.head J d j v) =
      m.head N d j (((L.res sub d).H j) v)
  delta {J a} (hit : Hits J a)
      (l : L.Monic J a) (p : ∀ i, (P i).Monic J a) (d v) :
    twice T (fun i => ((p i).short d).δ 0 1 rfl) (m.head (insert a J) d 0 v) =
      m.head J (d-a) 1 ((l.short d).δ 0 1 rfl v)

end Mallet

lemma Bits.forest {J : Set (Paint K)} (h : Forest (shortRoad K) J) : Bits J :=
  ⟨h.finite,fun _ => h.nonneg⟩

lemma Bits.empty : Bits (∅ : Set (Paint K)) := by simp [Bits]

lemma Bits.insert {J : Set (Paint K)} (h : Bits J) {a} (n : 0 ≤ a) : Bits (insert a J) :=
  ⟨h.1.insert a,Set.forall_mem_insert.mpr ⟨n,h.2⟩⟩

lemma Bits.union {J N : Set (Paint K)} (h : Bits J) (k : Bits N) : Bits (J ∪ N) :=
  ⟨h.1.union k.1,fun a ha => ha.elim (h.2 a) (k.2 a)⟩

lemma union_covers {J N : Set (Paint K)} {R : Type} [Ring R] {F : Fabric R (Paint K)}
    (h : F.Covers J N) : F.Covers (J ∪ N) N := by
  apply Fabric.Covers.ofGuards
  rintro a (g|g) n
  · exact h.guard (F.guard_mem g n)
  · exact F.guard_mem g n

variable {T} {L : Fabric T.target.R (Paint K)}
  {P : ∀ i, Fabric (src i).R (Paint K)} {m : Mallet T L P}

lemma Mallet.Aligned.overlap (h : m.Aligned) {J N}
    (a : Bits J) (b : Bits N)
    (l : L.Covers J N) (p : ∀ i, (P i).Covers J N) (d j v) :
    overlap T p d j (m.head J d j v) =
      m.head N d j (((l.map d).H j) v) := by
  let r : N ⊆ J ∪ N := Set.subset_union_right
  let s : J ⊆ J ∪ N := Set.subset_union_left
  have inj : Injective (D1.inlay T P r d j) := by
    apply LeftInverse.injective (g := D1.overlap T (fun i => union_covers (p i)) d j)
    intro; rw [pass_trans,pass_self]
  apply inj
  rw [pass_trans]
  change D1.inlay T P s d j _ = _
  rw [h.inlay s (a.union b), h.inlay r (a.union b)]
  have eq : (L.res r d).comp (l.map d) = L.res s d := by
    ext; exact (l.to d).map_trans (L.to_res r d) _
  rw [← eq,DC.Hom.comp_H]
  rfl

end OAI.NumberTheory.Langlands.BlochKato.TP.D1
