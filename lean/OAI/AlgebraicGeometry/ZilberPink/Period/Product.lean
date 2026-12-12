module

public import OAI.AlgebraicGeometry.ZilberPink.Period.Pair

/-!
# ProductSystem API

Products preserve field bounds and algebra generators.
Cf CampProof in GeometricPeriods.ProductSystems for generators before passage to IsCamp.
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Period

open OAI.NumberTheory.Transcendence
open Groups PeriodBounds MarkedSystems Matrix

open GeometricPeriods ProductSystems

namespace ProductSystem
variable {H K : Hall} (d : ProductSystem H K)

lemma E : d.hall.E = H.E ⊔ K.E := by
  rw [d.spec.field]
  refine le_antisymm (iSup_le ?_)
    (sup_le (le_iSup (fun a => (two H K a).E) false) (le_iSup (fun a => (two H K a).E) true))
  rintro (_|_)
  · exact le_sup_left
  · exact le_sup_right

lemma ext {s t : d.hall.Mark} (h : d.left.lift s = d.left.lift t)
    (k : d.right.lift s = d.right.lift t) : s = t :=
  d.spec.marks.injective (funext (by rintro (_|_); exact h; exact k))

@[simp] lemma left_mark (x y) : d.left.lift (d.mark x y) = x :=
  congrFun (d.spec.marks.homeomorph.apply_symm_apply _) false

@[simp] lemma right_mark (x y) : d.right.lift (d.mark x y) = y :=
  congrFun (d.spec.marks.homeomorph.apply_symm_apply _) true

@[simp] lemma mark_lift (s) : d.mark (d.left.lift s) (d.right.lift s) = s := by
  apply d.ext <;> simp

lemma continuous_mark : Continuous (Function.uncurry d.mark) := by
  refine d.spec.marks.isEmbedding.continuous_iff.mpr (continuous_pi ?_)
  rintro (_|_)
  · change Continuous (fun z : H.Mark × K.Mark => d.left.lift (d.mark z.1 z.2))
    simp; exact continuous_fst
  · change Continuous (fun z : H.Mark × K.Mark => d.right.lift (d.mark z.1 z.2))
    simp; exact continuous_snd

end ProductSystem

private lemma camp_top {ι : Type} {H : Hall} {J : ι → Hall} {p : ∀ i, Course H (J i)}
    (h : IsCamp p) (S : Subalgebra H.E H.A)
    (g : ∀ i x, (p i).ψ x ∈ S) : S = ⊤ := by
  let z (i) : Sol ((algebraMap H.E S).comp
      (IntermediateField.inclusion (p i).le).toRingHom) (J i).A :=
    ⟨(p i).ψ.codRestrict S (g i), fun a => Subtype.ext ((p i).comm a)⟩
  obtain ⟨x,hx⟩ := (h.universal (algebraMap H.E S)).2 z
  let y : Sol (algebraMap H.E H.A) H.A :=
    ⟨S.val.toRingHom.comp x.toRingHom,
      fun a => congrArg Subtype.val (x.commutes a)⟩
  let i : Sol (algebraMap H.E H.A) H.A := ⟨RingHom.id _, fun _ => rfl⟩
  have eq : y = i := by
    apply (h.universal _).1
    funext j
    exact Sol.ext fun a => congrArg Subtype.val (DFunLike.congr_fun (congrFun hx j) a)
  refine top_unique fun a _ => ?_
  change i a ∈ S
  rw [← eq]
  exact (x a).property

namespace AffineSystem
variable {i j k : FI} (A : AffineSystem i) (B : AffineSystem j) (e : k ≃ (i ⊕ j))

lemma pair_E : (A.pair B e).H.E = A.H.E ⊔ B.H.E := (duo ..).E

lemma pair_finrank :
    Module.finrank ℚ (A.pair B e).H.E ≤ Module.finrank ℚ A.H.E * Module.finrank ℚ B.H.E := by
  rw [pair_E]
  exact IntermediateField.finrank_sup_le ..

lemma pair_coord_left (u : i) :
    (A.pair B e).coord (e.symm (.inl u)) = (duo A.H B.H).left.ψ (A.coord u) := by
  dsimp only [pair]
  simp

lemma pair_coord_right (u : j) :
    (A.pair B e).coord (e.symm (.inr u)) = (duo A.H B.H).right.ψ (B.coord u) := by
  dsimp only [pair]
  simp

variable {A B}

private lemma ψ_mem (ha : A.Good) {H : Hall} (f : Pass H A.H) (S : Subalgebra H.E H.A)
    (h : ∀ u, f.ψ (A.coord u) ∈ S) (x : A.H.A) : f.ψ x ∈ S := by
  have : x ∈ Algebra.adjoin A.H.E (Set.range A.coord) := by rw [ha.adjoin]; trivial
  induction this using Algebra.adjoin_induction with
  | mem a hx => obtain ⟨u,rfl⟩ := hx; exact h u
  | algebraMap => rw [f.comm]; exact S.algebraMap_mem _
  | add _ _ _ _ i j => rw [map_add]; exact S.add_mem i j
  | mul _ _ _ _ i j => rw [map_mul]; exact S.mul_mem i j

lemma pair_adjoin (ha : A.Good) (hb : B.Good) :
    Algebra.adjoin (A.pair B e).H.E (Set.range (A.pair B e).coord) = ⊤ := by
  have hm (v : k) : (A.pair B e).coord v ∈
      Algebra.adjoin (A.pair B e).H.E (Set.range (A.pair B e).coord) :=
    Algebra.subset_adjoin ⟨_, rfl⟩
  refine camp_top (duo A.H B.H).spec _ ?_
  rintro (_|_)
  · refine ψ_mem ha (duo A.H B.H).left _ (fun u => ?_)
    rw [← pair_coord_left A B e u]
    exact hm _
  · refine ψ_mem hb (duo A.H B.H).right _ (fun u => ?_)
    rw [← pair_coord_right A B e u]
    exact hm _

end AffineSystem
end OAI.AlgebraicGeometry.ZilberPink.Period
