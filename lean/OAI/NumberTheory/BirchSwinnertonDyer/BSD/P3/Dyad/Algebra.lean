module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Core
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Pivot
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.BinSum
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Torsion

/-!
# Pivot formula and other consequences of structural laws
-/

@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits Filter
open scoped ENNReal Topology

namespace BSD.P3.Dyad
open Vol _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {P : Probe.{u}} [P.Saturated] {𝕜 : Type} [RCLike 𝕜]

open Paired

section Determinant

variable {X Y Z : Ban 𝕜 P}

theorem L_inv {f : X ⟶ X} [IsIso f] (hf : Fast (f - 𝟙 _)) :
    L (inv f) = -L f := by
  rw [eq_neg_iff_add_eq_zero, ← L_comp hf.inv_sub_id hf]
  simp

theorem L_iso {f : X ⟶ X} {g : Y ⟶ Y} (u : X ⟶ Y) [IsIso u]
    (h : u ≫ g = f ≫ u) : L f = L g := by
  rw [← L_conj f u, ← h]
  simp

theorem L_sq {f : X ⟶ X} (hf : Fast (f - 𝟙 _))
    (h : (f - 𝟙 _) ≫ (f - 𝟙 _) = 0) : L f = 0 :=
  L_nilpotent hf ⟨2, by rw [pow_two]; exact h⟩

theorem L_mat_upper (s : BinSum X Y)
    (a : X ⟶ X) (b : Y ⟶ X) (d : Y ⟶ Y) [IsIso a] [IsIso d]
    (h : Fast (s.mat s a b 0 d - 𝟙 _)) :
    L (s.mat s a b 0 d) = L a + L d := by
  exact L_mat_upper_trim s a b d h.tame

theorem L_triangular (s : SumFrame X Y Z)
    (a : X ⟶ X) (d : Y ⟶ Y) [IsIso a] [IsIso d]
    {u : Z ⟶ Z} (h : Fast (u - 𝟙 _))
    (ha : s.inl ≫ u = a ≫ s.inl) (hd : u ≫ s.snd = s.snd ≫ d) :
    L u = L a + L d := by
  exact L_triangular_trim s a d h.tame ha hd

theorem L_mat_lower (s : BinSum X Y)
    (a : X ⟶ X) (c : X ⟶ Y) (d : Y ⟶ Y) [IsIso a] [IsIso d]
    (h : Fast (s.mat s a 0 c d - 𝟙 _)) :
    L (s.mat s a 0 c d) = L a + L d := by
  exact L_mat_lower_trim s a c d h.tame

end Determinant

variable {X Y : Pair (Ban 𝕜 P) (ZMod 2)}

@[simp] theorem τ_flipNeg (X : Pair (Ban 𝕜 P) (ZMod 2)) : τ X.flipNeg = -τ X := by
  rw [τ_iso X.flipNegIso, τ_flip]

omit [P.Saturated] in
@[simp] theorem acyclic_flip_iff : Acyclic X.flip ↔ Acyclic X :=
  (X.map (Ban.forget 𝕜 P)).acyclic_flip_iff

omit [P.Saturated] in
@[simp] theorem acyclic_flipNeg_iff : Acyclic X.flipNeg ↔ Acyclic X := by
  rw [acyclic_iso X.flipNegIso, acyclic_flip_iff]

@[simp] theorem fastPair_flip_iff : FastPair X.flip ↔ FastPair X := by
  rw [fastPair_iff, fastPair_iff]
  constructor
  · intro h i
    rcases either2 i with rfl | rfl
    · exact h 1
    · exact h 0
  · exact fun h i => h (i+1)

@[simp] theorem fastPair_flipNeg_iff : FastPair X.flipNeg ↔ FastPair X := by
  rw [fastPair_iso X.flipNegIso, fastPair_flip_iff]

omit [P.Saturated] in
theorem acyclic_basis
    (s : Sums X.R) (f : ∀ i, X.R i ⟶ (s i).pt)
    (hi : ∀ i, IsIso (X.basis s f i)) : Acyclic X :=
  (acyclic_coord (X := reference X.R) (Y := X) (s := s) (t := s)
    (X.basis s f) hi (X.basis_comm s f)).mp (acyclic_reference _)

theorem τ_basis (X : Pair (Ban 𝕜 P) (ZMod 2))
    (s : Sums X.R) (f : ∀ i, X.R i ⟶ (s i).pt)
    (hi : ∀ i, IsIso (X.basis s f i))
    (hf : ∀ i, Fast (X.basis s f i - 𝟙 _)) :
    τ X = L (X.basis s f 0) - L (X.basis s f 1) := by
  exact τ_basis_trim X s f hi (fun i => (hf i).tame)

theorem FastPair.pivot (h : FastPair X) (s : Sums X.R) (i : ZMod 2) :
    Fast (X.pivot s i - 𝟙 _) := by
  rw [Pair.pivot_eq, fast_mat_sub_id_iff]
  exact ⟨h.p _, Fast.zero, (h.c _).comp_right _, Fast.refl _⟩

theorem FastPair.basis (h : FastPair X)
    (s : Sums X.R) (f : ∀ i, X.R i ⟶ (s i).pt) (hf : ∀ i, Fast (f i - (s i).inr)) (i : ZMod 2) :
    Fast (X.basis s f i - 𝟙 _) := by
  refine Fast.trans ?_ (h.pivot s i)
  rw [fast_out_iff, Pair.pivot, Preadditive.comp_sub, Preadditive.comp_sub,
    Pair.inl_basis, Pair.inl_basis, Pair.inr_basis, Pair.inr_basis, ← Preadditive.sub_comp]
  exact ⟨(hf _).comp_right _, hf _⟩

theorem L_pivot (h : FastPair X) (s : Sums X.R)
    (i : ZMod 2) [IsIso (X.blocks.p (i-1))] :
    L (X.pivot s i) = L (X.blocks.p (i-1)) := by
  exact L_pivot_trim h.tame s i

omit [P.Saturated] in
theorem exists_bin (X Y : Ban 𝕜 P) : Nonempty (BinSum X Y) := by
  exact ⟨Ban.bin X Y⟩

theorem τ_pivot (X : Pair (Ban 𝕜 P) (ZMod 2)) (h : FastPair X)
    (hp : ∀ i, IsIso (X.blocks.p i)) :
    τ X = L (X.blocks.p 1) - L (X.blocks.p 0) := by
  exact τ_pivot_trim X h.tame hp

end BSD.P3.Dyad

end OAI.NumberTheory.BirchSwinnertonDyer
