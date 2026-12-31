module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Contraction

/-!
# Maps respecting diagonals are isomorphisms

If a map respects multiplicative and Künneth structures and scales diagonal
classes by a nonzero coefficient, it's automatically bijective. We also
assume that point restriction is respected (automatic by Künneth).
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.GAlg

variable {K : Type} [Field K] {A C A' C' : GAlg K} {i j n : ℕ}
variable {l r : A.Hom C} {p : C.Hom A} {z : C n}
variable {l' r' : A'.Hom C'} {p' : C'.Hom A'} {z' : C' n}

structure PDMap (_h : IsDiagonal l r p z) (_h' : IsDiagonal l' r' p' z')
    (f : A.Hom A') (g : C.Hom C') (t : K) : Prop where
  cross_map {i j : ℕ} (e : i+j=n) (x : A i) (y : A j) :
    g n (cross l r e x y) = cross l' r' e (f i x) (f j y)
  point_map (w : C n) : f n (p n w) = p' n (g n w)
  scale : g n z = t • z'
  ne : t ≠ 0

namespace PDMap

variable {h : IsDiagonal l r p z} {h' : IsDiagonal l' r' p' z'}
variable {f : A.Hom A'} {g : C.Hom C'} {t : K}
variable (H : PDMap h h' f g t)
include H

lemma orientation (x : A n) :
    h.orientation x = t⁻¹ * h'.orientation (f n x) := by
  obtain ⟨s, rfl⟩ := h.point_basis.2 x
  simp [H.point_map, H.scale, h.orientation_pt, h'.orientation_pt,
    mul_comm s t, H.ne]

lemma pairing (e : i+j=n) (x : A i) (y : A j) :
    h.orientation (A.cup e x y) = t⁻¹ * h'.orientation (A'.cup e (f i x) (f j y)) := by
  rw [H.orientation, Hom.map_cup]

lemma injective (i : ℕ) : Function.Injective (f i) := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx => h.eq_zero x ?_
  intro j e y
  rw [H.pairing, hx, map_zero, map_zero, mul_zero]

lemma surjective (i : ℕ) : Function.Surjective (f i) := by
  intro x
  suffices aux : ∀ w, h'.act i (g n w) x ∈ LinearMap.range (f i) by
    have a := aux (t⁻¹ • z)
    rw [map_smul, H.scale, inv_smul_smul₀ H.ne, h'.act_self] at a
    exact a
  intro w
  induction w using h.kunneth.induction with
  | zero => simp
  | add _ _ hx hy =>
    rw [map_add, map_add]
    exact add_mem hx hy
  | @pure a b e u v =>
    rw [H.cross_map]
    by_cases hi : i = a
    · subst a
      rw [h'.act_cross]
      exact Submodule.smul_mem _ _ ⟨_, rfl⟩
    rw [h'.act_cross_of_ne _ hi]
    exact zero_mem _

lemma bijective (i : ℕ) : Function.Bijective (f i) := ⟨H.injective _, H.surjective _⟩

end PDMap
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.GAlg
