module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.System

/-!
# Filter maps

These unscaled maps on a single rig preserve all the state operations
but need not preserve distance nor volume. In approximate synchronization
we use them as projections of a mixture geometry to a dominated mixture.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2

open _root_.Filter Filter Topology CAT CategoryTheory MonoidalCategory

namespace Raw

variable {G : Rig}

structure FilterMap (X Y : Raw G) [X.Geo] [Y.Geo] where
  map {A : G} : X.pt A → Y.pt A
  bound : ∃ c : ℝ, ∀ {A : G} (x y : X.pt A), dist (map x) (map y) ≤ c * dist x y
  map_zero (A : G) : map (0 : X.pt A) = 0
  map_shift {A : G} (t : ℝ) (x : X.pt A) : map (shift t x) = shift t (map x)
  map_act {A B : G} (e : A ≅ B) (x : X.pt A) : map (e ◃ x) = e ◃ map x
  map_blk {A B C : G} (s : SumFrame A B C) (x : X.pt A) (y : X.pt B) :
    map s⟬x, y⟭ = s⟬map x, map y⟭
  map_ten {A B : G} (x : X.pt A) (y : X.pt B) : map (x ⊗ₛ y) = map x ⊗ₛ map y
  map_mix {A : G} (t : ℝ) (x y : X.pt A) : map (mix t x y) = mix t (map x) (map y)
  map_sup {A : G} (x y : X.pt A) : map (x ⊔ y) = map x ⊔ map y
  map_inf {A : G} (x y : X.pt A) : map (x ⊓ y) = map x ⊓ map y

namespace FilterMap

attribute [simp] map_zero map_shift map_act map_blk map_ten map_mix map_sup map_inf

variable {X Y : Raw G} [X.Geo] [Y.Geo] {A B C : G} (f : FilterMap X Y)

theorem bound_pos : ∃ c : ℝ, 0 ≤ c ∧
    ∀ {A : G} (x y : X.pt A), dist (f.map x) (f.map y) ≤ c * dist x y := by
  obtain ⟨c, h⟩ := f.bound
  exact ⟨|c|, abs_nonneg _, fun x y => (h x y).trans
    (mul_le_mul_of_nonneg_right (le_abs_self _) dist_nonneg)⟩

@[fun_prop] theorem continuous (A : G) : Continuous (f.map (A := A)) :=
  let ⟨_, hc, h⟩ := f.bound_pos
  (LipschitzWith.of_dist_le_mul (K := ⟨_,hc⟩) h).continuous

theorem monotone (A : G) : Monotone (f.map (A := A)) :=
  fun _ _ h => sup_eq_right.mp (by rw [← map_sup, sup_eq_right.mpr h])

@[simp] theorem map_prj (s : SumFrame A B C) (z : X.pt C) :
    f.map (prj s z) = prj s (f.map z) :=
  (grade_map _ _ _ _ _ f.map_sup f.map_inf (f.map_blk s) z).1.symm

@[simp] theorem map_rst (s : SumFrame A B C) (z : X.pt C) :
    f.map (rst s z) = rst s (f.map z) :=
  (grade_map _ _ _ _ _ f.map_sup f.map_inf (f.map_blk s) z).2.symm

@[simp] theorem map_scale [X.Conical] [Y.Conical] (t : ℝ) (x : X.pt A) :
    f.map (scale t x) = scale t (f.map x) :=
  map_scale_of_mix _ (f.map_zero _) f.map_mix t x

end FilterMap
end Raw
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2
