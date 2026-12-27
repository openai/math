module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Ramp.Cert
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Functor.LenPres
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Functor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Ramp.Clearance

/-!
# Certificate results
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Ramp

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Limits Filter
open BSD.SharedCat

variable {C : Type*} [Category* C] [Abelian C] [Length C]

namespace WSys

variable {D : Type*} [Category* D] [Abelian D] [Length D]

/-- A comparison with a system upstairs. -/
structure Comparison (W : WSys C) (V : WSys D) (G : C ⥤ D) where
  length : G.LenPres
  iso (R : Quad) : G.obj (W.obj R) ≅ V.obj R
  natural {R S : Quad} (h : S ≤ R) : G.map (W.arr h) ≫ (iso S).hom = (iso R).hom ≫ V.arr h

variable {W : WSys C} {V : WSys D} {G : C ⥤ D}

namespace Comparison

variable (c : W.Comparison V G)

def swap : W.swap.Comparison V.swap G where
  length := c.length
  iso R := c.iso R.swap
  natural h := c.natural (Quad.swap_le_swap h)

def map {R : Quad} (X : Subobject (W.obj R)) : Subobject (V.obj R) :=
  (X.fmap G).push (c.iso R).hom

variable {R : Quad}

lemma map_top : c.map (R := R) ⊤ = ⊤ := by
  rw [map, Subobject.fmap_top, Subobject.push_top]
  exact Subobject.image_eq_top_iff.mpr inferInstance

variable [PreservesFiniteLimits G]

lemma map_size (X : Subobject (W.obj R)) : size (c.map X) = size X := by
  rw [map, size_push_of_mono, c.length.size_fmap]

lemma map_cost (X : Subobject (W.obj R)) : cost (c.map X) = cost X := by
  rw [cost, cost, dirDist_top_left, dirDist_top_left, ← c.map_top, c.map_size, c.map_size]

lemma map_inf (X Y : Subobject (W.obj R)) : c.map (X ⊓ Y) = c.map X ⊓ c.map Y := by
  simp only [map, Subobject.fmap_inf, Subobject.push_inf]

variable [PreservesFiniteColimits G]

lemma map_le_map {X Y : Subobject (W.obj R)} : c.map X ≤ c.map Y ↔ X ≤ Y := by
  rw [map, map, Subobject.push_le_push_iff, c.length.fmap_le_fmap_iff]

lemma map_injective : Function.Injective (c.map (R := R)) := fun _ _ h =>
  le_antisymm (c.map_le_map.mp h.le) (c.map_le_map.mp h.ge)

lemma map_sup (X Y : Subobject (W.obj R)) : c.map (X ⊔ Y) = c.map X ⊔ c.map Y := by
  have := G.additive_of_preserves_binary_products
  simp only [map, Subobject.fmap_sup, Subobject.push_sup]

omit [PreservesFiniteLimits G] in
lemma map_push {S : Quad} (h : S ≤ R) (X : Subobject (W.obj R)) :
    c.map (X.push (W.arr h)) = (c.map X).push (V.arr h) := by
  rw [map, Subobject.fmap_push, ← Subobject.push_comp, c.natural, Subobject.push_comp, map]

variable [Length.Complete C] [Length.Complete D]

lemma map_iSup {ι : Sort*} (X : ι → Subobject (W.obj R)) :
    c.map (⨆ i, X i) = ⨆ i, c.map (X i) := by
  simp only [map, c.length.fmap_iSup, Subobject.push_iSup]

lemma map_F (t : ℝ) : c.map (W.F R t) = V.F R t := by
  simp only [F, map_iSup, ← Subobject.push_top, map_push, map_top]

end Comparison

section

variable [PreservesFiniteLimits G] [PreservesFiniteColimits G] {d r w δ : ℝ}
variable {I J K : W.Ink} {i j k : V.Ink}

lemma Billed.desc (h : V.Billed d i r) (c : W.Comparison V G) (a : ∀ R, c.map (I R) = i R) :
    W.Billed d I r where
  nonneg := h.nonneg
  push_le t := by rw [← c.map_le_map, c.map_push, a, a]; exact h.push_le t
  pre t := c.map_injective (by rw [c.map_push, a, a]; exact h.pre t)
  tall t := by rw [← c.map_cost, a]; exact h.tall t

variable [Length.Complete C] [Length.Complete D]

lemma Deep.desc (h : V.Deep d i r) (c : W.Comparison V G) (a : ∀ R, c.map (I R) = i R) :
    W.Deep d I r where
  toBilled := h.toBilled.desc c a
  cost_radial t p w u := by
    rw [← c.map_cost, ← c.map_cost (W.F _ _), c.map_sup, a, c.map_F, c.map_F]
    exact h.cost_radial t p w u

lemma Strong.desc (h : V.Strong d i r) (c : W.Comparison V G) (a : ∀ R, c.map (I R) = i R) :
    W.Strong d I r where
  toDeep := h.toDeep.desc c a
  swapDeep := h.swapDeep.desc c.swap (fun R => a R.swap)

lemma Knot.desc (h : V.Knot i j k w δ) (c : W.Comparison V G)
    (a : ∀ R, c.map (I R) = i R) (b : ∀ R, c.map (J R) = j R) (z : ∀ R, c.map (K R) = k R) :
    W.Knot I J K w δ where
  left R := by rw [← c.map_le_map, a, z]; exact h.left R
  right R := by rw [← c.map_le_map, b, z]; exact h.right R
  nonneg := h.nonneg
  beta t := by
    rw [← c.map_le_map]
    simp only [c.map_sup, c.map_inf, a, b, c.map_F]
    exact h.beta t
  gamma t := by
    rw [← c.map_le_map]
    simp only [c.map_sup, c.map_inf, a, b, z, c.map_F]
    exact h.gamma t

lemma License.desc {P : Type*} [PartialOrder P] [AddCommGroup P] [IsOrderedAddMonoid P]
    [Module ℝ P] {m : Market P} {A : P → W.Ink} {B : P → V.Ink}
    (h : V.License d m B) (c : W.Comparison V G)
    (a : ∀ p, 0 ≤ p → ∀ R, c.map (A p R) = B p R) : W.License d m A where
  strong hp := (h.strong hp).desc c (a _ hp)
  wide hp hq hm t _ u := by
    rw [← c.map_cost, c.map_sup, a _ hp, a _ hq]
    exact h.wide hp hq hm t u
  knot g nn pay :=
    (h.knot g nn pay).desc c (a _ g.first) (a _ g.second) (a _ (add_nonneg g.first g.second))
  over t R w := by
    rw [← c.map_le_map, a _ t.nonneg.1, a _ t.nonneg.2]
    exact h.over t R w

end

/-! ### Geometry -/

variable {d r : ℝ} {I : W.Ink} {X Y Z : Seg} {B : ∀ X, Subobject (W.obj ⟨X, Y⟩)}

/-- A consistent band is a complement on tall boxes. -/
theorem Billed.shelf (h : W.Billed d I r) (e : W.Exact d)
    (s : W.Shelf Y Z B) (w : Z.w = r) (tall : (Quad.mk X Y).Tall r) :
    IsCompl (B X) (I ⟨X, Y⟩) := by
  exact h.shelf_aux e s w tall

variable [Length.Complete C]

theorem Exact.F_eq (e : W.Exact d) (R : Quad) (t : ℝ) :
    W.F R t = ⨅ S, ⨅ h : Quad.Pre S R, ⨅ _ : S.x.hi + S.y.hi ≤ t,
      kernelSubobject (W.arr h.le) := by
  exact (e.normal R).F_eq t

theorem Exact.suf_F (e : W.Exact d) {R S : Quad} (h : S.Suf R) (t : ℝ) :
    (W.F R t).pull (W.arr h.le) = W.F S t := by
  exact (e.normal R).suf_F h t

theorem Exact.pre_F (e : W.Exact d) {R S : Quad} (h : S.Pre R) (t : ℝ) :
    (W.F R t).push (W.arr h.le) = W.F S t := by
  exact (e.normal R).pre_F h t

/-- The complement works strictly for the radial filtration. -/
theorem Deep.shelf_inf (h : W.Deep d I r) (e : W.Exact d)
    (s : W.Shelf Y Z B) (w : Z.w = r) (tall : (Quad.mk X Y).Tall r) (t : ℝ) :
    B X ⊓ (I ⟨X, Y⟩ ⊔ W.F ⟨X, Y⟩ t) = B X ⊓ W.F ⟨X, Y⟩ t := by
  exact h.shelf_inf_aux e s w tall t

theorem Deep.cost_huge (h : W.Deep d I r) (e : W.Exact d) (t : ℝ) : ∀ᶠ R in Quad.huge,
    cost (I R ⊔ W.F R t) = d * (r * (t - R.x.lo - R.y.lo) - r ^ 2 / 2) := by
  exact h.cost_huge_aux e t

end WSys

/-- Single and double oblique estimates on the whole room, supplying certificates
at any one twist. -/
theorem Room.Fair.license [Length.Complete C] {P : Type*} [PartialOrder P]
    [AddCommGroup P] [IsOrderedAddMonoid P] [Module ℝ P] [PosSMulMono ℝ P]
    {U : Room P C} {d : ℝ} {m : Market P} (h : U.Fair d m) (t : P) :
    (U.atTwist t).License d m (U.ink t) := by
  exact h.license_aux t

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Ramp
