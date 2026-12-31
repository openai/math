module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pad.Aspect
public import OAI.NumberTheory.Langlands.BlochKato.TP.Fusion.Rectangle
public import OAI.NumberTheory.Langlands.BlochKato.TP.Fusion.Panels.Spectator
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Tidy

/-!
# Fusion on a plate
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP

open Pad Fusion

variable {P L : Type} [AddCommGroup P] [Lattice P] [Module ℝ P]
variable {A : Chart P} [Lattice L]

/-- Plate geometry and rectangle laws in a length lattice. -/
structure Pad.Aspect.Solid (v : Aspect A) (D : Length L) (W : Cost P → L) : Prop
    extends v.Valid where
  ok (p) : D.ok (W p)
  meet (p q) : W (p ⊓ q) = W p ⊓ W q
  length (p) : D.d (W p) = v.vol p

/-- Length lattice structure on additive subgroups. -/
def Point.gauge (E : Point) (X : Type) [AddCommGroup X] [Module E.R X] :
    Length (AddSubgroup X) where
  ok := E.Tidy
  d := E.dime
  inf := Point.Tidy.inf
  sup := Point.Tidy.sup
  valuation := Point.Tidy.valuation
  mono _ := Point.Tidy.dime_le
  eq := Point.Tidy.eq_of_le

namespace Pad

variable [IsOrderedAddMonoid P] {i j : ℕ}

/-- Disjoint decrements combine as a cost meet. -/
theorem meet_disjoint {U : Type} [AddCommGroup U] [Lattice U] [IsOrderedAddMonoid U]
    (p : U) {a b : U} (h : a ⊓ b = 0) :
    (p - a) ⊓ (p - b) = p - a - b := by
  rw [sub_sub, ← inf_add_sup, h, zero_add, sub_sup]

omit [IsOrderedAddMonoid P] in
theorem poi_disjoint {a b : P} (ne : i ≠ j) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    poi i a ⊓ poi j b = 0 := by
  apply cost_ext
  · intro k
    by_cases h : k = i
    · subst k
      simp [ne, ha]
    · by_cases g : k = j <;> simp [g,h,ne.symm,hb]
  · simp

namespace Aspect.Solid

variable {v : Aspect A} {D : Length L} {W : Cost P → L}
variable (h : v.Solid D W)
include h

omit [IsOrderedAddMonoid P] in
theorem mono : Monotone W :=
  fun _ _ le => inf_eq_left.mp ((h.meet ..).symm.trans (congrArg _ (inf_eq_left.mpr le)))

theorem panels (hi : v.active (.inl i)) {p : Cost P} (hp : v.side i p = 0) :
    Panels D A (fun a => W (p + poi i a)) where
  ok _ := h.ok _
  meet _ _ := by rw [poi_inf, add_inf, h.meet]
  dims := ⟨v.rest {.inl i} p, fun a => by
    rw [h.length, h.toValid.vol_one hi, h.toValid.add (on_poi _ _),
      h.toValid.side_add, hp, zero_add, mul_comm]
    exact Finset.mem_singleton_self _⟩

theorem cuts (hi : v.active (.inl i)) (p : Cost P) :
    Cuts D A.width (fun a => W (p - poi i a)) (v.side i p) (v.rest {.inl i} p) where
  ok _ := h.ok _
  anti _ hle := h.mono (sub_le_sub_left (poi_le_poi.mpr hle) _)
  add hd := by
    rw [← h.meet, map_add, meet_disjoint, sub_sub]
    rw [← poi_inf, hd, map_zero]
  len _ := by
    rw [h.length, h.toValid.vol_one hi, h.toValid.sub (on_poi (Finset.mem_singleton_self _) _),
      h.toValid.side_sub, mul_comm]

theorem rectangle (hi : v.active (.inl i)) (hj : v.active (.inl j)) (ne : i ≠ j)
    (p : Cost P) :
    Rectangle D A.width (fun a => W (p - poi i a)) (fun b => W (p - poi j b))
      (v.side i p) (v.side j p) (v.rest {.inl i, .inl j} p) where
  nonneg := h.toValid.nonneg ..
  zero := by rw [map_zero,map_zero]
  left := by
    rw [mul_comm, Finset.pair_comm, side, side, h.toValid.insert hj (by simpa using ne.symm)]
    exact h.cuts hi p
  right := by
    rw [mul_comm, side, side, h.toValid.insert hi (by simpa)]
    exact h.cuts hj p
  length ha hb := by
    let k := h.toValid
    rw [← h.meet, meet_disjoint _ (poi_disjoint ne ha hb), h.length, k.vol_pair hi hj ne,
      k.side_sub_of_ne ne, k.side_sub, k.side_sub, k.side_sub_of_ne ne.symm,
      k.sub (on_poi (by simp) _), k.sub (on_poi (by simp) _), mul_assoc,
      mul_comm (v.rest _ p), mul_assoc]

end Aspect.Solid
end Pad

end OAI.NumberTheory.Langlands.BlochKato.TP
