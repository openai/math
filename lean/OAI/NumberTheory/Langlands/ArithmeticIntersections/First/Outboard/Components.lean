module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Outboard.Yoke.Crease
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Outboard.Yoke.Crossing

/-!
# Crossing rule and its restriction to the components

Here we spell out the result on box slots, including the arithmetic Frobenius
matching rule for components indexed by labels of an unramified subfield.
Labels are inverse colors, so the matching multiplies by the Frobenius power
on the right.

Take component slots in the chart of the whole box (same width and offset).
The shuttle into the whole is then the dual restriction, also the component
inclusion of the direct sum decomposition on the window (`split_components`).
We state "restricts to" precisely as commutation with those inclusions,
one for each matched pair. The general results apply too, e.g. to varying
offsets, or unions of matched pairs (`reach_colors`).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Outboard

open OrdFrame Mixed Price
open scoped Ac

set_option autoImplicit false

open Set

namespace Chart

variable {F K : GField} {x z t : ℝ} (c : Chart K)

lemma below_color (hc : c.p.f = .slab x z t) (A : Set K.G) :
    Profile.colored x z A t ≤ c.p.f := hc.symm ▸ colored_sub x z (subset_univ A) t

/-- Component for the label `g` (color `g⁻¹`) downstairs. -/
def component (hc : c.p.f = .slab x z t) (h : F ≤ K) (g : F.G) : Chart K :=
  { c with
    p := ⟨.colored x z (GField.res h ⁻¹' {g}) t, Profile.step_bar ..⟩
    fits := (Profile.mass_le_mass (c.below_color hc _)).trans_lt c.fits }

theorem component_move (hc : c.p.f = .slab x z t) (h : F ≤ K) (g : F.G) :
    Move (c.component hc h g) c 0 :=
  ⟨.zero le_rfl, c.below_color hc _, le_rfl⟩

end Chart

namespace Yoke

open ArithmeticGeometry.Langlands

variable {o : OrdFrame} {T : PlaceTower} {n : ℕ} (y : Yoke o T n)
local notation "K" => T.K n

variable [BoxBranchAPI] (v : FinPlace (T.K n))
  {c d : Chart (T.K n)} {F : GField} {x z s t a b : ℝ} {j : ℤ}

/-- At an unramified subfield, the grouping into components over its
labels gives a direct sum on all windows. -/
theorem split_components (hc : c.p.f = .slab x z t)
    (h : F ≤ K) (hw : z - x ≤ logPrime v.p)
    (hr : (v.restrict (GField.incl h)).ramIdx ℚ = 1) (a b : ℝ) :
    ((y.L.winAt v a b).map (y.crease (c.component hc h) c)).IsIso := by
  have hd : Pairwise fun g g' : F.G => Disjoint ({g} : Set F.G) {g'} :=
    fun _ _ ne => by simpa using ne
  refine (y.split_colors (c := c.component hc h) (A := fun g => GField.res h ⁻¹' {g})
    (fun _ => le_rfl) (fun _ => le_rfl) hc (fun _ => rfl) ?_
    (fun _ _ e => (hd e).preimage _)).2.2 v hw
    (fun _ _ e => apart_pullback h hr (hd e)) a b
  ext
  simp

variable (hc : c.p.f = Profile.slab x z s)
  (hd : d.p.f =
    Profile.slab (x + j * logPrime v.p) (z + j * logPrime v.p) t)
  (hw : z - x ≤ logPrime v.p) (hs : 0 ≤ s) (ht : s ≤ t)
  (hab : a ≤ b) (hD : b - a ≤ budget v j x s t)

include hc hd hw hs ht hD

/-- Crossing rule. -/
theorem crossed_boxes : y.Crossed v hab c d :=
  Reach.crossed (by rw [hc, hd]; exact y.reach_all v j hw hs ht) hab hD

/-- There are also crossings between components indexed by subfield
colors, matched by the Frobenius rule; the whole crossing restricts to
these via the splitting. -/
theorem crossing_component (h : F ≤ K)
    (hr : (v.restrict (GField.incl h)).ramIdx ℚ = 1) (g : F.G) :
    let g' := g * (v.restrict (GField.incl h)).arFrob ℚ ^ j
    let e := c.component hc h g
    let f := d.component hd h g'
    let W := y.L.winAt v a b
    y.Crossed v hab e f ∧
      W.map (y.shuttle e c 0) ≫ₐ y.crossing v hab c d =
        y.crossing v hab e f ≫ₐ W.map (y.shuttle f d 0) := by
  intro g' e f _
  have part : y.Crossed v hab e f :=
    Reach.crossed (y.reach_singleton v h g j hw hs ht hr) hab hD
  exact ⟨part, (part.square (y.crossed_boxes v hc hd hw hs ht hab hD)
    (c.component_move ..) (d.component_move ..)).symm⟩

end Yoke
end OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Outboard
