module

public import OAI.AlgebraicTopology.VanKampen.Paths

namespace OAI

@[expose] public section

/-!
# Change of spaces in the based van Kampen data
-/

noncomputable section
namespace AlgebraicTopology.VanKampen

open Topology TopologicalSpace
variable {X Y U V : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace U] [TopologicalSpace V]
variable {x x' : X} {y y' : Y} {u u' : U} {v v' : V}

lemma map_congr_cast (p : Arrow x x') {f g : C(X, Y)} (h : f = g) :
    p.map f = (p.map g).cast (h ▸ rfl) (h ▸ rfl) := by subst g; simp

lemma rev_cast (p : Arrow x x) (h k : x' = x) : (p.cast h k).symm = p.symm.cast h k := by
  subst x'; simp

-- cast endpoint of l, both endpoints of p
lemma cast_based {x y w : X} (l : Arrow x y) (p : Arrow y y) (h : w = y) :
    l.cast rfl h ▷ p.cast h h ▷ (l.cast rfl h).symm = l ▷ p ▷ l.symm := by subst w; simp

lemma mapBasedLoops_comp (f : C(X, Y)) (g : C(Y, U)) (l : Arrow y (f x)) (k : Arrow u (g y)) :
    (mapBasedLoops g k).comp (mapBasedLoops f l) = mapBasedLoops (g.comp f) (k ▷ l.map g) := by
  ext x; apply toPathClass_injective u; simp [Path.Homotopic.Quotient.map_comp]

lemma mapBasedLoops_congr (f g : C(X, Y)) (h : f = g) (l : Arrow y (f x)) (k : Arrow y (g x))
    (a : k = l.cast rfl (h ▸ rfl)) : mapBasedLoops f l = mapBasedLoops g k := by
  subst h; simp at a; rw [a]

def mapLoops (f : C(X, Y)) (x : X) := mapBasedLoops f (Path.Homotopic.Quotient.refl (f x))

lemma mapLoops_comp_based (f : C(X, Y)) (g : C(Y, U)) (l : Arrow y (f x)) :
    (mapLoops g y).comp (mapBasedLoops f l) = mapBasedLoops (g.comp f) (l.map g) := by
  unfold mapLoops; rw [mapBasedLoops_comp, Path.Homotopic.Quotient.refl_trans]

lemma based_comp_mapLoops (f : C(X, Y)) (g : C(Y, U)) (l : Arrow u (g (f x))) :
    (mapBasedLoops g l).comp (mapLoops f x) = mapBasedLoops (g.comp f) l := by
  unfold mapLoops; erw [mapBasedLoops_comp, map_refl, Path.Homotopic.Quotient.trans_refl]

lemma map_comp_eq_id (f : C(X, Y)) (g : C(Y, X)) (h : ∀ x, g (f x) = x) (p : Arrow x x') :
    p = ((p.map f).map g).cast (h _).symm (h _).symm := by
  induction p using Path.Homotopic.Quotient.ind with
  | mk P =>
    simp only [← Path.Homotopic.Quotient.mk_cast, ← Path.Homotopic.Quotient.mk_map]
    congr
    ext t
    exact (h (P t)).symm

abbrev continuousMapOfHomeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X ≃ₜ Y) : C(X,Y) :=
  ⟨f, f.continuous⟩

def arrowIso (f : X ≃ₜ Y) (x x' : X) : Arrow x x' ≃ Arrow (f x) (f x') where
  toFun p := p.map (continuousMapOfHomeomorph f)
  invFun p := (p.map (continuousMapOfHomeomorph f.symm)).cast (f.left_inv x).symm (f.left_inv x').symm
  left_inv p := (map_comp_eq_id (continuousMapOfHomeomorph f) (continuousMapOfHomeomorph f.symm) f.left_inv p).symm
  right_inv p := by
    dsimp only; erw [Path.Homotopic.Quotient.map_cast]
    exact (map_comp_eq_id (continuousMapOfHomeomorph f.symm) (continuousMapOfHomeomorph f) f.right_inv p).symm

def groupIso (f : X ≃ₜ Y) (x : X) : Loops X x ≃* Loops Y (f x) :=
  .ofBijective (mapLoops (continuousMapOfHomeomorph f) x) (by
    constructor
    · intro p q h
      apply toPathClass_injective x; apply (arrowIso f x x).injective
      have e := congrArg toPathClass h
      change (toPathClass p).map (continuousMapOfHomeomorph f) = (toPathClass q).map (continuousMapOfHomeomorph f)
      simpa [mapLoops] using e
    intro y
    obtain ⟨p, h⟩ := (arrowIso f x x).surjective (toPathClass y)
    refine ⟨toLoop p, toPathClass_injective (f x) ?_⟩
    erw [mapLoops, toPathClass_mapBasedLoops, toPathClass_toLoop, rev_refl, Path.Homotopic.Quotient.refl_trans,
      Path.Homotopic.Quotient.trans_refl]; exact h)

end AlgebraicTopology.VanKampen

end

end

end OAI
