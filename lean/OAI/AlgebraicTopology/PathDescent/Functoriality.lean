module

public import OAI.AlgebraicTopology.PathDescent.Arrows
public import Mathlib.Tactic.Group

namespace OAI

@[expose] public section

/-! # Basepoints and maps -/
set_option autoImplicit false
namespace AlgebraicTopology.PathDescent
open scoped PathOrder
open Path.Homotopic.Quotient
open Set
variable {W X Y Z : Type*} [TopologicalSpace W] [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] {x y z : X}
noncomputable section

lemma pathClass_map_eq {f g : C(X, Y)} (h : ∀ x, f x = g x) (p : PathClass x y) :
    p.map f = (p.map g).cast (h _) (h _) := by
  replace h' : f = g := ContinuousMap.ext h
  subst h'; simp

/-- A commuting square on the nose, where at the level of based paths the endpoints may have
non-definitional equality. -/
lemma pathClass_two_paths_eq {f : C(W, X)} {g : C(W, Y)} {r : C(X, Z)} {s : C(Y, Z)}
    (h : ∀ x, r (f x) = s (g x)) {a b} (p : PathClass a b) :
    (p.map f).map r = ((p.map g).map s).cast (h a) (h b) := by
  rw [← Path.Homotopic.Quotient.map_comp, ← Path.Homotopic.Quotient.map_comp]
  exact pathClass_map_eq (f := r.comp f) (g := s.comp g) h p

abbrev homeoMap (f : X ≃ₜ Y) : C(X,Y) := ⟨f,f.continuous⟩

lemma pathClass_homeo_inv (f : X ≃ₜ Y) (p : PathClass x y) :
    (p.map (homeoMap f)).map (homeoMap f.symm) = p.cast (f.symm_apply_apply _) (f.symm_apply_apply _) := by
  rw [← Path.Homotopic.Quotient.map_comp,
      pathClass_map_eq (g := ContinuousMap.id X) (h := f.symm_apply_apply)]; simp

def pathClassEquiv (f : X ≃ₜ Y) (x y : X) : PathClass x y ≃ PathClass (f x) (f y) where
  toFun p := p.map (homeoMap f)
  invFun p := (p.map (homeoMap f.symm)).cast (f.symm_apply_apply _).symm (f.symm_apply_apply _).symm
  left_inv p := by
    dsimp only
    rw [pathClass_homeo_inv]; exact (Path.Homotopic.Quotient.cast_cast ..).trans (cast_rfl_rfl _)
  right_inv p := by
    dsimp only
    rw [Path.Homotopic.Quotient.map_cast,
        (show (p.map (homeoMap f.symm)).map (homeoMap f) = _ from pathClass_homeo_inv f.symm p)];
      exact (Path.Homotopic.Quotient.cast_cast ..).trans (cast_rfl_rfl _)

theorem mapLoops_homeo_bij (f : X ≃ₜ Y) (x : X) :
    Function.Bijective (mapLoops (homeoMap f) x) := by
  constructor
  · intro a b h; apply LoopGroup.ext
    apply (pathClassEquiv f x x).injective
    exact congrArg LoopGroup.pathClass h
  · intro p; refine ⟨LoopGroup.mk ((pathClassEquiv f x x).symm (LoopGroup.pathClass p)), ?_⟩
    apply LoopGroup.ext; rw [map_apply_pathClass, LoopGroup.pathClass_mk]; exact (pathClassEquiv f x x).apply_symm_apply _

lemma mapLoops_comp {f : C(X, Y)} {g : C(Y, Z)} {x : X} {u : LoopGroup X x} :
    mapLoops (g.comp f) x u = mapLoops g _ (mapLoops f x u) := by
  apply LoopGroup.ext
  exact Path.Homotopic.Quotient.map_comp (p := LoopGroup.pathClass u)

/-- Kill commutes with a change of basepoint for a loop map. -/
lemma map_basedLoop (f : C(X, Y)) {b y z : X} (a : PathClass b y) (d : PathClass b z)
    (p : PathClass y z) :
    mapLoops f b (basedLoop a d p) = basedLoop (a.map f) (d.map f) (p.map f) := by
  apply LoopGroup.ext; rw [map_apply_pathClass]; simp

lemma pathClass_map_eq_refl {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f g : C(X, Y)}
    (h : ∀ x, f x = g x) {a} (p : PathClass a a) (e : p.map f = refl (f a)) : p.map g = refl (g a) := by
  obtain rfl := ContinuousMap.ext h; exact e

lemma changeBasepoint_eq_one (p : PathClass x y) (g : LoopGroup X y) : changeBasepoint p g = 1 ↔ g = 1 := by simp only [(changeBasepoint p).map_eq_one_iff] -- name

lemma mapBasedLoops_triv (f : C(X, Y)) {b a : X} (h : mapLoops f b = 1) (p : PathClass b a) :
    mapLoops f a = 1 := by
  apply MonoidHom.ext; intro x
  have e (x : LoopGroup X a) : basedLoop (p.map f) (p.map f) ((LoopGroup.pathClass x).map f) = 1 := by
    rw [←map_basedLoop, h]; rfl
  -- ext chain ends LoopGroup.pathClass or unop... use MonoidHom.ext
  exact (changeBasepoint_eq_one (p.map f) _).1 (e x)

end
end AlgebraicTopology.PathDescent

end

end OAI
