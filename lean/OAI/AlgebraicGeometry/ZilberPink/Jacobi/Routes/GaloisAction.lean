module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.ArithmeticSystem
public import OAI.NumberTheory.Transcendence.Geo.Point.Rational

/-!
# Color of a route

The projection to absolute Galois. For this we just use étale loops
on Spec ℚ.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi.Route

open OAI.NumberTheory.Transcendence Curves OAI.NumberTheory.Transcendence.Curves.Paths _root_.AlgebraicGeometry CategoryTheory
open PeriodBounds.MarkedSystems

attribute [local instance] etaleAnFacts

variable {X Y : Scheme.{0}} (π : X ⟶ Sp ℚ) {x y z : X.pt ℂ}

abbrev q := Sp.pt (algebraMap ℚ ℂ)
abbrev Color := ComplexEtalePath q q

def color : (r : ComplexEtalePath x y) → Color :=
  mapEtalePath π (Subsingleton.elim ..) (Subsingleton.elim ..)

lemma color_send (ρ : Y ⟶ Sp ℚ) (f : X ⟶ Y) {u v : Y.pt ℂ}
    (a : f.pt x = u) (b : f.pt y = v) (r : ComplexEtalePath x y) :
    color ρ (mapEtalePath f a b r) = color π r :=
  mapEtalePath_comp_of_eq _ _ _ (Subsingleton.elim ..) ..

lemma continuous_color : Continuous (color π (x := x) (y := y)) :=
  continuous_mapEtalePath ..

lemma color_trans (r : ComplexEtalePath x y) (s : ComplexEtalePath y z) :
    color π (r.trans s) = color π s * color π r :=
  mapEtalePath_trans _ _ (Subsingleton.elim ..) ..

lemma color_refl : color π (x := x) (y := x) (.refl _) = 1 := by
  apply mul_right_cancel (b := color π (x := x) (y := x) (.refl _))
  rw [← color_trans, one_mul, Site.FPath.trans_refl]

lemma color_symm (r : ComplexEtalePath x y) : color π r.symm = (color π r)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← color_trans, Site.FPath.trans_symm, color_refl]

def colorHom (x : X.pt ℂ) : ComplexEtalePath x x →* Color where
  toFun := color π
  map_one' := color_refl _
  map_mul' r s := color_trans _ s r

lemma color_arch {T : Type} [TopologicalSpace T] (g : C(T,X.pt ℂ)) {a b : T}
    (p : πpath a b) :
    color π (x := g a) (y := g b) (Arch.path g p) = 1 := by
  have e := mapEtalePath_arch π (g := g) (i := ContinuousMap.const T q)
    (fun _ => Subsingleton.elim ..) p
  unfold color
  refine e.trans ?_
  rw [Arch.path_rat]
  exact EtEmbedding.id_path

end OAI.AlgebraicGeometry.ZilberPink.Jacobi.Route
