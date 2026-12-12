module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Routes.GaloisAction
public import OAI.NumberTheory.Transcendence.Curves.Paths.ProfiniteEtalePaths

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi.Route

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Curves.Paths _root_.AlgebraicGeometry CategoryTheory Curves
open PeriodBounds.MarkedSystems

attribute [local instance] etaleAnFacts

variable {X Y : Scheme.{0}} {T S : Type} [TopologicalSpace T] [TopologicalSpace S]
variable (g : C(T,X.pt ℂ)) {x y z : T}

/-- The topological to étale comparison on pro-paths. -/
def cross (p : ProPath x y) : ComplexEtalePath (g x) (g y) := OAI.NumberTheory.Transcendence.Curves.Paths.etalePathOfProPath g p

lemma cross_of (p : πpath x y) : cross g (.of p) = Arch.path g p :=
  OAI.NumberTheory.Transcendence.Curves.Paths.etalePathOfProPath_of ..

lemma continuous_cross : Continuous (cross g (x := x) (y := y)) :=
  OAI.NumberTheory.Transcendence.Curves.Paths.continuous_etalePathOfProPath g

lemma cross_map (f : C(S,T)) {a b : S} (p : ProPath a b) :
    cross g (p.map f) = cross (g.comp f) p :=
  OAI.NumberTheory.Transcendence.Curves.Paths.etalePathOfProPath_map ..

lemma cross_trans (p : ProPath x y) (q : ProPath y z) :
    cross g (p.trans q) = (cross g p).trans (cross g q) := by
  unfold cross OAI.NumberTheory.Transcendence.Curves.Paths.etalePathOfProPath
  rw [ProPath.sitePath_trans, Geom.sendPath_trans]

lemma send_cross (f : X ⟶ Y) (h : C(T,Y.pt ℂ)) (comm : ∀ t, f.pt (g t) = h t)
    (p : ProPath x y) :
    mapEtalePath f (comm x) (comm y) (cross g p) = cross h p := by
  induction p using ProPath.induction with
  | closed => exact isClosed_eq ((continuous_mapEtalePath ..).comp (continuous_cross _)) (continuous_cross _)
  | of p =>
    rw [cross_of, cross_of]
    exact mapEtalePath_arch f comm p

lemma color_cross (π : X ⟶ Sp ℚ) (p : ProPath x y) :
    color π (cross g p) = 1 := by
  induction p using ProPath.induction with
  | closed => exact isClosed_eq ((continuous_color _).comp (continuous_cross _)) continuous_const
  | of => rw [cross_of]; exact color_arch ..

/-- Exactness at geometric paths, including injectivity on the left. -/
structure Exact (π : X ⟶ Sp ℚ) : Prop where
  inj {x y : T} : Function.Injective (cross g (x := x) (y := y))
  onto {x y : T} (r : ComplexEtalePath (g x) (g y)) : color π r = 1 → r ∈ Set.range (cross g)

variable {g} {π : X ⟶ Sp ℚ}

lemma Exact.comp (h : Exact g π) (e : S ≃ₜ T) : Exact (g.comp (e : C(S,T))) π where
  inj {_ _} p q eq :=
    (ProPath.congr e ..).injective <| h.inj <| (cross_map g (e : C(S,T)) p).trans
      (eq.trans (cross_map g (e : C(S,T)) q).symm)
  onto {a b} r hr := by
    obtain ⟨p,hp⟩ := h.onto (x := e a) (y := e b) r hr
    obtain ⟨q,rfl⟩ := (ProPath.congr e a b).surjective p
    exact ⟨q,(cross_map g (e : C(S,T)) q).symm.trans hp⟩

lemma Exact.mem_range (h : Exact g π) (r : ComplexEtalePath (g x) (g y)) :
    r ∈ Set.range (cross g) ↔ color π r = 1 :=
  ⟨by rintro ⟨p,rfl⟩; exact color_cross .., h.onto _⟩

end OAI.AlgebraicGeometry.ZilberPink.Jacobi.Route
