module

public import OAI.AlgebraicGeometry.Langlands.Betti.An.AnPlot
public import OAI.AlgebraicGeometry.Langlands.Betti.SS
public import OAI.AlgebraicGeometry.Langlands.Betti.An.Topology
public import OAI.AlgebraicGeometry.Langlands.Betti.Standard
public import OAI.AlgebraicGeometry.Langlands.Betti.Criterion
public import OAI.NumberTheory.Langlands.AG.DimensionDefs

@[expose] public section

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Betti.An

open NumberTheory.Langlands

open EtaleTheory _root_.CategoryTheory AG Space
open Topology Filter

variable {X Y : Over (spec ℂ)}

variable {A : Type} [CommRing A] [Algebra ℂ A]

lemma plot_value {n : ℕ} {p : V n → An (ofAlg A)} {z} :
    Plot p z ↔ ∀ᶠ t in 𝓝 z, ∀ a : A, AnalyticAt ℂ (fun x ↦ (p x).value a) t :=
  plot_spec

lemma holo_value (a : A) : Holo (fun x : An (ofAlg A) ↦ x.value a) :=
  holo_coord _

lemma holo_vector {I : Type} [Fintype I] [PlotSpace (I → ℂ)] [Standard (I → ℂ)] (a : I → A) :
    Holo (vector a) :=
  holo_pi.mpr (fun _ ↦ holo_value _)

/-- Analytification facts beyond topology. -/
structure Claims : Prop where
  etale {X Y : Over (spec ℂ)} {f : X ⟶ Y} :
    IsScheme Y.left → Etale f.left → LocalIso (map f)
  nice {X : Over (spec ℂ)} : SS X → Nice (An X)
  pure {X : Over (spec ℂ)} {n} : Smooth X.hom → AG.PureDim X.left n → Betti.PureDim (An X) n
  dense {X : Over (spec ℂ)} : Smooth X.hom → ∀ {U : Set X.left.Pt}, IsOpen U → Dense U →
    Dense ((pt : An X → _) ⁻¹' U)
  cusp {X : Over (spec ℂ)} {n} : SS X → ConnectedSpace X.left.Pt → AG.PureDim X.left n → Cusp (An X) n
  axes {X : Over (spec ℂ)} {n} (s : Smooth X.hom) (d : AG.PureDim X.left n) (t : An X) :
    ∃ (A : CommAlgCat.{0} ℂ) (f : ofAlg A ⟶ X) (x : An (ofAlg A)) (z : Fin n → A),
      OpenImm f.left ∧ map f x = t ∧ LocalIso (vector z) ∧
      Ideal.span (Set.range z) = RingHom.ker x.value
  immerse {A : Type} [CommRing A] [Algebra ℂ A]
      {I : Type} [Fintype I] [PlotSpace (I → ℂ)] [Standard (I → ℂ)] {g : I → A} :
    Smooth (ofAlg A).hom → Algebra.adjoin ℂ (Set.range g) = ⊤ →
      ∀ x, ∃ r, HoloAt r (vector g x) ∧ r ∘ vector g =ᶠ[𝓝 x] id

lemma Claims.denseRange (C : Claims) (s : Smooth X.hom) {f : Y ⟶ X}
    (o : OpenImm f.left) (d : DenseRange (ptMap f.left)) : DenseRange (map f) := by
  rw [DenseRange, range_map_open o]
  exact C.dense s o.isOpen d

end OAI.AlgebraicGeometry.Langlands.Betti.An
