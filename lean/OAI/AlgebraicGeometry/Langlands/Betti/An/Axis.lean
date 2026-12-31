module

public import OAI.AlgebraicGeometry.Langlands.Betti.An.Principal
public import OAI.NumberTheory.Langlands.AG.DimensionDefs
public import Mathlib.Algebra.MvPolynomial.Eval
import OAI.NumberTheory.Langlands.AG.Coordinates
import OAI.NumberTheory.Langlands.AG.DimensionExtension
import OAI.NumberTheory.Langlands.AG.Smooth

/-!
# Affine coordinates
-/

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Betti.An

open NumberTheory.Langlands

open EtaleTheory _root_.CategoryTheory AG Space
open Topology Filter

variable {X Y : Over (spec ℂ)}

open MvPolynomial

variable {A B : Type} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]
variable {n : ℕ}

public abbrev Box (n : ℕ) := MvPolynomial (Fin n) ℂ

@[expose] public def project (z : Fin n → A) : ofAlg A ⟶ ofAlg (Box n) :=
  spAlg (aeval z)

@[expose] public def Axis (z : Fin n → A) := Etale (project z).left

variable {z : Fin n → A}

public lemma Axis.restrict (h : Axis z) {φ : A →ₐ[ℂ] B} (e : Etale (spAlg φ).left) :
    Axis (φ ∘ z) := by
  have eq : aeval (φ ∘ z) = φ.comp (aeval z) := by ext i; simp
  rw [Axis, project, eq, spAlg_comp, Over.comp_left]
  exact e.comp h

def square (n : ℕ) : spec (Box n) ≅ AffSpace (spec ℂ) (Fin n) :=
  normalize (AffSpace.Poly complexTest (Fin n)) ≪≫
    asIso (AffSpace.ofSpec complexTest (Fin n))

lemma Axis.fibers (h : Axis z) : FibersPureDim (ofAlg A).hom n := by
  have e : Etale ((project z).left ≫ (square n).hom) :=
    (show Etale _ from h).comp (OpenImm.of_isIso _).etale
  rw [← Over.w (project z)]
  exact e.coordinates

public lemma Axis.pure (h : Axis z) : AG.PureDim (ofAlg A).left n :=
  h.fibers (Field.toIsField ℂ) .of_id_fst

lemma onto (g : ofAlg A ⟶ ofAlg (Box n)) : ∃ z, project z = g := by
  obtain ⟨φ, rfl⟩ := spAlg_surjective g
  exact ⟨_, congrArg spAlg (show aeval (φ ∘ MvPolynomial.X) = φ from by ext; simp)⟩

public lemma exists_axis (h : Smooth X.hom) (x : X.left.Pt) :
    ∃ (n : ℕ) (A : CommAlgCat.{0} ℂ) (f : ofAlg A ⟶ X) (z : Fin n → A),
      OpenImm f.left ∧ x ∈ Set.range (ptMap f.left) ∧ Axis z := by
  obtain ⟨n, B, s, g, o, m, e, w⟩ := h.coordinates x
  obtain ⟨A, H⟩ := exists_ofAlg (ofPoint s ≫ X.hom)
  have : ∃ (f : ofAlg A ⟶ X) (k : ofAlg A ⟶ ofAlg (Box n)),
      OpenImm f.left ∧ x ∈ Set.range (ptMap f.left) ∧ Etale k.left := by
    rw [← H]
    refine ⟨Over.homMk _ rfl, Over.homMk (g ≫ (square n).inv) ?_, o, ?_,
      e.comp (OpenImm.of_isIso _).etale⟩
    · change (g ≫ (square n).inv) ≫ (square n).hom ≫ AffSpace.π _ _ = ofPoint s ≫ X.hom
      rw [w, Category.assoc, Iso.inv_hom_id_assoc]
    · rwa [← range_ptMap_ofPoint] at m
  obtain ⟨f, k, H⟩ := this
  obtain ⟨z, rfl⟩ := onto k
  exact ⟨_, _, _, _, H⟩

public lemma Axis.dimension (h : Axis z) {f : ofAlg A ⟶ X} (o : OpenImm f.left)
    (s : Smooth X.hom) {m : ℕ} (d : AG.PureDim X.left m)
    (x : (ofAlg A).left.Pt) : n = m := by
  have t := s.locallyFiniteExpansion
  have e := ((fibersPureDim_spec_iff t (Field.toIsField ℂ) _).mpr d).etale t o.etale
  rw [Over.w] at e
  have : IsScheme (ofAlg A).left := inferInstanceAs (IsScheme (spec A))
  exact h.fibers.unique e (representable_spec _) x

end OAI.AlgebraicGeometry.Langlands.Betti.An
