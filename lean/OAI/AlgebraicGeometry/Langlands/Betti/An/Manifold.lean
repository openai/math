module

public import OAI.AlgebraicGeometry.Langlands.Betti.An.Etale
public import OAI.AlgebraicGeometry.Langlands.Betti.An.Axis
import OAI.AlgebraicGeometry.Langlands.Betti.An.Point
import OAI.AlgebraicGeometry.Langlands.Betti.An.Expression

/-!
# Smooth manifolds
-/

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Betti.An

open NumberTheory.Langlands

open EtaleTheory _root_.CategoryTheory AG Space
open Topology Filter

variable {X Y : Over (spec ℂ)}

open MvPolynomial

variable {A : Type} [CommRing A] [Algebra ℂ A] {n : ℕ}

lemma box : LocalIso (vector (A := Box n) MvPolynomial.X) := by
  let g (y : V n) := (values (Box n)).symm (aeval y)
  let z : Fin n → Box n := MvPolynomial.X
  have right (y) : vector z (g y) = y :=
    funext fun i ↦ aeval_X ..
  have left (x) : g (vector z x) = x := by
    apply (values _).injective
    change aeval (vector z x) = x.value
    ext i
    exact aeval_X ..
  have gen : Algebra.adjoin ℂ (Set.range z) = ⊤ := adjoin_range_X ..
  have hi (y) : HoloAt g y := by
    rw [← plot_iff, plot_value]
    exact .of_forall fun t a ↦ by
      obtain ⟨f, A, e⟩ := expression gen a
      exact (A t).congr (Eventually.of_forall fun u ↦ by simpa only [right] using e (g u))
  exact localIso_iff.mpr fun _ ↦ IsoAt.of_inverse (holo_vector z).holoAt (hi _)
    (Eventually.of_forall left) (Eventually.of_forall right)

public lemma Axis.iso {z : Fin n → A} (h : Axis z) : LocalIso (vector z) := by
  have e : vector z = vector MvPolynomial.X ∘ map (project z) := by
    funext x i
    exact (congrArg x.value (aeval_X (R := ℂ) z i)).symm
  rw [e]
  exact box.comp (etale (inferInstanceAs (IsScheme (spec (Box n)))) h)

public lemma axes (s : Smooth X.hom) (d : AG.PureDim X.left n) (t : An X) :
    ∃ (A : CommAlgCat.{0} ℂ) (f : ofAlg A ⟶ X) (x : An (ofAlg A)) (z : Fin n → A),
      OpenImm f.left ∧ map f x = t ∧ LocalIso (vector z) ∧
      Ideal.span (Set.range z) = RingHom.ker x.value := by
  obtain ⟨A, f, x, z, o, e, h, r⟩ := centered_axis s d t
  exact ⟨A, f, x, z, o, e, h.iso, r⟩

/-- Extend coordinates near a point in an affine chart. -/
public lemma extend_axis {z : Fin n → A} (h : Axis z) {f : ofAlg A ⟶ X}
    (o : OpenImm f.left) (x : An (ofAlg A)) :
    ∃ p, IsoAt p (map f x) ∧ p ∘ map f = vector z := by
  have : Nonempty (An (ofAlg A)) := ⟨x⟩
  obtain ⟨g, i⟩ := (map_injective o.mono).hasLeftInverse
  have e : vector z ∘ g ∘ map f = vector z := funext fun y ↦ congrArg (vector z) (i y)
  refine ⟨vector z ∘ g, ?_, e⟩
  rw [← (localIso_open o).isoAt.comp_iff, Function.comp_assoc, e]
  exact h.iso.isoAt

lemma patch (s : Smooth X.hom) (x : An X) :
    ∃ (n : ℕ) (e : Patch (An X) n), x ∈ e.target ∧
      ∀ {m}, AG.PureDim X.left m → n = m := by
  obtain ⟨n, A, f, z, o, M, h⟩ := exists_axis s x.pt
  obtain ⟨y, rfl⟩ : x ∈ Set.range (map f) := by rw [range_map_open o]; exact M
  obtain ⟨_, ⟨w, i, _⟩, _⟩ := extend_axis h o y
  exact ⟨n, w.flip, i, fun {_} d ↦ h.dimension o s d y.pt⟩

public lemma nice (h : SS X) : Nice (An X) where
  toT2Space := t2 h.scheme h.sep
  toSecondCountableTopology := secondCountable h.finiteType
  patch x :=
    let ⟨_, _, i, _⟩ := patch h.smooth x
    ⟨_, _, i⟩

public lemma pureDim (s : Smooth X.hom) (d : AG.PureDim X.left n) :
    Betti.PureDim (An X) n where
  patch x := by
    obtain ⟨_, _, i, w⟩ := patch s x
    rw [← w d]
    exact ⟨_, i⟩

public lemma immerse {I : Type} [Fintype I] [PlotSpace (I → ℂ)] [Standard (I → ℂ)] {g : I → A}
    (s : Smooth (ofAlg A).hom) (gen : Algebra.adjoin ℂ (Set.range g) = ⊤) (x) :
    ∃ r, HoloAt r (vector g x) ∧ r ∘ vector g =ᶠ[𝓝 x] id := by
  obtain ⟨a, n, z, ⟨y, rfl⟩, h⟩ := principal_axis s x
  let m := map (shrink a)
  choose F e using fun i ↦ expression_away gen (z i)
  let f (t : I → ℂ) (i : Fin n) := F i t
  have hf : HoloAt f (vector g (m y)) :=
    holoAt_pi.mpr fun i ↦ holoAt_of_analytic (e i y).1
  have hi : IsoAt (f ∘ vector g) (m y) := by
    have eq : (f ∘ vector g) ∘ m = vector z := funext fun t ↦ funext fun i ↦ (e i t).2
    have : IsoAt m y := (localIso_open (shrink_open a)).isoAt
    rw [← this.comp_iff, eq]
    exact h.iso.isoAt
  obtain ⟨w, ym, k⟩ := hi
  have t : f (vector g (m y)) ∈ w.target :=
    (show (f ∘ vector g) (m y) ∈ w.target from
      k.self_of_nhds.symm ▸ w.map_source ym)
  refine ⟨_, (w.holoAt_symm t).comp hf, ?_⟩
  exact (k.fun_comp w.symm).trans (w.eventually_left_inverse ym)

end OAI.AlgebraicGeometry.Langlands.Betti.An
