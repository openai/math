module

public import Mathlib.Analysis.Complex.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GeometryBoundary
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Perturb
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Topology
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DGFiber
import Mathlib.Algebra.MvPolynomial.Funext

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.WeakImpl.WeakImpl

/-!
# Weak Lefschetz: main results

For a smooth affine d-dimensional variety in affine space,
and general affine hyperplane section, concentration of relative
Betti cohomology in degree d.

* `affine_vanishing`: cohomology vanishes above d.
* `weak_generic`, `weak_exists`: relative cohomology,
  even allowing an extra fixed regular function in the cut.
* `weak_iterate`: consequence for iterated slices.

On an affine chart with a cotangent frame, resonance and de Rham
comparison give vanishing below d for an analytically dense set of
regular cuts. On a suitable nonempty Zariski open of parameters,
the relative Betti numbers are locally constant, so vanishing on
this dense set suffices. Mayer–Vietoris glues the vanishing on the
charts, yielding the generic concentration theorem
`OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.WeakImpl.generic`.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP

open BSD.Common AlgebraicGeometry CategoryTheory
open scoped BSD.Common.Analytic

variable {k : Type} [Field k] {d : ℕ}
variable {I : Type} [Fintype I]

/-- Vanishing above the dimension for smooth affine varieties. -/
public theorem affine_vanishing
    (X : QP k) (h : X.Dim d) (aff : IsAffine X.space.scheme.left) (s : k →+* ℂ)
    (A : Type) [Field A] [CharZero A] :
    (Sing.Betti (X.space.pt s) A).LE d := by
  exact WeakImpl.affine_vanishing X h aff s A

variable {X : QP k}

/-- A weak Lefschetz cut: transverse, relative cohomology
concentrated in degree d (characteristic zero Betti).
Using the Fiber complex, as for pair diagrams. -/
@[expose]
public def WeakCut (s : k →+* ℂ) (d : ℕ) {Y : Sch k} (c : Cut Y) : Prop :=
  c.Regular ∧ ∀ (A : Type) [Field A] [CharZero A],
    (Sing.pull (c.ι.continuous_app s) A).Fiber.H.Single d

variable (s : k →+* ℂ) (e : X ⟶ affine k I) (g : X ⟶ ga k)

/-- Given any regular function on a smooth closed subvariety of affine
space, after general affine-linear perturbation it induces a weak
Lefschetz cut. -/
public theorem weak_generic
    (h : X.Dim d) (he : IsClosedImmersion e.hom.scheme.left) :
    ∃ p : MvPolynomial (Option I) ℂ, p ≠ 0 ∧
      ∀ a : Option I → k, MvPolynomial.eval (s ∘ a) p ≠ 0 →
        WeakCut s d (Cut.scalar (perturb e g a).hom) := by
  exact WeakImpl.generic s e g h he

/-- Existence of a perturbation; allows restricting coefficients to
any infinite set (e.g., image of a subring). -/
public theorem weak_exists (h : X.Dim d) (he : IsClosedImmersion e.hom.scheme.left)
    {S : Set k} (hS : S.Infinite) :
    ∃ a : Option I → k, (∀ i, a i ∈ S) ∧
      WeakCut s d (Cut.scalar (perturb e g a).hom) := by
  obtain ⟨p, hp, hh⟩ := weak_generic s e g h he
  by_contra! hn
  apply hp
  refine MvPolynomial.funext_set (fun _ => s '' S) (fun _ => hS.image s.injective.injOn) ?_
  intro x hx
  rw [map_zero]
  choose a ha hax using fun i => hx i (Set.mem_univ _)
  rw [← show s ∘ a = x from funext hax]
  by_contra hne
  exact hn a ha (hh a hne)

/-- Choosing coefficients in an image, for spreading. Strict BC:
`perturb (e.bc f) (g.bc f) (f ∘ a)` is definitionally the base
change of `perturb e g a`. -/
public theorem weak_exists_image (h : X.Dim d) (he : IsClosedImmersion e.hom.scheme.left)
    {R : Type} [CommRing R] (f : R →+* k) :
    ∃ a : Option I → R,
      WeakCut s d (Cut.scalar (perturb e g (f ∘ a)).hom) := by
  have hinf : (Set.range f).Infinite :=
    (Set.infinite_range_of_injective
      (show Function.Injective (fun n : ℕ => f (n : R)) from fun m n hmn => by
        have h' := congrArg s hmn
        simpa using h')).mono (by rintro _ ⟨n,rfl⟩; exact ⟨_,rfl⟩)
  obtain ⟨a, ha, w⟩ := weak_exists s e g h he hinf
  choose b hb using ha
  exact ⟨b, by rw [show f ∘ b = a from funext hb]; exact w⟩

private lemma drop_coordinate {n : ℕ}
    (e : X ⟶ affine k (Fin (n+1)))
    (he : IsClosedImmersion e.hom.scheme.left)
    (a : Option (Fin (n+1)) → k)
    (ha : a (some 0) ≠ 0)
    (hz : ∀ {S} [CommRing S] (t : k →+* S) (x : X.space.pt t),
      t (a none) + ∑ i : Fin (n+1), t (a (some i)) * e.hom.app t x i = 0) :
    ∃ i : X ⟶ affine k (Fin n), IsClosedImmersion i.hom.scheme.left := by
  let i : X ⟶ affine k (Fin n) :=
    affineLift (fun j => e ≫ affineπ k j.succ)
  let h : affine k (Fin n) ⟶ ga k :=
    ⟨{ app := fun t x => -(t ((a (some 0))⁻¹) *
          (t (a none) + ∑ j : Fin n, t (a (some j.succ)) * x j))
       naturality := by
        intros S T _ _ s t j w x
        subst t
        change _ = j (-(_ * (_ + _)))
        rw [map_neg, map_mul, map_add, map_sum]
        simp only [map_mul]
        rfl }⟩
  let q : affine k (Fin n) ⟶ affine k (Fin (n+1)) :=
    affineLift (Fin.cases h (affineπ k))
  have eq : i ≫ q = e := by
    ext S _ t x : 2
    funext j
    change (Fin.cases h (affineπ k) j : affine k (Fin n) ⟶ ga k).hom.app t (i.hom.app t x) = _
    cases j using Fin.cases with
    | zero =>
      rw [Fin.cases_zero]
      change -(t ((a (some 0))⁻¹) *
        (t (a none) + ∑ j : Fin n, t (a (some j.succ)) * e.hom.app t x j.succ)) = _
      specialize hz t x
      rw [Fin.sum_univ_succ, add_left_comm] at hz
      rw [eq_neg_of_add_eq_zero_right hz, mul_neg, neg_neg, ← mul_assoc, ← map_mul,
        inv_mul_cancel₀ ha, map_one, one_mul]
    | succ j => rw [Fin.cases_succ]; rfl
  rw [← eq, comp_hom, Sch.scheme_comp, Over.comp_left] at he
  exact ⟨i, IsClosedImmersion.of_comp _ q.hom.scheme.left⟩

private lemma slice_inj {V W : DG} (f : V.Hom W) {n i : ℤ}
    (h : f.Fiber.H.Single n) (hi : i ≠ n) : Function.Injective (f.H.slice i) := by
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨x,hx⟩ e
  apply Subtype.ext
  change x = 0
  have hf : f.H x = 0 := congrArg Subtype.val e
  have hn : V.H.Deg n x := by
    obtain ⟨v,hv,rfl⟩ := V.exists_cl x
    rw [DG.Hom.H_cl, DG.cl_eq_zero] at hf
    obtain ⟨w, hw⟩ := hf
    have := f.fiberFst.H.deg₀ (h (f.Fiber.cl (v,w)
      ((DG.Hom.Fiber.cycle_iff f).mpr ⟨hv,hw.symm⟩)))
    rw [DG.Hom.H_cl] at this
    exact this
  exact hx.symm.trans (hn.eq_zero hi)

/-- Find a lower-dimensional model injecting on Betti cohomology,
keeping the codimension in affine space. -/
public theorem weak_iterate {c m : ℕ}
    (e : X ⟶ affine k (Fin (c + d)))
    (h : X.Dim d) (he : IsClosedImmersion e.hom.scheme.left) (hm : m ≤ d) :
    ∃ (Y : QP k) (f : Y ⟶ X) (i : Y ⟶ affine k (Fin (c + m))),
      Y.Dim m ∧ IsClosedImmersion f.hom.scheme.left ∧
      IsClosedImmersion i.hom.scheme.left ∧
      ∀ (A : Type) [Field A] [CharZero A], ∀ j : ℤ, j ≤ m →
        Function.Injective ((Sing.bPull (f.hom.continuous_app s) A).slice j) := by
  induction d, hm using Nat.le_induction generalizing X with
  | base =>
    refine ⟨X, 𝟙 X, e, h, inferInstance, he, fun A _ _ j _ => ?_⟩
    change Function.Injective ((Sing.bPull (X := X.space.pt s) continuous_id A).slice j)
    rw [Sing.bPull_id]
    exact fun _ _ eq => eq
  | succ d hm ih =>
    -- One regular cut, eliminating a coordinate.
    let z : X ⟶ ga k := X.toTrivial ≫ gaZero k
    have : Infinite k := Infinite.of_injective (fun n : ℕ => (n:k)) (by
      intro m n hmn
      have h' := congrArg s hmn
      simpa using h')
    obtain ⟨a, ha, cut⟩ := weak_exists s e z h he
      ((Set.finite_singleton (0 : k)).infinite_compl)
    let D := Cut.scalar (perturb e z a).hom
    have reg : D.Regular := cut.1
    let Z := X.zero D reg
    let b : Z ⟶ X := X.zeroι D reg
    have : IsClosedImmersion b.hom.scheme.left := by unfold b; infer_instance
    have he' : IsClosedImmersion (b ≫ e).hom.scheme.left := by
      rw [comp_hom, Sch.scheme_comp, Over.comp_left]
      infer_instance
    obtain ⟨i', hi'⟩ := drop_coordinate (n := c+d) (b ≫ e) he' a
      (ha _) (fun {S} _ t x => by
        have hx : (perturb e z a).hom.app t x.val = (0:S) := x.property
        rw [perturb_app, show z.hom.app t x.val = (0:S) by rfl, add_zero] at hx
        exact hx)
    have zd : Z.Dim d := reg.dim (d+1)
    obtain ⟨Y, v, i, hY, hv, hi, pull⟩ := ih i' zd hi'
    refine ⟨Y, v ≫ b, i, hY, ?_, hi, fun A _ _ j hj => ?_⟩
    · rw [comp_hom, Sch.scheme_comp, Over.comp_left]
      infer_instance
    · have b_inj : Function.Injective ((Sing.bPull (b.hom.continuous_app s) A).slice j) :=
        slice_inj _ (cut.2 A) (by omega)
      change Function.Injective ((Sing.bPull
        ((b.hom.continuous_app s).comp (v.hom.continuous_app s)) A).slice j)
      rw [Sing.bPull_comp]
      exact (pull A j hj).comp b_inj

/-- Variant without controlling the embedding codimension. -/
public theorem weak_lower {m : ℕ} (X : QP k)
    (h : X.Dim d) (aff : IsAffine X.space.scheme.left) (hm : m ≤ d) :
    ∃ (Y : QP k) (f : Y ⟶ X), Y.Dim m ∧ IsClosedImmersion f.hom.scheme.left ∧
      ∀ (A : Type) [Field A] [CharZero A], ∀ j : ℤ, j ≤ m →
        Function.Injective ((Sing.bPull (f.hom.continuous_app s) A).slice j) := by
  obtain ⟨c, e, he⟩ := X.exists_affine_closed
  -- Pad with zeros.
  let coords (i : Fin c) : X ⟶ ga k := e ≫ affineπ k i
  let z (_ : Fin d) : X ⟶ ga k := X.toTrivial ≫ gaZero k
  let e' := affineLift (Fin.append coords z)
  let q := affineLift (fun i : Fin c => affineπ k (Fin.castAdd d i))
  have eq : e' ≫ q = e :=
    affine_ext (fun i => show Fin.append coords z (Fin.castAdd d i) = _ from Fin.append_left ..)
  rw [← eq, comp_hom, Sch.scheme_comp, Over.comp_left] at he
  obtain ⟨Y,f,_,hY,hf,_,hp⟩ := weak_iterate s e' h (IsClosedImmersion.of_comp _ q.hom.scheme.left) hm
  exact ⟨Y,f,hY,hf,hp⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP
