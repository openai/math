module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import OAI.NumberTheory.EffectiveVojta.AffinePatch

/-!
# Affine patches, covers and pullback coordinates
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.EffectiveVojta

variable {X Y : Scheme.{0}}

namespace Patch

variable {R : Type} [CommRing R] {π : X ⟶ Sp R} (P : Patch π)
variable {A B : Type} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]

lemma length_coord (x : X.pt A) : (P.coord x).length = P.n :=
  List.length_ofFn

lemma pt_ext {x y : X.pt A} (hx : x.support ∈ P.U) (hy : y.support ∈ P.U)
    (he : π.pt x = π.pt y) (h : P.coord x = P.coord y) : x = y :=
  P.chart.pt_ext hx hy he (List.ofFn_injective h)

lemma eval_ev [Algebra R A] {x : X.pt A} (hx : π.pt x = Sp.pt (algebraMap R A))
    (p : MvPolynomial (Fin P.n) R) :
    x.eval (P.eval p) = MvPolynomial.aeval (P.ev x) p := by
  rw [P.chart.eval_ev, hx, Sp.toRingHom_pt]
  rfl

lemma coord_map {x : X.pt A} (hx : x.support ∈ P.U) (f : A →+* B) :
    P.coord (x.map f) = (P.coord x).map f := by
  rw [coord, coord, List.map_ofFn]
  exact congrArg List.ofFn (funext (P.chart.ev_map_of_mem hx f))

/-- Number an `AChart`. -/
@[expose] def ofChart (c : AChart π) {n : ℕ} (e : Fin n ≃ c.I) : Patch π where
  U := c.U
  aff := c.aff
  n := n
  z := c.z ∘ e
  reg i := c.reg (e i)
  gen s hs := by
    obtain ⟨p, hp⟩ := c.gen s hs
    refine ⟨MvPolynomial.rename e.symm p, ?_⟩
    rw [MvPolynomial.eval₂_rename, show (c.z ∘ e) ∘ e.symm = c.z by ext i; simp]
    exact hp

lemma exists_patch (π : X ⟶ Sp R) [LocallyOfFiniteType π] {U : X.Opens} (h : IsAffineOpen U) :
    ∃ P : Patch π, P.U = U := by
  obtain ⟨c, rfl⟩ := AChart.exists_chart π h
  exact ⟨ofChart c (Fintype.equivFin _).symm, rfl⟩

lemma exists_mem_patch_le (π : X ⟶ Sp R) [LocallyOfFiniteType π]
    {U : X.Opens} {x : X} (hx : x ∈ U) :
    ∃ P : Patch π, x ∈ P.U ∧ P.U ≤ U := by
  obtain ⟨V, hV, hxV, hVU⟩ := exists_isAffineOpen_mem_and_subset hx
  obtain ⟨P, rfl⟩ := exists_patch π hV
  exact ⟨P, hxV, hVU⟩

lemma exists_cover (π : X ⟶ Sp R) [LocallyOfFiniteType π] [QuasiCompact π] :
    ∃ L : List (Patch π), ∀ x : X, ∃ P ∈ L, x ∈ P.U := by
  have := QuasiCompact.compactSpace_of_compactSpace π
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun P : Patch π => (P.U : Set X)) (fun P => P.U.isOpen) (by
      intro x _
      obtain ⟨P, hP, -⟩ := exists_mem_patch_le π (U := ⊤) (x := x) trivial
      exact Set.mem_iUnion.mpr ⟨P, hP⟩)
  refine ⟨s.toList, fun x => ?_⟩
  obtain ⟨P, hm, hx⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
  exact ⟨P, Finset.mem_toList.mpr hm, hx⟩

variable {S : Type} [CommRing S] {ρ : Y ⟶ Sp S} {i : Y ⟶ X} {b : Sp S ⟶ Sp R}

/-- Base change. -/
@[expose] def pullback (pb : IsPullback i ρ π b) : Patch ρ :=
  ofChart (P.chart.pullback pb) (Equiv.refl (Fin P.n))

lemma pullback_coord (pb : IsPullback i ρ π b) (y : Y.pt A) :
    (P.pullback pb).coord y = P.coord (i.pt y) :=
  congrArg List.ofFn (P.chart.pullback_ev pb y)

end Patch

variable {K : Type} [Field K] {π : X ⟶ Sp K} {ρ : Y ⟶ Sp K}

/-- What we need of graph equations on pairs of patches. We orient
variables **target first**, to match reading prescriptions off the portal
patch (e.g. target of the morphism from a projective modification). -/
@[expose] def GraphEqs (P : Patch π) (Q : Patch ρ) (f : Y ⟶ X)
    (α : K) (E : List Poly) : Prop :=
  ∀ {F : Type} [Field F] [Algebra K F] (x : X.pt F),
    π.pt x = Sp.pt (algebraMap K F) → x.support ∈ P.U →
    ∀ ys : List F, ys.length = Q.n →
    ((∀ p ∈ E, p.eval (algebraMap K F α) (P.coord x ++ ys) = 0) ↔
     ∃ y : Y.pt F, y.support ∈ Q.U ∧ f.pt y = x ∧ Q.coord y = ys)

lemma GraphEqs.id_iff {P Q : Patch π} {α : K} {E : List Poly}
    (h : GraphEqs P Q (𝟙 X) α E) {F : Type} [Field F] [Algebra K F]
    (x : X.pt F) (hπ : π.pt x = Sp.pt (algebraMap K F)) (hx : x.support ∈ P.U)
    (ys : List F) (hl : ys.length = Q.n) :
    (∀ p ∈ E, p.eval (algebraMap K F α) (P.coord x ++ ys) = 0) ↔
    x.support ∈ Q.U ∧ Q.coord x = ys := by
  rw [h x hπ hx ys hl]
  simp

end OAI.NumberTheory.EffectiveVojta
