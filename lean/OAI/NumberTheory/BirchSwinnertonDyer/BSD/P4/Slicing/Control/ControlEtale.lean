module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Slicing.Control
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.RingTheory.Unramified.LocalStructure

/-!
# Étale lifting property for Tracks

For controlled arrays in a local ring, with the simple-root lifting property,
Tracks lifts through any étale morphism, uniquely (up to eventual equality).
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Filter BSD.Common

namespace BSD.P4.Slicing

open Polynomial

namespace Control

variable {k I A : Type} [CommRing k] [CommRing A]

variable {F : Filter I} {η : k →+* A} (C : Control F η)

/-- Simple-root lifting property. -/
def HasLift : Prop :=
  ∀ (p : Polynomial C.run), p.Monic → ∀ u,
    p.eval₂ C.anchor u = 0 → IsUnit ((derivative p).eval₂ C.anchor u) →
    ∃ w : I → A, C.Good u w ∧ ∀ᶠ i in F, p.eval₂ (C.read i) (w i) = 0


def Patch (φ : C.run →+* C.run) : Prop :=
  φ.comp C.base = C.base ∧ C.anchor.comp φ = C.anchor ∧
    ∀ᶠ i in F, (C.read i).comp φ = C.read i

variable {C}

namespace HasLift

lemma patch_root (h : C.HasLift) (p q : Polynomial C.run) (mon : p.Monic) (u : A)
    (h₁ : p.eval₂ C.anchor u = 0)
    (h₂ : IsUnit ((derivative p).eval₂ C.anchor u))
    (h₃ : IsUnit (q.eval₂ C.anchor u)) :
    ∃ φ, C.Patch φ ∧ ∃ v : C.run, C.anchor v = u ∧
      p.eval₂ φ v = 0 ∧ IsUnit (q.eval₂ φ v) := by
  obtain ⟨w, hw, e⟩ := h p mon u h₁ h₂
  let x : C.run := ⟨⟨u, w⟩, hw⟩
  have h1 : C.anchor (p.eval x) = 0 := by rw [← eval₂_at_apply]; exact h₁
  have h2 : IsUnit (C.anchor (q.eval x)) := by rw [← eval₂_at_apply]; exact h₃
  have hs : {i | C.read i (p.eval x) = 0 ∧ IsUnit (C.read i (q.eval x))} ∈ F := by
    apply Eventually.and _ ((C.good _).eventually_isUnit h2)
    filter_upwards [e] with i hi
    rw [← eval₂_at_apply]; exact hi
  obtain ⟨φ, b, a, y, n⟩ := C.exists_patch hs

  have ok (i : I) : C.read i (φ (p.eval x)) = 0 ∧ IsUnit (C.read i (φ (q.eval x))) := by
    rw [← RingHom.comp_apply, ← RingHom.comp_apply]
    by_cases hi : C.read i (p.eval x) = 0 ∧ IsUnit (C.read i (q.eval x))
    · rw [y i hi]; exact hi
    · rw [n i hi]; exact ⟨h1, h2⟩
  refine ⟨φ, ⟨b, a, eventually_of_mem hs y⟩, φ x, RingHom.congr_fun a x, ?_⟩
  rw [eval₂_at_apply, eval₂_at_apply]
  exact ⟨C.ext (by rw [← RingHom.comp_apply, a, map_zero]; exact h1)
      (fun i => by rw [map_zero]; exact (ok i).1),
    C.isUnit (by rw [← RingHom.comp_apply, a]; exact h2) (fun i => (ok i).2)⟩

section

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T] [Algebra R S]

private lemma std_lift (P : StandardEtalePresentation R S) (φ : R →+* T) (v : T)
    (h₁ : P.f.eval₂ φ v = 0) (h₂ : IsUnit (P.g.eval₂ φ v)) :
    ∃ ψ : S →+* T, ψ.comp (algebraMap R S) = φ ∧ ψ P.x = v := by
  let := φ.toAlgebra
  let l := P.lift v ⟨h₁, h₂⟩
  let ψ := l.comp P.equivRing.toAlgHom
  refine ⟨ψ.toRingHom, RingHom.ext ψ.commutes, ?_⟩
  change l (P.equivRing _) = v
  rw [P.equivRing_x]
  exact P.lift_X ..

end


variable {S : Type} [CommRing S]

lemma patch_standard (h : C.HasLift) [Algebra C.run S]
    [he : Algebra.IsStandardEtale C.run S] (x : S →+* A)
    (hx : x.comp (algebraMap C.run S) = C.anchor) :
    ∃ ψ : S →+* C.run, C.anchor.comp ψ = x ∧ C.Patch (ψ.comp (algebraMap C.run S)) := by
  obtain ⟨P⟩ := he.nonempty_standardEtalePresentation
  let := C.anchor.toAlgebra
  let a : S →ₐ[C.run] A := ⟨x, RingHom.congr_fun hx⟩
  have ha := P.hasMap.map a
  obtain ⟨φ, patch, v, hv, v₁, v₂⟩ := h.patch_root P.f P.g P.monic_f (a P.x)
    ha.1 ha.isUnit_derivative_f ha.2
  obtain ⟨ψ, hψ, e⟩ := std_lift P φ v v₁ v₂
  subst φ
  refine ⟨ψ, ?_, patch⟩
  let b : S →ₐ[C.run] A := ⟨C.anchor.comp ψ, RingHom.congr_fun patch.2.1⟩
  suffices b = a from congrArg AlgHom.toRingHom this
  apply P.hom_ext
  exact (congrArg C.anchor e).trans hv


variable [IsLocalRing A]

lemma patch_etale (h : C.HasLift) (q : C.run →+* S) (he : q.Etale) (x : S →+* A)
    (hx : x.comp q = C.anchor) :
    ∃ ψ : S →+* C.run, C.anchor.comp ψ = x ∧ C.Patch (ψ.comp q) := by
  let := q.toAlgebra
  have : Algebra.Etale C.run S := he
  obtain ⟨d, hd, std⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := C.run)
    (Ideal.comap x (IsLocalRing.maximalIdeal A))
  let T := Localization.Away d
  let y : T →+* A := IsLocalization.Away.lift d (g := x)
    (IsLocalRing.notMem_maximalIdeal.mp hd)
  have ey : y.comp (algebraMap S T) = x :=
    RingHom.ext (IsLocalization.Away.lift_eq d (IsLocalRing.notMem_maximalIdeal.mp hd))
  have eq : algebraMap C.run T = (algebraMap S T).comp q :=
    IsScalarTower.algebraMap_eq C.run S T
  have hy : y.comp (algebraMap C.run T) = C.anchor := by
    rw [eq, ← RingHom.comp_assoc, ey, hx]
  obtain ⟨ψ, a, b⟩ := h.patch_standard y hy
  refine ⟨ψ.comp (algebraMap S T), ?_, ?_⟩
  · rw [← RingHom.comp_assoc, a, ey]
  · rw [RingHom.comp_assoc, ← eq]; exact b


variable {X Y : Sch k}

lemma patch_spec (h : C.HasLift) (p : X ⟶ Sch.spec C.base) [Etale p.scheme.left]
    (x : X.pt η) (hx : (p.app η x).1 = C.anchor) :
    ∃ z : X.pt C.base, X.map _ C.anchor_base z = x ∧ C.Patch (p.app _ z).1 := by
  obtain ⟨c, hc⟩ := X.exists_affChart_contains x
  obtain ⟨u, hu, rfl⟩ := c.exists_lift hc
  rw [p.naturality] at hx
  let q := p.app c.a c.pt
  have he : Etale (spMap q.1) := by
    apply (MorphismProperty.cancel_right_of_respectsIso (P := @Etale) _
      ((Sch.spec C.base).probe (Sch.specId C.base))).mp
    rw [← Sch.probe_map q.1 q.2]
    change Etale ((Sch.spec C.base).probe (p.app c.a c.pt))
    rw [Sch.probe_app]
    infer_instance
  obtain ⟨ψ, e, patch⟩ := h.patch_etale q.1
    ((HasRingHomProperty.Spec_iff (P := @Etale)).mp he) u hx
  have eψ : ψ.comp c.a = C.base :=
    (congrArg ψ.comp q.2.symm).trans patch.1
  refine ⟨X.map ψ eψ c.pt, ?_, ?_⟩
  · rw [X.map_map]
    exact X.map_congr e _
  · rw [p.naturality]
    exact patch


/-- Lift tracked families through étale maps. -/
lemma etale (h : C.HasLift) (f : X ⟶ Y) [hf : Etale f.scheme.left]
    {x : X.pt η} {y : I → Y.pt η} (hy : C.Tracks Y (f.app _ x) y) :
    ∃ t, C.Tracks X x t ∧ (fun i => f.app η (t i)) =ᶠ[F] y := by
  obtain ⟨w, a, e⟩ := hy
  let g := Y.ofPt w
  let p := Sch.fiberSnd f g
  have : Etale p.scheme.left :=
    MorphismProperty.of_isPullback (P := @Etale) (Sch.fiberSquare f g).scheme hf
  let z : (Sch.fiberProd f g).pt η := ⟨⟨x, ⟨_, C.anchor_base⟩⟩, a.symm⟩
  obtain ⟨v, b, patch⟩ := h.patch_spec p z rfl
  let t := v.1.1
  refine ⟨(fun i => X.map _ (C.read_base i) t), ⟨t, congrArg (fun z => z.1.1) b,
    EventuallyEq.rfl⟩, .trans ?_ e⟩
  have hv : f.app _ t = Y.map _ v.1.2.2 w := v.2
  filter_upwards [patch.2.2] with i hi
  rw [f.naturality, hv, Y.map_map]
  exact Y.map_congr hi w

end HasLift


open Limits

private lemma diag_aux {X Y Z : Scheme.{0}} (f : X ⟶ Y) [Etale f]
    (g h : Z ⟶ X) :
    ∃ U : Z.Opens, ∀ {S : Scheme} (z : S ⟶ Z),
      z ≫ g ≫ f = z ≫ h ≫ f → (Set.range z ⊆ U ↔ z ≫ g = z ≫ h) := by
  let i := equalizer.ι (g ≫ f) (h ≫ f)
  let p := pullback.lift (i ≫ g) (i ≫ h) (show _ ≫ f = _ ≫ f by
    rw [Category.assoc, Category.assoc]; exact equalizer.condition ..)
  let d := pullback.diagonal f
  obtain ⟨U, hu, e⟩ := i.isEmbedding.isInducing.isOpen_iff.mp
    (d.opensRange.isOpen.preimage p.continuous)
  refine ⟨⟨U, hu⟩, fun {S} z hz => ?_⟩
  let l := equalizer.lift z hz
  let m := l ≫ p
  have li : l ≫ i = z := equalizer.lift_ι ..
  have norm : Set.range z ⊆ U ↔ Set.range m ⊆ Set.range d := by
    rw [← li, Set.range_subset_iff, Set.range_subset_iff]
    change (∀ s, l s ∈ i ⁻¹' U) ↔ _
    rw [e]; rfl
  have fst : m ≫ pullback.fst f f = z ≫ g := by
    rw [show m = l ≫ p from rfl, Category.assoc]
    unfold p
    rw [pullback.lift_fst, ← Category.assoc, li]

  have snd : m ≫ pullback.snd f f = z ≫ h := by
    rw [show m = l ≫ p from rfl, Category.assoc]
    unfold p
    rw [pullback.lift_snd, ← Category.assoc, li]
  refine norm.trans ⟨fun a => ?_, fun a => ?_⟩
  · rw [← fst, ← snd, ← IsOpenImmersion.lift_fac d m a,
      Category.assoc, Category.assoc]
    simp [d]
  · have eq : m = (z ≫ g) ≫ d := by
      apply pullback.hom_ext
      · rw [fst, Category.assoc, pullback.diagonal_fst, Category.comp_id]
      · rw [snd, Category.assoc, pullback.diagonal_snd, Category.comp_id, a]
    rw [eq]
    rintro _ ⟨s, rfl⟩
    exact ⟨_, rfl⟩


variable {X Y Z : Sch k}

/-- Open condition ensuring uniqueness of lifts through an étale map. -/
lemma exists_eq_open (f : X ⟶ Y) [Etale f.scheme.left] (g h : Z ⟶ X) :
    ∃ U : Z.OpenSub, ∀ {S : Type} [CommRing S] {a : k →+* S} (z : Z.pt a),
      f.app a (g.app _ z) = f.app a (h.app _ z) →
        (U.contains z ↔ g.app _ z = h.app _ z) := by
  obtain ⟨U, hu⟩ := diag_aux f.scheme.left g.scheme.left h.scheme.left
  refine ⟨.ofOpens U, ?_⟩
  intro S _ a z hz
  rw [← Y.probe_injective.eq_iff, Sch.probe_app, Sch.probe_app,
    Sch.probe_app, Sch.probe_app, Category.assoc, Category.assoc] at hz
  rw [← X.probe_injective.eq_iff, Sch.probe_app, Sch.probe_app]
  exact hu _ hz

lemma Tracks.etale_unique [IsLocalRing A]
    {x : X.pt η} {t t' : I → X.pt η} (ht : C.Tracks X x t) (ht' : C.Tracks X x t')
    (f : X ⟶ Y) [Etale f.scheme.left]
    (e : ∀ᶠ i in F, f.app η (t i) = f.app η (t' i)) : t =ᶠ[F] t' := by
  obtain ⟨U, hu⟩ := exists_eq_open f (Sch.prodFst X X) (Sch.prodSnd X X)
  have hx : U.contains (a := η) (x, x) := (hu _ rfl).mpr rfl
  filter_upwards [(ht.prod ht').eventually_open U hx, e] with i h hi
  exact (hu (a := η) (t i, t' i) hi).mp h

end Control
end BSD.P4.Slicing

end OAI.NumberTheory.BirchSwinnertonDyer
