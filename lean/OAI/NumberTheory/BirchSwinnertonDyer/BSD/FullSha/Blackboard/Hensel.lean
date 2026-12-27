module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.TangentEtale
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.Unramified.LocalStructure

/-!
# Étale lifting across local ring maps
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blackboard

open AlgebraicGeometry CategoryTheory Limits BSD.Common

variable {O R S T : Type} [CommRing O] [CommRing R] [CommRing S] [CommRing T]
variable {X Y : Sch O} {i : O →+* R} {j : O →+* S}

open Polynomial

/-- Simple-root lifting property along p. -/
def HenselMap (p : R →+* S) : Prop :=
  ∀ (f : Polynomial R), f.Monic →
    ∀ b : S, f.eval₂ p b = 0 → IsUnit (f.derivative.eval₂ p b) →
      ∃ a : R, p a = b ∧ f.eval a = 0

lemma HenselMap.of_henselian (p : R →+* S) [IsLocalHom p]
    (hp : Function.Surjective p) [HenselianRing R (RingHom.ker p)] :
    HenselMap p := by
  rintro f hf b h₁ h₂
  obtain ⟨c,rfl⟩ := hp b
  rw [eval₂_at_apply, ←RingHom.mem_ker] at h₁
  rw [eval₂_at_apply,isUnit_map_iff] at h₂
  obtain ⟨a,ha,e⟩ := HenselianRing.is_henselian f hf c h₁ (h₂.map _)
  rw [RingHom.mem_ker,map_sub,sub_eq_zero] at e
  exact ⟨a,e,ha⟩


variable {p : R →+* S} [IsLocalHom p]

lemma HenselMap.lift_standard (h : HenselMap p) [Algebra R T]
    [he : Algebra.IsStandardEtale R T] (x : T →+* S)
    (hx : x.comp (algebraMap R T) = p) :
    ∃ y : T →+* R, p.comp y = x ∧ y.comp (algebraMap R T) = RingHom.id R := by
  obtain ⟨P⟩ := he.nonempty_standardEtalePresentation
  let := p.toAlgebra
  let a : T →ₐ[R] S := ⟨x,RingHom.congr_fun hx⟩
  have ha := P.hasMap.map a
  obtain ⟨b,hb,hb'⟩ := h P.f P.monic_f (a P.x) ha.1 ha.isUnit_derivative_f
  have hg := ha.2
  rw [← hb] at hg
  change IsUnit (P.g.eval₂ p _) at hg
  rw [eval₂_at_apply,isUnit_map_iff] at hg
  have ok : P.HasMap b := by
    exact ⟨hb',hg⟩
  let l := P.lift b ok
  let y := l.comp P.equivRing.toAlgHom
  refine ⟨y.toRingHom, ?_, RingHom.ext y.commutes⟩
  suffices (Algebra.ofId R S).comp y = a from congrArg AlgHom.toRingHom this
  apply P.hom_ext
  change p (l (P.equivRing P.x)) = _
  rw [P.equivRing_x]
  unfold l
  rw [P.lift_X]
  exact hb


variable [IsLocalRing S]

lemma HenselMap.lift_etale (h : HenselMap p) (q : R →+* T) (he : q.Etale) (x : T →+* S)
    (hx : x.comp q = p) :
    ∃ ψ : T →+* R, p.comp ψ = x ∧ ψ.comp q = RingHom.id R := by
  let := q.toAlgebra
  have : Algebra.Etale R T := he
  obtain ⟨d, hd, std⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := R)
    (Ideal.comap x (IsLocalRing.maximalIdeal S))
  let U := Localization.Away d
  let y : U →+* S := IsLocalization.Away.lift d (g := x)
    (IsLocalRing.notMem_maximalIdeal.mp hd)
  have ey : y.comp (algebraMap T U) = x :=
    RingHom.ext (IsLocalization.Away.lift_eq d (IsLocalRing.notMem_maximalIdeal.mp hd))
  have eq : algebraMap R U = (algebraMap T U).comp q :=
    IsScalarTower.algebraMap_eq R T U
  have hy : y.comp (algebraMap R U) = p := by
    rw [eq, ← RingHom.comp_assoc, ey, hx]
  obtain ⟨ψ, a, b⟩ := h.lift_standard y hy
  refine ⟨ψ.comp (algebraMap T U), ?_, ?_⟩
  · rw [← RingHom.comp_assoc, a, ey]
  · rw [RingHom.comp_assoc, ← eq]; exact b


lemma HenselMap.lift_spec (h : HenselMap p) (f : X ⟶ Sch.spec i)
    [Etale f.scheme.left] (x : X.pt (p.comp i)) (hx : (f.app _ x).1 = p) :
    ∃ z : X.pt i, X.map (g := p.comp i) p rfl z = x ∧ (f.app i z).1 = RingHom.id R := by
  obtain ⟨c,hc⟩ := X.exists_affChart_contains x
  obtain ⟨u,hu,rfl⟩ := c.exists_lift hc
  rw [f.naturality] at hx
  let q := f.app c.a c.pt
  have he : Etale (spMap q.1) := by
    apply (MorphismProperty.cancel_right_of_respectsIso (P := @Etale) _
      ((Sch.spec i).probe (Sch.specId i))).mp
    rw [← Sch.probe_map q.1 q.2]
    change Etale ((Sch.spec i).probe (f.app c.a c.pt))
    rw [Sch.probe_app]
    infer_instance
  obtain ⟨ψ,e,patch⟩ := h.lift_etale q.1
    ((HasRingHomProperty.Spec_iff (P := @Etale)).mp he) u hx
  have eψ : ψ.comp c.a = i := (congrArg ψ.comp q.2.symm).trans (by
    rw [←RingHom.comp_assoc, patch]; rfl)
  refine ⟨X.map ψ eψ c.pt, ?_, ?_⟩
  · rw [X.map_map]
    exact X.map_congr e _
  · rw [f.naturality]
    exact patch


lemma HenselMap.lift (h : HenselMap p) (hij : p.comp i = j)
    (f : X ⟶ Y) [hf : Etale f.scheme.left]
    (x : X.pt j) (y : Y.pt i)
    (e : f.app j x = Y.map p hij y) :
    ∃ z : X.pt i, X.map p hij z = x ∧ f.app i z = y := by
  subst j
  let g := Y.ofPt y
  let q := Sch.fiberSnd f g
  have : Etale q.scheme.left :=
    MorphismProperty.of_isPullback (P := @Etale) (Sch.fiberSquare f g).scheme hf
  let w : (Sch.fiberProd f g).pt (p.comp i) := ⟨⟨x, ⟨p,rfl⟩⟩, e⟩
  obtain ⟨v,b,patch⟩ := h.lift_spec q w rfl
  refine ⟨v.1.1, congrArg (fun z => z.1.1) b, ?_⟩
  have hv : f.app i v.1.1 = Y.map _ v.1.2.2 y := v.2
  rw [hv]
  exact (Y.map_congr (j := RingHom.id R) (hj := rfl) patch _).trans (Y.map_id _)


variable [IsLocalRing R]

open IsLocalRing

lemma uniqueLift (hij : p.comp i = j) (f : X ⟶ Y)
    [Etale f.scheme.left] (x y : X.pt i)
    (h : X.map p hij x = X.map p hij y) (e : f.app i x = f.app i y) : x = y := by
  rw [← X.probe_injective.eq_iff,Sch.probe_map,Sch.probe_map] at h
  rw [← Y.probe_injective.eq_iff,Sch.probe_app,Sch.probe_app] at e
  let d := pullback.diagonal f.scheme.left
  let z := pullback.lift _ _ e
  have eq : spMap p ≫ z = spMap p ≫ X.probe x ≫ d := by
    unfold d z
    apply pullback.hom_ext
    · rw [Category.assoc,pullback.lift_fst,Category.assoc,Category.assoc,
        pullback.diagonal_fst,Category.comp_id]
    · rw [Category.assoc,pullback.lift_snd,Category.assoc,Category.assoc,
        pullback.diagonal_snd,Category.comp_id, h]
  have hz : z (closedPoint R) ∈ d.opensRange := by
    rw [← show spMap p (closedPoint S) = closedPoint R from comap_closedPoint p,
      ← Scheme.Hom.comp_apply,eq]
    exact ⟨_,rfl⟩
  have sub : Set.range z ⊆ Set.range d := by
    rintro _ ⟨t,rfl⟩
    exact ((specializes_closedPoint t).map z.continuous).mem_open d.opensRange.isOpen hz
  apply X.probe_injective
  rw [← show z ≫ pullback.fst _ _ = _ from pullback.lift_fst ..,
      ← show z ≫ pullback.snd _ _ = _ from pullback.lift_snd ..,
      ← IsOpenImmersion.lift_fac d z sub]
  unfold d
  rw [Category.assoc,pullback.diagonal_fst, Category.assoc,pullback.diagonal_snd]


variable [Smooth X.scheme.hom] [Smooth Y.scheme.hom]

omit [IsLocalRing R] in
lemma HenselMap.lift_locus (h : HenselMap p) (hij : p.comp i = j)
    (f : X ⟶ Y) (x : X.pt j) (y : Y.pt i)
    (hx : f.tangentLocus.contains x)
    (e : f.app j x = Y.map p hij y) :
    ∃ z : X.pt i, X.map p hij z = x ∧ f.app i z = y := by
  have := f.etale_tangentLocus
  obtain ⟨z,hz,eq⟩ := h.lift hij (f.tangentLocus.ι ≫ f) ⟨x,hx⟩ y e
  exact ⟨z.val, congrArg Subtype.val hz,eq⟩

lemma uniqueLift_locus (hij : p.comp i = j)
    (f : X ⟶ Y) (x y : X.pt i) (hx : f.tangentLocus.contains x)
    (h : X.map p hij x = X.map p hij y) (e : f.app i x = f.app i y) : x = y := by
  have hy : f.tangentLocus.contains y := by
    rw [← Sch.OpenSub.contains_map_local_iff _ _ p hij,←h]
    exact f.tangentLocus.contains_map hx _ _
  have := f.etale_tangentLocus
  exact congrArg Subtype.val (uniqueLift hij (f.tangentLocus.ι ≫ f)
    ⟨x,hx⟩ ⟨y,hy⟩ (Subtype.ext h) e)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blackboard
