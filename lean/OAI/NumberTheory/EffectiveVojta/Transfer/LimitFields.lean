module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.EssentialFiniteness
public import Mathlib.Algebra.Ring.Action.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
import OAI.NumberTheory.Transcendence.Fields.Kaehler
import Mathlib.FieldTheory.Fixed
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import all OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.WitnessExistence

/-!
# Choosing a field for the arithmetic limit

Realize the invariant field in the internal rationals and construct
the subfield of small height used in the logarithmic Jacobian bound.
-/

namespace OAI.NumberTheory.EffectiveVojta.Transfer

/-- A finite invariant-field extension containing conjugate copies of K. -/
public structure Packet (G K : Type) [Group G] [Field K] where
  E : Type
  [fieldE : Field E]
  [charE : CharZero E]
  [fgE : Algebra.EssFiniteType ℚ E]
  [act : MulSemiringAction G E]
  θ : G → K →+* E
  smul_θ (g h z) : g • θ h z = θ (g * h) z
  L : Type
  [fieldL : Field L]
  [charL : CharZero L]
  [alg : Algebra L E]
  [finite : FiniteDimensional L E]
  fixed (z : E) : (∀ g : G, g • z = z) ↔ z ∈ Set.range (algebraMap L E)

namespace Packet
attribute [instance] fieldE charE fgE act fieldL charL alg finite

end Packet

open IntermediateField OAI.NumberTheory.Transcendence.Fields

variable {U : Type} [Field U] [CharZero U]

/-- Given a finitely generated field F and a possibly large field k of constants,
extract a finitely generated k₀ capturing all algebraic dependence over k
among tuples in the compositum F k₀. -/
private lemma capture (F k : IntermediateField ℚ U) (hF : F.FG) :
    ∃ k₀ : IntermediateField ℚ U, k₀.FG ∧ k₀ ≤ k ∧
      ∀ {I : Type} (x : I → U), (∀ i, x i ∈ k₀ ⊔ F) →
        AlgebraicIndependent k₀ x → AlgebraicIndependent k x := by
  let d (K : IntermediateField ℚ U) := dSpan ℚ (K : Set U)
  have hdF : (d F).FG := by
    obtain ⟨s, hs⟩ := hF
    rw [← hs]
    unfold d
    rw [dSpan_adjoin]
    exact Submodule.fg_span (s.finite_toSet.image _)
  -- Enclose dF ∩ dk in dk₀.
  obtain ⟨s, hs⟩ : (d F ⊓ d k).FG := hdF.of_le inf_le_left
  have h : Submodule.span U (s : Set _) ≤ d k := hs.symm ▸ inf_le_right
  obtain ⟨t, ht, hst⟩ := Submodule.subset_span_finite_of_subset_span (Submodule.span_le.mp h)
  obtain ⟨a, ha, hf, he⟩ := t.finite_toSet.exists_subset_finite_image_eq ht
  let k₀ := adjoin ℚ a
  have hk : k₀ ≤ k := adjoin_le_iff.mpr ha
  have h₀ : d F ⊓ d k ≤ d k₀ := by
    rw [← hs]
    unfold d k₀
    rw [dSpan_adjoin, dSpan, he]
    exact Submodule.span_le.mpr hst
  -- The intersection can now be computed exactly.
  have h₁ : d (k₀ ⊔ F) ⊓ d k = d k₀ := by
    rw [show d (k₀ ⊔ F) = d k₀ ⊔ d F from dSpan_sup ..,
      sup_inf_assoc_of_le _ (dSpan_mono hk), sup_eq_left.mpr h₀]
  refine ⟨k₀, fg_adjoin_of_finite hf, hk, fun {I} x hm hx => ?_⟩
  rw [ai_field_iff] at hx ⊢
  have hx' : dSpan ℚ (Set.range x) ≤ d (k₀ ⊔ F) :=
    dSpan_mono (Set.range_subset_iff.mpr hm)
  exact ⟨hx.1, fun _ l r => hx.2 l ((le_inf (l.trans hx') r).trans h₁.le)⟩

private abbrev overQ (k : Subfield U) : IntermediateField ℚ U :=
  k.toIntermediateField fun q =>
    show (q : U) ∈ k from map_ratCast k.subtype q ▸ (q : k).property

variable {R : Type} [Field R] [CharZero R]

private lemma factor (r : R →+* U) {L : Type} [Field L] [CharZero L]
    (f : L →+* U) (hf : ∀ x, f x ∈ Set.range r) :
    ∃ ψ : L →+* R, ∀ x, r (ψ x) = f x := by
  let e := AlgEquiv.ofInjectiveField r.toRatAlgHom
  let g := f.toRatAlgHom.codRestrict r.toRatAlgHom.range hf
  exact ⟨(e.symm.toAlgHom.comp g).toRingHom, fun x =>
    congrArg Subtype.val (e.apply_symm_apply (g x))⟩

variable {G K : Type} [Group G] [MulSemiringAction G U]

private lemma augment (B : Subfield U) (F : Subfield U) [IsInvariantSubfield G F]
    [Algebra.EssFiniteType ℚ F] (hF : F ≤ B)
    (k : IntermediateField ℚ U) (hb : k ≤ overQ B)
    (hk : ∀ x ∈ k, ∀ g : G, g • x = x) :
    ∃ E : Subfield U, Algebra.EssFiniteType ℚ E ∧ IsInvariantSubfield G E ∧
      F ≤ E ∧ E ≤ B ∧
      ∀ {I : Type} (x : I → U), (∀ i, x i ∈ E) →
        AlgebraicIndependent (↥(k ⊓ overQ E)) x → AlgebraicIndependent k x := by
  have fg : (overQ F).FG := essFiniteType_iff.mp (inferInstanceAs (Algebra.EssFiniteType ℚ F))
  obtain ⟨k₀, fg₀, hk₀, h⟩ := capture _ k fg
  let e := k₀ ⊔ overQ F
  have left : k₀ ≤ e := le_sup_left
  have right : overQ F ≤ e := le_sup_right
  refine ⟨e.toSubfield, essFiniteType_iff.mpr (fg_sup fg₀ fg), ⟨?_⟩, right,
    show e ≤ overQ B from sup_le (hk₀.trans hb) hF, fun x hx hx' =>
      h x hx (hx'.mono_base (le_inf hk₀ left))⟩
  intro g x hx
  suffices e ≤ e.comap (MulSemiringAction.toRingHom G U g).toRatAlgHom from this hx
  refine sup_le (fun y hy => ?_) (fun _ hy => right (IsInvariantSubfield.smul_mem g hy))
  change g • y ∈ e
  rw [hk y (hk₀ hy)]
  exact left hy

variable [Finite G] [Field K] [CharZero K] [Algebra.EssFiniteType ℚ K]

/-- Package up conjugate subfields in the ambient G-field U,
with invariant field R. Here B is a bounding field,
k a field of constants, and u a marked element.

Find a finitely generated G-stable E inside both U and B,
containing u and the conjugate fields, and such that on its
invariant field L the algebraic dependence over k can already
be seen over k ∩ L.
-/
public lemma exists_packet
    (r : R →+* U) (hr : ∀ x, (∀ g : G, g • x = x) ↔ x ∈ Set.range r)
    (θ : G → K →+* U) (hθ : ∀ g h x, g • θ h x = θ (g * h) x)
    (B : Subfield U) (hb : ∀ g x, θ g x ∈ B)
    (k : Subfield R) (hk : ∀ x ∈ k, r x ∈ B)
    (u : R) (hu : r u ∈ B) :
    ∃ (W : Packet G K) (φ : W.E →+* U) (ψ : W.L →+* R),
      (∀ x, φ x ∈ B) ∧
      (∀ (g : G) x, φ (g • x) = g • φ x) ∧
      (∀ g x, φ (W.θ g x) = θ g x) ∧
      (∀ x, r (ψ x) = φ (algebraMap W.L W.E x)) ∧
      u ∈ Set.range ψ ∧
      ∀ {I : Type} (x : I → W.L), AlgebraicIndependent (k.comap ψ) x →
        AlgebraicIndependent k (ψ ∘ x) := by
  -- Find E by the stable-field lemma followed by the augmentation.
  obtain ⟨F, _, _, hθF, huF, hFB⟩ :=
    OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.stable θ hθ (r u) ((hr _).mpr ⟨_, rfl⟩) B hb hu
  let kU := (overQ k).map r.toRatAlgHom
  have hkU : kU ≤ overQ B := map_le_iff_le_comap.mpr hk
  have hfix : ∀ x ∈ kU, ∀ g : G, g • x = x := by
    rintro _ ⟨y, _, rfl⟩
    exact (hr _).mpr ⟨y, rfl⟩
  obtain ⟨E, _, _, hFE, hEB, hai⟩ := augment B F hFB kU hkU hfix

  -- Realize L inside R.
  let L := FixedPoints.subfield G (↥E)
  let f := E.subtype.comp L.subtype
  obtain ⟨ψ, hψ⟩ := factor r f fun x =>
    (hr _).mp (fun g => congrArg Subtype.val (x.property g))
  have lift {z : R} (hz : r z ∈ E) : z ∈ Set.range ψ := by
    let y : L := ⟨⟨_, hz⟩, fun g => Subtype.ext ((hr _).mpr ⟨_, rfl⟩ g)⟩
    exact ⟨y, r.injective (hψ y)⟩
  let W : Packet G K := {
    E := E
    θ g := (θ g).codRestrict E (fun x => hFE (hθF g x))
    smul_θ g h x := Subtype.ext (hθ g h x)
    L := L
    fixed x := ⟨fun hx => ⟨⟨x, hx⟩, rfl⟩, by rintro ⟨y, rfl⟩; exact y.property⟩
  }
  refine ⟨W, E.subtype, ψ, fun x => hEB x.property, fun _ _ => rfl, fun _ _ => rfl,
    hψ, lift (hFE huF), ?_⟩

  -- Algebraic independence.
  intro I x hx
  let ι := (r.comp ψ).toRatAlgHom
  change AlgebraicIndependent (overQ (k.comap ψ)) x at hx
  change AlgebraicIndependent (overQ k) _
  apply (ai_map_iff r.toRatAlgHom).mp
  have mem (y : L) : ι y ∈ E := by
    show r (ψ y) ∈ E
    rw [hψ]
    exact y.val.property
  refine hai (ι ∘ x) (fun i => mem (x i)) (((ai_map_iff ι).mpr hx).mono_base ?_)
  rintro _ ⟨⟨z, hz, rfl⟩, hE⟩
  obtain ⟨y, rfl⟩ := lift hE
  exact ⟨y, hz, rfl⟩

end OAI.NumberTheory.EffectiveVojta.Transfer
