module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Affine
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Data.Rat.Encodable

/-!
# Countability up to isomorphism

Over ℚ, schemes of finite type fall into countably many isomorphism
classes; and morphisms between any two also form a countable set.
(Using universes as in our definitions of finite type group schemes.)

To see the statement on schemes:

* There are countably many affine presentations; morphisms among
  these are countable (elementary algebra).
* Each scheme X is a coequalizer R ⇉ U → X with R,U affine.
  Indeed take U an affine flat cover (from a finite affine cover);
  this is an effective epi. Similarly present the kernel pair of U→X
  by an affine cover R. This gives the coequalizer statement. Thus
  countably many X up to isomorphism.
* For homs, fix U→X, V→Y as above. Given X→Y, take an affine cover W
  of U ×_Y V. The maps W→U, W→V determine our morphism.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Limits

namespace BSD.Common

universe u

namespace CountFT

/-- Schemes of finite type over ℚ. -/
@[expose] public def FiniteTypeQ (X : Scheme.{0}) : Prop :=
  ∃ f : X ⟶ Spec (.of ℚ), LocallyOfFiniteType f ∧ QuasiCompact f

variable {X Y : Scheme.{0}}

private abbrev Poly (n : ℕ) := MvPolynomial (Fin n) ℚ

local instance (n : ℕ) : Countable (Poly n) :=
  AddMonoidAlgebra.coeffEquiv.injective.countable

private abbrev Palette := Σ n : ℕ, Ideal (Poly n)

local instance (n : ℕ) : Countable (Ideal (Poly n)) := by
  apply Function.Surjective.countable
    (f := fun s : Finset (Poly n) ↦ Ideal.span (s : Set _))
  intro I
  exact IsNoetherian.noetherian I

private abbrev RingOf (i : Palette) := Poly i.1 ⧸ i.2

local instance (i : Palette) : Countable (RingOf i) :=
  Ideal.Quotient.mk_surjective.countable

private noncomputable def tile (i : Palette) : Scheme := Spec (.of (RingOf i))

local instance (i j : Palette) : Countable (tile i ⟶ tile j) := by
  have : Countable (RingOf j →+* RingOf i) := by
    apply Function.Injective.countable
      (f := fun u : RingOf j →+* RingOf i ↦
        fun k ↦ u (Ideal.Quotient.mk _ (MvPolynomial.X k)))
    intro u v h
    apply Ideal.Quotient.ringHom_ext
    apply MvPolynomial.ringHom_ext _ (congrFun h)
    intro q
    have e : (u.comp (Ideal.Quotient.mk _)).comp MvPolynomial.C =
        (v.comp (Ideal.Quotient.mk _)).comp MvPolynomial.C :=
      Subsingleton.elim _ _
    exact DFunLike.congr_fun e q
  apply Function.Surjective.countable (f := spMap)
  exact fun f ↦ ⟨_,spMap_spPreimage f⟩

private theorem tile_iso {R : Type} [CommRing R] (f : Spec (.of R) ⟶ Spec (.of ℚ))
    [LocallyOfFiniteType f] :
    ∃ i, Nonempty (tile i ≅ Spec (.of R)) := by
  let := (spPreimage f).toAlgebra
  have hr : Algebra.FiniteType ℚ R := by
    have : LocallyOfFiniteType (spMap (spPreimage f)) := by
      rw [spMap_spPreimage]
      infer_instance
    rw [spMap, HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)] at this
    exact this
  obtain ⟨n,p,hp⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp hr
  let e := RingHom.quotientKerEquivOfSurjective (f := p.toRingHom) hp
  exact ⟨⟨n,_⟩, ⟨Scheme.Spec.mapIso e.symm.toCommRingCatIso.op⟩⟩

private theorem tile_cover (h : FiniteTypeQ X) :
    ∃ i, ∃ p : tile i ⟶ X, LocallyOfFiniteType p ∧ QuasiCompact p ∧ Flat p ∧ Surjective p := by
  obtain ⟨f,hf,qf⟩ := h
  have := (quasiCompact_iff_compactSpace f).mp qf
  have := LocallyOfFiniteType.isLocallyNoetherian f
  let c := X.affineCover.finiteSubcover
  let U := ∐ c.X
  let u : U ⟶ X := Sigma.desc c.f
  have : LocallyOfFiniteType u :=
    IsZariskiLocalAtSource.sigmaDesc (fun i ↦ inferInstance)
  have : QuasiCompact u := (quasiCompact_iff_compactSpace u).mpr inferInstance
  obtain ⟨i,⟨e⟩⟩ := tile_iso (U.isoSpec.inv ≫ u ≫ f)
  exact ⟨i, e.hom ≫ U.isoSpec.inv ≫ u, inferInstance, inferInstance, inferInstance, inferInstance⟩

private lemma pre (h : FiniteTypeQ X) (p : Y ⟶ X) [LocallyOfFiniteType p] [QuasiCompact p] :
    FiniteTypeQ Y := by
  obtain ⟨f,hf,qf⟩ := h
  exact ⟨p ≫ f, inferInstance, inferInstance⟩

private abbrev Code := Σ i : Palette, Σ j : Palette, (tile j ⟶ tile i) × (tile j ⟶ tile i)

private def Presents (d : Code) (X : Scheme.{0}) : Prop :=
  ∃ p : tile d.1 ⟶ X,
    Epi p ∧ d.2.2.1 ≫ p = d.2.2.2 ≫ p ∧
      ∀ (Y : Scheme.{0}) (q : tile d.1 ⟶ Y),
        d.2.2.1 ≫ q = d.2.2.2 ≫ q → ∃ u : X ⟶ Y, p ≫ u = q

private lemma presents (h : FiniteTypeQ X) : ∃ d, Presents d X := by
  obtain ⟨i,p,hp,qp,fp,sp⟩ := tile_cover h
  obtain ⟨j,r,hr,qr,fr,sr⟩ := tile_cover (pre (pre h p) (pullback.fst p p))
  refine ⟨⟨i,j,r ≫ pullback.fst p p,r ≫ pullback.snd p p⟩,p,(inferInstanceAs (Epi p)),
    by simp [pullback.condition],?_⟩
  dsimp only
  intro Y q hq
  rw [Category.assoc, Category.assoc, cancel_epi] at hq
  refine ⟨_, EffectiveEpi.fac p q ?_⟩
  intro Z f g he
  simpa only [pullback.lift_fst_assoc,pullback.lift_snd_assoc] using
    congrArg (pullback.lift f g he ≫ ·) hq

private lemma Presents.iso {d : Code} (h : Presents d X) (k : Presents d Y) :
    Nonempty (X ≅ Y) := by
  obtain ⟨p,hp,ep,dp⟩ := h
  obtain ⟨q,hq,eq,dq⟩ := k
  obtain ⟨f,hf⟩ := dp _ q eq
  obtain ⟨g,hg⟩ := dq _ p ep
  exact ⟨⟨f,g,by rw [← cancel_epi p, ← Category.assoc,hf,hg,Category.comp_id],
    by rw [← cancel_epi q, ← Category.assoc,hg,hf,Category.comp_id]⟩⟩

public lemma by_code {A B : Type*} [Countable B] (c : A → B) {R : A → A → Prop}
    (h : ∀ a b, c a = c b → R a b) :
    ∃ S : Set A, S.Countable ∧ ∀ a, ∃ b ∈ S, R a b := by
  choose r hr using fun b : Set.range c ↦ b.property
  exact ⟨Set.range r, Set.countable_range _, fun a ↦
    ⟨r ⟨c a,_⟩, ⟨_,rfl⟩, h _ _ (hr ⟨c a,a,rfl⟩).symm⟩⟩

/-- Up to isomorphism any family of finite-type ℚ-schemes is countable. -/
public theorem countable_schemes {A : Type*} (X : A → Scheme.{0})
    (h : ∀ a, FiniteTypeQ (X a)) :
    ∃ S : Set A, S.Countable ∧ ∀ a, ∃ b ∈ S, Nonempty (X a ≅ X b) := by
  choose d hd using fun a ↦ presents (h a)
  exact by_code d fun a b e ↦ (hd a).iso (e.symm ▸ hd b)

/-- Hom between any two such schemes is also countable. -/
public theorem countable_hom (hX : FiniteTypeQ X) (hY : FiniteTypeQ Y) :
    Countable (X ⟶ Y) := by
  obtain ⟨i,p,hp,qp,fp,sp⟩ := tile_cover hX
  obtain ⟨j,q,hq,qq,fq,sq⟩ := tile_cover hY
  let B := Σ k : Palette, (tile k ⟶ tile i) × (tile k ⟶ tile j)
  have H (f : X ⟶ Y) :
      ∃ b : B, Epi b.2.1 ∧ b.2.1 ≫ p ≫ f = b.2.2 ≫ q := by
    obtain ⟨k,r,hr,qr,fr,sr⟩ :=
      tile_cover (pre (pre hX p) (pullback.fst (p ≫ f) q))
    use ⟨k, r ≫ pullback.fst (p ≫ f) q, r ≫ pullback.snd (p ≫ f) q⟩
    dsimp only
    exact ⟨inferInstance, by rw [Category.assoc, Category.assoc, pullback.condition]⟩
  choose c hc using H
  apply Function.Injective.countable (f := c)
  intro f g he
  obtain ⟨e,hf⟩ := hc f
  rw [← cancel_epi p, ← cancel_epi (c f).2.1,hf,he,(hc g).2]

end CountFT
end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
