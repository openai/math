module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CrystallineCohomology.MilnorAffine
/-!
# Milnor square: local existence
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Milnor

open RingHom Ideal.Quotient
open Ideal.Quotient renaming mk → qmk

variable {R A B T T' : Type u} [CommRing R] [CommRing A] [CommRing B]
  [CommRing T] [CommRing T'] {X : Scheme.{u}}
  {f : R →+* A} {g : R →+* B} {x : X.pt A} {y : X.pt B}

private lemma follows {P : PrimeSpectrum R} (hf : Function.Surjective f)
    (hp : ker f ≤ P.asIdeal) :
    ∃ i : A →+* R ⧸ P.asIdeal, i.comp f = qmk _ :=
  ⟨f.liftOfSurjective hf ⟨qmk _,fun _ h => eq_zero_iff_mem.mpr (hp h)⟩,
    RingHom.ext fun _ => by rw [comp_apply,liftOfSurjective_comp_apply]⟩

private lemma image_of_factor
    {P : PrimeSpectrum R} {i : A →+* R ⧸ P.asIdeal} (hi : i.comp f = qmk _)
    (hg : Function.Surjective g) (e : Agree f x g y)
    (b : PrimeSpectrum B) (hb : Sp.map g b = P) :
    y.hom b = (x.map i).hom (⟨⊥, inferInstance⟩ : PrimeSpectrum (R ⧸ P.asIdeal)) := by
  obtain ⟨j,hj⟩ := follows (P := P) hg (by
    intro r hr
    rw [← hb]
    change g r ∈ b.asIdeal
    rw [mem_ker.mp hr]
    exact b.asIdeal.zero_mem)
  rw [e i j (by rw [hi,hj])]
  change y.hom b = y.hom (Sp.map j _)
  apply congrArg
  apply PrimeSpectrum.comap_injective_of_surjective g hg
  let point : Sp (R ⧸ P.asIdeal) := ⟨⊥, inferInstance⟩
  change Sp.map g b = (Sp.map j ≫ Sp.map g) point
  rw [hb, ← Sp.map_comp, hj]
  apply PrimeSpectrum.ext
  symm
  change Ideal.comap (qmk _) ⊥ = _
  exact Ideal.ext fun _ => eq_zero_iff_mem

lemma glue_near
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (h : ker f ⊓ ker g = ⊥)
    (e : Agree f x g y) (P : PrimeSpectrum R) :
    ∃ a : R, a ∉ P.asIdeal ∧ ∃ z,
      Glue f x g y (algebraMap R (Localization.Away a)) z := by
  obtain ⟨p,hx,hy⟩ : ∃ p : X, (∀ a, Sp.map f a = P → x.hom a = p) ∧
      (∀ b, Sp.map g b = P → y.hom b = p) := by
    rcases P.isPrime.inf_le.mp (h.le.trans bot_le) with ha | hb
    · obtain ⟨i,hi⟩ := follows hf ha
      exact ⟨_, image_of_factor hi hf (Agree.self hf x), image_of_factor hi hg e⟩
    · obtain ⟨j,hj⟩ := follows hg hb
      exact ⟨_, image_of_factor hj hf e.symm, image_of_factor hj hg (Agree.self hg y)⟩
  obtain ⟨U,aff,hp,-⟩ := exists_isAffineOpen_mem_and_subset
    (show p ∈ (⊤ : X.Opens) from trivial)
  let S : Set (PrimeSpectrum R) := (Sp.map f '' (x.hom ⁻¹' U)ᶜ ∪
    Sp.map g '' (y.hom ⁻¹' U)ᶜ)ᶜ
  have openS : IsOpen S :=
    (((PrimeSpectrum.isClosedEmbedding_comap_of_surjective A f hf).isClosedMap _
      (U.isOpen.preimage x.hom.continuous).isClosed_compl).union
      ((PrimeSpectrum.isClosedEmbedding_comap_of_surjective B g hg).isClosedMap _
        (U.isOpen.preimage y.hom.continuous).isClosed_compl)).isOpen_compl
  have ps : P ∈ S := by
    rintro (⟨a,ha,ea⟩|⟨b,hb,eb⟩)
    · exact ha (show x.hom a ∈ U by rw [hx a ea]; exact hp)
    · exact hb (show y.hom b ∈ U by rw [hy b eb]; exact hp)
  obtain ⟨_, ⟨a,rfl⟩, ha, sub⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open ps openS
  beta_reduce at sub
  rw [← PrimeSpectrum.localization_away_comap_range (Localization.Away a)] at sub
  refine ⟨a, ha, glue_in hf hg _ ?_ e U aff ?_ ?_⟩
  · rw [← IsLocalization.map_inf (Submonoid.powers a), h, Ideal.map_bot]
  · exact fun q hq => of_not_not fun hn => sub hq (Or.inl ⟨q,hn,rfl⟩)
  · exact fun q hq => of_not_not fun hn => sub hq (Or.inr ⟨q,hn,rfl⟩)

end AlgebraicGeometry.Scheme.Milnor
