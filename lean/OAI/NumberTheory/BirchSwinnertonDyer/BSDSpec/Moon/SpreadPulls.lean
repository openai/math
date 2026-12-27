module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.MoonPulls
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-!
# API for Pulls and SamePull
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Limits

namespace BSDSpec.Moon

section

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

/-- Map on spectra. -/
abbrev spm (f : R →+* S) := Spec.map (CommRingCat.ofHom f)

lemma spm_comp (f : R →+* S) (g : S →+* T) : spm (g.comp f) = spm g ≫ spm f :=
  Spec.map_comp (CommRingCat.ofHom f) (CommRingCat.ofHom g)

lemma spm_id : spm (RingHom.id R) = 𝟙 _ :=
  Spec.map_id (.of R)

end

variable {X X' Y Z S T U V W : Scheme.{0}} {f : X ⟶ S} {g : Y ⟶ T} {h : Z ⟶ U}

namespace Pulls

variable {η : S ⟶ T} {ζ : T ⟶ U}

lemma id (f : X ⟶ S) : Pulls f (𝟙 _) f :=
  ⟨_, .id_horiz f⟩

lemma pb (f : X ⟶ S) (a : U ⟶ S) : Pulls (pullback.snd f a) a f :=
  ⟨_, .of_hasPullback f a⟩

lemma comp (p : Pulls f η g) (q : Pulls g ζ h) : Pulls f (η ≫ ζ) h := by
  obtain ⟨_, p⟩ := p
  obtain ⟨_, q⟩ := q
  exact ⟨_, p.paste_horiz q⟩

lemma of_comp (p : Pulls f (η ≫ ζ) h) (q : Pulls g ζ h) : Pulls f η g := by
  obtain ⟨i, p⟩ := p
  obtain ⟨_, q⟩ := q
  have w : i ≫ h = (f ≫ η) ≫ ζ := p.w.trans (Category.assoc ..).symm
  exact ⟨_, .of_right (by simpa using p) (q.lift_snd _ _ w) q⟩

lemma iso {f' : X' ⟶ S} (p : Pulls f η g) (p' : Pulls f' η g) :
    ∃ e : X ≅ X', e.hom ≫ f' = f := by
  obtain ⟨_, p⟩ := p
  obtain ⟨_, p'⟩ := p'
  exact ⟨_, p.isoIsPullback_hom_snd _ _ p'⟩

lemma of_iso {f' : X' ⟶ S} (p : Pulls f η g) (e : X' ≅ X) (h : e.hom ≫ f = f') :
    Pulls f' η g := by
  rw [← Category.id_comp η]
  exact (show Pulls f' (𝟙 _) f from
    ⟨_, .of_horiz_isIso ⟨h.trans (Category.comp_id _).symm⟩⟩).comp p

lemma prop (p : Pulls f η g) (P : MorphismProperty Scheme.{0}) [P.IsStableUnderBaseChange]
    (h : P g) : P f := by
  obtain ⟨_, p⟩ := p
  exact MorphismProperty.of_isPullback p h

lemma proper (p : Pulls f η g) [IsProper g] : IsProper f :=
  p.prop @IsProper inferInstance

lemma smooth (p : Pulls f η g) [Smooth g] : Smooth f :=
  p.prop @Smooth inferInstance

end Pulls

namespace SamePull

variable {a : V ⟶ S} {b : V ⟶ T}

lemma symm (s : SamePull f a g b) : SamePull g b f a := by
  obtain ⟨_, _, p, q⟩ := s
  exact ⟨_, _, q, p⟩

lemma refl (f : X ⟶ S) (a : V ⟶ S) : SamePull f a f a :=
  ⟨_, _, .pb .., .pb ..⟩

lemma pulls {m : W ⟶ V} (s : SamePull f a g b) (p : Pulls m a f) : Pulls m b g := by
  obtain ⟨_, _, q, r⟩ := s
  obtain ⟨e, h⟩ := p.iso q
  exact r.of_iso e h

lemma trans {c : V ⟶ U} (s : SamePull f a g b) (t : SamePull g b h c) :
    SamePull f a h c := by
  obtain ⟨_, _, p, q⟩ := s
  exact ⟨_, _, p, t.pulls q⟩

lemma pre (s : SamePull f a g b) (i : W ⟶ V) :
    SamePull f (i ≫ a) g (i ≫ b) := by
  obtain ⟨_, _, p, q⟩ := s
  exact ⟨_, _, (Pulls.pb _ _).comp p, (Pulls.pb _ _).comp q⟩

lemma post {ζ : T ⟶ U} (s : SamePull f a g b) (q : Pulls g ζ h) :
    SamePull f a h (b ≫ ζ) := by
  obtain ⟨_, _, p, r⟩ := s
  exact ⟨_, _, p, r.comp q⟩

lemma of_post {ζ : T ⟶ U} (s : SamePull f a h (b ≫ ζ)) (q : Pulls g ζ h) :
    SamePull f a g b := by
  obtain ⟨_, _, p, r⟩ := s
  exact ⟨_, _, p, r.of_comp q⟩

lemma iff_pulls {h : W ⟶ V} (p : Pulls h a f) : SamePull f a g b ↔ Pulls h b g :=
  ⟨fun s => s.pulls p, fun r => ⟨_, _, p, r⟩⟩

lemma iff_iso {x : X' ⟶ V} {y : W ⟶ V} (p : Pulls x a f) (q : Pulls y b g) :
    SamePull f a g b ↔ ∃ e : X' ≅ W, e.hom ≫ y = x := by
  rw [iff_pulls p]
  exact ⟨fun r => r.iso q, by rintro ⟨e, h⟩; exact q.of_iso e h⟩

lemma id_iff {a : S ⟶ T} : SamePull f (𝟙 _) g a ↔ Pulls f a g :=
  iff_pulls (.id f)

end SamePull

end BSDSpec.Moon

end OAI.NumberTheory.BirchSwinnertonDyer
