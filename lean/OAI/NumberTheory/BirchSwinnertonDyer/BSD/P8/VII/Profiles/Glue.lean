module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Profiles.Locus

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P8.VII.Profiles

open BSD.Common CategoryTheory AlgebraicGeometry

variable {R : Type} [CommRing R] {P : Profile R} {X Y Z : Sch R}


variable [IsDomain R] [IsNoetherianRing R] [UniqueFactorizationMonoid R] [CharZero R]
variable {S : Type} [CommRing S] {a : R →+* S}

namespace Chart

variable (c d e : Chart P)

def Related (x : c.X.pt a) (y : d.X.pt a) : Prop :=
  ∃ z : (c.mark.locus d).obj.pt a,
    (c.mark.locus d).ι.app a z = x ∧ (c.mark.transition d).app a z = y

theorem sweep [Smooth X.scheme.hom] (i : X ⟶ c.X) (j : X ⟶ d.X)
    (h : ∀ (s : Spark R) (x : X.pt s.ι),
      d.mark.app s (j.app _ x) = c.mark.app s (i.app _ x))
    (x : X.pt a) : c.Related d (i.app _ x) (j.app _ x) := by
  obtain ⟨k, rfl, rfl⟩ := c.mark.factors d i j h
  exact ⟨k.app _ x, rfl, rfl⟩

theorem refl (x : c.X.pt a) : c.Related c x x :=
  c.sweep c (𝟙 _) (𝟙 _) (fun _ _ => rfl) x

theorem symm (x : c.X.pt a) (y : d.X.pt a) (h : c.Related d x y) : d.Related c y x := by
  have := smooth_open (c.mark.locus d).ι
  obtain ⟨z, rfl, rfl⟩ := h
  exact d.sweep c _ _ (fun _ _ => (c.mark.transition_spec d ..).symm) z

theorem unique (x : c.X.pt a) (y z : d.X.pt a)
    (hy : c.Related d x y) (hz : c.Related d x z) : y = z := by
  obtain ⟨w, rfl, rfl⟩ := hy
  obtain ⟨w', h, rfl⟩ := hz
  have : w' = w := Subtype.ext h
  subst w'
  rfl

theorem trans (x : c.X.pt a) (y : d.X.pt a) (z : e.X.pt a)
    (h : c.Related d x y) (h' : d.Related e y z) :
    c.Related e x z := by
  obtain ⟨⟨p, hx⟩, rfl, rfl⟩ := c.symm d x y h
  obtain ⟨⟨q, hz⟩, he, rfl⟩ := h'
  change q = p at he; subst q
  let U := d.mark.locus c ⊓ d.mark.locus e
  have := smooth_open U.ι
  let i : U.obj ⟶ _ := Sch.OpenSub.inclusion inf_le_left
  let j : U.obj ⟶ _ := Sch.OpenSub.inclusion inf_le_right
  exact c.sweep e (i ≫ d.mark.transition c) (j ≫ d.mark.transition e)
    (fun s x => (d.mark.transition_spec e s (j.app _ x)).trans
      (d.mark.transition_spec c s (i.app _ x)).symm)
    ⟨_, (Sch.OpenSub.contains_inf ..).mpr ⟨hx, hz⟩⟩

theorem geometric (s : Spark R) (x : c.X.pt s.ι) (y : d.X.pt s.ι) :
    c.Related d x y ↔ c.mark.app s x = d.mark.app s y := by
  constructor
  · rintro ⟨z, rfl, rfl⟩
    exact (c.mark.transition_spec d ..).symm
  · intro h
    have hz := (c.mark.locus_iff d s x).mpr ⟨_, h.symm⟩
    exact ⟨⟨x, hz⟩, rfl, d.injective s ((c.mark.transition_spec d ..).trans h)⟩

end Chart

variable {I : Type} (c : I → Chart P)

def atlas : Sch.AtlasRel (fun i => (c i).X) where
  rel := Chart.Related _ _
  same := ⟨fun h => Chart.unique _ _ _ _ _ (Chart.refl ..) h, by rintro rfl; apply Chart.refl⟩
  symm := Chart.symm _ _ _ _
  trans := Chart.trans _ _ _ _ _ _
  map := by
    rintro i j S T _ _ a b _ _ ⟨z, rfl, rfl⟩ f h
    exact ⟨_, Sch.NatHom.naturality _ f h z, Sch.NatHom.naturality _ f h z⟩
  domain := by
    intro i j
    let U := (c i).mark.locus (c j)
    refine ⟨U.opens, fun x => Iff.trans ?_ (U.contains_iff x)⟩
    constructor
    · rintro ⟨_, z, rfl, rfl⟩
      exact z.property
    · exact fun h => ⟨_, ⟨x,h⟩, rfl, rfl⟩

/-- Candidate underlying scheme from gluing. -/
structure Candidate (P : Profile R) where
  X : Sch R
  mark : Mark P X
  bijective (s : Spark R) : Function.Bijective (mark.app s)
  I : Type
  [finite : Finite I]
  c : I → Chart P
  incl (i : I) : (c i).X ⟶ X
  cover : Sch.IsCover incl
  realizes (i : I) : Realizes (c i).mark mark (incl i)

attribute [instance] Candidate.finite

theorem exists_candidate (h : HasCharts P) : Nonempty (Candidate P) := by
  obtain ⟨I, _, c, hc⟩ := h
  obtain ⟨X, u, hu, rel⟩ := (atlas c).exists_glue
  have ge (s : Spark R) (i j : I) (x : (c i).X.pt s.ι) (y : (c j).X.pt s.ι) :
      (u i).app _ x = (u j).app _ y ↔ (c i).mark.app s x = (c j).mark.app s y :=
    rel.symm.trans (Chart.geometric ..)
  have (s : Spark R) (x : X.pt s.ι) :
      ∃ z, ∀ i y, (u i).app _ y = x → z = (c i).mark.app s y := by
    obtain ⟨i, y, rfl⟩ := hu.exists_lift x
    exact ⟨_, fun j w h => (ge s ..).mp h.symm⟩
  choose e he using this
  have e_u (s : Spark R) (i : I) (y : (c i).X.pt s.ι) :
      e s ((u i).app _ y) = (c i).mark.app s y := he _ _ _ _ rfl
  have bij (s : Spark R) : Function.Bijective (e s) := by
    constructor
    · intro x y h
      obtain ⟨i, x, rfl⟩ := hu.exists_lift x
      obtain ⟨j, y, rfl⟩ := hu.exists_lift y
      rwa [ge, ← e_u, ← e_u]
    · intro z
      obtain ⟨i, y, rfl⟩ := hc s z
      exact ⟨_, e_u s i y⟩
  refine ⟨X, ⟨e, ?_, ?_⟩, bij, I, c, u, hu, fun i s y => e_u s i y⟩
  · intro s t f hf x
    obtain ⟨i, y, rfl⟩ := hu.exists_lift x
    rw [← (u i).naturality, e_u, e_u, Mark.natural]
  · intro b x
    obtain ⟨i, y, rfl⟩ := hu.exists_lift x
    rw [← (u i).naturality, ← (u i).naturality, e_u, e_u, Mark.specialize]

end BSD.P8.VII.Profiles

namespace BSD.P8.VII.Profiles.Candidate

open BSD.Common CategoryTheory AlgebraicGeometry

variable {R : Type} [CommRing R] {P : Profile R} (d : Candidate P)

instance (i : d.I) : IsOpenImmersion (d.incl i).scheme.left :=
  d.cover.openImmersion i

instance : Smooth d.X.scheme.hom := by
  apply (IsZariskiLocalAtSource.iff_of_openCover (P := @Smooth) d.cover.cover).mpr
  intro i
  change Smooth ((d.incl i).scheme.left ≫ _)
  rw [Over.w]
  infer_instance

instance : CompactSpace d.X.scheme.left := by
  have : Finite d.cover.cover.I₀ := show Finite d.I from inferInstance
  have (i : d.cover.cover.I₀) : CompactSpace (d.cover.cover.X i) := by
    have := (d.c i).aff.scheme
    change CompactSpace (d.c i).X.scheme.left
    infer_instance
  exact Scheme.OpenCover.compactSpace d.cover.cover

theorem covers (s : Spark R) (z : P.pt s) :
    ∃ i, z ∈ Set.range ((d.c i).mark.app s) := by
  obtain ⟨x, rfl⟩ := (d.bijective s).surjective z
  obtain ⟨i, y, rfl⟩ := d.cover.exists_lift x
  exact ⟨i, y, (d.realizes i s y).symm⟩

end BSD.P8.VII.Profiles.Candidate

end OAI.NumberTheory.BirchSwinnertonDyer
