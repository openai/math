module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Profiles.Local
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.Atlas

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Profiles

open BSD.Common CategoryTheory AlgebraicGeometry

variable {R : Type} [CommRing R] {P : Profile R} {X Y Z : Sch R}

theorem cover (Q : ∀ W : Sch R, (W ⟶ X) → Prop)
    (h : ∀ (s : Spark R) (x : X.pt s.ι), ∃ (W : Sch R) (i : W ⟶ X),
      IsOpenImmersion i.scheme.left ∧ x ∈ Set.range (i.app s.ι) ∧ Q W i) :
    ∃ (I : Type) (W : I → Sch R) (i : ∀ k, W k ⟶ X), Sch.IsCover i ∧ ∀ k, Q _ (i k) := by
  have hp (p : X.scheme.left) : ∃ (W : Sch R) (i : W ⟶ X),
      IsOpenImmersion i.scheme.left ∧ p ∈ Set.range i.scheme.left ∧ Q W i := by
    obtain ⟨s, x, rfl⟩ := exists_spark p
    obtain ⟨W, i, hi, hx, hq⟩ := h s x
    exact ⟨W, i, hi, (i.range_app_local _).mp hx, hq⟩
  choose W i hi hp hq using hp
  exact ⟨_, W, i, ⟨hi, fun p => ⟨p, hp _⟩⟩, hq⟩

variable [IsDomain R] [IsNoetherianRing R] [UniqueFactorizationMonoid R]
variable [Smooth X.scheme.hom]

theorem hom_ext [IsSeparated Y.scheme.hom] {u v : X ⟶ Y}
    (h : ∀ (s : Spark R) (x : X.pt s.ι), u.app s.ι x = v.app s.ι x) :
    u = v := by
  obtain ⟨I, W, i, hi, hw⟩ := cover (X := X)
    (fun W _ => AlgebraicGeometry.IsIntegral W.scheme.left) fun s x => by
      obtain ⟨W, i, ho, hw, hx⟩ := exists_open_integral x
      exact ⟨W, i, ho, hx, hw⟩
  refine hi.hom_ext fun k => Sch.hom_ext_eta ?_
  let j := algebraMap (W k).ff (AlgebraicClosure (W k).ff)
  change u.app _ _ = v.app _ _
  apply Y.map_injective_sep j.injective rfl
  rw [← u.naturality, ← v.naturality]
  exact h (Spark.closure (algebraMap R _)) _

theorem realizes_local [IsSeparated Y.scheme.hom]
    (m : Mark P X) (n : Mark P Y) (inj : ∀ s, Function.Injective (n.app s))
    (h : ∀ (s : Spark R) (x : X.pt s.ι),
      ∃ (W : Sch R) (i : W ⟶ X), IsOpenImmersion i.scheme.left ∧
        x ∈ Set.range (i.app s.ι) ∧ ∃ u, Realizes (m.pull i) n u) :
    ∃ u, Realizes m n u := by
  obtain ⟨I, W, i, hi, hw⟩ := cover (fun _ i => ∃ u, Realizes (m.pull i) n u) h
  choose u hu using hw
  have := hi.openImmersion
  obtain ⟨v, hv⟩ := hi.exists_glue u (by
    intro k l S _ a x y e
    have := smooth_open (i k)
    have := MorphismProperty.of_isPullback (P := @IsOpenImmersion)
      (Sch.fiberSquare (i k) (i l)).scheme.flip (hi.openImmersion l)
    have := smooth_open (Sch.fiberFst (i k) (i l))
    have w : Sch.fiberFst (i k) (i l) ≫ u k = Sch.fiberSnd _ _ ≫ u l := by
      apply hom_ext
      intro s z
      apply inj s
      exact (hu k s z.val.1).trans ((congrArg (m.app s) z.property).trans
        (hu l s z.val.2).symm)
    exact congrArg (fun f => f.app a ⟨(x,y), e⟩) w)
  refine ⟨v, fun s x => ?_⟩
  obtain ⟨k, y, rfl⟩ := hi.exists_lift x
  change n.app s ((i k ≫ v).app s.ι y) = _
  rw [hv]
  exact hu k s y

variable [CharZero R]

namespace Mark

variable (m : Mark P X) (c : Chart P)

def locusSet : Set X.scheme.left :=
  {p | ∃ (s : Spark R) (x : X.pt s.ι),
    X.support x = p ∧ m.app s x ∈ Set.range (c.mark.app s)}

theorem locus_open : IsOpen (m.locusSet c) := by
  rw [isOpen_iff_forall_mem_open]
  rintro _ ⟨s, x, rfl, hx⟩
  obtain ⟨W, i, ho, hr, u, hu⟩ := local_realization m c x hx
  refine ⟨_, ?_, i.scheme.left.opensRange.isOpen, (i.range_app_local x).mp hr⟩
  rintro _ ⟨p, rfl⟩
  obtain ⟨t, w, rfl⟩ := exists_spark p
  exact ⟨t, i.app _ w, Sch.support_app i w, _, hu t w⟩

def locus : X.OpenSub := .ofOpens ⟨_, m.locus_open c⟩

theorem locus_iff (s : Spark R) (x : X.pt s.ι) :
    (m.locus c).contains x ↔ m.app s x ∈ Set.range (c.mark.app s) := by
  rw [Sch.OpenSub.contains_local, locus, Sch.OpenSub.opens_ofOpens]
  refine ⟨?_, fun h => ⟨s, x, rfl, h⟩⟩
  rintro ⟨t, y, e, h⟩
  exact (transfer_range m c e).mp h

theorem exists_transition : ∃ u, Realizes (m.pull (m.locus c).ι) c.mark u := by
  have := smooth_open (m.locus c).ι
  have := (show c.X.Aff from inferInstance).scheme
  apply realizes_local _ _ c.injective
  intro s x
  apply local_realization _ c
  exact (m.locus_iff c s _).mp x.property

/-- Transition into a chart on the corresponding open. -/
def transition : (m.locus c).obj ⟶ c.X := (m.exists_transition c).choose

theorem transition_spec (s : Spark R) (x : (m.locus c).obj.pt s.ι) :
    c.mark.app s ((m.transition c).app _ x) = m.app s x.val :=
  (m.exists_transition c).choose_spec s x

theorem factors [Smooth Y.scheme.hom] (i : Y ⟶ X) (j : Y ⟶ c.X)
    (h : Realizes (m.pull i) c.mark j) :
    ∃ k, k ≫ (m.locus c).ι = i ∧ k ≫ m.transition c = j := by
  have e {S : Type} [CommRing S] (a : R →+* S) (y : Y.pt a) :
      (m.locus c).contains (i.app _ y) := by
    rw [Sch.OpenSub.contains_iff, Sch.probe_app]
    rintro _ ⟨p, rfl⟩
    change i.scheme.left (Y.probe y p) ∈ (m.locus c).opens
    obtain ⟨s, z, hz⟩ := exists_spark (Y.probe y p)
    rw [← hz, ← Sch.support_app, ← Sch.OpenSub.contains_local, m.locus_iff]
    exact ⟨_, h s z⟩
  let k := (m.locus c).lift i (fun _ => e _ _)
  refine ⟨k, rfl, ?_⟩
  have := (show c.X.Aff from inferInstance).scheme
  exact hom_ext fun s y => c.injective s
    ((m.transition_spec c s (k.app _ y)).trans (h s y).symm)

end Mark
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Profiles
