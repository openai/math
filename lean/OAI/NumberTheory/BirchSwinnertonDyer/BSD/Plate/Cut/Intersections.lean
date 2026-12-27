module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GeometryCut

/-!
# Meets and complements of cuts
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common AlgebraicGeometry CategoryTheory Limits

namespace BSD.Plate

variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]

variable {I J : Type} {k : Type} [Field k]
variable {X Y Z : Sch R} {a : R →+* S} {b : R →+* T}

namespace Cut

private def Vanish (C : I → Cut X) (s : Set I) : Sch.PtPred X :=
  fun x => ∀ i ∈ s, (C i).Zero x

private def ClosedRep (p : Sch.PtPred X) : Prop :=
  ∃ (A : Sch R) (i : A ⟶ X), IsClosedImmersion i.scheme.left ∧
    ∀ {S} [CommRing S] {a : R →+* S} (x : X.pt a), x ∈ Set.range (i.app a) ↔ p x

private lemma vanish_cls (C : I → Cut X) {s : Set I} (h : s.Finite) :
    ClosedRep (Vanish C s) := by
  induction s,h using Set.Finite.induction_on with
  | empty =>
    refine ⟨X, 𝟙 X, by rw [Sch.scheme_id, Over.id_left]; infer_instance, fun x =>
      ⟨fun _ _ h => h.elim, fun _ => ⟨_,rfl⟩⟩⟩
  | @insert i s _ _ ih =>
    obtain ⟨A,j,_,hj⟩ := ih
    refine ⟨_, ((C i).pull j).ι ≫ j, by rw [Sch.scheme_comp, Over.comp_left]; infer_instance, ?_⟩
    intro S _ a x
    change _ ↔ ∀ k ∈ insert i s, _
    rw [Set.forall_mem_insert]
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨y.property,(hj _).mp ⟨y.val,rfl⟩⟩
    · rintro ⟨h,h'⟩
      obtain ⟨y,rfl⟩ := (hj _).mpr h'
      exact ⟨⟨y,h⟩,rfl⟩

variable (C : I → Cut X)

abbrev MeetPt (a : R →+* S) := {x : X.pt a // ∀ i, (C i).Zero x}

def meetMap (i : S →+* T) (w : i.comp a = b) (x : MeetPt C a) : MeetPt C b :=
  ⟨_, fun t => (x.property t).map i w⟩

variable [Finite I] [Finite J]

private lemma closed_aux :
    ∃ (A : Sch R) (i : A ⟶ X) (_ : IsClosedImmersion i.scheme.left)
      (e : ∀ {S} [CommRing S] (a : R →+* S), MeetPt C a ≃ A.pt a),
      ∀ {S} [CommRing S] (a : R →+* S) (x : MeetPt C a), i.app a (e a x) = x.val := by
  obtain ⟨A,i,h,hi⟩ := vanish_cls C Set.finite_univ
  simp only [Vanish, Set.mem_univ, forall_true_left] at hi
  let e {S} [CommRing S] (a : R →+* S) : A.pt a ≃ MeetPt C a :=
    Equiv.ofBijective (fun x => ⟨_,(hi _).mp ⟨x,rfl⟩⟩)
      ⟨fun _ _ k => i.app_injective_of_mono _ (congrArg Subtype.val k), fun x => by
        obtain ⟨y,hy⟩ := (hi _).mpr x.property
        exact ⟨y,Subtype.ext hy⟩⟩
  exact ⟨A,i,h,fun a => (e a).symm, fun a x =>
    congrArg Subtype.val ((e a).apply_symm_apply x)⟩

@[instance_reducible]
def meet : Sch R where
  pt := MeetPt C
  map := meetMap C
  representable := by
    obtain ⟨A,i,h,e,he⟩ := closed_aux C
    exact ⟨Sch.modelVia _ e fun j w x => i.app_injective_of_mono _ (by
      rw [he, i.naturality, he]; rfl)⟩

@[instance_reducible]
def meetι : meet C ⟶ X := ⟨fun _ => Subtype.val, fun _ _ _ => rfl⟩

instance : Mono (meetι C) := (Sch.mono_iff_app _).mpr fun _ => Subtype.val_injective

instance : IsClosedImmersion (meetι C).scheme.left := by
  obtain ⟨A,i,h,e,he⟩ := closed_aux C
  let u : meet C ⟶ A := ⟨fun a => e a, fun j w x => i.app_injective_of_mono _ (by
    rw [he, i.naturality, he]; rfl)⟩
  have := (Sch.isIso_scheme_iff u).mpr ((Sch.isIso_iff_app u).mpr fun a => (e a).bijective)
  rw [show meetι C = u ≫ i from Sch.hom_ext fun a x => (he a x).symm,
    Sch.scheme_comp, Over.comp_left]
  infer_instance

@[simp]
lemma range_meetι (x : X.pt a) :
    x ∈ Set.range ((meetι C).app a) ↔ ∀ i, (C i).Zero x :=
  ⟨by rintro ⟨y,rfl⟩; exact y.property, fun h => ⟨⟨_,h⟩,rfl⟩⟩

@[instance_reducible]
def meetLift (u : Y ⟶ X)
    (h : ∀ {S} [CommRing S] {a : R →+* S} (y : Y.pt a), ∀ i, (C i).Zero (u.app a y)) :
    Y ⟶ meet C :=
  ⟨fun a y => ⟨u.app a y,h y⟩, fun j w y => Subtype.ext (u.naturality j w y)⟩

@[instance_reducible]
def meetPull (u : Y ⟶ X) : meet (fun i => (C i).pull u) ⟶ meet C :=
  meetLift _ (meetι _ ≫ u) fun y => y.property

lemma pb_meet (u : Y ⟶ X) :
    Sch.PtPullback (meetι _) (meetPull C u) u (meetι C) where
  w := rfl
  ext h _ := Subtype.ext h
  lift y z e := ⟨⟨y, fun i => ((C i).pull_zero u y).mpr (by rw [e]; exact z.property i)⟩,
    rfl, Subtype.ext e⟩

@[instance_reducible]
def meetSelect (f : J → I) : meet C ⟶ meet (fun j => C (f j)) :=
  meetLift _ (meetι C) fun y _ => y.property _

omit [Finite I] in
private lemma away_aux {s : Set I} (h : s.Finite) :
    ∃ c : Cut X, ∀ {S} [CommRing S] {a : R →+* S} (x : X.pt a),
      c.Good x ↔ ∀ i ∈ s, (C i).Good x := by
  induction s,h using Set.Finite.induction_on with
  | empty => exact ⟨1, by simp⟩
  | @insert i s _ _ ih =>
    obtain ⟨c,hc⟩ := ih
    exact ⟨C i*c, by simp [hc]⟩

/-- Complement of a union of zero loci. -/
@[instance_reducible]
def away : X.OpenSub where
  contains x := ∀ i, (C i).Good x
  definesOpen := by
    obtain ⟨c,h⟩ := away_aux C Set.finite_univ
    simp only [Set.mem_univ, forall_true_left] at h
    exact ⟨c.basic.opens, fun x => (h x).symm.trans (c.basic.contains_iff x)⟩

@[simp]
lemma contains_away (x : X.pt a) :
    (away C).contains x ↔ ∀ i, (C i).Good x := .rfl

lemma away_basic : ∃ c : Cut X, away C = c.basic := by
  obtain ⟨c,h⟩ := away_aux C Set.finite_univ
  simp only [Set.mem_univ, forall_true_left] at h
  exact ⟨c, Sch.OpenSub.ext fun x => (h x).symm⟩

instance : IsAffineHom (away C).ι.scheme.left := by
  obtain ⟨c,h⟩ := away_basic C
  rw [h]
  infer_instance

@[simp]
lemma away_single (c : Cut X) : away c.single = c.basic :=
  Sch.OpenSub.ext fun _ => ⟨fun h => h (), fun h _ => h⟩

@[simp]
lemma away_join (D : J → Cut X) : away (join C D) = away C ⊓ away D := by
  refine Sch.OpenSub.ext fun x => ?_
  simp

lemma away_pull (u : Y ⟶ X) :
    (away C).pull u = away (fun i => (C i).pull u) := rfl

lemma opens_away :
    ((away C).opens : Set X.scheme.left) =
      ⋂ i, ((C i).basic.opens : Set X.scheme.left) := by
  ext x
  obtain ⟨_,_,_,y,rfl⟩ := Sch.exists_support_field x
  simp only [Set.mem_iInter, SetLike.mem_coe, ← Sch.OpenSub.contains_local]
  rfl

/-- A map cuts out this family. -/
structure CutBy (u : Y ⟶ X) : Prop where
  mono : Mono u
  range {S : Type} [CommRing S] {a : R →+* S} (x : X.pt a) :
    x ∈ Set.range (u.app a) ↔ ∀ i, (C i).Zero x

lemma cutBy_meet : CutBy C (meetι C) := ⟨inferInstance,range_meetι C⟩

lemma cutBy_ι (c : Cut X) : CutBy c.single c.ι :=
  ⟨inferInstance, fun x => (c.range_ι x).trans ⟨fun h _ => h, fun h => h ()⟩⟩

namespace CutBy

variable {C} {u : Y ⟶ X}

omit [Finite I] in
lemma zero (h : CutBy C u) (y : Y.pt a) (i : I) : (C i).Zero (u.app a y) :=
  (h.range _).mp ⟨y,rfl⟩ i

/-- Any two such maps are isomorphic. -/
lemma exists_iso (h : CutBy C u) : ∃ e : Y ≅ meet C, e.hom ≫ meetι C = u := by
  let t := meetLift C u h.zero
  refine ⟨Sch.isoOfBijective t ?_,rfl⟩
  intro S _ a
  constructor
  · exact fun _ _ e => ((Sch.mono_iff_app u).mp h.mono a) (congrArg Subtype.val e)
  · intro x
    obtain ⟨y,hy⟩ := (h.range _).mpr x.property
    exact ⟨y,Subtype.ext hy⟩

lemma closed (h : CutBy C u) : IsClosedImmersion u.scheme.left := by
  obtain ⟨e,rfl⟩ := h.exists_iso
  have := (Sch.isIso_scheme_iff e.hom).mpr inferInstance
  rw [Sch.scheme_comp,Over.comp_left]; infer_instance

omit [Finite I] in
lemma bc (h : CutBy C u) (a : R →+* S) : CutBy (fun i => (C i).bc a) (u.bc a) where
  mono := (Sch.mono_iff_app _).mpr fun b => (Sch.mono_iff_app _).mp h.mono (b.comp a)
  range _ := h.range _

omit [Finite I] in
lemma of_pb {W : Sch R} {p : W ⟶ Y} {q : W ⟶ Z} {v : Z ⟶ X}
    (h : CutBy C u) (sq : Sch.PtPullback p q u v) :
    CutBy (fun i => (C i).pull v) q where
  mono := by
    have := h.mono
    exact sq.pb.mono_snd_of_mono
  range z := by
    change _ ↔ ∀ i, (C i).Zero (v.app _ z)
    rw [← h.range]
    constructor
    · rintro ⟨w,rfl⟩
      exact ⟨p.app _ w, congr($(sq.w).app _ w)⟩
    · rintro ⟨y,hy⟩
      obtain ⟨w,_,hw⟩ := sq.lift y z hy
      exact ⟨w,hw⟩

omit [Finite I] in
lemma pb {W : Sch R} {p : W ⟶ Y} {q : W ⟶ Z} {v : Z ⟶ X}
    (h : CutBy C u) (k : CutBy (fun i => (C i).pull v) q)
    (w : p ≫ u = q ≫ v) : Sch.PtPullback p q u v where
  w := w
  ext _ e := (Sch.mono_iff_app _).mp k.mono _ e
  lift y z e := by
    obtain ⟨r,rfl⟩ := (k.range z).mpr ((h.range _).mp ⟨y,e⟩)
    exact ⟨r,(Sch.mono_iff_app _).mp h.mono _ ((congr($(w).app _ r)).trans e.symm),rfl⟩

end CutBy

/-- Two complementary sub-intersections meet in the full intersection. -/
lemma pb_split {K : Type} [Finite K] (f : J → I) (g : K → I)
    (cover : ∀ i, (i ∈ Set.range f) ∨ (i ∈ Set.range g)) :
    Sch.PtPullback (meetSelect C f) (meetSelect C g) (meetι _) (meetι _) where
  w := rfl
  ext h _ := by have := congrArg Subtype.val h; exact Subtype.ext this
  lift y z e := by
    change y.val = z.val at e
    refine ⟨⟨y.val, fun i => ?_⟩,Subtype.ext rfl,Subtype.ext e⟩
    rcases cover i with ⟨j,rfl⟩|⟨k,rfl⟩
    · exact y.property j
    · rw [e]; exact z.property k

end Cut
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
