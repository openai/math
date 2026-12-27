module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Replay.Tape
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Replay.Integral
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Replay.Book
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.RealChar
public import Mathlib.Order.Filter.Curry
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Amplitude

/-!
# Recovery from two axes

`DerivedRecovery` is the claim from H⁰ ports: finite/admissible
derived recovery, and integral derived recovery.

* `records`: the input to reconstruction: a **filter of tapes**.
  For every sufficiently deep first level and then every sufficiently
  deep second level, we will have recovery as specified from that tape.
* `Returns` states the ordinary conclusion: match the tape output
  with the wire of a finite-term grid (there exists a match!);
  this recovers the localization grid up to vertical quasi-isos,
  after unfencing in the integral case.
* `Realizes` states the wired conclusion: tape output itself
  realizes the wired localization grid.

Also extracted: reconstruction from the filter without even being
told a sufficient depth. For either conclusion, we can define from
that filter an answer predicate on diagrams, characterizing the
desired DQRel class exactly (`answer_iff`, `wire_iff`).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits _root_.HomologicalComplex HomologicalComplex _root_.CochainComplex CochainComplex BSD.SharedCat
namespace BSD.P3.Replay

open BSD.Common Filter

universe v u v' u'

variable {K : Type} [Field K] [NumberField K] [Places K] {S : Finset Nat.Primes}
  {R : Type} [CommRing R]
  {J : Type u} [Category.{v} J]
  {D : Type u'} [Category.{v'} D] [Abelian D]


attribute [local instance] Abelian.hasFiniteBiproducts


abbrev Records (J D : Type*) [Category* J] [Category* D] [Abelian D] :=
  Filter (Tape (J ⥤ D))

section
variable {I : Type*} [Category* I]
  (W : Modules R ⥤ D) [W.Additive]
  (out : Grid I (Modules R) → Grid J (Modules R))

/-- Recovery of an ordinary grid X from one tape. -/
structure Returns (a : J → ℤ) (X : Grid J (Modules R)) (t : Tape (I ⥤ D)) : Prop where
  exists_match : ∃ Y, Match W t.run Y
  any_match (Y) (h : Match W t.run Y) : VMatch a X (out Y)

/-- Realization of a wired grid. -/
def Realizes (a : J → ℤ) (X : Grid J (Modules R)) (t : Tape (J ⥤ D)) : Prop :=
  VMatch a ((postGrid _ W).obj X) t.run

/-- Recovery of ordinary diagrams up to quasi-isomorphism:
every sufficiently deep tape yields this answer by matching. -/
def Answer (a : J → ℤ) (o : Option ℤ) (f : Records I D)
    (Z : ChDiagram J (Modules R)) : Prop :=
  ∀ᶠ t in f, ∃ Y, Match W t.run Y ∧ ∃ g : Gate a (out Y), DQRel (project g o) Z

/-- Same for wired diagrams: every sufficiently deep tape runs to
a realization quasi-isomorphic to this answer. -/
def WireAnswer (a : J → ℤ) (o : Option ℤ) (f : Records J D)
    (Z : ChDiagram J D) : Prop :=
  ∀ᶠ t in f, ∃ g : Gate a t.run, DQRel (project g o) Z


variable {a : J → ℤ} {X : Grid J (Modules R)} {W out}

lemma Match.postIso {Z Z' : Grid I D} {Y : Grid I (Modules R)}
    (h : Match W Z Y) (e : Z ≅ Z') : Match W Z' Y :=
  ⟨h.fin,h.iso.map (· ≪≫ e)⟩

lemma Returns.iso {t t' : Tape (I ⥤ D)} (h : Returns W out a X t)
    (e : t.input ≅ t'.input) : Returns W out a X t' where
  exists_match := by
    obtain ⟨Y,m⟩ := h.exists_match
    exact ⟨Y,m.postIso (Tape.runIso e)⟩
  any_match Y m := h.any_match Y (m.postIso (Tape.runIso e.symm))

lemma Realizes.iso {t t' : Tape (J ⥤ D)} (h : Realizes W a X t)
    (e : t.input ≅ t'.input) : Realizes W a X t' :=
  VMatch.transIso h (Tape.runIso e)

variable (g : Gate a X) (o : Option ℤ)

lemma answer_iff {f : Records I D} [NeBot f] (h : ∀ᶠ t in f, Returns W out a X t)
    (Z : ChDiagram J (Modules R)) :
    Answer W out a o f Z ↔ DQRel (project g o) Z := by
  constructor
  · intro ans
    obtain ⟨t,r,Y,m,_,d⟩ := (h.and ans).exists
    exact ((r.any_match Y m).project_dq o).trans d
  intro d
  filter_upwards [h] with t r
  obtain ⟨Y,m⟩ := r.exists_match
  have v := r.any_match Y m
  exact ⟨Y,m,v.right,(v.project_dq o).symm.trans d⟩


lemma wire_iff {f : Records J D} [NeBot f] (h : ∀ᶠ t in f, Realizes W a X t)
    (Z : ChDiagram J D) :
    WireAnswer a o f Z ↔ DQRel (project g o ⋙ Palette.star W) Z := by
  constructor
  · intro ans
    obtain ⟨t,r,_,d⟩ := (h.and ans).exists
    exact (VMatch.projectPost g W r o).trans d
  intro d
  filter_upwards [h] with t r
  exact ⟨VMatch.right r,(VMatch.projectPost g W r o).symm.trans d⟩

end


abbrev Two (S : Finset Nat.Primes) := (⟨2,Nat.prime_two⟩ : Nat.Primes) ∈ S

variable (two : Two S) (r : Ref K)

def realKey : Key (world S r) where
  D := (ZMod 4)ˣ
  a := -1
  double := double_neg_one
  χ a := (realChar K S two).comp (placeInto r a)
  sq f g := by cases f <;> rfl

variable {r}

section
variable {p : J ⥤ Arms K S}
  (M : CochainComplex (Ports.Banners r R p) ℤ)
  {P : Ports S r D} (l : (P.draft R p).Lawful)

def records : Records J D :=
  (atBot.curry atBot).map (fun st ↦ sectionTape ((realKey two r).reindex p) st.1 st.2 M l)

lemma deep (q : Tape (J ⥤ D) → Prop) :
    (∀ᶠ t in records two M l, q t) ↔
      ∀ᶠ s in atBot, ∀ᶠ t in atBot, q (sectionTape ((realKey two r).reindex p) s t M l) :=
  eventually_map.trans eventually_curry_iff

instance : NeBot (records two M l) := by
  refine ⟨fun e ↦ ?_⟩
  have h : ∀ᶠ _ in records two M l, False := by rw [e]; exact eventually_bot
  rw [deep] at h
  exact h.exists.choose_spec.exists.choose_spec

end


variable (K S J) in
abbrev singleIndex : J × Arms K S ⥤ Arms K S :=
  CategoryTheory.Prod.snd J _

variable (K S J) in
abbrev fenceIndex : (J × Arms K S) × Fence ⥤ Arms K S :=
  CategoryTheory.Prod.fst _ _ ⋙ singleIndex K S J

variable (r) {p : Nat.Primes}

def smallBanners {X : Inputs K S R J} (h : SmallInput X) :
    CochainComplex (Ports.Banners r R (singleIndex K S J)) ℤ :=
  parade r h.allow

lemma IntegralInput.lattice {X : Inputs K S ℤ_[p] J} (h : IntegralInput X) :
    Lattice (parade r (always X)) :=
  fun i z ↦ h z.1 i

def fenceBanners {X : Inputs K S ℤ_[p] J} (h : IntegralInput X) (hp : p ∈ S) :
    CochainComplex (Ports.Banners r ℤ_[p] (fenceIndex K S J)) ℤ :=
  (h.lattice r).small hp

variable {r}

/-- The derived recovery claim (when there are at least two axes). -/
structure DerivedRecovery (P : Ports S r D) (W : Modules ℤ ⥤ D) [W.Additive] : Prop where
  finite {R : Type} [CommRing R] (approx : Approx R)
      {J : Type u} [Category.{v} J] [FinitePast J]
      {X : Inputs K S R J} {lo hi : J → ℤ}
      (small : SmallInput X) (bound : Bound X lo hi) :
    ∃ l : (P.draft R (singleIndex K S J)).Lawful,
      ∀ᶠ t in records two (smallBanners r small) l,
        Realizes (through R W) (lo ∘ Prod.fst) (actual r X) t ∧
        Returns (through R W) id (lo ∘ Prod.fst) (actual r X) t
  integral {p : Nat.Primes} (hp : p ∈ S)
      {J : Type u} [Category.{v} J] [FinitePast J]
      {X : Inputs K S ℤ_[p] J} {lo hi : J → ℤ}
      (lat : IntegralInput X) (bound : Bound X lo hi) :
    ∃ l : (P.draft ℤ_[p] (fenceIndex K S J)).Lawful,
      ∀ᶠ t in records two (fenceBanners r lat hp) l,
        Returns (through ℤ_[p] W) (unfence _ _).obj (lo ∘ Prod.fst) (actual r X) t



variable {P : Ports S r D} {W : Modules ℤ ⥤ D}

variable (R) in
omit [Abelian D] in
lemma Counts.through (h : Counts W) : Counts (through R W) :=
  fun M N ↦ h ((forgetAb R).obj M) ((forgetAb R).obj N)

section
variable (R S) in
private structure Nice {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (χ : G →ₜ* (ZMod 4)ˣ) : Prop where
  fin (M : CRep R G) (h : Good S M) (i : ℤ) : Finite (M.H i)
  high (M : CRep R G) (h : Good S M) (i : ℤ) (hi : 2 < i) :
    Subsingleton ((M.table χ).H i)

variable (r R)
private lemma niceStar : Nice S R (realChar K S two) where
  fin M h i := have := h.1; CRep.finite_H_global M h.2 i
  high M h i hi := have := h.1; CRep.subsingleton_H_realChar two M h.2 i hi

private lemma nicePlace (v : Place K) :
    Nice S R ((realChar K S two).comp (GalS.loc S r v)) where
  fin M h i := have := h.1; have := h.2.finite; CRep.finite_H_place v M i
  high M h i hi := have := h.1; have := h.2.finite; CRep.subsingleton_H_realChar_place two r v M i hi

private lemma nice (j : Arms K S) :
    Nice S R (G := (world S r).grp j) ((realKey two r).χ j) := by
  cases j with
  | star => exact niceStar R two
  | place v => exact nicePlace R two r v

lemma adequate : Adequate R S (realKey two r) where
  fin j := (nice R two r j).fin
  high j := (nice R two r j).high

end

omit [Abelian D] in
lemma through_lim [PreservesFiniteLimits W] : PreservesFiniteLimits (through R W) :=
  comp_preservesFiniteLimits (forgetAb R) W

omit [Abelian D] in
lemma through_colim [PreservesFiniteColimits W] : PreservesFiniteColimits (through R W) :=
  comp_preservesFiniteColimits (forgetAb R) W

section
variable [W.Additive] [PreservesFiniteLimits W] [PreservesFiniteColimits W]

lemma success [FinitePast J] {p : J ⥤ Arms K S} (c : Conductor P W) (counts : Counts W)
    (approx : Approx R) {M : CochainComplex (Ports.Banners r R p) ℤ}
    {a b : J → ℤ} (h : Band a b M) (l : (P.draft R p).Lawful) :
    ∀ᶠ t in records two M l, Recovers (through R W) a M t.run := by
  have : PreservesFiniteLimits (through R W) := through_lim
  have : PreservesFiniteColimits (through R W) := through_colim
  rw [deep]
  filter_upwards [
    recover (through R W) ((adequate R two r).reindex p)
      ((counts.through R).rigid approx _) _ (c.compare R p l) h] with s hs
  filter_upwards [hs] with t ht
  rw [sectionTape_run]
  exact ht


theorem derive (c : Conductor P W) (counts : Counts W) :
    DerivedRecovery.{v,u} two P W where
  finite {R _} f {J _ _ _ _ _} small b := by
    refine ⟨c.law R _, ?_⟩
    filter_upwards [
      success two (p := singleIndex K S J) c counts f (M := smallBanners r small)
        (b.band r small.allow) (c.law _ _)] with t h
    exact ⟨h.wired,h.exists_match,h.any_match⟩
  integral {p} hp {J _ _ X _ _} lat b := by
    refine ⟨c.law ℤ_[p] _, ?_⟩
    have hlat := lat.lattice r
    have hb := b.band r (always X)
    filter_upwards [
      success two (p := fenceIndex K S J) c counts (.padic p) (M := fenceBanners r lat hp)
        (hb.small hlat hp) (c.law _ _)] with t h
    have h' := int_recovers hlat hp hb (Z := t.run) h
    exact ⟨h'.exists_match,h'.any_match⟩


end

private def asInts (X : AddCommGrpCat.{0}) : Modules ℤ := ModuleCat.of ℤ X

private lemma all_ints (M : Modules ℤ) : ∃ X, M = asInts X :=
  ⟨AddCommGrpCat.of M, congrArg (@ModuleCat.of ℤ _ M _) (Subsingleton.elim _ _)⟩

private lemma forget_int : forgetAb.{0} ℤ = 𝟭 _ := by
  have h (M : Modules ℤ) : (forgetAb ℤ).obj M = (𝟭 _).obj M := by
    obtain ⟨X,rfl⟩ := all_ints M
    rfl
  refine CategoryTheory.Functor.ext h ?_
  intro M N
  obtain ⟨X,rfl⟩ := all_ints M
  obtain ⟨Y,rfl⟩ := all_ints N
  intro f
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

omit [Abelian D] in
lemma through_int (V : Modules ℤ ⥤ D) : through ℤ V = V := by
  unfold through
  rw [forget_int]
  rfl


namespace DerivedRecovery
variable {two} [W.Additive] (d : DerivedRecovery.{v,u} two P W)
    [FinitePast J] {lo hi : J → ℤ}
include d

/-- Thus the answer predicates really recover. See `Reads.triangle`,
`Reads.all` etc. -/
theorem finite_reads (approx : Approx R) {X : Inputs K S R J}
    (small : SmallInput X) (b : Bound X lo hi) :
    ∃ l : (P.draft R (singleIndex K S J)).Lawful,
      let f := records two (smallBanners r small) l
      ∀ o, (∀ Z, Answer (through R W) id (lo ∘ Prod.fst) o f Z ↔ Reads r b o Z) ∧
        (∀ Z, WireAnswer (lo ∘ Prod.fst) o f Z ↔ ReadsPost r b o (through R W) Z) := by
  obtain ⟨l,h⟩ := d.finite approx small b
  exact ⟨l, fun o ↦ ⟨answer_iff (b.gate r) o (h.mono (fun _ ↦ And.right)),
    wire_iff (b.gate r) o (h.mono (fun _ ↦ And.left))⟩⟩


theorem integral_reads (hp : p ∈ S) {X : Inputs K S ℤ_[p] J}
    (lat : IntegralInput X) (b : Bound X lo hi) :
    ∃ l : (P.draft ℤ_[p] (fenceIndex K S J)).Lawful,
      let f := records two (fenceBanners r lat hp) l
      ∀ o Z, Answer (through ℤ_[p] W) (unfence _ _).obj (lo ∘ Prod.fst) o f Z ↔ Reads r b o Z := by
  obtain ⟨l,h⟩ := d.integral hp lat b
  exact ⟨l,fun o ↦ answer_iff (b.gate r) o h⟩

end DerivedRecovery
end BSD.P3.Replay

end OAI.NumberTheory.BirchSwinnertonDyer
