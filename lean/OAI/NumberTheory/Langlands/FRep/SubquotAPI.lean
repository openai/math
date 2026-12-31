module

public import OAI.NumberTheory.Langlands.FRep.FRepSubquot
public import OAI.NumberTheory.Langlands.FRep.Subrep

/-!
# Exact sequences on subquotients

`X.subquot S T` means `S / (S ∩ T)`; usually `T ≤ S`.
Also restriction of a short exact sequence to subobjects or quotients,
along strict maps.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
open Function

namespace OAI.NumberTheory.Langlands.FRep

open Langlands

variable {k : Type} {G : Type*} [Field k] [Group G] (X : FRep k G)
  {Y Z : FRep k G}

section

variable (S T : X.Subrep)

@[simp] lemma mem_subInter {x : X.sub S} :
    x ∈ X.subInter S T ↔ x.1 ∈ T := Iff.rfl

/-- Natural map `S / (S ∩ T) → X / T`. -/
def subquotToQuot : (X.subquot S T).Hom (X.quot T) :=
  (X.subtype S).mapQ (X.subInter S T) T le_rfl

@[simp] lemma subquotToQuot_mk (x : X.sub S) :
    X.subquotToQuot S T (X.mkSubquot S T x) = X.mkQ T x.1 := rfl

lemma subquotToQuot_injective : Injective (X.subquotToQuot S T) := by
  rw [injective_iff_map_eq_zero]
  rintro x
  obtain ⟨x, rfl⟩ := X.mkSubquot_surjective S T x
  rw [subquotToQuot_mk, mkQ_eq_zero, mkSubquot_eq_zero]
  exact id

lemma embeds_subquot_quot : (X.subquot S T).Embeds (X.quot T) :=
  ⟨_, X.subquotToQuot_injective S T⟩

variable {S T} (h : T ≤ S)
include h

/-- Natural map `X / T → X / S`. -/
def quotOfLE : (X.quot T).Hom (X.quot S) :=
  (X.mkQ S).liftQ T (by rw [ker_mkQ]; exact h)

@[simp] lemma quotOfLE_mk (x : X) :
    X.quotOfLE h (X.mkQ T x) = X.mkQ S x := rfl

lemma quotOfLE_surjective : Surjective (X.quotOfLE h) := by
  rintro z
  obtain ⟨x, rfl⟩ := X.mkQ_surjective S z
  exact ⟨_, X.quotOfLE_mk h x⟩

lemma shortExact_subquot : ShortExact (X.inclusion h) (X.mkSubquot S T) := by
  refine ⟨X.inclusion_injective h, X.mkSubquot_surjective S T, fun x => ?_⟩
  rw [mkSubquot_eq_zero]
  exact ⟨fun hx => ⟨⟨x.1, hx⟩, rfl⟩, by rintro ⟨y, rfl⟩; exact y.2⟩

lemma shortExact_subquot_quot : ShortExact (X.subquotToQuot S T) (X.quotOfLE h) := by
  refine ⟨X.subquotToQuot_injective S T, X.quotOfLE_surjective h, fun x => ⟨?_, ?_⟩⟩
  · obtain ⟨x, rfl⟩ := X.mkQ_surjective T x
    rw [quotOfLE_mk, mkQ_eq_zero]
    exact fun hx => ⟨X.mkSubquot S T ⟨x, hx⟩, rfl⟩
  · rintro ⟨y, rfl⟩
    obtain ⟨y, rfl⟩ := X.mkSubquot_surjective S T y
    simp only [subquotToQuot_mk, quotOfLE_mk, mkQ_eq_zero]
    exact y.2

lemma ses_subquot : (X.sub T).SES (X.sub S) (X.subquot S T) :=
  (X.shortExact_subquot h).ses

lemma ses_subquot_quot : (X.subquot S T).SES (X.quot T) (X.quot S) :=
  (X.shortExact_subquot_quot h).ses

end

variable {X}

section
namespace Hom
variable (f : X.Hom Y) (S T : X.Subrep) (S' T' : Y.Subrep)

/-- Induced map on subquotients. -/
def mapSubquot (hs : S ≤ S'.comap f) (ht : T ≤ T'.comap f) :
    (X.subquot S T).Hom (Y.subquot S' T') :=
  (f.mapSub S S' hs).mapQ _ _ (fun {x} hx => ht (show x.1 ∈ T from hx))

@[simp] lemma mapSubquot_mk (hs ht) (x : X.sub S) :
    f.mapSubquot S T S' T' hs ht (X.mkSubquot S T x) =
      Y.mkSubquot S' T' (f.mapSub S S' hs x) := rfl

variable {S S'}

lemma mapSub_injective (h : S ≤ S'.comap f) (hf : Injective f) :
    Injective (f.mapSub S S' h) :=
  fun _ _ h => Subtype.ext (hf (congrArg Subtype.val h))

lemma mapQ_injective (h : S'.comap f = S) :
    Injective (f.mapQ S S' h.ge) := by
  rw [injective_iff_map_eq_zero]
  intro x
  obtain ⟨x, rfl⟩ := X.mkQ_surjective S x
  rw [mapQ_mk, mkQ_eq_zero, mkQ_eq_zero]
  exact fun hx => h.le hx

lemma mapQ_surjective (h : S ≤ S'.comap f) (hf : Surjective f) :
    Surjective (f.mapQ S S' h) := by
  intro y
  obtain ⟨y, rfl⟩ := Y.mkQ_surjective S' y
  obtain ⟨x, rfl⟩ := hf y
  exact ⟨_, f.mapQ_mk S S' h x⟩

end Hom
end

namespace ShortExact

variable {i : X.Hom Y} {p : Y.Hom Z} {A : X.Subrep} {B : Y.Subrep} {C : Z.Subrep}
  (H : ShortExact i p) (hi : B.comap i = A) (hp : B.map p = C)

include H hi hp

lemma sub :
    ShortExact (i.mapSub A B hi.ge)
      (p.mapSub B C (Subrepresentation.map_le_iff_le_comap.mp hp.le)) := by
  refine ⟨i.mapSub_injective hi.ge H.injective, p.mapSub_surjective hp, ?_⟩
  intro y
  rw [Subtype.ext_iff, Hom.mapSub_val]
  change p y.1 = 0 ↔ _
  rw [H.exact]
  constructor
  · rcases y with ⟨y, hy⟩
    change y ∈ Set.range i → _
    rintro ⟨x, rfl⟩
    exact ⟨⟨x, hi.le hy⟩, rfl⟩
  · rintro ⟨x, rfl⟩
    exact ⟨x.1, rfl⟩

lemma quot :
    ShortExact (i.mapQ A B hi.ge)
      (p.mapQ B C (Subrepresentation.map_le_iff_le_comap.mp hp.le)) := by
  apply of_dim (i.mapQ_injective hi) (p.mapQ_surjective _ H.surjective)
  · intro x
    obtain ⟨x, rfl⟩ := X.mkQ_surjective A x
    rw [Hom.mapQ_mk, Hom.mapQ_mk, H.zero, map_zero]
  · have := H.ses.dim
    have := (H.sub hi hp).ses.dim
    have := (X.ses_sub_quot A).dim
    have := (Y.ses_sub_quot B).dim
    have := (Z.ses_sub_quot C).dim
    omega

lemma subquot {A' : X.Subrep} {B' : Y.Subrep} {C' : Z.Subrep}
    (hle : B' ≤ B) (hi' : B'.comap i = A') (hp' : B'.map p = C') :
    ShortExact (i.mapSubquot A A' B B' hi.ge hi'.ge)
      (p.mapSubquot B B' C C'
        (Subrepresentation.map_le_iff_le_comap.mp hp.le)
        (Subrepresentation.map_le_iff_le_comap.mp hp'.le)) := by
  subst A A' C C'
  let C := B.map p
  have hp : B ≤ C.comap p := Subrepresentation.le_comap_map p B
  have hp'' :
      (Y.subInter B B').map (p.mapSub B C hp) = Z.subInter C (B'.map p) := by
    apply SetLike.ext
    intro z
    rw [mem_subInter]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨_, hy, rfl⟩
    · rintro ⟨y, hy, he⟩
      exact ⟨⟨y, hle hy⟩, hy, Subtype.ext he⟩
  have hi'' :
      (Y.subInter B B').comap (i.mapSub _ _ le_rfl) = X.subInter (B.comap i) (B'.comap i) :=
    SetLike.ext fun _ => Iff.rfl
  exact (H.sub (B := B) rfl rfl).quot hi'' hp''

end ShortExact

section
variable {i : X.Hom Y} {p : Y.Hom Z} (C : Z.Subrep)

/-- Restrict a short exact sequence on the right (pullback along a subobject). -/
lemma ShortExact.pull (H : ShortExact i p) :
    ShortExact
      (i.codRestrict (C.comap p) (fun x => show p (i x) ∈ C by
        rw [H.zero]; exact C.zero_mem))
      (p.mapSub (C.comap p) C le_rfl) := by
  refine ⟨fun _ _ h => H.injective (congrArg Subtype.val h),
    p.mapSub_surjective (C.map_comap_eq_of_surjective H.surjective), ?_⟩
  intro y
  rw [Subtype.ext_iff, Hom.mapSub_val]
  change p y.1 = 0 ↔ _
  rw [H.exact]
  exact exists_congr (fun x => by rw [Subtype.ext_iff]; rfl)

end

end OAI.NumberTheory.Langlands.FRep
