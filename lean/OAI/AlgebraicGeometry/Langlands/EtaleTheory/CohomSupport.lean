module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.SheafSupport
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Adjunction

/-! # Open and closed embeddings -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory Site Function

variable {S : Site} {X Y Z : Spc} {f : X ⟶ Y}

namespace Sh

/-- Unit. -/
def sendTo (B : Sh S Y) (f : X ⟶ Y) : B.Hom ((B.pull f).image f 0) :=
  B.adjoint f (B.pull f).id

lemma review_sendTo (B : Sh S Y) (f : X ⟶ Y) (p : S.Pt X) (x) :
    ((B.pull f).review f).pt p ((B.sendTo f).pt (p.map f) x) = x :=
  congrArg (fun u => u.pt p x) (B.review_adjoint f (B.pull f).id)

lemma Hom.sendTo {B C : Sh S Y} (b : B.Hom C) (f : X ⟶ Y) :
    ((b.pull f).image f 0).comp (B.sendTo f) = (C.sendTo f).comp b :=
  adjoint_natural f _ _ _ b rfl

variable {B C : Sh S Y}

lemma Supported.sendTo (b : B.Supported f) : (B.sendTo f).Injective :=
  b.injective (fun p => LeftInverse.injective (B.review_sendTo f p))

lemma pull_adjoint {A : Sh S X} {a : (B.pull f).Hom A} (ha : a.Bijective)
    (h : (A.review f).Bijective) :
    ((B.adjoint f a).pull f).Bijective := by
  rw [← review_adjoint B f a] at ha
  exact fun p => ((h p).of_comp_iff' _).mp (ha p)

lemma pull_sendTo (B : Sh S Y) (h : ((B.pull f).review f).Bijective) :
    ((B.sendTo f).pull f).Bijective :=
  pull_adjoint (a := (B.pull f).id) (fun _ => bijective_id) h

lemma Supported.full (b : B.Supported f) (c : C.Supported f)
    (h : ((C.pull f).review f).Bijective)
    (u : (B.pull f).Hom (C.pull f)) : ∃ v : B.Hom C, v.pull f = u := by
  have range (p : S.Pt Y) (x) : (B.adjoint f u).pt p x ∈ Set.range ((C.sendTo f).pt p) := by
    by_cases hp : p.Hit f
    · obtain ⟨q,rfl⟩ := hp
      exact (C.pull_sendTo h q).2 _
    · rw [(b p hp).allEq x 0, map_zero]
      exact ⟨0,map_zero _⟩
  obtain ⟨v,e⟩ := c.sendTo.lift (B.adjoint f u) range
  refine ⟨v, ?_⟩
  have k := (B.eq_adjoint ..).mp e
  rw [← k]
  ext p x
  exact (C.review_sendTo f p _).symm

end Sh

/-! ## Chart case -/

lemma Coeff.local_eval (A : Coeff X) (f : X ⟶ Y) [Mono f] (S : Site) :
    (A.evalPush f).Local S :=
  Coeff.Hom.local_of (fun _ u _ => Cx.Hom.qi_of_bijective _ (A.pushRes_bijective _
    (show IsPullback u (𝟙 _) f (u ≫ f) from .of_vert_isIso_mono ⟨rfl⟩)))

lemma Coeff.review_chart (A : Coeff X) [Mono f] (hf : S.Chart f) (i) :
    (Coeff.overCoh S f (A := A.push f) (A.evalPush f) i).Bijective :=
  ((A.local_eval f S).coh i).comp (Coeff.bijective_cohBase S hf i)

lemma Sh.review_chart (A : Sh S X) [Mono f] (hf : S.Chart f) :
    (A.review f).Bijective :=
  A.bijective_intoCoh.bijective_symm.comp (A.resolved.review_chart hf 0)

lemma Sh.higher_chart (A : Sh S X) [Mono f] (hf : S.Chart f) (i : ℕ) (p : S.Pt X) :
    Subsingleton ((A.image f (i+1)).pt (p.map f)) := by
  have := A.resolved_succ i p
  exact (A.resolved.review_chart hf (i+1) p).1.subsingleton

lemma Site.embedded_chart [Mono f] (hf : S.Chart f) : S.Embedded f where
  inj := Pt.map_inj_mono ..
  full b c := b.full c (Sh.review_chart _ hf)
  ess A :=
    ⟨_, (A.image f 0).supported_cut hf,
      ((A.image f 0).cut_extension hf).iso.trans ⟨_, A.review_chart hf⟩⟩

/-! ## Closed case -/

/-- Sheaf-theoretic properties of a closed embedding. -/
structure Site.ClosedEmbed (S : Site) (f : X ⟶ Y) : Prop where
  inj : Injective (fun p : S.Pt X => p.map f)
  review (A : Sh S X) : (A.review f).Bijective
  support (A : Sh S X) : (A.image f 0).Supported f
  higher (A : Sh S X) (i : ℕ) (p : S.Pt Y) : Subsingleton ((A.image f (i+1)).pt p)

namespace Site.ClosedEmbed

variable (h : S.ClosedEmbed f)
include h

lemma extension (A : Sh S X) : (A.image f 0).Extension f A :=
  ⟨h.support A, _, h.review A⟩

lemma embedded : S.Embedded f where
  inj := h.inj
  full b c := b.full c (h.review _)
  ess A := ⟨_,h.extension A⟩

lemma acyclic {B : Sh S Y} (b : B.Supported f) {A : Sh S X}
    {a : (B.pull f).Hom A} (ha : a.Bijective) : B.AcyclicAdjoint f a :=
  ⟨b.bijective (h.support A) (Sh.pull_adjoint ha (h.review A)), h.higher A⟩

lemma pullH {B : Sh S Y} (b : B.Supported f) (i) : Bijective (B.pullH f i) := by
  have e := (h.acyclic b (a := (B.pull f).id) (fun _ => bijective_id)).H i
  rw [Sh.id_H] at e
  exact e

variable {j : Z ⟶ Y}

lemma localization (B : Sh S Y) (hj : S.Chart j)
    (cover : ∀ p : S.Pt Y, p.Hit j ↔ ¬p.Hit f) :
    Sh.SES (B.uncut hj) (B.sendTo f) := by
  intro p
  refine ⟨B.injective_uncut hj p, ?_,
    (h.support _).surjective (B.pull_sendTo (h.review _)).surjective p⟩
  intro x
  by_cases hp : p.Hit f
  · have z := B.supported_cut hj p (fun e => (cover p).mp e hp)
    obtain ⟨q,rfl⟩ := hp
    constructor
    · intro e
      refine ⟨0,?_⟩
      rw [map_zero]
      exact (B.pull_sendTo (h.review _) q).1 ((map_zero _).trans e.symm)
    · rintro ⟨y,rfl⟩
      rw [z.allEq y 0,map_zero,map_zero]
  · have z := h.support (B.pull f) p hp
    obtain ⟨q,rfl⟩ := (cover p).mpr hp
    exact ⟨fun _ => (B.pull_uncut hj q).2 _, fun _ => z.allEq ..⟩

lemma cut_exact (B : Sh S Y) (hj : S.Chart j)
    (cover : ∀ p : S.Pt Y, p.Hit j ↔ ¬p.Hit f) (i) :
    Exact ((B.uncut hj).H i) (B.pullH f i) := by
  intro x
  rw [← (h.localization B hj cover).exact_middle,
    ← (h.pullH (h.support (B.pull f)) i).1.eq_iff,
    (B.sendTo f).pullH, map_zero]
  exact ((B.pull_sendTo (h.review _)).H i).1.eq_iff.symm.trans (by rw [map_zero])

end Site.ClosedEmbed

namespace Sh

variable {n : ℕ}

lemma Supported.killed {B : Sh S Y} (b : B.Supported f)
    (h : (B.pull f).Killed n) : B.Killed n := by
  intro p x
  by_cases hp : p.Hit f
  · obtain ⟨q,rfl⟩ := hp; exact h q x
  · exact (b p hp).allEq ..

lemma Killed.cut {B : Sh S Y} (h : B.Killed n) (hf : S.Chart f) :
    (B.cut hf).Killed n := by
  intro p x
  apply B.injective_uncut hf p
  rw [map_nsmul, map_zero]
  exact h p _

lemma Killed.extend {A : Sh S X} (h : A.Killed n) (hf : S.Embedded f) :
    (A.extend hf).Killed n := by
  apply (A.supported_extend hf).killed
  intro p x
  apply (A.bijective_unextend hf p).1
  rw [map_nsmul,map_zero]
  exact h p _

end Sh
end OAI.AlgebraicGeometry.Langlands.EtaleTheory
