module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Textbook.Divisible
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Psh.Psh

/-!
# Godement resolution after the divisible replacement

* Divisibility of terms preserved: use a short exact sequence for
  multiplication by an integer.
* Local quasi-isomorphism from the original presheaf.
* Natural comparison: the new complex computes the same cohomology.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Textbook

open Function CategoryTheory

set_option autoImplicit false

variable (S : Site) {X : Spc}

section Exact

private def kernelMap {A B C D : Ab} {f : A →+ B} {g : C →+ D} (k : A →+ C) (p : B →+ D)
    (h : ∀ x, p (f x) = g (k x)) : f.ker →+ g.ker :=
  (k.domRestrict _).codRestrict _ fun x =>
    show g (k x) = 0 by rw [← h, show f x = 0 from x.property, map_zero]

variable {A B : Coeff X} (f : A.Hom B)

@[instance_reducible]
private def kernel : Coeff X where
  val u := {
    X i := .of ((f.app u).f i).ker
    d i := kernelMap _ _ ((f.app u).comm i)
    d_d i x := Subtype.ext ((A.val u).d_d i x) }
  r u v := {
    f i := kernelMap _ _ (f.natural u v i)
    comm i x := Subtype.ext ((A.r u v).comm i x) }
  laws.r_id u i x := Subtype.ext (A.r_id u i x)
  laws.r_r u v w i x := Subtype.ext (A.r_r u v w i x)

private def inc : (kernel f).Hom A where
  app _ := ⟨fun _ => AddSubgroup.subtype _, fun _ _ => rfl⟩
  natural _ _ _ _ := rfl

lemma surjective_R
    (h : ∀ U (u : U ⟶ X) i, Surjective ((f.app u).f i))
    (i) : Surjective ((f.R S).f i) := by
  have s : Coeff.LocalSES S (inc f) f := Coeff.localSES_of fun U u _ j =>
    ⟨Subtype.val_injective,
     fun x => ⟨fun hx => ⟨⟨x, hx⟩, rfl⟩, by rintro ⟨y, rfl⟩; exact y.property⟩,
     h U u j⟩
  exact (s.R i).surj

lemma divisible_R (A : Coeff X) (m : ℕ)
    (h : ∀ U (u : U ⟶ X) i (x : (A.val u).X i), ∃ y, m • y = x)
    (i) (x : (A.R S).X i) : ∃ y, m • y = x := by
  obtain ⟨y, hy⟩ := surjective_R S (m • A.id) (by
    intro U u j z
    obtain ⟨a, rfl⟩ := h U u j z
    let e : A.Hom A →+ (A.val u).X j :=
      .mk' (fun g => (g.app u).f j a) (fun _ _ => rfl)
    exact ⟨a, map_nsmul e m A.id⟩) i x
  let e : A.Hom A →+ (A.R S).X i :=
    .mk' (fun g => (g.R S).f i y) (by intros; rw [Coeff.Hom.add_R]; rfl)
  have eid : e A.id = y := by change (A.id.R S).f i y = y; rw [Coeff.id_R]; rfl
  exact ⟨y, (show e (m • A.id) = m • y by rw [map_nsmul, eid]).symm.trans hy⟩

end Exact

namespace Divisible

variable (F : Psh X)

/-- Derived complex after the divisible replacement. -/
abbrev total : Coeff X := (complex F).derived S

lemma divisible_total (i) {m : ℕ} (hm : m ≠ 0) (x : (total S F).Ob.X i) : ∃ y, m • y = x :=
  divisible_R S (complex F) m (fun _ _ j => divisible _ j hm) i x

/-- From the original presheaf into the resolution. -/
def aug : F.one.Hom (total S F) := ((complex F).unit S).comp (coaug F)

lemma local_coaug : (coaug F).Local S := Coeff.Hom.local_of fun _ _ _ => qi _

lemma local_aug : (aug S F).Local S :=
  ((complex F).local_unit S).comp (local_coaug S F)

/-- Computes cohomology. -/
def iso (i) : F.H S i ≃+ (total S F).Ob.H i :=
  AddEquiv.ofBijective ((coaug F).HH S i) ((local_coaug S F).qi i)

lemma pull_iso {Y} (u : Y ⟶ X) (i x) :
    ((total S F).ρ u).H i (iso S F i x) =
      iso S (F.pull u) i (F.pullH S u i x) :=
  (coaug F).pullH S u i x

variable {F} {G : Psh X} (f : F.Hom G)

def totalMap : (total S F).Hom (total S G) := (morph f).derived S

lemma totalMap_iso (i x) :
    (totalMap S f).atX.H i (iso S F i x) = iso S G i (f.H S i x) := by
  have h := congrArg (fun g => g.HH S i) (natural f)
  rw [Coeff.Hom.comp_HH, Coeff.Hom.comp_HH] at h
  exact DFunLike.congr_fun h x

lemma totalMap_aug (i x) :
    (totalMap S f).atX.f i ((aug S F).atX.f i x) =
      (aug S G).atX.f i (f.one.atX.f i x) :=
  ((morph f).R_unit S i _).trans (congrArg _ (congrArg (fun g => g.atX.f i x) (natural f)))

end Divisible
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Textbook
