module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Adic.Image

/-! # Isomorphisms for adic systems -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory

variable {ℓ : ℕ} {S : Site} {X Y Z W : Spc}

namespace Adic

section iso

variable {A B C : Adic ℓ S X} {f : A.Hom B} {g : B.Hom C}

lemma Hom.pull_comp (g : B.Hom C) (f : A.Hom B) (u : Y ⟶ X) :
    (g.comp f).pull u = (g.pull u).comp (f.pull u) := rfl

lemma Hom.comp_assoc {D : Adic ℓ S X} (h : C.Hom D) (g : B.Hom C) (f : A.Hom B) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

namespace Hom.Bijective

lemma injective (hf : f.Bijective) : f.Injective := fun n => (hf n).injective

lemma surjective (hf : f.Bijective) : f.Surjective := fun n => (hf n).surjective

lemma pt (hf : f.Bijective) (p) : (f.pt p).Bijective := fun n => hf n p

lemma pull (hf : f.Bijective) (u : Y ⟶ X) : (f.pull u).Bijective :=
  fun n => (hf n).pull u

lemma comp (hg : g.Bijective) (hf : f.Bijective) : (g.comp f).Bijective :=
  fun n => (hg n).comp (hf n)

variable (hf : f.Bijective)

def symm (hf : f.Bijective) : B.Hom A where
  app n := (hf n).symm
  comm n := by
    ext p x
    simp only [Sh.Hom.comp_pt, AddMonoidHom.comp_apply]
    apply (hf n p).1
    rw [← f.comm_pt, Sh.Hom.Bijective.apply_symm_apply, Sh.Hom.Bijective.apply_symm_apply]

lemma bijective_symm : hf.symm.Bijective :=
  fun n => (hf n).bijective_symm

lemma symm_comp : hf.symm.comp f = A.id := by
  ext n; exact (hf n).symm_apply_apply ..

lemma comp_symm : f.comp hf.symm = B.id := by
  ext n; exact (hf n).apply_symm_apply ..

end Hom.Bijective

lemma bijective_id (A : Adic ℓ S X) : A.id.Bijective :=
  fun _ _ => Function.bijective_id

def Iso (A B : Adic ℓ S X) : Prop := ∃ f : A.Hom B, f.Bijective

namespace Iso

@[refl] lemma refl (A : Adic ℓ S X) : A.Iso A := ⟨_,A.bijective_id⟩

@[symm] lemma symm : A.Iso B → B.Iso A
  | ⟨_,hf⟩ => ⟨_,hf.bijective_symm⟩

lemma trans : A.Iso B → B.Iso C → A.Iso C
  | ⟨_,hf⟩, ⟨_,hg⟩ => ⟨_,hg.comp hf⟩

lemma pull (e : A.Iso B) (u : Y ⟶ X) : (A.pull u).Iso (B.pull u) := by
  obtain ⟨_,h⟩ := e; exact ⟨_,h.pull u⟩

lemma image (e : A.Iso B) (u : X ⟶ Y) (i) : (A.image u i).Iso (B.image u i) := by
  obtain ⟨_,h⟩ := e; exact ⟨_,h.image u i⟩

lemma obj (e : A.Iso B) (n) : (A.obj n).Iso (B.obj n) := by
  obtain ⟨_,h⟩ := e; exact ⟨_,h n⟩

end Iso

def cast (e : A = B) : A.Hom B := Eq.rec (motive := fun x _ => A.Hom x) A.id e

lemma bijective_cast (e : A = B) : (cast e).Bijective := by cases e; exact A.bijective_id

end iso

/-! ## Zero and exactness -/

variable {A B C D : Adic ℓ S X} {f : A.Hom B} {g : B.Hom C}

lemma Hom.bijective (i : f.Injective) (s : f.Surjective) : f.Bijective :=
  fun n p => ⟨i n p,s n p⟩

lemma Hom.Injective.comp (hg : g.Injective) (hf : f.Injective) : (g.comp f).Injective :=
  fun n p => (hg n p).comp (hf n p)

lemma Hom.Surjective.comp (hg : g.Surjective) (hf : f.Surjective) : (g.comp f).Surjective :=
  fun n p => (hg n p).comp (hf n p)

def Vanishes (A : Adic ℓ S X) : Prop := ∀ n p, Subsingleton ((A.obj n).pt p)

lemma Vanishes.iso (z : A.Vanishes) (e : A.Iso B) : B.Vanishes := by
  obtain ⟨_,h⟩ := e.symm
  exact fun n p => ⟨fun _ _ => (h n p).1 ((z n p).allEq _ _)⟩

namespace Exact

variable (s : Exact f g)
include s

lemma pt (q) : Tower.Exact (f.pt q) (g.pt q) :=
  fun n => s n q

lemma pull (u : Y ⟶ X) : Exact (f.pull u) (g.pull u) :=
  fun n p => s n (p.map u)

lemma injective (z : A.Vanishes) : g.Injective := by
  intro n p
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨y,rfl⟩ := (s n p x).mp hx
  rw [(z n p).allEq y 0, map_zero]

lemma surjective (z : C.Vanishes) : f.Surjective :=
  fun n p x => (s n p x).mp ((z n p).allEq _ _)

lemma pre {a : D.Hom A} (h : a.Surjective) : Exact (f.comp a) g := by
  intro n p x
  rw [s n p x]
  exact ⟨by rintro ⟨y,rfl⟩; obtain ⟨z,rfl⟩ := h n p y; exact ⟨z,rfl⟩,
    by rintro ⟨z,rfl⟩; exact ⟨_,rfl⟩⟩

lemma post {c : C.Hom D} (h : c.Injective) : Exact f (c.comp g) :=
  fun n p => (s n p).comp_injective _ (h n p) (map_zero ((c.app n).pt p))

lemma middle {b : D.Hom B} (h : b.Bijective) :
    Exact (h.symm.comp f) (g.comp b) := by
  intro n p x
  change (g.app n).pt p ((b.app n).pt p x) = 0 ↔ _
  rw [s n p]
  constructor
  · rintro ⟨y,hy⟩
    refine ⟨y,?_⟩
    change (h n).symm.pt p _ = _
    rw [hy]
    exact (h n).symm_apply_apply ..
  · rintro ⟨y,rfl⟩
    exact ⟨y,((h n).apply_symm_apply ..).symm⟩

end Exact

end Adic

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
