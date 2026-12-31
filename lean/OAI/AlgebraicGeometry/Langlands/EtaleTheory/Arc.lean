module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.LineDrop
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Spatial

/-!
# Rising support under proper image
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory NumberTheory.Langlands.AG Space Site Function
set_option autoImplicit false

namespace Sh

variable {X Y Z : Spc} {A B C : Sh etale X} {D : Sh etale Z}
variable {f : X ⟶ Y}

lemma Rises.transfer {g : Z ⟶ Y} (h : D.Rises g)
    (image : ∀ i q, Nontrivial ((A.image f i).pt q) → Nontrivial ((D.image g i).pt q))
    (point : ∀ p, Nontrivial (D.pt p) → ∃ r, Nontrivial (A.pt r) ∧ dimCl p.loc ≤ dimCl r.loc) :
    A.Rises f := by
  intro i q ne
  obtain ⟨p,n,e⟩ := h i q (image i q ne)
  obtain ⟨r,nr,g⟩ := point p n
  exact ⟨r,nr,e.trans (by gcongr)⟩

lemma Blank.rises (h : A.Blank) : A.Rises f := fun i q n =>
  (not_nontrivial_iff_subsingleton.mpr (h.image f i q) n).elim

lemma Exact.nt {a : A.Hom B} {b : B.Hom C} (s : Exact a b)
    (p) (h : Nontrivial (B.pt p)) : Nontrivial (A.pt p) ∨ Nontrivial (C.pt p) := by
  by_contra! k
  exact (not_nontrivial_iff_subsingleton.mpr (s.small p k.1 k.2)) h

lemma SES.rises {a : A.Hom B} {b : B.Hom C} (s : SES a b)
    (x : A.Rises f) (y : C.Rises f) : B.Rises f := by
  intro i q nt
  rcases (s.image_exact_middle f i).nt q nt with h|h
  · obtain ⟨p,n,k⟩ := x i q h
    exact ⟨p,(s p).1.nontrivial,k⟩
  · obtain ⟨p,n,k⟩ := y i q h
    exact ⟨p,(s p).3.nontrivial,k⟩

structure Arc (A : Sh etale X) (f : X ⟶ Y) (d : ℕ) (abs : Prop) : Prop where
  beam : A.Beam f d
  rises : abs → A.Rises f

variable {abs : Prop} {d d' : ℕ}

lemma Arc.mono (h : A.Arc f d abs) (e : d ≤ d') : A.Arc f d' abs :=
  ⟨h.beam.mono e,h.rises⟩

lemma Blank.arc (h : A.Blank) : A.Arc f d abs :=
  ⟨h.beam,fun _ => h.rises⟩

variable [Concrete]

lemma SES.arc {a : A.Hom B} {b : B.Hom C} (s : SES a b)
    (x : A.Arc f d abs) (y : C.Arc f d abs) : B.Arc f d abs :=
  ⟨s.beam x.beam y.beam,fun z => s.rises (x.rises z) (y.rises z)⟩

lemma Arc.transfer {g : Z ⟶ Y} (h : D.Arc g d abs)
    (image : ∀ i, ∃ a : (A.image f i).Hom (D.image g i), a.Injective)
    (point : abs → ∀ p, Nontrivial (D.pt p) → ∃ r, Nontrivial (A.pt r) ∧ dimCl p.loc ≤ dimCl r.loc) :
    A.Arc f d abs := by
  choose a e using image
  exact ⟨fun i => (h.beam i).sub _ (e i),
    fun x => (h.rises x).transfer (fun i q _ => (e i q).nontrivial) (point x)⟩

end Sh

/-- Uniform cohomological bound and constructibility, with optional support assertion. -/
def Arched {X Y : Spc} (f : X ⟶ Y) (ℓ d : ℕ) (abs : Prop) : Prop :=
  ∀ {n : ℕ} {A : Sh etale X}, A.Killed (ℓ^n) → A.Constructible → A.Arc f d abs

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
