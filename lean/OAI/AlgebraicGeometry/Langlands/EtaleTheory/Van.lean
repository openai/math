module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.StrictLocal.Strict
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Killed
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Invertible
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh.Sub

/-!
# The vanishing property V

For morphisms, ask for the following after base change to
arbitrary strict local rings (with ℓ invertible):
cohomology of any ℓ-killed sheaf zero over the closed fiber vanishes.
-/

@[expose] public section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory Site NumberTheory.Langlands.AG Space

variable {X Y : Spc} {R : Type} [CommRing R]

def Site.Pt.Closed (p : etale.Pt (spec R)) : Prop :=
  IsLocalHom (ringOfSpec (S := p.F) p.x)

def Sh.Away (A : Sh etale X) (f : X ⟶ spec R) : Prop :=
  ∀ p, (p.map f).Closed → Subsingleton (A.pt p)

def Here (ℓ : ℕ) (f : X ⟶ spec R) : Prop :=
  ∀ (A : Sh etale X), A.Killed ℓ → A.Away f → ∀ i, Subsingleton (A.H i)

def Van (ℓ : ℕ) (f : X ⟶ Y) : Prop :=
  ∀ {R : Type} [CommRing R] [IsLocalRing R] [StrictLocal R]
    {u : spec R ⟶ Y} {V} {v : V ⟶ X} {g : V ⟶ spec R},
    IsPullback v g f u → IsUnit (ℓ : R) → Here ℓ g

variable {ℓ : ℕ}

lemma Van.base {f : X ⟶ Y} (h : Van ℓ f)
    {X' Y'} {v : X' ⟶ X} {g : X' ⟶ Y'} {u : Y' ⟶ Y} (sq : IsPullback v g f u) :
    Van ℓ g :=
  fun sq' => h (sq'.paste_horiz sq)

variable {f : X ⟶ spec R} {A B : Sh etale X}

lemma Sh.Away.mono (h : B.Away f) {a : A.Hom B} (i : a.Injective) :
    A.Away f := fun p hp => have := h p hp; (i p).subsingleton

lemma Sh.Away.epi (h : A.Away f) {a : A.Hom B} (s : a.Surjective) :
    B.Away f := fun p hp => have := h p hp; (s p).subsingleton

lemma Here.pow (h : Here ℓ f) (n) : Here (ℓ^n) f := by
  induction n with
  | zero =>
    exact fun A k => h A (k.dvd (by simp))
  | succ n ih =>
    intro A k off i
    let a := ℓ • A.id
    have left : a.ker.obj.Killed ℓ := by
      intro p x
      have e : (ℓ • A.id).pt p x.1 = 0 := x.2
      rw [Sh.Hom.nsmul_pt] at e
      exact Subtype.ext e
    have right : a.range.obj.Killed (ℓ^n) := by
      rintro p ⟨_,x,rfl⟩
      apply Subtype.ext
      change (ℓ^n : ℕ) • (ℓ • A.id).pt p x = 0
      rw [Sh.Hom.nsmul_pt]
      exact (mul_smul _ ℓ x).symm.trans (k p x)
    suffices ∀ x : A.H i, x = 0 from ⟨fun x y => (this x).trans (this y).symm⟩
    intro x
    obtain ⟨y,rfl⟩ := (a.ses_factor.exact_middle i x).mp
      ((ih _ right (off.mono a.range.injective) i).allEq _ _)
    rw [(h _ left (off.mono a.ker.injective) i).allEq y 0,map_zero]

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
