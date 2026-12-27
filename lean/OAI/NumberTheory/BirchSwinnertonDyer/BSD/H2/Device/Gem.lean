module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Device
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Token

/-!
# Device coherence via tokens

Token-extensionality for state equalities. Usage:

    gem_ext
    intros
    simp only [..., Device.gem_act, Device.gem_tensor, ...]
    ac_rfl

Often plain `simp` works. See examples at end.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory MonoidalCategory

namespace BSD.H2.Device

open SharedCat

variable {C : Type*} [Category C] [MonoidalCategory C] [SymmetricCategory C]
variable (X : Device C)


namespace Gem

/-- The pair before taking iso quotient. -/
structure Pre where
  A : C
  t : Token A
  x : X.pt A

variable {X}

def setoid : Setoid (Pre X) where
  r p q := ∃ f : p.A ≅ q.A, Token.ap f.hom p.t = q.t ∧ f ◃ p.x = q.x
  iseqv := {
    refl := fun p ↦ ⟨Iso.refl _, by simp⟩
    symm := by
      rintro p q ⟨f,h,k⟩
      exact ⟨f.symm, by rw [← h]; simp, by rw [← k]; simp⟩
    trans := by
      rintro p q r ⟨f,h,k⟩ ⟨g,h',k'⟩
      exact ⟨f ≪≫ g, by simp [h,h'], by simp [k,k']⟩
  }

end Gem

/-- A token/state pair up to iso. -/
def Gem := Quotient (Gem.setoid (X := X))

variable {X} {A B D E : C}

/-- Record the joint iso-orbit. -/
def gem (t : Token A) (x : X.pt A) : X.Gem :=
  Quotient.mk _ ⟨_,t,x⟩

theorem gem_eq_iff (t : Token A) (x : X.pt A) (u : Token B) (y : X.pt B) :
    gem t x = gem u y ↔ ∃ f : A ≅ B, Token.ap f.hom t = u ∧ f ◃ x = y :=
  ⟨Quotient.exact,fun h ↦ Quotient.sound h⟩

@[simp] theorem gem_act (f : A ≅ B) (x : X.pt A) (u : Token B) :
    gem u (f ◃ x) = gem (Token.ap f.inv u) x :=
  (gem_eq_iff ..).mpr ⟨f.symm,rfl,by simp⟩


instance : Mul X.Gem where
  mul := Quotient.lift₂
    (fun (p q : Gem.Pre X) ↦ gem (p.t.tensor q.t) (p.x ⊗ₛ q.x)) (by
      rintro p p' q q' ⟨f,h,k⟩ ⟨g,h',k'⟩
      rw [gem_eq_iff]
      exact ⟨f ⊗ᵢ g, by simp [h,h'], by simp [k,k']⟩)

@[simp] theorem gem_tensor (t : Token A) (u : Token B) (x : X.pt A) (y : X.pt B) :
    gem (t.tensor u) (x ⊗ₛ y) = gem t x * gem u y := rfl

@[elab_as_elim, cases_eliminator, induction_eliminator]
theorem gem_ind {motive : X.Gem → Prop} (z : X.Gem)
    (mk : ∀ {A} (t : Token A) (x : X.pt A), motive (gem t x)) : motive z :=
  Quotient.inductionOn z (fun p ↦ mk p.t p.x)

instance : CommSemigroup X.Gem where
  mul_assoc x y z := by
    cases x; cases y; cases z
    simp_rw [← gem_tensor]
    rw [gem_eq_iff]
    exact ⟨α_ _ _ _, by simp⟩
  mul_comm x y := by
    cases x; cases y
    rw [←gem_tensor,←gem_tensor,gem_eq_iff]
    exact ⟨β_ _ _, by simp⟩

theorem gem_inj {t : Token A} {lo hi} (ht : t.Fresh lo hi) :
    Function.Injective (fun x : X.pt A ↦ gem t x) := by
  intro x y h
  obtain ⟨f,a,b⟩ := (gem_eq_iff ..).mp h

  obtain ⟨s,_,e,rfl⟩ := ht
  have g : f = Iso.refl _ := by
    ext
    rw [← cancel_epi e.hom]
    simpa using a
  simpa [g] using b

theorem gem_test {x y : X.pt A} {P : Type*} {t : P → Token A} (h : Token.Generates t)
    (eqs : ∀ p, gem (t p) x = gem (t p) y) : x = y := by
  obtain ⟨_,_,p,hp⟩ := h 0
  exact gem_inj hp (eqs p)

/-- Reduce equality of states to equality on all pure tokens;
see also `token_ext`. -/
macro "gem_ext" : tactic => `(tactic|
  (apply gem_test
   · token_gen
   token_curry))

@[simp] theorem ap_shuffle4 (a : Token A) (b : Token B) (d : Token D) (e : Token E) :
    Token.ap (shuffle4 A B D E).hom ((a.tensor b).tensor (d.tensor e)) =
      (a.tensor d).tensor (b.tensor e) := by simp [shuffle4]

@[simp] theorem ap_shuffle4_inv (a : Token A) (b : Token B) (d : Token D) (e : Token E) :
    Token.ap (shuffle4 A B D E).inv ((a.tensor d).tensor (b.tensor e)) =
      (a.tensor b).tensor (d.tensor e) := by simp [shuffle4]

@[simp] theorem ap_flipSnd (a a' : Token A) (b b' : Token B) :
    Token.ap (flipSnd A B).hom ((a.tensor b).tensor (a'.tensor b')) =
      (a.tensor b').tensor (a'.tensor b) := by simp [flipSnd]

@[simp] theorem ap_flipSnd_inv (a a' : Token A) (b b' : Token B) :
    Token.ap (flipSnd A B).inv ((a.tensor b).tensor (a'.tensor b')) =
      (a.tensor b').tensor (a'.tensor b) := by simp [flipSnd]


theorem swap_iff_gem (x : X.pt (A ⊗ B)) :
    Swap x ↔ ∀ (a a' : Token A) (b b' : Token B),
      gem (a.tensor b') x * gem (a'.tensor b) x =
        gem (a.tensor b) x * gem (a'.tensor b') x := by
  unfold Swap
  constructor
  · intro h a a' b b'
    simpa using congrArg (gem ((a.tensor b).tensor (a'.tensor b'))) h
  · intro h
    gem_ext
    intro a b a' b'
    simpa using h a a' b b'

/-! ## Coherent backgrounds

A common zero assignment (or any coherent family) gives a unit.
-/

def background (c : X.Family) (t : Token A) := gem t (c A)

namespace Coherent

variable {c : X.Family}

theorem background_ap (hc : Coherent c) (e : A ≅ B) (t : Token A) :
    background c (Token.ap e.hom t) = background c t := by
  unfold background
  rw [← hc.act e]
  simp

theorem background_tensor (hc : Coherent c) (t : Token A) (u : Token B) :
    background c (t.tensor u) = background c t * background c u := by
  simp [background,hc.tensor]

theorem unitor (hc : Coherent c) (x : X.pt A) :
    (ρ_ A) ◃ (x ⊗ₛ c _) = x := by
  -- follows from cancellation by tensoring with cUnit and associativity

  let t := background c Token.unit
  have ht : t*t = t := by
    unfold t
    rw [← hc.background_tensor, ← hc.background_ap (ρ_ _)]
    simp
  rw [← ten_right_inj _ _ (c (𝟙_ C))]
  gem_ext
  intro a
  simp
  change gem a x * t * t = gem a x * t
  rw [mul_assoc,ht]

theorem gem_mul_unit (hc : Coherent c) (z : X.Gem) :
    z * background c Token.unit = z := by
  cases z with
  | @mk A t x =>
    have := congrArg (gem t) (hc.unitor x)
    simpa [background] using this

end Coherent

/-! ## Examples -/

example (x : X.pt (A ⊗ B)) (y : X.pt (D ⊗ E)) :
    (_ ◁ᵢ β_ B E) ◃ (shuffle4 ..) ◃ (x ⊗ₛ y) =
      ((β_ D A) ▷ᵢ _) ◃ (shuffle4 ..) ◃ (y ⊗ₛ x) := by
  gem_ext; intros
  simp
  ac_rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Device
