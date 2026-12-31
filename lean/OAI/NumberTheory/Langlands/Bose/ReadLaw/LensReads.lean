module

public import OAI.NumberTheory.Langlands.Bose.Lens.LensSheet
public import OAI.NumberTheory.Langlands.Bose.ReadAPI

/-! # Deleting and installing lenses -/

public section
namespace OAI.NumberTheory.Langlands.Bose.ReadLaw

open Tensor _root_.MeasureTheory

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
  {p : Price Space K} {τ b} {s : Back Space K A} (H : ReadLaw p τ b s)
  {x : Sheet Space A} {y : A} {l : Lens Space} {g f : Space → ℝ}

include H

theorem lens_del {r} (hl : l.Valid r) (y : A) : Under p s 1 (l.sheet b y) := by
  induction l using Lens.inductionOn with
  | nil => exact Under.refl _
  | cons m l ih =>
    obtain ⟨⟨hm,_⟩,hl⟩ := Lens.valid_cons.mp hl
    simpa only [one_mul, Lens.sheet_cons] using (H.mask_del m hm y).mul (ih hl)

theorem lens_read {r} (hl : l.Valid r) (h : Reads p b s x y g) :
    Reads p b s (x * l.sheet b y) y (l.profile g) := by
  induction l using Lens.inductionOn with
  | nil => simpa only [Lens.profile_nil, Lens.sheet_nil, mul_one] using h
  | cons m l ih =>
    obtain ⟨⟨hm,_⟩,hl⟩ := Lens.valid_cons.mp hl
    rw [Lens.sheet_cons, mul_left_comm]
    exact H.max ((H.mask_read m hm y).right _) ((ih hl).left _)

theorem upgrade_del (hl : l.Upgrade g f) (y : A) : Under p s 1 (l.sheet b y) :=
  H.lens_del hl.1 y

theorem upgrade_read (hl : l.Upgrade g f) (h : Reads p b s x y g) :
    Reads p b s (x * l.sheet b y) y f :=
  hl.2 ▸ H.lens_read hl.1 h

theorem upgrade_pay (hl : l.Upgrade g f) (h : Reads p b s x y g) :
    Pays p s x (l.sheet b y) (∫ z, f z - g z ∂(beta b)) :=
  hl.2 ▸ H.lens_pay h l hl.1

theorem upgrade_free (hl : l.Upgrade g f) (h : Reads p b s x y f) :
    Free p s x (l.sheet b y) := by
  simpa only [sup_idem, sub_self, integral_zero, pays_zero]
    using H.upgrade_pay (hl.mono hl.le) h

end OAI.NumberTheory.Langlands.Bose.ReadLaw
