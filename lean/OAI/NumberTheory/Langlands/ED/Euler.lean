module

public import OAI.NumberTheory.Langlands.ED.SquareRect
public import OAI.NumberTheory.Langlands.ED.PencilExtension
import OAI.NumberTheory.Langlands.ED.Target.TargetBasic
import OAI.NumberTheory.Langlands.ED.Width.WidthCone

/-! # Euler polynomial for pencil modules -/

public section

namespace OAI.NumberTheory.Langlands.ED

universe u

open scoped Ac

variable {C : Ac.{u}} {T : Target C} {f : C → ℝ}

theorem AdditiveFor.bip (hf : AdditiveFor T f) (ht : T.Effective) (X Y : C) :
    f (bip X Y) = f X + f Y :=
  hf (ht.short_inl X Y)

theorem AdditiveFor.iso (hf : AdditiveFor T f) (ht : T.Effective)
    {X Y : C} (i : IsoA X Y) : f X = f Y := by
  have h := hf (ht.iso (ht.short_inl X X) i (.refl _) (.refl _)
    (i' := i.inv ≫ₐ bip.inl) (p' := bip.snd) (by simp [IsoA.refl]) (by simp [IsoA.refl]))
  rw [hf.bip ht] at h
  exact add_right_cancel h

variable [Division] {d : Type} [Fintype d]
variable {D : Set (Width d)} {A : Diagram d C} {P : Matrix d d ℂ → ℂ}

theorem IsEuler.real (hp : IsEuler f D A P) (hd : Upper D) : RealPoly P :=
  hp.poly.real_upper hd (fun W h => by rw [hp.eval h, Complex.conj_ofReal])

/-- To identify an Euler polynomial, it suffices to check agreement; the second
polynomial need not separately satisfy `Rect`. -/
theorem IsEuler.eq_of_eval (hp : IsEuler f D A P) (hd : Upper D)
    {Q : Matrix d d ℂ → ℂ} (hq : Poly Q)
    (h : ∀ W ∈ D, Q W.mat = f (A W)) : P = Q :=
  hp.poly.ext_upper hq hd fun W hw => by rw [hp.eval hw, h W hw]

theorem isEuler_of_exists (h : ∃ P, IsEuler f D A P) : IsEuler f D A (euler f D A) := by
  rw [euler, dite_eq_left h]
  exact h.choose_spec

theorem IsEuler.euler_eq (hp : IsEuler f D A P) (hd : Upper D) : euler f D A = P :=
  (isEuler_of_exists ⟨P,hp⟩).eq_of_eval hd hp.poly fun _ => hp.eval

variable [PencilExtension.{u}]

theorem IsPencil.squareLaw (ha : IsPencil T D A) (ht : T.Effective) (hd : Upper D)
    (hf : AdditiveFor T f) : SquareLaw D (fun W => f (A W)) := by
  intro W hw x q hq
  obtain ⟨_, _, _, _, h⟩ := PencilExtension.square.{u} W x q hq
  have hu := (Width.nonneg_sq x).smul hq
  have e := hf (h ht ha hw (hd.add hw hu) (hd.add (hd.add hw hu) hu))
  rw [hf.bip ht] at e
  dsimp only
  exact_mod_cast e

/-- Euler polynomial theorem in the setting used here. -/
theorem IsPencil.isEuler (ha : IsPencil T D A) (ht : T.Effective) (hd : Upper D)
    (hf : AdditiveFor T f) : IsEuler f D A (euler f D A) := by
  obtain ⟨P,hp,ep⟩ := (ha.squareLaw ht hd hf).exists_rect hd
  exact isEuler_of_exists ⟨P,hp,ep⟩

end OAI.NumberTheory.Langlands.ED
