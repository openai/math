module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Parapet.Gauze.Coarse.Add
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Parapet.Gauze.Ceiling

/-!
Feedback through a tilted purchase.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace Parapet.Gauze

open Oscillator OC Literal Filter
open scoped NNRat
variable {p : ℕ} [Fact p.Prime] {N L L' : Type}
variable {Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L} [∀ n, Finite (Ls n)]
variable [Finite L] [Finite L']


open Assembly Model _root_.MeasureTheory
open scoped RealInnerProductSpace

variable {D : Stage p N κ} {M : Model D.rawData}
variable {w v : World D} {a : Apt N} {X Y Z : Raw p Ls}
variable {z ℓ q : Plane} {c b d R : ℝ}

private lemma boot (s : ℝ → Prop) (low : ∃ r, s r)
    (mono : ∀ r d, d ≤ r → s r → s d)
    (closed : ∀ r, (∀ d < r, s d) → s r)
    (more : ∀ r < b, s r → ∃ d > r, s d) :
    s b := by
  by_contra e
  have bound : BddAbove {r | s r} := ⟨b,fun r hr => by
    by_contra! h
    exact e (mono _ _ h.le hr)⟩
  have m := closed (sSup {r | s r}) (fun d hd => by
    obtain ⟨_,h,i⟩ := exists_lt_of_lt_csSup low hd
    exact mono _ _ i.le h)
  obtain ⟨_,h,i⟩ := more _ (lt_of_not_ge fun l => e (mono _ _ l m)) m
  exact h.not_ge (le_csSup bound i)

variable [Engine] [Nontrivial N] [Good M]
variable [Bose.SlabAPI]

lemma bootstrap (hx : w.Compact X) (hy : w.Compact Y)
    (capped : Ceiling M a w X ℓ R) (band : Ceiling M a w (X-Y) ℓ c)
    (h : Coarse w (a.site z) X b) (low : Coarse w (a.site z) Y d)
    (c0 : 0 < c) (sep : c < R) {k} (k0 : 0 < k)
    (high : Posted M a w Y (eval (z-k • ℓ,b+k*c))) :
    Posted M a w Y (eval (z,b)) := by
  refine Coarse.posted ?_ hy high (lt_add_of_pos_right _ (by positivity))
  refine boot (Coarse w _ Y) ⟨_,low⟩ (fun _ _ e h => h.mono e)
    (fun _ => coarse_of_lt) ?_
  intro r e j
  obtain ⟨t,t0,balance⟩ : ∃ t : ℝ, 0 < t ∧ b-t*R = r-t*c := by
    have p := sub_pos.mpr sep
    refine ⟨(b-r)/(R-c),div_pos (sub_pos.mpr e) p,?_⟩
    linarith only [div_mul_cancel₀ (b-r) p.ne']

  have sub := (h.mono e.le).sub j hx hy
  have s := h.shift hx capped t0.le
  rw [balance] at s
  have l := s.sub (sub.shift (hx.sub hy) band t0.le) hx (hx.sub hy)
  rw [sub_sub_cancel] at l

  let u := t/(k+t)
  have pos : 0 < k+t := by positivity
  have u0 : 0 < u := div_pos t0 pos
  have u1 : u ≤ 1 := by unfold u; rw [div_le_iff₀ pos]; linarith
  have g : (1-u)*t = u*k := by
    have : u * (k+t) = t := div_mul_cancel₀ _ pos.ne'
    linarith

  have m := l.interpolate (coarse_posted hy high) ⟨u0.le,u1⟩
  rw [smul_add,smul_sub,smul_smul,smul_smul,g,sub_eq_add_neg (u • z),add_comm (u • z) (-_)] at m
  rw [← add_assoc,add_neg_cancel_right,← add_smul,sub_add_cancel,one_smul] at m
  exact ⟨_,by linarith only [congrArg (·*c) g,mul_pos u0 (sub_pos.mpr e)],m⟩

end Parapet.Gauze

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
