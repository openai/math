module

public import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.FlagJump
public import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.ApproxFlag
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.Basic.Frames

/-!
# Rank-one weights
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.MumfordTate

open Period Matrix OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags FlagInterpolation
open scoped Matrix.Norms.Elementwise

open Nonstandard Availability

open Grid
variable [M : World] [Arith M] {I : Type} [DecidableEq I] [Fintype I]
variable {p : ★ℝ → Prop} {i j : I}

variable [Alcove p]

lemma slot_split {P : GL I (★ℂ)} {w : I → ℤ} {v : Matrix I Unit (★ℂ)}
    {n : ℤ} (a : I) (ha : w a = n)
    (h : ∀ b, w b < n → (P⁻¹.val * v) b () = 0)
    (nz : (P⁻¹.val * v) a () ≠ 0)
    (c : Holds p ((P⁻¹.val * v) a ())⁻¹)
    (r : MaxEntry p (eye _ a * P⁻¹.val)) :
    SplitMono p (ModuleFlag.jump n) (push P.val (FlagInterpolation.std w)) v := by
  rw [FlagGeneration.jump_framed]; change SplitMono p (push 1 _) _ _
  rw [push_one]
  let t := ((P⁻¹.val * v) a ())⁻¹ • eye (★ℂ) a
  have s : Split (FlagInterpolation.std (fun _ => n)) (FlagInterpolation.std w) (P⁻¹.val * v) t := by
    constructor
    · ext ⟨⟩ ⟨⟩
      unfold t; rw [ Matrix.smul_mul]
      rw [Matrix.smul_apply, Matrix.mul_apply (M:=eye _ a)]
      simpa [eye_apply] using inv_mul_cancel₀ nz
    · apply maps_std.mpr; rintro b ⟨⟩ e; exact h b (sub_neg.mp e)
    · apply maps_std.mpr; rintro ⟨⟩ b e
      unfold t
      rw [Matrix.smul_apply,eye_apply, ite_eq_right (show b ≠ a by
        apply ne_of_apply_ne w; rw [ha]; exact (sub_neg.mp e).ne'), smul_zero]
  have f := (Split.forward _ P).comp s
  rw [← Matrix.mul_assoc, P.mul_inv,Matrix.one_mul] at f
  refine ⟨_,f,?_⟩
  unfold t; rw [Matrix.smul_mul]
  exact r.smul c

def polarity {R : Type} [Neg R] (z : R) (a : Bool) := if a then -z else z

variable {B : ℕ} {z : ★ℂ} (d : i ≠ j)

lemma leap_both (c : Holds p z) : Both p (leap d z) := by
  have h {t : ★ℂ} (v : Holds p t) : MaxEntry p (transvection i j t) := by
    refine MaxEntry.one.add ?_
    intro a b
    rw [single_apply]; split
    · exact v
    · exact .zero
  exact ⟨h c,h c.neg⟩

def tolling (B : ℕ) (a b : Bool) : ℤ := if a = b then B+1 else B

lemma blip_split {P : GL I (★ℂ)} (g : Both p P)
    (nz : z ≠ 0) (h : Holds p z) (m : Holds p (2*z)⁻¹)
    (a b : Bool)
    {v : Matrix I Unit (★ℂ)}
    (u : (P⁻¹.val * v) i () = polarity z b)
    (w : (P⁻¹.val * v) j () = 1) :
    SplitMono p (ModuleFlag.jump (tolling B a b))
      (push P.val (flagDifference d B (polarity z a))) v := by
  let Q := P * leap d (polarity z a)
  have cheap : Both p Q := g.mul (leap_both d (by cases a; exact h;exact h.neg))
  have col l : MaxEntry p (eye _ l * Q⁻¹.val) :=
    (max_basisMap (p:=p) _).transpose.mul cheap.back
  have eq : Q⁻¹.val * v = transvection i j (-(polarity z a)) * (P⁻¹.val * v) := by
    unfold Q
    rw [_root_.mul_inv_rev, Units.val_mul, Matrix.mul_assoc]
    rfl
  have x : (Q⁻¹.val * v) i () = polarity z b - polarity z a := by
    rw [eq, transvection_mul_apply_same,u,w,mul_one,sub_eq_add_neg]
  change SplitMono _ _ (push _ (push _ _)) _
  rw [← push_mul]; change SplitMono _ _ (push Q.val _) _

  unfold tolling; split
  next e =>
    have r : (Q⁻¹.val * v) j () = 1 := by
      rw [eq, transvection_mul_apply_of_ne _ _ _ _ (Ne.symm d),w]
    apply slot_split j (ite_eq_right (Ne.symm d)) _ (by rw [r]; exact one_ne_zero)
      (by rw [r, inv_one]; exact .one) (col _)
    intro l lt
    obtain rfl : l = i := by unfold crest at lt; split at lt; assumption; omega
    rw [x,e,sub_self]
  next e =>
    have y : (Q⁻¹.val * v) i () = polarity (2*z) b := by
      rw [x]; cases a <;> cases b <;> simp [polarity] at * <;> ring
    refine slot_split i (ite_eq_left rfl)
      (fun _ lt => by unfold crest at lt; split at lt <;> omega) ?_ ?_ (col _)
    · rw [y]; unfold polarity; split <;> simp [nz]
    · rw [y]; unfold polarity; split
      · rw [inv_neg]; exact m.neg
      · exact m

variable {q : ★ℝ → Prop} [AddCut q] [MulTo q p q]

lemma blip_blur {P : GL I (★ℂ)} (g : Both p P)
    (h : Holds p z) {y} (r : Holds q (y - z)) (c : BoundLE q p) :
    NearFlags q (push P.val (flagDifference d B y)) (push P.val (flagDifference d B z)) := by
  refine NearFlags.act (NearFlags.framed _ ?_ (leap_both d ?_) (leap_both d h)) g
  · change MaxEntry q ((1 + Matrix.single i j y) - (1 + Matrix.single i j z))
    rw [add_sub_add_left_eq_sub]
    intro a b; rw [Matrix.sub_apply, Matrix.single_apply, Matrix.single_apply]
    split
    · exact r
    rw [sub_zero]; exact .zero
  rw [← sub_add_cancel y z]
  exact (r.relax c).add h

end OAI.AlgebraicGeometry.ZilberPink.MumfordTate
