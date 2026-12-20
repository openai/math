module
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.LitShadow
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.ZoneInstall
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Part
import OAI.NumberTheory.BSD.RADCOM.Tactic.Chase

/-! # Zoned vanishing of a global matrix on reduction -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet

variable (W : Coh) [W.Coords] {r : RP} {h : ℝ}

lemma lit_here : W.lit.Here := W.lit_line

lemma red_mask_unit (p : 0 ≤ h) (S : Zone r) :
    ((W.place r).redArr h (W.incl (W.lit.mask S h) 1)).im =
      (W.project S ((W.place r).tape h)).im := by
  rwₒ [(W.place r).im_redArr _ (B := 1), Place.reduce_one,
    W.lit_agrees.project S p]
  rfl

lemma red_mask_mul (p : 0 ≤ h) (S : Zone r) (A : W.C.Ob) :
    ((W.place r).redArr h (W.incl (W.lit.mask S h) 1 * A.id)).im =
      (W.project S ((W.place r).red h A)).im := by
  rw [Place.redArr_mul, Arr.im_mul, W.red_mask_unit p S, Place.red,
    W.project_left S ((W.place r).killed_tape p).isLocal, Arr.im_mul]

lemma mask_below (p : 0 ≤ h) (S : Zone r) {A : W.C.Ob} (a : W.Bundle A) :
    W.Below (W.lit.mask S h * A) A := by
  simpa using (W.lit.mask_right p S).mul a.below

lemma red_mask (p : 0 ≤ h) (S : Zone r) {A : W.C.Ob} (a : W.Bundle A) :
    ((W.place r).redArr h (W.incl (W.lit.mask S h * A) A)).im =
      (W.project S ((W.place r).red h A)).im := by
  have e := (W.lit.mask_right p S).incl_mul a.below
  rw [one_mul,W.incl_self a] at e
  rw [e, W.red_mask_mul p]

/-- Enlarging target. -/
lemma Place.Specializes.enlarge {W : Coh} [W.Strict] {v : W.Place}
    {A B D : W.C.Ob} {f : W.G.Arr} {g : W.C.Arr}
    (s : v.Specializes h A B f g) (b : W.Below B D) (ext : v.Extended) :
    v.Specializes h A D f (v.redArr h (W.incl B D) ⊚ g) := by
  have t := (b.toIntegral.specializes v s.nonneg).comp s ext
  rwₒ [Arr.id_comp] at t
  exact t

lemma shadow_killed (S : Zone r) {A B : W.C.Ob} (b : W.Bundle B) {f : W.G.Arr}
    (s : (W.place r).Specializable h A (W.lit.mask Sᶜ h * B) f) :
    ((W.place r).shadow h A B f).im ≤ (W.project S ((W.place r).red h B)).ker := by
  have p := s.nonneg
  rw [(s.specializes.enlarge (W.mask_below p Sᶜ b) (W.extended r)).shadow,
    W.ker_project S ((W.place r).killed_red p B).isLocal, ← W.red_mask p Sᶜ b]
  chase

open Mold Budget
variable {X Y : Mold} {A : X.Mat Y} {c : ℝ}

lemma lit_shadow_killed (S : Zone r) (p : 0 ≤ h)
    (ha : A.Global ⊤) (hl : A.Local (⊤ : Zone r) c)
    (err : ∀ v ∈ S, Low v (c-h) (entries A)) :
    let B := (W.place r).shift c (W.lit.obj Y)
    ((W.place r).shadow h (W.lit.obj X) B (W.lit.map A)).im ≤
      (W.project S ((W.place r).red h B)).ker := by
  apply W.shadow_killed
  · simpa using W.lit.bundle ha.tgt
  rw [Twist.mask,compl_compl,Place.shift,← W.lit_line,← mul_assoc,← W.lit.all_add]
  apply W.lit_specializable_bill p ha
  intro v
  by_cases hv : v ∈ S
  · simpa [Zone.bill_mem hv,neg_add_eq_sub] using err v hv
  · simpa [Zone.bill_notMem hv] using hl.low_all v

end OAI.NumberTheory.BSD.RADCOM.Coh
