module
public import OAI.NumberTheory.BSD.RADCOM.C02.Enlarge.Raise.Atom
public import OAI.NumberTheory.BSD.RADCOM.C02.Enlarge.Raise.Shear

/-!
# Coats of fixed families

A coat is indexed by a word spelling the layers of meets and joins
used on top of atoms. The coats form a directed system. They have
common lengths via shear contrast; hence there are common distances
on their union.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Enlarge.Raise

open OAI.NumberTheory.HeckeWeil G AR C02 Mark Web Lat Loose Filter
open scoped Classical Topology

variable {F : Frame} [Copies F] {S : Signals F}
  {τ : Type} {σ : Type 1} {r : σ → Meter S τ}
  {X Y : Mark.frame F τ}

inductive Coat (d : Ink r) : List Bool → Family r X → Prop
  | nil {x} : Atom d x → Coat d [] x
  | step (b : Bool) {l x y} : Coat d l x → Coat d l y →
      Coat d (b :: l) (fun a => pick b (x a) (y a))

namespace Coat
variable {d : Ink r} {l : List Bool} {x : Family r X} (hx : Coat d l x)
include hx

lemma tiny : Tiny X.1 := by
  induction hx with
  | nil hx => exact hx.tiny
  | step _ _ _ h => exact h

lemma capped (a) : Capped (x a) := by
  induction hx with
  | nil hx => exact hx.capped a
  | step b _ _ h k =>
    cases b
    · exact h.inf k
    · exact h.sup k

lemma mono {m} (h : List.Sublist l m) : Coat d m x := by
  induction h generalizing x with
  | slnil => exact hx
  | cons b _ ih =>
    convert step b (ih hx) (ih hx) using 1
    funext a
    cases b <;> simp [pick]
  | cons_cons b _ ih =>
    obtain (_|⟨_,hy,hz⟩) := hx
    exact step b (ih hy) (ih hz)

lemma map (m : List Bool) (f : ∀ a, (r a).W X → (r a).W Y)
    (hi : ∀ a x y, f a (x ⊓ y) = f a x ⊓ f a y)
    (hs : ∀ a x y, f a (x ⊔ y) = f a x ⊔ f a y)
    (ha : ∀ {x}, Atom d x → Coat d m (fun a => f a (x a))) :
    Coat d (l ++ m) (fun a => f a (x a)) := by
  induction hx with
  | nil hx => exact ha hx
  | step b _ _ h k =>
    rw [List.cons_append]
    convert step b h k using 1
    funext a
    cases b
    · exact hi ..
    · exact hs ..

lemma map₀ (f : ∀ a, (r a).W X → (r a).W Y)
    (hi : ∀ a x y, f a (x ⊓ y) = f a x ⊓ f a y)
    (hs : ∀ a x y, f a (x ⊔ y) = f a x ⊔ f a y)
    (ha : ∀ {x}, Atom d x → Atom d (fun a => f a (x a))) :
    Coat d l (fun a => f a (x a)) := by
  simpa using hx.map [] f hi hs (fun h => .nil (ha h))

lemma act (g : X ⟶ᵍ Y) : Coat d l (fun a => g ▷ᵍ x a) :=
  hx.map₀ (fun _ t => g ▷ᵍ t) (fun _ => act_inf g) (fun _ => act_sup g) (fun h => h.act g)

lemma slide (s : ℝ) : Coat d l (fun a => shift (x a) s) :=
  hx.map₀ (fun _ t => shift t s) (fun _ _ _ => shift_inf ..)
    (fun _ _ _ => shift_sup ..) (fun h => h.slide s)

lemma ten {m} {y : Family r Y} (hy : Coat d m y) :
    Coat d (l ++ m) (fun a => x a ⊗ᵍ y a) :=
  hx.map m (fun a t => t ⊗ᵍ y a) (fun _ _ _ => inf_ten ..)
    (fun _ _ _ => sup_ten ..) (fun {z} hz =>
      hy.map₀ (fun a t => z a ⊗ᵍ t) (fun _ => ten_inf _)
        (fun _ => ten_sup _) (fun h => hz.prod h))

lemma ten_atom {y : Family r Y} (hy : Atom d y) :
    Coat d l (fun a => x a ⊗ᵍ y a) := by simpa using hx.ten (.nil hy)

omit hx

lemma mix (I : Slots) {x : Family r (I ▤ X)} (hx : Coat d l x) (ht : Tiny X.1) (g : I.GLQ) :
    Coat d l (fun a => lmix I g (x a)) :=
  hx.map₀ (fun _ => lmix I g) (fun _ => lmix_inf I g) (fun _ => lmix_sup I g) (atom_mix I ht g)

lemma asAtom {x : Family r X} (hx : Coat d [] x) : Atom d x := by cases hx; assumption

lemma stack (I : Slots) {x : I → Family r X} (hx : ∀ i, Coat d l (x i)) :
    Coat d l (fun a => lstk I (x · a)) := by
  induction l generalizing x with
  | nil => exact Coat.nil (atom_stack I (fun i => (hx i).asAtom))
  | cons b l ih =>
    have split (w : Family r X) (hw : Coat d (b :: l) w) :
        ∃ y z, Coat d l y ∧ Coat d l z ∧ w = fun a => pick b (y a) (z a) := by
      cases hw with
      | step _ h k => exact ⟨_,_,h,k,rfl⟩
    choose y z hy hz eq using fun i => split _ (hx i)
    rw [funext eq]
    convert step b (ih hy) (ih hz) using 1
    funext a
    cases b
    · exact lstk_inf ..
    · exact lstk_sup ..

include hx

lemma duo {y} (hy : Coat d l y) : Coat d l (fun a => x a ⊕ₘ y a) := by
  convert stack .two (x := vec x y) (by intro i; cases i; exact hx; exact hy) using 1
  funext a; unfold lpair; congr 1; funext i; cases i <;> rfl

lemma shear {y} (hy : Coat d l y) : Coat d l (fun a => lshear (x a) (y a)) :=
  mix _ (hx.duo hy) hx.tiny _

omit hx

lemma atom_other {x : Family r X} (hx : Atom d x) (b s) : Atom d (fun a => other b (x a) s) := by
  have H (t) := Coat.nil (atom_anchor d X hx.tiny t)
  cases b
  · exact ((Coat.nil hx).duo (H (-s))).asAtom
  · exact ((H s).duo (Coat.nil hx)).asAtom

include hx

lemma common_contrast {t u} (ht : Atom d t) (hu : Atom d u) (i j) :
    contrast (x i) (t i) (u i) = contrast (x j) (t j) (u j) := by
  induction l generalizing X with
  | nil =>
    rw [contrast, contrast, ht.common hx.asAtom i j, hu.common hx.asAtom i j]
  | cons b l ih =>
    cases hx with
    | step _ hx hy =>
      let _ := d.tight
      have p (a) := shear_contrast b (hx.capped a) (hy.capped a) (ht.capped a) (hu.capped a)
      obtain ⟨s,hi,hj⟩ := ((p i).and (p j)).exists
      rw [hi, hj]
      exact congrArg (2 * ·) (ih (hx.shear hy) (atom_other ht b s) (atom_other hu b s))

lemma len_eq (i j) : len (x i) = len (x j) := by
  have h := hx.common_contrast (atom_anchor d X hx.tiny 1) (atom_zero d X hx.tiny) i j
  simp only [contrast, anchor, dist_sq_shift, len_zero, rate_one, Pi.zero_apply] at h
  linarith

lemma common {m y} (hy : Coat d m y) (i j) :
    dist (x i) (y i) = dist (x j) (y j) := by
  let _ := d.tight
  apply same_distance
  intro s
  have p := (hx.slide s).mono (List.sublist_append_left l m)
  have q := hy.mono (List.sublist_append_right l m)
  constructor
  · rw [gap, gap, hy.len_eq i j]
    exact congrArg (_ - ·) ((step false q p).len_eq i j)
  · rw [gap, gap, p.len_eq i j]
    exact congrArg (_ - ·) ((step false p q).len_eq i j)

end Coat
end OAI.NumberTheory.BSD.RADCOM.Enlarge.Raise
