module
public import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.Mask

/-! # Store extension and seal descent -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Dusk

open OAI.NumberTheory.RankCircuits
open scoped Classical

variable {S : Scene} {p : Nat.Primes} {A : Type}
  [CommRing A] [Algebra (Cp p) A]


variable (S p A) in
/-- Store over A: resource state on an algebra over A. -/
structure Store where
  B : Type
  [ring : CommRing B]
  [alg : Algebra (Cp p) B]
  val : A →ₐ[Cp p] B
  r : Asset S p B

namespace Store
attribute [instance] ring alg

@[simps] abbrev root (r : Asset S p A) : Store S p A where
  B := A
  val := AlgHom.id _ _
  r := r

variable (u v : Store S p A)

/-- Extension = push along a Cp-algebra map over A, then add resources. -/
structure Extends (φ : u.B →ₐ[Cp p] v.B) : Prop where
  val : φ.comp u.val = v.val
  r : ∃ s, v.r = issue φ u.r + s

@[simps] abbrev more (x : Asset S p u.B) : Store S p A :=
  {u with r := u.r + x}

lemma extends_more (x : Asset S p u.B) :
    u.Extends (u.more x) (AlgHom.id _ _) := by
  exact ⟨rfl,x, (by rw [issue_id])⟩

lemma fromRoot : (root 0).Extends u u.val :=
  ⟨rfl, u.r, by simp⟩

namespace Extends

lemma refl : u.Extends u (AlgHom.id _ _) :=
  ⟨rfl, 0, by simp⟩

variable {u v} {w : Store S p A} {φ : u.B →ₐ[Cp p] v.B} (h : u.Extends v φ)
include h

lemma trans {ψ : v.B →ₐ[Cp p] w.B} (g : v.Extends w ψ) :
    u.Extends w (ψ.comp φ) := by
  obtain ⟨x,hx⟩ := h.r
  obtain ⟨y,hy⟩ := g.r
  exact ⟨by rw [AlgHom.comp_assoc, h.val, g.val], issue ψ x + y, by
    rw [hy, hx, map_add, issue_issue, add_assoc]⟩

lemma more (x : Asset S p u.B) :
    (u.more x).Extends (v.more (issue φ x)) φ := by
  obtain ⟨s,hs⟩ := h.r
  exact ⟨h.val, s, by rw [more_r, more_r, hs, map_add, add_right_comm]⟩

lemma free {x} (hx : Free x u.r) : Free (issue φ x) v.r := by
  obtain ⟨s,hs⟩ := h.r
  rw [hs]; exact (hx.push φ).more _

lemma val_free {x} (hx : Free (issue u.val x) u.r) : Free (issue v.val x) v.r := by
  rw [← h.val, ← issue_issue]; exact h.free hx

lemma val_apply (x) : φ (u.val x) = v.val x := by rw [← h.val]; rfl

end Extends

open Polynomial

section
variable (t : Tool S.Site) (x : u.B)

@[simps] abbrev split : Store S p A where
  B := u.B[X]
  val := CAlgHom.comp u.val
  r := issue CAlgHom u.r + expose p t x

lemma extends_split : u.Extends (u.split t x) CAlgHom :=
  ⟨rfl, _, rfl⟩

lemma split_free : Free (expose p t x) (u.split t x).r := by
  rw [split_r, add_comm]; exact (free_refl _).more _

lemma close_split (h : Free (mask p t x) u.r) :
    close t (u.split t x).r = u.r := by
  rw [split_r, close_issue_add]; exact h.eq

variable {u v}

lemma Extends.split {φ : u.B →ₐ[Cp p] v.B} (h : u.Extends v φ) :
    (u.split t x).Extends (v.split t (φ x)) (mapAlgHom φ) := by
  have e : (mapAlgHom φ).comp CAlgHom = CAlgHom.comp φ := by
    ext a; simp
  obtain ⟨s,hs⟩ := h.r
  exact ⟨by rw [split_val, split_val, ← AlgHom.comp_assoc, e, AlgHom.comp_assoc, h.val],
    issue CAlgHom s, by
      rw [split_r, split_r, hs, map_add, map_add, issue_expose,
        issue_issue, issue_issue, e, add_right_comm]⟩
end


/-- Extension by a chain of free splits. -/
inductive Path : (u v : Store S p A) → (u.B →ₐ[Cp p] v.B) → Prop
  | refl (u : Store S p A) : Path u u (AlgHom.id _ _)
  | split {u : Store S p A} {t : Tool S.Site} {x : u.B} (h : Free (mask p t x) u.r) : Path u (u.split t x) CAlgHom
  | trans {u v w : Store S p A} {φ : u.B →ₐ[Cp p] v.B} {ψ : v.B →ₐ[Cp p] w.B} (h : Path u v φ) (k : Path v w ψ) : Path u w (ψ.comp φ)

namespace Path
variable {u v} {φ : u.B →ₐ[Cp p] v.B} (h : u.Path v φ)
include h

lemma extd : u.Extends v φ := by
  induction h with
  | refl => exact .refl _
  | split => exact extends_split ..
  | trans _ _ h k => exact h.trans k

/-- Reflection by closing rows. -/
lemma reflect {x y : Asset S p u.B}
    (g : v.r + issue φ x ≤ v.r + issue φ y) :
    u.r + x ≤ u.r + y := by
  induction h with
  | refl => simpa using g
  | @split u t z h =>
    have e := (close t).monotone g
    rwa [close_add_issue, close_add_issue, close_split u t z h] at e
  | trans _ _ h k =>
    apply h; apply k; rwa [issue_issue, issue_issue]

lemma free {x} : Free (issue φ x) v.r ↔ Free x u.r := by
  refine ⟨fun g => ?_, h.extd.free⟩
  simpa [Free] using h.reflect (y:=0) (by rw [map_zero, add_zero]; exact g)

end Path


variable (P : Store S p A → Prop)

/-- Persistent postcondition. -/
def Stable := ∀ ⦃u v : Store S p A⦄ ⦃φ⦄, u.Extends v φ → P u → P v

/-- Asset universally entailed by postcondition. -/
def Entails (x : Asset S p u.B) :=
  ∀ ⦃v : Store S p A⦄ ⦃φ⦄, u.Extends v φ → P v → Free (issue φ x) v.r

/-- Asset payment characterizing the postcondition's entailments. -/
structure Seal (x : Asset S p u.B) : Prop where
  nn : 0 ≤ x
  sound : u.Entails P x
  complete' {v : Store S p A} {φ} (e : u.Extends v φ) {y} :
    v.Entails P y → Free y (v.r + issue φ x)

variable {u v P} {φ : u.B →ₐ[Cp p] v.B} {x y : Asset S p u.B}

lemma Entails.push (h : u.Entails P x) (e : u.Extends v φ) :
    v.Entails P (issue φ x) := by
  intro w ψ g hp
  rw [issue_issue]
  exact h (e.trans g) hp

lemma Entails.free (h : u.Entails P x) (hp : P u) : Free x u.r := by
  simpa using h (.refl _) hp


namespace Seal

lemma push (h : u.Seal P x) (e : u.Extends v φ) : v.Seal P (issue φ x) where
  nn := by simpa using issue_mono φ h.nn
  sound := h.sound.push e
  complete' g _ hy := by rw [issue_issue]; exact h.complete' (e.trans g) hy

lemma complete (h : u.Seal P x) (hy : u.Entails P y) : Free y (u.r + x) := by
  simpa using h.complete' (.refl _) hy

lemma ge (h : u.Seal P x) (hy : u.Entails P y) : u.r + y ≤ u.r + x :=
  (add_le_add_left (le_add_of_nonneg_right h.nn) _).trans (h.complete hy)

lemma eq (h : u.Seal P x) (k : u.Seal P y) : u.r + x = u.r + y :=
  le_antisymm (k.ge h.sound) (h.ge k.sound)

variable {x y : Asset S p A} in
lemma root_ge (h : (root 0).Seal P x) (hy : (root 0).Entails P y) : y ≤ x := by
  simpa using h.ge hy

variable {x : Asset S p A} in
lemma token (h : (root 0).Seal P x) : Token x where
  nonneg := h.nn
  idem := le_antisymm (by simpa [Free] using h.complete h.sound)
    (le_add_of_nonneg_right h.nn)

/-- Seal from a payment guaranteeing the postcondition. -/
lemma of_buy (stable : Stable P) (nn : 0 ≤ x) (sound : u.Entails P x) (buy : P (u.more x)) :
    u.Seal P x where
  nn := nn
  sound := sound
  complete' {v φ} e {y} hy := by
    simpa using hy (extends_more v (issue φ x)) (stable (e.more x) buy)

/-- Descent after adding an entailed nonnegative. -/
lemma add (stable : Stable P) (hx : 0 ≤ x) (ex : u.Entails P x)
    (h : (u.more x).Seal P y) : u.Seal P (x + y) where
  nn := add_nonneg hx h.nn
  sound := by
    intro v φ e hp
    have hx' := ex e hp
    have hy' := h.sound (e.more x) (stable (extends_more v _) hp)
    rw [map_add, Free, ← add_assoc]
    exact le_trans hy' hx'
  complete' {v φ} e {z} hz := by
    simpa [← add_assoc] using h.complete' (e.more x)
      (hz.push (extends_more v _))

/-- Descent through a split. -/
lemma close_split (stable : Stable P) {t : Tool S.Site} {z : u.B}
    (hz : u.Entails P (mask p t z)) {x : Asset S p u.B[X]} (h : (u.split t z).Seal P x) :
    u.Seal P (close t (expose p t z + x)) where
  nn := (mask_nn t z).trans ((close t).monotone (le_add_of_nonneg_right h.nn))
  sound := by
    intro v φ e hp
    have hx := h.sound (e.split t z) (stable (extends_split ..) hp)
    have hz := hz e hp
    rw [issue_mask] at hz
    rw [issue_close, map_add, issue_expose, Free, ← close_issue_add, ← add_assoc]
    exact le_trans ((close t).monotone hx) (Store.close_split v _ _ hz).le
  complete' {v φ} e {y} hy := by
    have hy := h.complete' (e.split t z) (hy.push (extends_split ..))
    rw [issue_close, map_add, issue_expose, Free, ← close_issue_add, ← add_assoc, ← close_add_issue]
    exact (close t).monotone hy

end Seal

lemma Path.descent (stable : Stable P) (h : u.Path v φ) (g : ∃ y, v.Seal P y) :
    ∃ x, u.Seal P x := by
  induction h with
  | refl => exact g
  | split h =>
    obtain ⟨_,g⟩ := g
    exact ⟨_, g.close_split stable (fun _ _ e _ => e.free h)⟩
  | trans _ _ h k => exact h (k g)
