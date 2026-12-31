module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Draws

/-!
# Conditional lifting on directed unions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR

variable {R : Type*} [Ring R] {A B : Type*}
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] {ι : Type*}
  {U V W : ι → Submodule R A} {U' V' W' : ι → Submodule R B}

structure Uncap (U V : ι → Submodule R A) (U' V' : ι → Submodule R B) : Prop where
  le : U ≤ V
  restrict {f} : Draws V V' f → Draws U U' f
  full {f} : Draws U U' f → ∃ g, Draws V V' g ∧ Same U g f
  faithful {f g} : Draws V V' f → Draws V V' g → Same U f g → Same V f g

namespace Uncap

theorem refl : Uncap U U U' U' :=
  ⟨le_rfl, id, fun hf => ⟨_,hf,fun _ _ _ => rfl⟩, fun _ _ => id⟩

theorem trans (h : Uncap U V U' V') (k : Uncap V W V' W') : Uncap U W U' W' where
  le := h.le.trans k.le
  restrict hf := h.restrict (k.restrict hf)
  full hf := by
    obtain ⟨g,hg,a⟩ := h.full hf
    obtain ⟨_,hy,b⟩ := k.full hg
    exact ⟨_, hy, fun i _ m => (b i (h.le i m)).trans (a i m)⟩
  faithful hf hg e := k.faithful hf hg (h.faithful (k.restrict hf) (k.restrict hg) e)

end Uncap

variable {J : Type*} [Preorder J] {H : J → Prop}
  {X : J → ι → Submodule R A} {Y : J → ι → Submodule R B}
  (up : ∀ j k, ∃ l, H l ∧ j ≤ l ∧ k ≤ l)
  (u : ∀ j k, H j → H k → j ≤ k → Uncap (X j) (X k) (Y j) (Y k))
  {j : J} {f : A → B}
include up u

theorem uncap_full (hj : H j) (hf : Draws (X j) (Y j) f) :
    ∃ g, (∀ k, H k → Draws (X k) (Y k) g) ∧ Same (X j) g f := by
  let Lift k g := H k ∧ j ≤ k ∧ Draws (X k) (Y k) g ∧ Same (X j) g f
  have large k (hk : H k) (le : j ≤ k) : ∃ g, Lift k g := by
    obtain ⟨_,h,e⟩ := (u j k hj hk le).full hf
    exact ⟨_,hk,le,h,e⟩
  have compatible k l g h (a : Lift k g) (b : Lift l h) (le : k ≤ l) :
      Same (X k) g h :=
    (u j k hj a.1 a.2.1).faithful a.2.2.1 ((u k l a.1 b.1 le).restrict b.2.2.1)
      (fun i _ m => (a.2.2.2 i m).trans (b.2.2.2 i m).symm)
  have pick x : ∃ y, ∀ k g, Lift k g → ∀ i, x ∈ X k i → g x = y := by
    by_cases e : ∃ k g, Lift k g ∧ ∃ i, x ∈ X k i
    · obtain ⟨k,g,a,i,m⟩ := e
      refine ⟨g x, fun l h b n p => ?_⟩
      obtain ⟨t,ht,r,s⟩ := up k l
      obtain ⟨z,c⟩ := large t ht (a.2.1.trans r)
      exact (compatible _ _ _ _ b c s n p).trans (compatible _ _ _ _ a c r i m).symm
    exact ⟨0,fun _ _ a _ m => (e ⟨_,_,a,_,m⟩).elim⟩
  choose g eq using pick
  have init : Lift j f := ⟨hj,le_rfl,hf,fun _ _ _ => rfl⟩
  refine ⟨g, fun k hk => ?_,fun i _ m => (eq _ _ _ init i m).symm⟩
  obtain ⟨t,ht,r,s⟩ := up j k
  obtain ⟨z,c⟩ := large t ht r
  exact (u k t hk ht s).restrict (c.2.2.1.congr (fun i x => eq x _ _ c i))

theorem uncap_faithful (hj : H j) {g : A → B}
    (hf : ∀ k, H k → Draws (X k) (Y k) f) (hg : ∀ k, H k → Draws (X k) (Y k) g)
    (eq : Same (X j) f g) (k : J) (hk : H k) : Same (X k) f g := by
  obtain ⟨t,ht,r,s⟩ := up j k
  exact fun i _ m => (u j t hj ht r).faithful (hf t ht) (hg t ht) eq i ((u k t hk ht s).le i m)

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR
