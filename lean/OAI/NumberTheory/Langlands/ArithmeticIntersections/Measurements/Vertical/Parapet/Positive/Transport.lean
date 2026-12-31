module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Parapet.Positive.Semantics
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Parapet.Send

/-!
# Persistence of positive diagrams
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace Parapet.Positive

open Oscillator Filter
open scoped NNRat
open MvPolynomial (aeval)
variable {p : ℕ} [Fact p.Prime] {N L : Type} [Finite L] {I J : Type}
variable {Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L} [∀ n, Finite (Ls n)]

variable {D : Stage p N κ} {w v : World D} {X Y : I → Raw p Ls}
variable {B : Kind N} {A : Atom N I} {F : Code N I}

variable {L' : Type} [Finite L']
variable {Ls' : Ω → Type} {κ' : Casting Ls' L'} [∀ n, Finite (Ls' n)]
variable {E : Stage p N κ'}
variable {c : LocalScene p N} {P : Probe c.D.data L} {K K' : Kit c.s p N L} {Z : Signal p L}

namespace Kind.Test

lemma extend (h : B.Test c P K Z) (hg : K.Good) (hs : K.Sub K') (hg' : K'.Good) :
    B.Test c P K' Z := by
  cases B with
  | live => exact fun t ht => (h t ht).extend hs hg hg'
  | charge => exact Charge.extend h hs hg'

lemma pull (h : B.Test c P K Z) (f : L' → L) (Q : Probe c.D.data L') :
    B.Test c (Q * P.pull f) (K.pull f) (Z ∘ f) := by
  cases B with
  | live => exact fun t ht => (h t ht).pull f
  | charge A =>
    have k := (Charge.pull h f).mul_bg Q
    cases A <;> simpa [Test, Resource.basket, Vertical.pull_full] using k

lemma rename [Engine] (h : B.Test c P K Z) (hg : K.Good) (e : Equiv.Perm Var) :
    B.Test c P (K.rename e) (fun l => MvPolynomial.rename e (Z l)) := by
  cases B with
  | live => exact fun t ht => (h t ht).rename hg e
  | charge A =>
    have k := Charge.rename h e
    cases A <;> simpa [Test, Resource.basket, Vertical.rename_full] using k

end Kind.Test
lemma Atom.Holds.extend (h : A.Holds w X) (hv : w ≤ v) : A.Holds v X := by
  filter_upwards [h,w.good,World.sub hv,v.good] with _ k hg hs hg'
  exact k.extend hg hs hg'

lemma Code.Holds.extend (h : F.Holds w X) (hv : w ≤ v) : F.Holds v X :=
  h.imp fun _ k b => (k b).extend hv

/-- Sufficient condition to send diagram witnesses by a raw map. -/
def Keeps (w : World D) (w' : World E) (φ : Raw p Ls →+* Raw p Ls') :=
  ∀ (B : Kind N) Z, B.Holds w Z → B.Holds w' (φ Z)

lemma keeps_pull (f : ∀ n, Ls' n → Ls n) (Q : ∀ n, Probe (D.c n).D.data (Ls' n)) :
    Keeps w (pullWorld κ' f Q w) (Raw.pull f) :=
  fun _ _ h => h.mono fun _ k => k.pull _ _

lemma keeps_rename [Engine] (e : Perms Ω) : Keeps w (w.rename e) (Raw.rename e) :=
  fun _ _ h => (h.and w.good).mono fun _ k => k.1.rename k.2 _

variable {w' : World E} {φ : Raw p Ls →+* Raw p Ls'}

lemma Atom.Holds.map (h : A.Holds w X) (k : Keeps w w' φ) : A.Holds w' (φ ∘ X) := by
  exact (congrArg (A.kind.Holds w') (eval_map φ X A.term)).mpr (k _ _ h)

lemma Code.Holds.map (h : F.Holds w X) (k : Keeps w w' φ) : F.Holds w' (φ ∘ X) := by
  obtain ⟨Y,h⟩ := h
  have eq : φ ∘ Sum.elim X Y = Sum.elim (φ ∘ X) (φ ∘ Y) := by
    funext i; cases i <;> rfl
  exact ⟨φ ∘ Y,fun b => by rw [← eq]; exact (h b).map k⟩

namespace Code.Poss

lemma pull (h : F.Poss w X) (f : ∀ n, Ls' n → Ls n) (Q : ∀ n, Probe (D.c n).D.data (Ls' n)) :
    F.Poss (pullWorld κ' f Q w) (Raw.pull f ∘ X) := by
  obtain ⟨_,k,h⟩ := h
  exact ⟨_,(pullSend κ' f Q).cost k,h.map (keeps_pull f Q)⟩

variable [Engine]

lemma rename (h : F.Poss w X) (e : Perms Ω) : F.Poss (w.rename e) (Raw.rename e ∘ X) := by
  obtain ⟨_,k,h⟩ := h
  exact ⟨_,k.rename e,h.map (keeps_rename e)⟩

lemma extend (h : F.Poss w X) (hx : ∀ i, w.Open (X i)) (hv : w ≤ v) :
    F.Poss v X := by
  obtain ⟨_,k,h⟩ := h
  obtain ⟨e,_,he,l,m⟩ := k.replay hv
  exact ⟨_,m,((h.map (keeps_rename e)).extend l).congr fun i => he.raw (hx i)⟩

omit [Engine] in
lemma reflect (h : F.Poss v X) (hv : w.Free v) : F.Poss w X := by
  obtain ⟨_,k,h⟩ := h
  exact ⟨_,hv.trans k,h⟩

end Code.Poss

end Parapet.Positive

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
