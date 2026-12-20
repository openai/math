module
public import OAI.NumberTheory.EllipticRank.XTR.Lookup.Factors
import Mathlib.Algebra.BigOperators.Fin

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XTR.Lookup
open Equiv
open scoped Classical

/-- n layers with gates of the indicated kind. -/
def Steps {A G : Type} [Monoid G] (gate : (A → G) → Prop) (n : ℕ) (p : A → G) :=
  ∃ f : Fin n → A → G, (∀ i, gate (f i)) ∧ ∀ a, word (fun i => f i a) = p a

namespace Steps
variable {A G H : Type} [Monoid G] [Monoid H] {gate : (A → G) → Prop}
variable {p q : A → G} {m n : ℕ}

lemma nil : Steps gate 0 (fun _ => 1) :=
  ⟨Fin.elim0, fun i => i.elim0, fun _ => word_zero _⟩

lemma one (h : gate p) : Steps gate 1 p :=
  ⟨fun _ => p, fun _ => h, fun _ => word_one _⟩

lemma mul (f : Steps gate m p) (g : Steps gate n q) :
    Steps gate (m+n) (fun a => p a * q a) := by
  obtain ⟨f,gf,pf⟩ := f
  obtain ⟨g,gg,pg⟩ := g
  refine ⟨Fin.append f g, ?_, fun a => ?_⟩
  · intro i
    induction i using Fin.addCases <;> simp [gf,gg]
  · rw [word_add]; simp only [Fin.append_left, Fin.append_right, pf, pg]

lemma series {v : Fin n → A → G} (f : ∀ i, Steps gate m (v i)) :
    Steps gate (n*m) (fun a => word (fun i => v i a)) := by
  induction n with
  | zero => simp only [zero_mul,word_zero]; exact nil
  | succ n ih =>
    simp only [word_succ]
    rw [Nat.succ_mul, add_comm]
    exact (f 0).mul (ih (fun i => f i.succ))

lemma map {gate' : (A → H) → Prop} (f : Steps gate m p) (φ : G →* H)
    (h : ∀ g, gate g → gate' (fun a => φ (g a))) :
    Steps gate' m (fun a => φ (p a)) := by
  obtain ⟨v,gv,pv⟩ := f
  exact ⟨fun i a => φ (v i a), fun i => h _ (gv i), fun a => by rw [← map_word,pv]⟩

end Steps

variable {G M : Type} [Monoid G] [AddCommMonoid M] {n : ℕ}

lemma word_of_add (t : M → G) (add : ∀ v w, t (v+w) = t v * t w) (z : t 0 = 1)
    (v : Fin n → M) :
    word (fun i => t (v i)) = t (∑ i, v i) := by
  induction n with
  | zero => simp [z]
  | succ n ih => rw [word_succ,Fin.sum_univ_succ,add,ih]

/-! Dirty address shifts. -/

variable {A S : Type} {m : ℕ}

/-- Gate with only one nontrivial variant. -/
def Click (p : A → G) := ∃ g, ∀ a, p a = 1 ∨ p a = g

/--
Recover indicator vectors `single a` as sums of `n` arbitrary readings
of the dirty state, each after `m` address-dependent binary choices;
with cheap uncomputation.
-/
def Mask (A S : Type) (m n : ℕ) :=
  ∃ (read : Fin n → S → A → B) (move : Fin n → A → Perm S),
    (∀ i, Steps Click m (move i)) ∧
    (∀ i, Steps Click m (fun a => (move i a)⁻¹)) ∧
    ∀ a s, (∑ i, read i (move i a s)) = single a

lemma Mask.frame {T : Type} (e : S ≃ T) (h : Mask A S m n) : Mask A T m n := by
  obtain ⟨r,p,c,d,f⟩ := h
  let t := e.permCongrHom.toMonoidHom
  have k : ∀ g : A → Perm S, Click g → Click (fun a => t (g a)) := by
    rintro g ⟨w,h⟩
    exact ⟨t w, fun a => (h a).imp (by intro eq; dsimp; rw [eq,map_one]) (congrArg t)⟩
  refine ⟨fun i x => r i (e.symm x), fun i a => t (p i a), fun i => (c i).map t k,
    fun i => ?_, fun a x => ?_⟩
  · simpa using (d i).map t k
  · change (∑ i, r i (e.symm (e (p i a (e.symm x))))) = _
    simp [f]
