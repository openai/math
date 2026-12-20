module

public import OAI.NumberTheory.BSD.C14.Register.Bank
public import OAI.NumberTheory.ShaFiniteness.Flags.Reg
public import OAI.NumberTheory.ShaFiniteness.Base

@[expose] public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness
open scoped BigOperators

namespace OAI.NumberTheory.BSD.C14.Collision

universe v
variable {σ : Type v} (K : Bank σ) {R : Type}

/-- Sector inputs: step flags depending only on the sector up to twins,
supported on a common word. -/
structure Inputs (twins : R → R → Prop) (u : Finset ℕ) (f : R → K.X) : Prop where
  step : ∀ r, K.Step (bits u) (f r)
  eq_of : ∀ {r s}, twins r s → f r = f s

variable [Fintype R]

/-- Comparison map on a finite word window, with one auxiliary register.
`n` is its prescribed index; the exact auxiliary type can depend on the
pricing problem. -/
structure Comparison (twins : R → R → Prop) (w : Finset ℕ) (n : ℕ) where
  aux : σ
  lam : (R → K.X) → K.X
  on : ∀ {u f}, u ⊆ w → Inputs K twins u f →
    K.On (insert (.slot aux n) (bits u)) (lam f)
  trace : ∀ {f}, Inputs K twins w f → len (lam f) = 𝔼 r, len (f r)
  mono : ∀ {f g}, Inputs K twins w f → Inputs K twins w g →
    (∀ r, f r ≤ g r) → lam f ≤ lam g
  cash : ∀ {f}, Inputs K twins w f → ∀ s : ℝ,
    lam (fun r => shift (f r) s) = shift (lam f) s
  act : ∀ {f} {g : Gate}, Inputs K twins w f → g.On w →
    lam (fun r => K.act g (f r)) = K.act g (lam f)
  add : ∀ {u v f b}, u ⊆ w → v ⊆ w → Disjoint u v →
    Inputs K twins u f → K.Split (bits v) b →
    lam (fun r => cadd (f r) b) = cadd (lam f) b

variable {p : Param}

/-- Available comparison maps with the good-output guarantee.
There are finitely many forbidden addresses; our collision uses the
complement. -/
def Prices (twins : R → R → Prop) (avoid : Finset (Addr σ))
    (H : Reg p.Box → R → K.X) (Good : Reg p.Box → K.X → Prop) : Prop :=
  ∀ (w : Finset ℕ), Disjoint (bits w) avoid →
  ∀ n, (∀ a, Addr.slot a n ∉ avoid) →
  ∀ (weights : Finset ℝ), weights.Nonempty → (∀ c ∈ weights, 0 < c) →
  ∀ D : ℝ, 0 < D →
  ∃ P : Comparison K twins w n,
    ∀ c ∈ weights, ∀ x : Reg p.Box, x.bits ⊆ w →
      ∀ (u : Finset ℕ), u ⊆ w → Disjoint x.bits u →
      ∀ f, Inputs K twins u f → (∀ r, len (f r) = 0) → (∀ r, InCap (-D) D (f r)) →
      Good x (dil c⁻¹ (P.lam (fun r => cadd (dil c (H x r)) (f r))))

abbrev Vertex (p : Param) := Fin p.d → Bool

variable (p)

/-- Data of the problem. `g` will be used only for disjoint `x,z`. -/
structure Problem (R : Type) [Fintype R] (m : ℕ) where
  x_exists : Nonempty (Reg p.Box)
  z_exists : Nonempty (Reg (Fin m))
  twins : R → R → Prop
  H : Reg p.Box → R → K.X
  B : Reg (Fin m) → K.X
  N : ℝ
  g : Reg p.Box → Reg (Fin m) → Vertex p → Gate
  code : R → Vertex p → p.Γ
  H_inputs (x : Reg p.Box) : Inputs K twins x.bits (H x)
  H_center (x r) : len (H x r) = 0
  H_cap (x r) : InCap (-p.X) p.X (H x r)
  B_split (z : Reg (Fin m)) : K.Split (bits z.bits) (B z)
  B_center (z) : len (B z) = 0
  B_cap (z) : InCap (-p.X) p.X (B z)
  B_size (z) : size (B z) = N
  N_ge : 1 ≤ N
  B_move (z) (e : Rename σ) : K.move e (B z) = B (z.rename e.bit.toEmbedding)
  g_on {x : Reg p.Box} {z : Reg (Fin m)} : Disjoint x.bits z.bits → ∀ i, (g x z i).On (x.bits ∪ z.bits : Finset ℕ)
  g_move {x : Reg p.Box} {z : Reg (Fin m)} : Disjoint x.bits z.bits → ∀ i (e : Rename σ),
    Gate.rename e.bit.toEmbedding (g x z i) = g (x.rename e.bit.toEmbedding) (z.rename e.bit.toEmbedding) i
  root {x : Reg p.Box} {z : Reg (Fin m)} : Disjoint x.bits z.bits → ∀ r i,
    dist (K.act (g x z i) (cadd (H x r) (B z))) (cadd (H x r) (B z)) ≤ 1 / p.P^5000
  diam {x : Reg p.Box} {z : Reg (Fin m)} : Disjoint x.bits z.bits → ∀ r i j, code r i = code r j →
    dist (K.act (g x z i) (H x r)) (K.act (g x z j) (H x r)) ≤ 1 / p.P^5000
  avoid : Finset (Addr σ)
  Good : Reg p.Box → K.X → Prop
  convex {x y y'} : Good x y → Good x y' → ∀ t, Good x (chord y y' t)
  move {x y} : Good x y → ∀ e : Rename σ, (∀ a ∈ avoid, e a = a) →
    Good (x.rename e.bit.toEmbedding) (K.move e y)
  act {x y} : Good x y → ∀ w : Finset ℕ, Disjoint x.bits w → Disjoint (bits w) avoid →
    ∀ f : Gate, f.On w → Good x (K.act f y)
  prices : Prices K twins avoid H Good

variable {K p} {m : ℕ}

def Solved (D : Problem K p R m) : Prop :=
  ∃ (x : Reg p.Box) (z : Reg (Fin m)), Disjoint x.bits z.bits ∧
    Disjoint (bits x.bits) D.avoid ∧ Disjoint (bits z.bits) D.avoid ∧
  ∃ (S : Finset (Addr σ)), Disjoint S D.avoid ∧ Disjoint S (bits z.bits) ∧
  ∃ y, D.Good x y ∧ len y = 0 ∧ K.On S y ∧
  ∃ i j, i ≠ j ∧ dist (K.act (D.g x z i) y) (K.act (D.g x z j) y) ≤ 1 / p.P^4

/-- Polymorphic target. -/
def Target : Prop :=
  ∀ {σ : Type v} {K : Bank σ} {p : Param}
    {R : Type} [Fintype R] [Nonempty R] {m : ℕ} (D : Problem K p R m), Solved D

class Theorem : Prop where
  collision : Target.{2}

/-! ## Basic API -/

variable {twins : R → R → Prop} {u v w : Finset ℕ} {n : ℕ} {f h : R → K.X}

namespace Inputs

omit [Fintype R]

lemma const {x} (hx : K.Step (bits u) x) : Inputs K twins u (fun _ => x) :=
  ⟨fun _ => hx, fun _ => rfl⟩

lemma mono (hf : Inputs K twins u f) (le : u ⊆ v) : Inputs K twins v f :=
  ⟨fun r => (hf.step r).mono (bits_mono le), hf.eq_of⟩

lemma sup (hf : Inputs K twins u f) (hh : Inputs K twins u h) :
    Inputs K twins u (fun r => f r ⊔ h r) :=
  ⟨fun r => (hf.step r).sup (hh.step r), fun e => by rw [hf.eq_of e, hh.eq_of e]⟩

lemma shift (hf : Inputs K twins u f) (s : ℝ) : Inputs K twins u (fun r => shift (f r) s) :=
  ⟨fun r => (hf.step r).shift s, fun e => by rw [hf.eq_of e]⟩

lemma dil (hf : Inputs K twins u f) (s : ℝ) : Inputs K twins u (fun r => dil s (f r)) :=
  ⟨fun r => (hf.step r).dil s, fun e => by rw [hf.eq_of e]⟩

lemma cadd (hf : Inputs K twins u f) (hh : Inputs K twins u h) :
    Inputs K twins u (fun r => cadd (f r) (h r)) :=
  ⟨fun r => (hf.step r).cadd (hh.step r), fun e => by rw [hf.eq_of e, hh.eq_of e]⟩

lemma act (hf : Inputs K twins u f) {g : Gate} (hg : g.On u) :
    Inputs K twins u (fun r => K.act g (f r)) :=
  ⟨fun r => (hf.step r).act hg (by rfl), fun e => by rw [hf.eq_of e]⟩

end Inputs

/-- Use an available comparison for a larger window. -/
def Comparison.restrict (P : Comparison K twins w n) (le : u ⊆ w) :
    Comparison K twins u n where
  aux := P.aux
  lam := P.lam
  on sub := P.on (sub.trans le)
  trace hf := P.trace (hf.mono le)
  mono hf hh := P.mono (hf.mono le) (hh.mono le)
  cash hf := P.cash (hf.mono le)
  act hf hg := P.act (hf.mono le) (hg.mono le)
  add l r := P.add (l.trans le) (r.trans le)

end OAI.NumberTheory.BSD.C14.Collision
