module
public import OAI.NumberTheory.BSD.RADCOM.C07.Batch.Engine

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.BSD.RADCOM.Trials

open Sheet MeasureTheory OAI.NumberTheory.HeckeWeil.AR

variable {T : Tower} {W : Coh} [W.Here] {P : GoodSet} [W.RRegular P]

/-- A query to a run (finite batch of trials). -/
structure Ask where
  t : Draw
  e : ℝ
  l : ℝ

/-- A legal query. -/
structure Ask.Live (a : Ask) (B : Box) (D : Finset Draw) : Prop where
  mem : a.t ∈ D
  legal : a.t.w.Legal B a.e a.l

/-- A panel bit. -/
inductive Flag
| clock (b : Box)
| win (a : Ask) (i : Fin 4) (s : Bool)

namespace Engine

variable (o : Engine T W P) (L : Arena T W P) (D : Finset Draw)

/-- A run's win kernel, abbreviated. -/
abbrev hit (a : Ask) := o.wins L D a.t a.e a.l

abbrev ghost := W.η.ob (o.host L D)

def flag : Flag → W.G.Cut
| .clock b => o.clock L D b
| .win a i s => if a.t ∈ D then o.hit L D a i s else (o.ghost L D).full

def mass (X : W.G.Cut) : ℝ :=
  ((o.ghost L D).rk - len X) / o.mult L D

def read : PosExpr Flag → W.G.Cut :=
  PosExpr.kern (o.ghost L D).full ⊥ (o.flag L D)

/-- Basic laws, purely from RF and extern laws. -/
structure Timed : Prop where
  bundle : W.Bundle (o.host L D)
  pos : 0 < o.mult L D
  rank : (o.ghost L D).rk = o.mult L D * L.B.mass
  clock_mass {b} (h : b ≤ L.B) : o.mass L D (o.clock L D b) = b.mass
  clock_le {b b'} (hb : b ≤ b') (hb' : b' ≤ L.B) :
    o.clock L D b' ≤ o.clock L D b
  clock_disj {b b'} (hb : b ≤ L.B) (hb' : b' ≤ L.B) (h : b.Disj b'.band) :
    o.clock L D b ⊔ o.clock L D b' = (o.ghost L D).full

/-- Positive lattice and specialization laws of a finite batch. -/
structure Panel : Prop where
  flag_le (i) : o.flag L D i ≤ (o.ghost L D).full
  imp {e f : PosExpr Flag} (h : e.Implies f) : o.read L D f ≤ o.read L D e
  spec {p : Nat.Primes} {d : ℝ} (hp : p ∈ P) (hd : 0 ≤ d) (e : PosExpr Flag) :
    let v := W.place p
    v.spec d (o.host L D) (o.read L D e) =
      e.kern (v.red d (o.host L D)).full ⊥ (fun i => v.spec d (o.host L D) (o.flag L D i))

def rate (A : Box) (a : Ask) (i : Fin 4) (s : Bool) : ℝ :=
  o.mass L D (o.clock L D A ⊔ o.hit L D a i s)

def rate2 (A : Box) (a b : Ask) (i : Fin 4) (s r : Bool) : ℝ :=
  o.mass L D (o.clock L D A ⊔ o.hit L D a i s ⊔ o.hit L D b i r)

/-- One-rate moment. -/
def OneRate (a : Ask) : Prop :=
  ∀ ⦃A⦄, A ≤ L.B → ∀ i,
    bipolar (o.rate L D A a i) =
      ∫ x in rect A, a.t.w.A a.e a.l x

/-- Pair-rate moments. -/
def TwoRate (a b : Ask) : Prop :=
  ∀ ⦃A⦄, A ≤ L.B →
    (∀ i, bipolar (fun s => bipolar (o.rate2 L D A a b i s)) =
        ∫ x in rect A, a.t.w.A a.e a.l x * b.t.w.A b.e b.l x) ∧
    (∑ i, a.t.w.signal (fun s => b.t.w.signal (o.rate2 L D A a b i s))) =
        ∫ x in rect A, d a.e a.l x * d b.e b.l x

/-- One and two trial moment laws. -/
structure Moments : Prop where
  one {a : Ask} : a.Live L.B D → o.OneRate L D a
  two {a b : Ask} : a.Live L.B D → b.Live L.B D → a.t ≠ b.t → o.TwoRate L D a b

/-- Raw price bound (quotient cost of kernel) on a sized trial. -/
def Price (M K : ℝ) (t : Draw) : Prop :=
  t.w.Sized L.B M →
    ∃ e ∈ Set.Icc (M * L.B.nuLo * L.B.h) (2 * M * L.B.nuLo * L.B.h), ∀ i s,
      let Q := o.host L D
      let X := o.wins L D t e (2 * L.B.nuLo) i s
      W.Reg Q X ∧ W.d Q - W.deg Q X ≤ o.mult L D * (K * L.B.nuLo * L.B.h^2)

variable (ready : VMark T .E W P → Prop)

/-- A ready run; assume at least one draw to measure. -/
structure Active : Prop where
  ready : ready L.v
  plays : Plays D L.v.y L.A
  some : D.Nonempty

/-- Run laws required for realization. -/
structure Rounds : Prop where
  timed {L : _} {D : _} : Active L D ready → o.Timed L D
  panel {L : _} {D : _} : Active L D ready → o.Panel L D
  moments {L : _} {D : _} : Active L D ready → o.Moments L D
  price (M : ℝ) : 10 ≤ M → ∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ 0.54 →
    ∃ K : ℝ, ∀ ⦃L D⦄, Active L D ready → L.B.ell = ℓ → 0 < L.B.h → L.w = L.B.mass →
      ∀ t ∈ D, o.Price L D M K t

/-- Only minimal sizes needed for moments+price. -/
structure Short : Prop where
  one {a : Ask} {L : Arena T W P} :
    Active L {a.t} ready → a.t.w.Legal L.B a.e a.l →
      o.OneRate L {a.t} a
  two {a b : Ask} {L : Arena T W P} :
    Active L {a.t, b.t} ready → a.t ≠ b.t →
      a.t.w.Legal L.B a.e a.l → b.t.w.Legal L.B b.e b.l →
      o.TwoRate L {a.t, b.t} a b
  price (M : ℝ) : 10 ≤ M → ∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ 0.54 →
    ∃ K : ℝ, ∀ ⦃L⦄ (t : Draw), Active L {t} ready →
      L.B.ell = ℓ → 0 < L.B.h → L.w = L.B.mass → o.Price L {t} M K t

variable {ready o L D}

theorem Active.subset (h : Active L D ready) {D'} (hs : D' ⊆ D) (hn : D'.Nonempty) :
    Active L D' ready :=
  ⟨h.ready, h.plays.subset hs, hn⟩

theorem Active.one (h : Active L D ready) {t} (ht : t ∈ D) : Active L {t} ready :=
  h.subset (Finset.singleton_subset_iff.mpr ht) (Finset.singleton_nonempty _)

theorem Active.game (h : Active L D ready) {t} (ht : t ∈ D) : L.Game ready t :=
  ⟨h.ready, h.plays.each ht⟩

theorem active_one {t} (ht : L.Game ready t) : Active L {t} ready :=
  ⟨ht.ready, .singleton ht.eye, Finset.singleton_nonempty _⟩

theorem Panel.clock_bound (h : o.Panel L D) (b) : o.clock L D b ≤ (o.ghost L D).full :=
  h.flag_le (.clock b)

theorem Panel.hit_le (h : o.Panel L D) (a : Ask) (ht : a.t ∈ D) (i s) :
    o.hit L D a i s ≤ (o.ghost L D).full := by
  simpa [flag, ht] using h.flag_le (.win a i s)

theorem Panel.wins_le (h : o.Panel L D) {t} (ht : t ∈ D) (e l i s) :
    o.wins L D t e l i s ≤ (o.ghost L D).full :=
  h.hit_le ⟨t,e,l⟩ ht i s

end Engine
end OAI.NumberTheory.BSD.RADCOM.Trials
