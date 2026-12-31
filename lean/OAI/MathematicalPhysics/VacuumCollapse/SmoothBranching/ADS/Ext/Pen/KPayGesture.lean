module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.BLinkSnap
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Logic.PolyAt
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.KBrokerCore

/-!
# Structural degree constraints on emissions

The part of the solo constraints enforced just by which degrees are
emitted, as opposed to balance; and freshness of another pen's stamps.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen

set_option autoImplicit false

@[expose] public section
noncomputable section

open Nib

variable {k : ℕ}

/-- The monotonicity and mute conditions from `Settled`. -/
structure Backed (bill : Coin k → ℕ) : Prop where
  tends (b neg) : bill (.drive b neg) ≤ bill (.solo b neg)
  muted (b neg) : Pen.muted (true, b) = true →
    bill (.drive b neg) = bill (.solo b neg)

theorem Backed.zero : Backed (k := k) 0 :=
  ⟨fun _ _ => le_rfl, fun _ _ _ => rfl⟩

theorem Backed.add {x y : Coin k → ℕ} (hx : Backed x) (hy : Backed y) :
    Backed (x + y) :=
  ⟨fun _ _ => Nat.add_le_add (hx.tends ..) (hy.tends ..),
   fun _ _ h => congrArg₂ (· + ·) (hx.muted _ _ h) (hy.muted _ _ h)⟩

variable {s : Staff} {σ : Type} {stamp : Coin s.size → σ} {d : MI σ}

theorem Nib.degree_off (n : Nib s) (j : Bool → ℕ) {x : σ}
    (hx : x ∉ Set.range stamp) :
    n.degree stamp j x = 0 := by
  have h (c) : x ≠ stamp c := fun he => hx ⟨c, he.symm⟩
  simp [Nib.degree, MI.basis_ne (h _)]

theorem Nib.On.off_range {n : Nib s} (h : n.On stamp d) {x} (hx : x ∉ Set.range stamp) :
    d x = 0 := by
  rw [← h.1]
  exact n.degree_off _ hx

theorem Nib.On.backed {n : Nib s} (h : n.On stamp d) (hs : Function.Injective stamp) :
    Backed (d ∘ stamp) := by
  have hsolo (b neg) :
      d (stamp (.drive b neg)) ≤ d (stamp (.solo b neg)) ∧
      (muted (true, b) = true → d (stamp (.drive b neg)) = d (stamp (.solo b neg))) := by
    classical
    by_cases he : n.batch = (true, b)
    · have sl : n.solo = true := congrArg Prod.fst he
      have hd : d (stamp (.drive b neg)) = n.counts stamp d neg := by
        simp [Nib.counts, marker, he, Coin.marker]
      have hl : d (stamp (.solo b neg)) = if neg = n.neg then 1 else 0 := by
        rw [← h.1]
        simp [degree, marker, leaf, he, Coin.marker, Coin.leaf, MI.basis, hs.eq_iff]
      rw [hd, hl]
      rcases h.2.2.2 sl with h1 | ⟨h1, h2⟩
      · simp [h1, MI.basis_apply]
      · have : muted (true, b) = false := by rw [← he]; exact h2
        simp [h1, this]
    · rw [← h.1]
      unfold degree leaf marker
      rcases hbn : n.batch with ⟨_ | _, b'⟩
      · simp [Coin.leaf, Coin.marker, MI.basis, hs.eq_iff]
      · have : b ≠ b' := fun hab => he (by rw [hab]; exact hbn)
        simp [Coin.leaf, Coin.marker, MI.basis, hs.eq_iff, this]
  exact ⟨fun b neg => (hsolo b neg).1, fun b neg => (hsolo b neg).2⟩

open ZoomCalc

theorem Page.on_of_emit_ne_zero [Zoom] {p : Page s} {f : Fog s} {a : Drum KC} {ink : Ink K KC}
    (h : p.emit f a ink stamp d ≠ 0) :
    ∃ n : Nib s, n.On stamp d := by
  by_contra! hn
  exact h (by simp [Page.emit, hn])

/-! ## Gestures

To rule out some responses we vary the pen by a `Gesture` through
`Fog` decorations. This variation is small and uniform; its trial
only multiplies the existing ink by very small scalars constant in
all spacetime, clock, spectator variables. The command depends on
a gesture parameter `n : ℕ`.

Special gestures can realize a formal variation of the emissions:
a `Logic.Dial` describing a grading or lowering Lie algebra action.
We test agreement with this variation in the sense of polynomial
approximation through arbitrary precisions (`Logic.Twist`).

`PayTheory` is the result that if a backed degree has a settlement
problem, there is such a gesture with a **nonzero rate at that degree**.
-/

section
variable [Zoom]

/-- A gesture sends commands uniformly to the pen. -/
structure Gesture (s : Staff) where
  ψ : ℕ → Fin s.size → K
  γ : ℕ → Bool × Fin s.size → Fin 23 → K
  miss : Fin s.size → Fin 24
  scale : ℕ → ℕ → Bool → KC

def Gesture.fog (g : Gesture s) (n : ℕ) (f : Ink K KC) : Fog s where
  ψ := g.ψ n
  γ := g.γ n
  miss := g.miss
  trial l e t x := g.scale n l t * f l e t x

structure Strike {σ : Type} (stamp : Coin s.size → σ)
    (d : MI σ) (w : ℝ) (g : Gesture s) (τ : Logic.Dial σ) : Prop where
  /-- Cost of the trial. -/
  tiny : Price (w + 1) g.scale
  /-- At zero the gesture has no effect on emissions. -/
  zero (p : Page s) (f a i) :
    p.emit (g.fog 0 f) a f stamp i = p.emit 0 a f stamp i
  /-- This rate detects the degree. -/
  hit : τ.rate d ≠ 0
  /-- The rate touches only these stamps. -/
  fresh {i : MI σ} : i ∘ stamp = 0 → τ.rate i = 0
  /-- Twist law for the emissions. -/
  twist {X : Type} (p : X → Page s) (f : X → Ink K KC) (a : Drum KC)
      (hf : ∀ x (l : s.Lane), Price (-w) (f x l))
      (hfl : ∀ x (n : Nib s), n.Active → Price 0 (p x n).flare)
      (hb : ∀ x (n : Nib s), n.Active → Price (-w) (p x n).base) (i j) :
    Logic.Twist τ {e | e ≤ d} Set.univ
      (fun n => ⟨fun e x => (p x).emit (g.fog n (f x)) a (f x) stamp e i j⟩)

end

/-- Detecting a settlement violation by a gesture. -/
class PayTheory : Prop where
  strike : ∀ [Zoom] {σ : Type} [Finite σ] {s : Staff} {stamp : Coin s.size → σ},
    Function.Injective stamp → ∀ {d : MI σ}, Backed (d ∘ stamp) → ¬Settled (d ∘ stamp) →
    ∀ {w : ℝ}, 0 ≤ w → ∃ g τ, Strike stamp d w g τ

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen
