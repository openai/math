module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Cen.Defs

/-!
# Vertical energy precision and comparison by rich nulls

The analytic interfaces for centering. Required only for **one** distinguished
tape. The energy condition in an edge costs the *reversed* incoming profile.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Cen

open ArithmeticIntersections Arith TimeGroup Filter Topology
open scoped Ac

variable {R : Arith} [Ambient R]
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {p : PrimePlaces R} {s : Sample p G}

/-- Degree at effective width k with profile P. -/
abbrev dKernel (M : Source s) (P : LProfile G) (k : ℝ) : EReal :=
  (M.k.T (k + P.mass)).d (M.t.kernel (k + P.mass) P)

/-- Negative degree model with energy e. -/
abbrev dModel (M : Source s) (P : LProfile G) (k e : ℝ) : EReal :=
  ↑(-(M.k.mult * (k * P.moment + e)))

/-- Upper bound e on the energy cost of the reverse profile. -/
def Cost (M : Source s) (P : LProfile G) (e : ℝ) : Prop :=
  ∀ k : ℝ, 0 < k → dModel M P.rev k e ≤ dKernel M P.rev k

/-- Null in both directions, and preserves energy on a rich set. -/
structure RichNull (M : Source s) (P : LProfile G) : Prop where
  cost : Cost M P 0
  rev : Cost M P.rev 0
  rich (Q : LProfile G) : ∃ F : ℕ → LProfile G,
    Monotone F ∧ (∀ z, Tendsto (fun n => F n z) atTop (𝓝 (Q z))) ∧
    ∀ n k, 0 < k → ∃ e,
      dKernel M (F n) k = dModel M (F n) k e ∧
      dKernel M (F n + P) k = dModel M (F n + P) k e

open _root_.MeasureTheory

def Pays (M : Source s) (P Q : LProfile G) (e : ℝ) : Prop :=
  ∃ X Y, RichNull M X ∧ Cost M Y e ∧
    ((P + X : LProfile G) : TimeGroup G → ℝ) =ᵐ[kappa G] (Q + Y : LProfile G)

/-- Addition-comparison in both directions with reverse energy error e. -/
structure Close (M : Source s) (P Q : LProfile G) (e : ℝ) : Prop where
  nonneg : 0 ≤ e
  pays : Pays M P Q e
  paid : Pays M Q P e

variable {M : Source s} {P Q : LProfile G} {e : ℝ}

lemma Pays.add_left (h : Pays M P Q e) (Z : LProfile G) :
    Pays M (Z + P) (Z + Q) e := by
  obtain ⟨X,Y,hX,hY,hXY⟩ := h
  refine ⟨X,Y,hX,hY,?_⟩
  rw [add_assoc, add_assoc]
  exact hXY.mono fun z h => (add_right_inj (Z z)).mpr h

lemma Close.add_left (h : Close M P Q e) (Z : LProfile G) :
    Close M (Z + P) (Z + Q) e :=
  ⟨h.nonneg, h.pays.add_left Z, h.paid.add_left Z⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Cen
