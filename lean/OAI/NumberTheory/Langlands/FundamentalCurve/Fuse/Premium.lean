module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Fuse.Face
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.EvalSubrank


/-!
# Premium for combining tests
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Fuse

open ArithmeticIntersections Arith Filter Topology
open scoped Ac

section

variable {S Q : Type*} [Lattice S] [Lattice Q]

/-- Benefit for including a test on the second axis against an arbitrary
flag on the first. -/
def Premium (l : Subrank S) (L : Subrank Q) (m r : ℝ) (f : S → Q) (y : Q) :=
  ∀ ⦃u v⦄, u ≤ v →
    m * l v - (m-r) * (l v - l u) ≤ L (f u ⊔ (f v ⊓ y))

namespace Premium

variable {l : Subrank S} {L : Subrank Q} {m r : ℝ} {f : S → Q} {y : Q}
variable (h : Premium l L m r f y)
include h

lemma expand (u) : m * l u ≤ L (f u) := by
  simpa using h (le_refl u)

variable [BoundedOrder S] [BoundedOrder Q]

lemma low (hf : f ⊥ = ⊥) (hl : l ⊥ = 0) (v) :
    r * l v ≤ L (f v ⊓ y) := by
  have k := h (show ⊥ ≤ v from bot_le)
  rw [hf, hl, bot_sup_eq] at k
  linarith

lemma bound (hf : f ⊥ = ⊥) (hl : l ⊥ = 0)
    {u} (hu : L (f u) = m * l u) :
    L (f u ⊓ y) - r * l u ∈ Set.Icc 0 (L y - r * l ⊤) := by
  refine ⟨sub_nonneg.mpr (h.low hf hl u), ?_⟩
  have k := (h (show u ≤ ⊤ from le_top)).trans (L.mono (sup_le_sup le_rfl inf_le_right))
  linarith only [k, L.mod (f u) y, hu]

end Premium
end

variable {R : Arith} {P : PrimePlaces R} {L : ℝ}
variable (A B : Tape P L) (D X : Box L) (u v : ℝ)

def rear (V : (B.T v).Cut) : (Q A B D X u v).Cut :=
  (qG A B D X u v).push ((tRight (A.S X u).gen).sub V)

def rearW (p : Nat.Primes) (a b : ℝ) (V : Sb (P.reduce p a b (B.T v).obj)) :
    Sb (P.reduce p a b (Q A B D X u v).obj) :=
  ((P.reduce p a b).map (q A B D X u v)).push
    ((P.place p).lft a b (B.T v) (A.S X u) V)

structure Costs : Prop where
  generic {r V} :
    (∀ z, X.band.lo ≤ z → z ≤ X.band.hi → r ≤ rk ((B.evG (D.shift z) v).push V)) →
      Premium (Ranked.subrank _) (Ranked.subrank _) (m B D) r
        (F A B D X u v) (rear A B D X u v V)
  window (p : Nat.Primes) (e : (P.place p).Eval) {a b} (hab : a ≤ b) {r V} :
    (∀ z, X.band.lo ≤ z → z ≤ X.band.hi → ∀ c, a ≤ c → c ≤ b →
      r * (b-c) ≤ e.len (((P.reduce p c b).map (B.ev (D.shift z) v)).push
        (((P.place p).slide a b c b (B.T v).obj).push V)).obj) →
      Premium (e.subrank ((P.place p).isLocal_reduce ..))
        (e.subrank ((P.place p).isLocal_reduce ..)) (m B D) r
        (WF A B D p a b X u v) (rearW A B D X u v p a b V)

class CostsAPI : Prop where
  costs {R : Arith} [Ambient R] {P : PrimePlaces R} {L}
    {A B : Tape P L} : Ready A → Ready B →
      ∀ {D : Box L} (X u) {v}, D.mass < v → Costs A B D X u v

end OAI.NumberTheory.Langlands.FundamentalCurve.Fuse
