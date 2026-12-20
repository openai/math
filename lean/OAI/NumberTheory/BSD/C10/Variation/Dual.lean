module

public import OAI.NumberTheory.BSD.C10.Variation.Sampler
public import OAI.NumberTheory.BSD.C11.B.Biform
public import OAI.NumberTheory.BSD.C11.B.QDegree
public import OAI.NumberTheory.BSD.Prob.Penalty.Basic

@[expose] public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR
open scoped Matrix Matrix.Norms.Frobenius RealInnerProductSpace

namespace OAI.NumberTheory.BSD.C10

variable {ι : Type} [Fintype ι] {L : Type*}

namespace DualVariation

/-- Step test and offered cost. -/
structure Bid (ι : Type) (L : Type*) where
  v : QCol ι
  f : ℝ
  reward : Penalty L
  cost : ℝ

def drift (a : ℝ) (Y : QHerm ι) (v : QCol ι) : QCol ι × ℝ :=
  (Y.m * v, -a * Y.eval v)

def charge (N : ℝ) (A B : L) (z : ℝ) : Penalty L :=
  .one (N + z) A + .one (N - z) B

/-- Moving weight `hi-lo` to `S` rather than `B`. -/
def viaCharge (N : ℝ) (A B : L) (lo hi : ℝ) (S : L) : Penalty L :=
  .one (hi - lo) S + (.one (N + lo) A + .one (N - hi) B)

variable (W : QCol ι → ℝ → Penalty L → ℝ)

def delta (N : ℝ) (A B : L) (lo hi : ℝ) (w : QCol ι × ℝ) : ℝ :=
  W w.1 (N + w.2) (charge N A B lo) - W w.1 (N + w.2) (charge N A B hi)

def viaDelta (N : ℝ) (A B : L) (lo hi : ℝ) (S : L) (w : QCol ι × ℝ) : ℝ :=
  W w.1 (N + w.2) (viaCharge N A B lo hi S) - W w.1 (N + w.2) (charge N A B hi)

def clamp [Min L] [Max L] (A B S : L) : L :=
  A ⊔ (S ⊓ B)

def boundary [RankLat L] (N : ℝ) (w : QCol ι × ℝ) : ℝ :=
  W w.1 (w.2 - N) 0 + W w.1 (N + w.2) 0 - (N + w.2) * total L

/-- Contribution of the step (cost moved to the left). -/
def term [Min L] [Max L] (a : ℝ) (Y : QHerm ι) (μ : Sampler (QCol ι × ℝ))
    (N : ℝ) (A B : L) (lo hi : ℝ) (b : Bid ι L) : ℝ :=
  b.f * μ.mean (delta W N A B lo hi) +
    b.reward.sum (fun S => μ.mean (viaDelta W N A B lo hi (clamp A B S))) +
    μ.D (drift a Y b.v) (delta W N A B lo hi) -
    (hi - lo) * b.cost

variable [RankLat L]

/-- Regularity, cost and sampler condition on each bid. -/
structure Valid (a : ℝ) (D : QDegree ι L) (Y : QHerm ι) (μ : Sampler (QCol ι × ℝ))
    (A : L) (b : Bid ι L) : Prop where
  reg : ∀ S ∈ b.reward, D.reg S
  bound (U : L) : D.reg U →
    ⟪D.d U - D.d A, Y⟫ + b.f * (len U - len A) +
      b.reward.sum (fun S => len (U ⊓ S) - len (A ⊓ S)) ≤ b.cost
  der : μ.Derivable (drift a Y b.v)

/-- Vertical cut grid, indexed by any finite type. -/
structure CutPath (D : QDegree ι L) {I : Type*} [Fintype I] (A B : I → L) : Prop where
  regA (i) : D.reg (A i)
  regB (i) : D.reg (B i)
  le (i) : A i ≤ B i
  tele (g : L → ℝ) : ∑ i, (g (B i) - g (A i)) = g ⊤ - g ⊥

/-- Strike grid; each step goes from hi to lo. -/
structure Grid (N : ℝ) {J : Type*} [Fintype J] (lo hi : J → ℝ) : Prop where
  pos : 0 < N
  left (j) : -N ≤ lo j
  right (j) : hi j ≤ N
  lt (j) : lo j < hi j
  tele (g : ℝ → ℝ) : ∑ j, (g (lo j) - g (hi j)) = g (-N) - g N

end DualVariation

open DualVariation

variable [RankLat L]

structure DualVariation (a : ℝ) (D : QDegree ι L)
    (W : QCol ι → ℝ → Penalty L → ℝ) (e : Biform ι) : Prop where
  small {Y : QHerm ι} (hY : 0 ≤ Y) (μ : Sampler (QCol ι × ℝ))
      {I : Type} [Fintype I] {A B : I → L} (hp : CutPath D A B)
      {J : Type} [Fintype J] {N : ℝ} {lo hi : J → ℝ} (hg : Grid N lo hi)
      (b : I → J → Bid ι L)
      (hb : ∀ i j, Valid a D Y μ (A i) (b i j)) :
    μ.mean (fun w => e (QHerm.rankOne w.1) Y) +
        ∑ i, ∑ j, term W a Y μ N (A i) (B i) (lo j) (hi j) (b i j) ≤
      a * Y.trace * μ.mean (boundary W N)

namespace DualVariation

variable {I J : Type*} [Fintype I] [Fintype J]
variable {a : ℝ} {D : QDegree ι L}
  {W : QCol ι → ℝ → Penalty L → ℝ} {e : Biform ι}

theorem CutPath.reindex {A B : I → L} (h : CutPath D A B) (f : J ≃ I) :
    CutPath D (fun j => A (f j)) (fun j => B (f j)) where
  regA j := h.regA (f j)
  regB j := h.regB (f j)
  le j := h.le (f j)
  tele g := (f.sum_comp fun i => g (B i) - g (A i)).trans (h.tele g)

theorem Grid.reindex {N : ℝ} {lo hi : I → ℝ} (h : Grid N lo hi) (f : J ≃ I) :
    Grid N (fun j => lo (f j)) (fun j => hi (f j)) where
  pos := h.pos
  left j := h.left (f j)
  right j := h.right (f j)
  lt j := h.lt (f j)
  tele g := (f.sum_comp fun i => g (lo i) - g (hi i)).trans (h.tele g)

theorem bound (h : DualVariation a D W e)
    {Y : QHerm ι} (hY : 0 ≤ Y) (μ : Sampler (QCol ι × ℝ))
    {A B : I → L} (hp : CutPath D A B)
    {N : ℝ} {lo hi : J → ℝ} (hg : Grid N lo hi)
    (b : I → J → Bid ι L)
    (hb : ∀ i j, Valid a D Y μ (A i) (b i j)) :
    μ.mean (fun w => e (QHerm.rankOne w.1) Y) +
        ∑ i, ∑ j, term W a Y μ N (A i) (B i) (lo j) (hi j) (b i j) ≤
      a * Y.trace * μ.mean (boundary W N) := by
  let f := (Fintype.equivFin I).symm
  let g := (Fintype.equivFin J).symm
  refine le_trans (le_of_eq ?_) (h.small hY μ (hp.reindex f) (hg.reindex g)
    (fun i j => b (f i) (g j)) (fun i j => hb (f i) (g j)))
  symm
  refine congrArg _ (Fintype.sum_equiv f _ _ fun i => ?_)
  exact Fintype.sum_equiv g _ _ fun j => rfl

end DualVariation
end OAI.NumberTheory.BSD.C10
