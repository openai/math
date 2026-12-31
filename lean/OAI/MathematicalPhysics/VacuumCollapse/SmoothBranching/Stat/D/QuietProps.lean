module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Moderate
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Quiet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.WickGaussNet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Gamble
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Order
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.RBill
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.ChartBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Project

/-!
# Statistical error interface (V.D4, D5, D7)

The pre-solution `Pieces` on a whole ball of inputs has both horizontal
tensor bounds and a high-probability moderate residual estimate
uniformly for inputs within a batch. The horizontal estimates are also
used to prepare data on the disks. This file describes these outputs, packaged
as `Quiet`, at the soft (subpower) level. `Origin` records the relationship of
the insertion terms with the first-chaos launch field.

Here the core and ball regimes are implicit. To obtain this package one
also has to prescribe and control the first-chaos field ("wave").
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Render Ultra Filter

/-- Exact source identities at an input, in terms of first-chaos synthesis.
In particular the singleton label (first on H3) interacts with the other slots
by ordinary product on Wick readout of H, giving an ordinary directional
derivative; the singleton keeps the noise support of the first-chaos field. -/
structure Origin {K : Type} [Fintype K] (N : ℝ)
    (wave : Seed → K → Tensor) (u : Parts) (p : Pieces K) : Prop where
  A : p.A = wave (Parts.w N u, u.2)
  H3 (s : K) (k : K × K) :
    p.H3 (s, k) =
      linDiff (fun v => wave v s) (Parts.w N u, u.2) (∑ i ∈ lower N, p.Z i k, 0)
  singleton (g : K → ℝ) (s : K) :
    p.singleton g s = linDiff (fun v => wave v s) (Parts.w N u, u.2) (p.lowZ N g, 0)
  readH (g : K → ℝ) : p.readH g = ∑ s, g s • p.singleton g s

variable [Freq]
local notation "N" => Freq.N

/-! ## Horizontal costs

A batch will index eligible inputs for one macro record. It goes in the
open parameter slot of all the mask bills. Costs below are soft and
normalized: with frequency `q`, the cost on the field itself has an extra
factor `1/q`. Everything is on packets.
-/

structure WaveBill {T I : Hy Type} (d : Hy Core) (m : Family (Mask I)) (x : Bool)
    (q : Hy ℝ) (f : Family (T → I → Tensor)) (b : Hy ℝ) : Prop where
  value : MBill m x True q f (b / q)
  eqn : MBill m x True q (fun t k => lhs d (f t k)) b

/-- Like `WaveBill` but with an angular source subtracted from lhs (we
take minus the quadratic source as angular source). -/
structure QuadraticBill {T : Hy Type} (d : Hy Core)
    (p : Family (T → Pieces NoiseSlot))
    (i : Hy ℕ) (m : Family (Mask (NoiseSlot × NoiseSlot))) (x : Bool) (b : Hy ℝ) : Prop where
  value : MBill m x True (width N i) (fun t => (p t).Z i) (b / width N i)
  eqn : MBill m x True (width N i)
    (fun t k => lhs d ((p t).Z i k) + cLP (dyFreq i) (quadOp d ((p t).A k.1) ((p t).A k.2))) b

/-- Horizontal mask estimates. Noise masks index labeled slots in order,
then specify spatial bit x (`true` means output). All-out costs include a
spatial-slice Hilbert–Schmidt estimate. `base` is the first-chaos
coefficient field at zero input. -/
structure Horizontal {T : Hy Type} (d : Hy Core) (δ : ℝ)
    (base : Family (NoiseSlot → Tensor)) (p : Family (T → Pieces NoiseSlot)) : Prop where
  A (a x : Bool) : a ≠ x →
    WaveBill d (mask a) x N (fun t => (p t).A) (Npow (-1.5))
  shift (a x : Bool) : a ≠ x →
    WaveBill d (mask a) x N (fun t k => (p t).A k - base k) (Npow (-1.5 - δ))
  Z ⦃i : Hy ℕ⦄ : Ev (i ∈ active N) → ∀ a b x : Bool, (a ≠ x ∨ b ≠ x) →
    QuadraticBill d p i (mask2 a b) x (Npow (-1.5) / width N i)
  Z_mix ⦃i : Hy ℕ⦄ : Ev (i ∈ active N) → ∀ a b x : Bool, a ≠ b →
    QuadraticBill d p i (mask2 a b) x (Npow (-2.5))
  H3 (a b c x : Bool) : a ≠ x →
    WaveBill d (mask3 a b c) x N (fun t => (p t).H3) (Npow (-1.5 - 0.73))
  H3_mix (a b c x : Bool) : b ≠ c →
    WaveBill d (mask3 a b c) x N (fun t => (p t).H3) (Npow (-1.5 - 0.46))
  H1 (a x : Bool) : a ≠ x →
    WaveBill d (mask a) x N (fun t => (p t).H1) (Npow (-2.5 - gap / 2))
  H1_hs :
    WaveBill d (mask true) true N (fun t => (p t).H1) (Npow (-1 - gap / 2))
  V3 ⦃i : Hy ℕ⦄ : Ev (i ∈ active N) → ∀ a b c x : Bool, (a ≠ x ∨ b ≠ x ∨ c ≠ x) →
    WaveBill d (mask3 a b c) x (width N i) (fun t => (p t).V3 i) (Npow (-2.5 + 3 * gap))
  V1 ⦃i : Hy ℕ⦄ : Ev (i ∈ active N) → ∀ a x : Bool, a ≠ x →
    WaveBill d (mask a) x (width N i) (fun t => (p t).V1 i) (Npow (-2.5 + 3 * gap))
  V1_hs ⦃i : Hy ℕ⦄ : Ev (i ∈ active N) →
    WaveBill d (mask true) true (width N i) (fun t => (p t).V1 i) (Npow (-1 - theta / 8))
  W1 :
    WaveBill d (mask false) true N (fun t => (p t).W1) (Npow (-1.5 - 1.19))
  W3 :
    WaveBill d (mask false) true N (fun t => (p t).W3) (Npow (-1.5 - 1.19))
  W5 :
    WaveBill d (mask false) true N (fun t => (p t).W5) (Npow (-1.5 - 1.19))

/-! ## Readout -/

/-- A useful size estimate on Z (e.g. for insertion). -/
def ZRead (p : Family (Pieces NoiseSlot)) (g : Family Dice) : Prop :=
  ∀ ⦃i : Hy ℕ⦄, Ev (i ∈ active N) →
    CStamp True (width N i) (p.readZ g i) (Npow (-1.5) * width N i ^ (-0.5 : ℝ))

def CanUse (d : Hy Core) (δ : ℝ) (u : Hy Parts) : Prop :=
  Allowed d δ (topFreq N δ) u

def Batch {T : Hy Type} (d : Hy Core) (δ : ℝ) (U : Family (T → Parts)) : Prop :=
  ∀ t : Family T, CanUse d δ (U t)

/-- Echo closure, to allow high-probability readout through a batch on the cover,
by working on one period. -/
def BatchLoops {T : Hy Type} (P : Hy ℕ) (U : Family (T → Parts)) : Prop :=
  Ev (∀ (j : ℤ), (P : ℤ) ∣ j → ∀ t, ∃ t', U t' = scroll j (U t))

/-- Readout package for the master at an input. -/
structure Readout (ag δ : ℝ) (M : Family (Master NoiseSlot))
    (d : Hy Core) (u : Hy Parts) (g : Family Dice) : Prop where
  zread : ZRead (M d u) g
  yield ⦃B : Hy ℝ⦄ : SlotCut δ B → Allowed d δ B u →
    Yield d ag δ B u ((M d u).X N g) ((M d u).readA g) ((M d 0).readA g)

/-! ## The package -/

/-- Output of the statistical construction on a family K with echo period P.

Polynomiality, echo and insertion identities are exact and even hold for arbitrary
inputs. Nearness and mask costs apply on the allowed inputs. Nearness is only
requested between macros at a common parts input.

For the high-probability statements, work with nonempty batches. `gaussNet`:
readout holds with high probability simultaneously over any hyperfinite net of
the pairs (macro, batch) of log-cardinality ≲ the exponent budget D. No count
on the batch size within such a pair. -/
structure Quiet (K : Hy (Set Core)) (P : Hy ℕ) (ag δ : ℝ)
    (wave : Family (Core → Seed → NoiseSlot → Tensor))
    (M : Family (Master NoiseSlot)) : Prop where
  polynomial : ∃ n : ℕ, Ev (∀ d ∈ K, ∀ g, LinePoly n (fun u => (M d u).X N g))
  echo : Ev (∀ d ∈ K, ∀ j : ℤ, (P : ℤ) ∣ j →
    ∀ u g, (M d (scroll j u)).X N g = scroll j ((M d u).X N g))
  origin : Ev (∀ d ∈ K, ∀ u, Origin N (wave d) u (M d u))
  nudge ⦃d d' : Hy Core⦄ ⦃u : Hy Parts⦄ ⦃g : Family Dice⦄ :
    Ev (d ∈ K) → Ev (d' ∈ K) → Nudge d d' → CanUse d δ u → CanUse d' δ u →
    (∀ s : Family NoiseSlot, g s ≲[poly] 1) → (M d u).X N g ≋ (M d' u).X N g
  horizontal ⦃T : Hy Type⦄ [∀ [UIdx], Nonempty T] ⦃d : Hy Core⦄ ⦃U : Family (T → Parts)⦄ :
    Ev (d ∈ K) → Batch d δ U → Horizontal d δ (wave d 0) (fun t => M d (U t))
  motion ⦃T : Hy Type⦄ [∀ [UIdx], Nonempty T] ⦃d : Hy Core⦄ ⦃U : Family (T → Parts)⦄ :
    Ev (d ∈ K) → Batch d δ U → ∀ a x : Bool, a ≠ x →
    MBill (mask a) x True N
      (fun t k => lhs d ((M d (U t)).A k) +
        (2 : ℝ) • quadOp d (Parts.w N (U t)) ((M d (U t)).A k))
      (Npow (-1.5) / N)
  readout (T : Hy Type) [∀ [UIdx], Nonempty T] ⦃D : Hy ℝ⦄ :
    Real.log N ≲ max 1 D → D ≲ₛ 1 →
    ∀ᶠ p in gaussNet NoiseSlot D (Core × (T → Parts)),
      Ev (p.1.1 ∈ K) → Batch p.1.1 δ p.1.2 → BatchLoops P p.1.2 →
      ∀ t : Family T, Readout ag δ M p.1.1 (p.1.2 t) p.2

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D
