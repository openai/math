module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsGalaxyWindows
public import OAI.MathematicalPhysics.VacuumCollapse.Extensions.Matrix

/-!
# Deep locality

Part of the interface assembled in Galaxy.API (`[GalaxyAPI]`). See Galaxy.Defs.
Locality up to negligible errors, between time windows:

* `Deep`: distant tile interactions extend L² → L² negligible.
* `DeepLane`: they are also smoothing between the indicated lanes,
  with negligible cost.

`Deep` is stable under L²-bounded composition and is easy to upgrade to
`DeepLane` for `Rough` operators. These and similar statements are
quite robust to losses: e.g., it's enough to be L²-bounded up to arbitrary
polynomial losses.

`Deep` is automatic for much of the operator calculus *before*
diagonalization, but not after. Here are some methods to establish it:

* compact range, or composition from such factors;
* already a cost that improves as we worsen order (e.g., high frequency);
* direct gain per scalar commutator;
* control during the passage to the diagonal (see Galaxy.API).

In particular we have a diagonal property `FlashGate` ensuring
`Deep` for simple temporal-frequency transition profiles.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open Micro Ultra MeasureTheory
open scoped Matrix Matrix.Norms.Elementwise
sb_fix_matrix

section

variable {I J : Type} [Request] [Design] [Scene]

def DeepLane (a b : Lane) (X : Hy (COp I J)) : Prop :=
  ∀ i j : HPane, Distant i j → ∀ s t,
    RMB coarse.Little (a.wt s) (b.wt t) (tile i ⊚ X ⊚ tile j) 1

end

/-! ## Operations -/

class StarFacts.DeepSimple : Prop where
  congr [Request] [Design] [Scene] {I J} {X Y : Hy (COp I J)}
    (h : Deep X) (e : Ev (X = Y)) : Deep Y
  range [Request] [Design] [Scene] {I J} {X : Hy (COp I J)}
    (h : ∀ i j : HPane, Distant i j → Ev (tile i ⊚ X ⊚ tile j = 0)) : Deep X
  zero [Request] [Design] [Scene] {I J} : Deep (I := I) (J := J) 0
  add [Request] [Design] [Scene] {I J} {X Y : Hy (COp I J)}
    (h : Deep X) (g : Deep Y) : Deep (X + Y)
  neg [Request] [Design] [Scene] {I J} {X : Hy (COp I J)} (h : Deep X) : Deep (-X)
  sub [Request] [Design] [Scene] {I J} {X Y : Hy (COp I J)}
    (h : Deep X) (g : Deep Y) : Deep (X - Y)
  smul [Request] [Design] [Scene] {I J} {X : Hy (COp I J)} {c : Hy ℂ}
    (h : Deep X) (hc : ‖c‖ ≲[coarse] 1) : Deep (c • X)
  smul_real [Request] [Design] [Scene] {I J} {X : Hy (COp I J)} {c : Hy ℝ}
    (h : Deep X) (hc : c ≲[coarse] 1) : Deep (c • X)
  sum [Request] [Design] [Scene] {I J} {α : Type} (s : Finset α)
    (X : Hy (α → COp I J))
    (h : ∀ p ∈ s, Deep (X p)) : Deep (∑ p ∈ s, X p)
  hsum [Request] [Design] [Scene] {I J} {α : Hy Type}
    (hne : ∀ [UIdx], Nonempty α) (s : [UIdx] → Finset α)
    (X : [UIdx] → α → COp I J) (hs : Nat.cast s.card ≲[coarse] 1)
    (h : ∀ p : [UIdx] → α, Ev (p ∈ s) → Deep (X p)) :
    Deep (∑ p ∈ s, X p)

namespace Deep
export StarFacts.DeepSimple (congr range zero add neg sub smul smul_real sum hsum)
end Deep

class StarFacts.DeepAlgebra : Prop where
  one [Request] [Design] [Scene] {I} [Fintype I] : Deep (I := I) (J := I) 1
  mul₀ [Request] [Design] [Scene] {I J K} [Fintype I] [Fintype J] [Fintype K]
    {Y : Hy (COp J K)} {X : Hy (COp I J)} (hy : Deep Y) (hx : Deep X)
    (gy : OMB coarse 1 1 Y 1) (gx : OMB coarse 1 1 X 1) :
    Deep (Y ⊚ X)
  mul [Request] [Design] [Scene] {I J K} [Fintype I] [Fintype J] [Fintype K]
    {Y : Hy (COp J K)} {X : Hy (COp I J)} (hy : Deep Y) (hx : Deep X)
    {a b c : Lane} {s t : ℝ}
    (gy : Rough coarse 1 t b c Y) (gx : Rough coarse 1 s a b X) :
    Deep (Y ⊚ X)
  dag [Request] [Design] [Scene] {I J} [Fintype I] [Fintype J]
    {X : Hy (COp I J)} (h : Deep X) {a b : Lane} {s t : ℝ}
    (g : Ev (MMaps (a.wt s) (b.wt t) X)) : Deep (X†)
  dag₀ [Request] [Design] [Scene] {I J} [Fintype I] [Fintype J]
    {X : Hy (COp I J)} (h : Deep X) (g : Ev (MMaps 1 1 X)) : Deep (X†)
  bar [Request] [Design] [Scene] {I J} [Fintype I] [Fintype J]
    {X : Hy (COp I J)} (h : Deep X) {a b : Lane} {s t : ℝ}
    (g : Ev (MMaps (a.wt s) (b.wt t) X)) : Deep (barMat X)
  negligible [Request] [Design] [Scene] {I J} [Fintype I] [Fintype J]
    {X : Hy (COp I J)} (h : RMB coarse.Little 1 1 X 1) : Deep X
  neumann [Request] [Design] [Scene] {I} [Fintype I] {X : Hy (COp I I)}
    (h : Deep X) (small : Ev (MBd 1 1 X (1/2))) :
    Deep (MatOp.neumann X)

namespace Deep
export StarFacts.DeepAlgebra (one mul₀ mul dag dag₀ bar negligible neumann)
end Deep

/-! ## Distant interactions on lanes -/

class StarFacts.DeepLanes : Prop where
  deep [Request] [Design] [Scene] {I J} {X : Hy (COp I J)} {a b}
    (h : DeepLane a b X) : Deep X
  congr [Request] [Design] [Scene] {I J} {X Y : Hy (COp I J)} {a b}
    (h : DeepLane a b X) (e : Ev (X = Y)) :
    DeepLane a b Y
  range [Request] [Design] [Scene] {I J} {X : Hy (COp I J)} {a b}
    (h : ∀ i j : HPane, Distant i j → Ev (tile i ⊚ X ⊚ tile j = 0)) :
    DeepLane a b X
  of_comm [Request] [Design] [Scene] {I J} [Fintype I] [Fintype J]
    {X : Hy (COp I J)} {a b} {a' b' : Lane} {s t : ℝ}
    (h : Ev (MMaps (a'.wt s) (b'.wt t) X))
    (he : ∀ i : HPane, Ev (tile i ⊚ X = X ⊚ tile i)) :
    DeepLane a b X
  mul [Request] [Design] [Scene] {I J K} [Fintype I] [Fintype J] [Fintype K]
    {Y : Hy (COp J K)} {X : Hy (COp I J)} {a b c} {s t : ℝ}
    (hy : DeepLane b c Y) (hx : DeepLane a b X)
    (gy : Shift coarse 1 t b c Y) (gx : Shift coarse 1 s a b X) :
    DeepLane a c (Y ⊚ X)
  lane [Request] [Design] [Scene] {I J} [Fintype I] [Fintype J]
    {X : Hy (COp I J)} {a b} {s : ℝ}
    (h : Deep X) (g : Rough coarse 1 s a b X) :
    DeepLane a b X
  zero [Request] [Design] [Scene] {I J} {a b} : DeepLane (I := I) (J := J) a b 0
  add [Request] [Design] [Scene] {I J} {X Y : Hy (COp I J)} {a b}
    (h : DeepLane a b X) (g : DeepLane a b Y) : DeepLane a b (X + Y)
  neg [Request] [Design] [Scene] {I J} {X : Hy (COp I J)} {a b}
    (h : DeepLane a b X) : DeepLane a b (-X)
  sub [Request] [Design] [Scene] {I J} {X Y : Hy (COp I J)} {a b}
    (h : DeepLane a b X) (g : DeepLane a b Y) : DeepLane a b (X - Y)
  smul [Request] [Design] [Scene] {I J} {X : Hy (COp I J)} {a b} {c : Hy ℂ}
    (h : DeepLane a b X) (hc : ‖c‖ ≲[coarse] 1) : DeepLane a b (c • X)
  smul_real [Request] [Design] [Scene] {I J} {X : Hy (COp I J)} {a b} {c : Hy ℝ}
    (h : DeepLane a b X) (hc : c ≲[coarse] 1) : DeepLane a b (c • X)
  dag [Request] [Design] [Scene] {I J} [Fintype I] [Fintype J]
    {X : Hy (COp I J)} {a b} (h : DeepLane a b X) {s t : ℝ}
    (g : Ev (MMaps (a.wt s) (b.wt t) X)) : DeepLane b a (X†)
  bar [Request] [Design] [Scene] {I J} [Fintype I] [Fintype J]
    {X : Hy (COp I J)} {a b} (h : DeepLane a b X) {s t : ℝ}
    (g : Ev (MMaps (a.wt s) (b.wt t) X)) : DeepLane a b (barMat X)

namespace DeepLane
export StarFacts.DeepLanes
  (deep congr range of_comm mul zero add neg sub smul smul_real dag bar)
end DeepLane

namespace Deep
export StarFacts.DeepLanes (lane)
end Deep

/-- Arbitrary smoothing on separated sets (no scene or Deep needed). -/
class StarFacts.Separated : Prop where
  separated [HPeriod] {I J K L} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    {T : Hy (COp J K)} {X : Hy (COp I J)} {Y : Hy (COp K L)}
    {A B C : Hy ℝ} {u v w : ℝ} {a b c e : Lane} {g : Budget}
    {f : Hy (ESU → ℂ)}
    (ht : Rough g B v b c T)
    (hx : Shift g C w a b X) (hy : Shift g A u c e Y)
    (hf : Coeff g 1 f)
    (h₁ : Ev (scalarOp f ⊚ X = 0)) (h₂ : Ev (Y ⊚ scalarOp f = Y))
    (p : ℝ) : Shift g (A * (B * C)) p a e (Y ⊚ T ⊚ X)
  tile_separated [HPeriod] {I J} [Fintype I] [Fintype J] {X : Hy (COp I J)}
    {A : Hy ℝ} {u : ℝ} {a b : Lane} {g : Budget} {i j : [UIdx] → Pane}
    (h : Rough g A u a b X) (hij : Ev (4 ≤ arc (mark i) (mark j))) (p : ℝ) :
    Shift g A p a b (tile i ⊚ X ⊚ tile j)

namespace Rough
export StarFacts.Separated (separated tile_separated)
end Rough

/-! ## Criteria -/

class StarFacts.DeepBuilders : Prop where
  of_matrix [Request] [Design] [Scene] {I J} [Fintype I] [Fintype J]
    {f : Hy (ESU → Matrix J I ℂ)} {a b} (h : Ev (MemLp f 2 cylVol)) :
    DeepLane a b (matrixOp f)
  of_scalar [Request] [Design] [Scene] {I} [Fintype I]
    {f : Hy (ESU → ℂ)} {a b} (h : Ev (MemLp f 2 cylVol)) :
    DeepLane a b (scalarOp (I := I) f)
  of_spatial [Request] [Design] [Scene] {I J} [Fintype I] [Fintype J] {a b}
    (T : Hy (SOp I J)) : DeepLane a b (fiberOp (fun _ => T))

  deep_matrixOp [Request] [Design] [Scene] {I J} [Fintype I] [Fintype J]
    {f : Hy (ESU → Matrix J I ℂ)} (h : Ev (MemLp f 2 cylVol)) :
    Deep (matrixOp f)
  deep_scalarOp [Request] [Design] [Scene] {I} [Fintype I]
    {f : Hy (ESU → ℂ)} (h : Ev (MemLp f 2 cylVol)) :
    Deep (scalarOp (I := I) f)
  deep_spatial [Request] [Design] [Scene] {I J} [Fintype I] [Fintype J]
    (T : Hy (SOp I J)) : Deep (fiberOp (fun _ => T))
  deep_shift [Request] [Design] [Scene] {I} [Fintype I]
    {t : Hy ℝ} (h : ¬ FarArc t 0) :
    Deep (shiftOp (I := I) t)
  deep_block [Request] [Design] [Block] {I J} [Fintype I] [Fintype J]
    {X : Hy (COp I J)} {A : Hy ℝ} {k : ℝ} {a b}
    (h : Rough faint A k a b X) (ha : A ≲[coarse] 1) :
    Deep X
  deep_high [Request] [Design] [Scene] {I J} [Fintype I] [Fintype J]
    {X : Hy (COp I J)} {a b} {ε : ℝ} (hp : 0 < ε) (C : ℝ) (n₀ : ℕ)
    (h : ∀ n : ℕ, n₀ ≤ n → Rough faint (m ^ (ε * n - C)) n a b X) :
    Deep X
  deep_ad [Request] [Design] [Scene] {I J} [Fintype I] [Fintype J]
    {X : Hy (COp I J)} {ε : ℝ} (hp : 0 < ε)
    (h : ∀ (f : Hy (ESU → ℂ)), Coeff .base 1 f → ∀ n : ℕ,
      OMB faint 1 1 (adWord (List.replicate n (.scalar f)) X) (m ^ (ε * n))) :
    Deep X

export StarFacts.DeepBuilders (deep_matrixOp deep_scalarOp deep_spatial deep_shift
  deep_block deep_high deep_ad)

namespace DeepLane
export StarFacts.DeepBuilders (of_matrix of_scalar of_spatial)
end DeepLane

/-! ## Transition templates -/

/-- Deep locality for particular smooth frequency transitions,
ensured when passing to the diagonal.

Allows independent choices for each spatial mode and fiber index, and
arbitrary centers; we only have to limit how sharp the cut is in τ. -/
class FlashGate [Request] [Design] [Scene] : Prop where
  deep_transition {I} [Fintype I] (a b : Hy (S3.Freq × I → ℝ))
    (h : ∀ i : Hy (S3.Freq × I), a i ≲ 1) :
    Deep (MatOp.diag fun p : CIdx × I =>
      Real.smoothTransition (a (p.1.2, p.2) * tau p.1.1 + b (p.1.2, p.2)))
  deep_transition_ball {I} [Fintype I] (a b c : Hy (S3.Freq × I → ℝ))
    (h : ∀ i : Hy (S3.Freq × I), a i ≲ 1) :
    Deep (MatOp.diag fun p : CIdx × I =>
      Real.smoothTransition
        (2 - (a (p.1.2, p.2) * tau p.1.1 + b (p.1.2, p.2)) ^ 2 - c (p.1.2, p.2) ^ 2))
  deep_transition_sqrt {I} [Fintype I] (a b c : Hy (S3.Freq × I → ℝ))
    (h : ∀ i : Hy (S3.Freq × I), a i ≲ 1) :
    Deep (MatOp.diag fun p : CIdx × I =>
      Real.smoothTransition
        (Real.sqrt ((a (p.1.2, p.2) * tau p.1.1 + b (p.1.2, p.2)) ^ 2 +
          c (p.1.2, p.2) ^ 2) - 1))
  deep_lam_low {I} [Fintype I] (r : Hy ℝ) (h : 1 ≲ r) :
    Deep (MatOp.diag fun p : CIdx × I =>
      Real.smoothTransition (2 - (lam p.1 / r) ^ 2))
  deep_lam_high {I} [Fintype I] (r : Hy ℝ) (hp : Ev (0 < r)) (h : 1 ≲ r) :
    Deep (MatOp.diag fun p : CIdx × I =>
      Real.smoothTransition (lam p.1 / r - 1))

export FlashGate (deep_transition deep_transition_ball deep_transition_sqrt
  deep_lam_low deep_lam_high)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM
