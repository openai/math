module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Core.Spectral

/-!
# Harmonic estimates for the core

Compare ADS Xflat (“Fourier estimates on a patch” and spectral summations
in the trilinear and quartic estimates). Here are the specifications
for estimates that don't involve the null structure (nor its symbols).
We give them as a class `HarmonicAPI`.

The inputs are arbitrary clips, called ledgers here when packaged with
their frequencies. We normalize so that:

* each coefficient is represented by an amplitude `b` (relative to the
  original state estimate, we divide by √frequency);
* the square cost per coefficient is `d b²` with `d` akin to modulation.

We estimate sums (of coefficients or interactions) given estimates on
the individual terms.
In particular we define *charges* against the spectral estimates.
For example, to verify a quartic bound one can compare with either
of two products of pair charges, corresponding to different pairings
in the summation over coefficients.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Core.Flat

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Micro Ultra RM
open scoped Real FastInstances FastInstances.Normed

structure Ledger where
  p : ℝ
  x : Clip

namespace Ledger

/-- Index set for the sum of tones. -/
def page (A : Ledger) := notes A.p

/-- Amplitude (relative to √p). -/
def b (A : Ledger) (n : Note) : ℝ :=
  match waveSign n.2 with
  | none => ‖A.x n‖ / √A.p
  | some _ => ‖A.x n‖

/-- Modulation. -/
def d (A : Ledger) (R : ℝ) (n : Note) : ℝ :=
  match waveSign n.2 with
  | none => A.p
  | some _ => massWeight R n

def cost (A : Ledger) (C : Cell) := fare C.R A.p A.x

end Ledger

/-- (Chart) velocity. -/
def v (n : Note) : V 3 :=
  match waveSign n.2 with
  | none => 0
  | some s => velocity s (space (freq n.1))

/-- Pair charge. Used when k doesn't exceed either frequency by more
than a bounded factor. -/
def pair (R k : ℝ) (A B : Ledger) (a b : Note) : ℝ :=
  √(k / A.p + k / B.p + A.d R a / k + B.d R b / k + ‖v a - v b‖)

/-- Trilinear charge with k the frequency of ledger A. -/
def triple (R k : ℝ) (A B D : Ledger) (a b d : Note) : ℝ :=
  √(A.d R a) * pair R k B D b d +
  √(B.d R b) * pair R k A D a d +
  √(D.d R d) * pair R k A B a b

/-- Quartic charge. The last terms help pay for the regularization cap;
in using this charge the requirement is a bound holding for *every*
choice of unit vector η. Here j is the exchange frequency. -/
def quad (R k : ℝ) (A B D E : Ledger) (a b d e : Note) (j : Λ 4) (η : V 3) : ℝ :=
  pair R k A B a b * pair R k D E d e +
  pair R k A D a d * pair R k B E b e +
  |η ⬝ᵥ v a| + R⁻¹ / (1 + |η ⬝ᵥ space (freq j)|)

variable [Request] [Design] [Scene]

structure Charge3 (C : Hy Cell) (A B D : Hy Ledger) (l : Hy (Λ 4))
    (a b d : Hy Note) (F : Hy ℂ) : Prop where
  high : A.p ≲ B.p ∧ A.p ≲ D.p
  conserve : Ev (a.1 + (l + b.1 + d.1) = 0)
  cost : ‖F‖ ≲[faint]
    C.P / A.p * triple C.R A.p A B D a b d * (A.b a * B.b b * D.b d)

structure Charge4 (C : Hy Cell) (k : Hy ℝ) (A B D E : Hy Ledger) (l n : Hy (Λ 4))
    (a b d e : Hy Note) (F : Hy ℂ) : Prop where
  high : k ≲ A.p ∧ k ≲ B.p ∧ k ≲ D.p ∧ k ≲ E.p
  comparable : A.p ≐ B.p
  conserve : Ev (l + a.1 + b.1 + (n + d.1 + e.1) = 0)
  size : ‖freq (l + a.1 + b.1)‖ ≲ k
  cost (η : Hy (V 3)) (h : Ev (‖η‖ = 1)) :
    ‖F‖ ≲[faint] C.P ^ 2 / k ^ 2 *
      quad C.R k A B D E a b d e (l + a.1 + b.1) η * (A.b a * B.b b * D.b d * E.b e)

/-- Bounds on a tone arising in a correction (weight shift l). -/
structure Charge2 (k : Hy ℝ) (A B : Hy Ledger) (l : Hy (Λ 4))
    (a b : Hy Note) (F : Hy Display) : Prop where
  high : k ≲ A.p ∧ k ≲ B.p
  size : ‖freq (l + a.1 + b.1)‖ ≲ k
  cost : ‖F‖ ≲[faint] k⁻¹ * A.b a * B.b b

structure Harmonic (C : Hy Cell) : Prop where
  single (A : Hy Ledger) (ha : High C A.p) {H : Hy Head}
      {f : Hy PaneView} (hc : Ev (Color H A.p f))
      (G : Hy (Note → Display))
      (hf : Ev (∀ X, f X = ∑ a ∈ A.page, osc a.1 X • G a))
      (hg : ∀ a : Hy Note, Ev (a ∈ A.page) → ‖G a‖ ≲[faint] √A.p * A.b a) :
    Level C H A.p f false (A.cost C)
  mixture (A B : Hy Ledger) (ha : High C A.p) (hb : High C B.p)
      {k : Hy ℝ} (hk : High C k) {H : Hy Head} {f : Hy PaneView}
      (hc : Ev (Color H k f))
      (s : Hy (Finset (Λ 4))) (w : Hy (Λ 4 → ℂ))
      (hw : (∑ l ∈ s, ‖w l‖) ≲[faint] 1)
      (hs : ∀ l : Hy (Λ 4), Ev (l ∈ s) → ‖freq l‖ ≲ k)
      (G : Hy (Λ 4 → Note → Note → Display))
      (hf : Ev (∀ X, f X = ∑ l ∈ s, w l •
        ∑ a ∈ A.page, ∑ b ∈ B.page, osc (l + a.1 + b.1) X • G l a b))
      (hg : ∀ (l : Hy (Λ 4)) (a b : Hy Note),
        Ev (l ∈ s) → Ev (a ∈ A.page) → Ev (b ∈ B.page) → Ev (G l a b ≠ 0) →
          Charge2 k A B l a b (G l a b)) :
    Level C H k f true (A.cost C * B.cost C)
  three (A B D : Hy Ledger) (ha : High C A.p) (hb : High C B.p) (hd : High C D.p)
      (l : Hy (Λ 4)) (hl : ‖freq l‖ ≲ A.p)
      (F : Hy (Note → Note → Note → ℂ))
      (hf : ∀ a b d : Hy Note,
        Ev (a ∈ A.page) → Ev (b ∈ B.page) → Ev (d ∈ D.page) →
        Ev (F a b d ≠ 0) → Charge3 C A B D l a b d (F a b d)) :
    ‖∑ a ∈ A.page, ∑ b ∈ B.page, ∑ d ∈ D.page, F a b d‖ ≲[faint]
      C.P * A.cost C * B.cost C * D.cost C
  four (A B D E : Hy Ledger)
      (ha : High C A.p) (hb : High C B.p) (hd : High C D.p) (he : High C E.p)
      (k : Hy ℝ) (hk : High C k)
      (l n : Hy (Λ 4)) (hl : ‖freq l‖ ≲ k) (hn : ‖freq n‖ ≲ k)
      (F : Hy (Note → Note → Note → Note → ℂ))
      (hf : ∀ a b d e : Hy Note,
        Ev (a ∈ A.page) → Ev (b ∈ B.page) → Ev (d ∈ D.page) → Ev (e ∈ E.page) →
        Ev (F a b d e ≠ 0) → Charge4 C k A B D E l n a b d e (F a b d e)) :
    ‖∑ a ∈ A.page, ∑ b ∈ B.page, ∑ d ∈ D.page, ∑ e ∈ E.page, F a b d e‖ ≲[faint]
      C.P ^ 2 * A.cost C * B.cost C * D.cost C * E.cost C

class HarmonicAPI : Prop where
  harmonic {C : Hy Cell} : BasicScale C → Harmonic C

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Core.Flat
