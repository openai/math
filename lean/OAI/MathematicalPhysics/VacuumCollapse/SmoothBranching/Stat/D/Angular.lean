module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Base
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Rows
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Mass.Face
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Exchange
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Project
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.RBill

/-!
# Quadratic division on the physical cylinder (V.D1.5)

At high frequencies we bill a quadratic interaction with a gain: inversely
proportional to the *least* of the three frequencies. The inputs should be
waves (approximate kernel of the linearized equation). And the gain is for
the **error**: after splitting off a linearized equation term.
Thus, writing schematically `S = L b + error`, we get

* cost `H` of `S`, even on non-wave inputs;
* (high output frequency `r`) cost `H / (r * gain)` of `b`, even on non-wave inputs;
* (high output frequency `r`) cost `H / gain` of `error` on waves.

Here

* `S = cLP r ∘ quadOp` is the projected quadratic source;
* `H` is the expected cost from the two derivatives, two inputs and
  interaction price;
* `gain` is the least of the three frequencies.

The estimates are flexible in the sense of Wick vertices: we get a version
for any orientation mask (with corresponding interaction price), and
also deterministic estimates with no Bernstein factor if one input uses
a sup bound instead of a slice cost.

The construction also provides the principal short-wave response `face`
for the aggregate `b` used in V.D6.

This is the interface for division on the cylinder. For the local version
(and diagonal version V.D1.6), see `AngularLocal`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Ultra Render Micro
open scoped FastInstances

namespace Division

variable [Freq]

/-- Input frequency condition. -/
structure Strong (p : Hy ℝ) : Prop where
  pos : Ev (0 < p)
  lower : Freq.N ^ (0.1 : ℝ) ≲ₛ p
  upper : p ≲ₛ Freq.N ^ 2

namespace Strong

variable {p : Hy ℝ}

theorem high (h : Strong p) : High p :=
  ⟨h.pos, by dgrow [freq_hints, h.lower], by dgrow [freq_hints, h.upper]⟩

theorem scale (h : Strong p) : Scale p :=
  h.high.scale

theorem N : Strong Freq.N :=
  ⟨freq_hints.1, by dgrow [freq_hints], by dgrow [freq_hints]⟩

end Strong

/-- Prices for the three outputs of a division. The two wave hypotheses
(`wa`, `wb`) are needed only for the error. -/
structure Prices {X : Type*} (r gain H : Hy ℝ) (price : X → Hy ℝ → Prop)
    (wa wb : Prop) (s b e : X) : Prop where
  raw : price s H
  cost : High r → price b (H / (r * gain))
  error : High r → wa → wb → price e (H / gain)

/-- Postcompose a division, transporting the prices for its outputs. -/
theorem Prices.map {X Y : Type*} {r g H : Hy ℝ} {p : X → Hy ℝ → Prop} {q : Y → Hy ℝ → Prop}
    {wa wb : Prop} {s b e : X} (h : Prices r g H p wa wb s b e) (f : X → Y)
    (hmap : ∀ {x : X} {A : Hy ℝ}, p x A → q (f x) A) :
    Prices r g H q wa wb (f s) (f b) (f e) :=
  ⟨hmap h.raw, fun hr => hmap (h.cost hr), fun hr ha hb => hmap (h.error hr ha hb)⟩

end Division

open Division

structure Divider where
  b (d : Core) (p q r : ℝ) : Tensor →ₗ[ℝ] Tensor →ₗ[ℝ] Tensor
  face (d : Core) : Mass.Face

namespace Divider

def upper (N : ℝ) : Finset ℕ :=
  (blocks N).filter fun i => knee N < dyFreq i ∧ dyFreq i ≤ N ^ (1 + gap)

/-- Aggregate used in the quadratic correction and in the definition
of its coherent cubic interaction. -/
def agg (op : Divider) (N : ℝ) (d : Core) : Tensor →ₗ[ℝ] Tensor →ₗ[ℝ] Tensor :=
  ∑ i ∈ upper N, op.b d N N (dyFreq i)

theorem agg_apply (op : Divider) (N : ℝ) (d : Core) (f g : Tensor) :
    op.agg N d f g = ∑ i ∈ upper N, op.b d N N (dyFreq i) f g := by
  rw [agg, LinearMap.sum_apply, LinearMap.sum_apply]

/-- Echo identities (exactly, even on irregular inputs). -/
structure Exact (op : Divider) : Prop where
  b_scroll (d : Core) (p q r : ℝ) (f g : Tensor) (j : ℤ) :
    op.b (scroll j d) p q r (scroll j f) (scroll j g) =
      scroll j (op.b d p q r f g)
  face_scroll (d : Core) (j : ℤ) : op.face (scroll j d) = scroll j (op.face d)

theorem Exact.agg_scroll {op : Divider} (h : op.Exact) (N : ℝ) (d : Core)
    (f g : Tensor) (j : ℤ) :
    op.agg N (scroll j d) (scroll j f) (scroll j g) = scroll j (op.agg N d f g) := by
  simp only [agg_apply, map_sum, h.b_scroll]

variable [Freq]

structure Good (op : Hy Divider) : Prop where
  exact : Ev op.Exact

  bundle {d : Hy Core} {p q r : Hy ℝ} {f g : Hy Tensor} :
    Background d → Strong p → Strong q → High r →
    CBundle True p f → CBundle True q g →
    CBundle True r (op.b d p q r f g)

  fuzz {d d' : Hy Core} {p q r : Hy ℝ} {f f' g g' : Hy Tensor} :
    Background d → Background d' → Nudge d d' → Strong p → Strong q → High r →
    CBundle True p f → CBundle True q g → CBundle True p f' → CBundle True q g' →
    f ≋ f' → g ≋ g' →
    op.b d p q r f g ≋ op.b d' p q r f' g'

  tiny {d : Hy Core} {p q r : Hy ℝ} {f g : Hy Tensor} :
    Background d → Strong p → Strong q → High r →
    CBundle True p f → CBundle True q g → max p q ≺ₛ r →
    op.b d p q r f g ≋ 0

  prices {d : Hy Core} {p q r A B C : Hy ℝ}
      {I J K : Hy Type} [Testable I] [Testable J] [Testable K]
      {t : Tariff subpow I} {u : Tariff subpow J} {v : Tariff subpow K}
      {l : Family (K → I)} {h : Family (K → J)}
      {f : Family (I → Tensor)} {g : Family (J → Tensor)} :
    Background d → Strong p → Strong q → Scale r →
    t.IsReal → u.IsReal → v.IsReal → Tariff.Pairs p q r t u v l h C →
    t.RBill True p f A → u.RBill True q g B →
    Prices r (min p (min q r)) (C*A*B*max p q^2) (v.RBill True r)
      (t.RBill True p (fun i => lhs d (f i)) (A*p))
      (u.RBill True q (fun j => lhs d (g j)) (B*q))
      (fun k => cLP r (quadOp d (f (l k)) (g (h k))))
      (fun k => op.b d p q r (f (l k)) (g (h k)))
      (fun k => cLP r (quadOp d (f (l k)) (g (h k))) -
        lhs d (op.b d p q r (f (l k)) (g (h k))))

  left {d : Hy Core} {p q r A B : Hy ℝ} {f g : Hy Tensor} :
    Background d → Strong p → Strong q → Scale r →
    CStamp True p f A → CSlip True q g B →
    Prices r (min p (min q r)) (A*B*max p q^2) (CSlip True r)
      (CStamp True p (lhs d f) (A*p)) (CSlip True q (lhs d g) (B*q))
      (cLP r (quadOp d f g)) (op.b d p q r f g)
      (cLP r (quadOp d f g) - lhs d (op.b d p q r f g))

  right {d : Hy Core} {p q r A B : Hy ℝ} {f g : Hy Tensor} :
    Background d → Strong p → Strong q → Scale r →
    CSlip True p f A → CStamp True q g B →
    Prices r (min p (min q r)) (A*B*max p q^2) (CSlip True r)
      (CSlip True p (lhs d f) (A*p)) (CStamp True q (lhs d g) (B*q))
      (cLP r (quadOp d f g)) (op.b d p q r f g)
      (cLP r (quadOp d f g) - lhs d (op.b d p q r f g))

  smooth {d : Hy Core} : Background d → Mass.Face.Smooth (op.face d)
  near {d d' : Hy Core} :
    Background d → Background d' → Nudge d d' → Mass.Face.Near (op.face d) (op.face d')
  approximates {d : Hy Core} :
    Background d → Mass.Face.Approximates (op.face d) (fun f g => op.agg Freq.N d f g)

end Divider

class AngularAPI : Prop where
  divide [Freq] [Later] : ∃ op : Hy Divider, Divider.Good op

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D
