module

public import OAI.MathematicalPhysics.NewtonianGravity.One.Problem.Install
public import OAI.MathematicalPhysics.NewtonianGravity.One.InputSpec
-- Only needed here, to access opaque definitions for the equations below.
import all OAI.MathematicalPhysics.NewtonianGravity.One.InputSpec

/-!
# Using the terminals: base eligibility

Here we also see installation details, hidden by `Spec`.

Interface between the encounter base and the terminal calculation.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.One

open Three Filter
open scoped Topology FastNormed FastBox FastVolume

/-! ## Installation details -/

namespace Problem.Query

variable {P : Problem} (q : P.Query)

def setup := P.setup q.site

def inst := P.install q.k q.site

def charts (p : Panel P.D) := q.inst.charts q.n p.setting

lemma spin_eq : q.spin = q.inst.j * (P.t.units P.m q.site q.y 0).action := Eq.refl _

lemma action_eq (p : Panel P.D) :
    (q.enc p).S = (q.charts p).S q.setup.w := Eq.refl _

lemma embed_eq (p : Panel P.D) :
    (q.enc p).embed = fun side e b z =>
      toPhysical q.V q.sign ((q.charts p).emb side q.setup.w e (b,z)) := Eq.refl _

end Problem.Query

/-! ## Base eligibility -/

namespace Enc

variable {D : Dim} (r : Enc D)

/-- Certificate ensuring seat uniqueness even when the base
is given only up to spinor sheet. -/
structure Authentic (a : Biv D.d) (c : Seat D.p D.d) : Prop where
  unbase : r.unbase (r.base a c) = (a,c)
  deck : ‖(r.unseat (r.base a c)).beta‖ <
    ‖(r.unseat (D.deckBase (r.base a c))).beta‖

lemma Authentic.unique {r : Enc D} {a a' : Biv D.d} {c c' : Seat D.p D.d}
    (h : r.Authentic a c) (h' : r.Authentic a' c')
    (hor : r.base a' c' = r.base a c ∨ r.base a' c' = D.deckBase (r.base a c)) :
    (a', c') = (a, c) := by
  rcases hor with e|e
  · rw [← h'.unbase, e, h.unbase]
  · have hdeck : ∀ b, D.deckBase (D.deckBase b) = b :=
      fun b => Prod.ext rfl (neg_neg b.2)
    have hh := h'.deck
    rw [e, hdeck] at hh
    exact (not_lt_of_gt h.deck hh).elim

end Enc

namespace Problem

variable {P : Problem}

/-- Seat admissible at base level for T. -/
structure Query.Primed (q : P.Query) (p : Panel P.D) (K : P.D.Env)
    (e : ℝ) (a : Biv P.D.d) (c : Seat P.D.p P.D.d) : Prop where
  near : q.setup.Near q.inst.j K q.n (scaleL q.n ^ (-6.99 * q.k.A))
    q.setup.w e ((q.enc p).base a c)
  config : q.inst.Configured q.setup q.k q.n p.setting
  analytic : AnalyticAt ℝ (Function.uncurry (q.enc p).base) (a,c)
  authentic : (q.enc p).Authentic a c
  warm : (q.enc p).Warm e a c P.m

/-- Base interface for the terminals. -/
structure Loaded (P : Problem) : Prop where
  env : ∃ K : P.Outer → Option P.D.Ext → P.D.Env,
    (∀ o i, Dim.Bounded (P.setup i).idx (K o i)) ∧
    ∀ ⦃α : Type⦄ ⦃l : Filter α⦄ ⦃q : α → P.Query⦄ ⦃p g e a c⦄,
    Seating.Visit l q p g e a c →
    ∀ᶠ i in l, ∀ᶠ y in 𝓝 (e i, a i, c i),
      (q i).Primed (p i) (K (q i).o (q i).site) y.1 y.2.1 y.2.2
  stint (q : P.Query) ⦃w b x y⦄ :
    P.D.Pass q.setup.idx P.m q.L⁻¹ w b x y →
      Stint P.m q.V (10 * w) b (toPhysical q.V q.sign x) (toPhysical q.V q.sign y)
  transfer ⦃r : Enc P.D⦄ ⦃e f g x⦄ :
    StateOK r P.m e f x → AnalyticAt ℝ g x →
    (∀ᶠ y in 𝓝 x, ∃ t, P.m.Pass t (f y) (g y)) →
      StateOK r P.m e g x

end Problem
end OAI.MathematicalPhysics.NewtonianGravity.One
