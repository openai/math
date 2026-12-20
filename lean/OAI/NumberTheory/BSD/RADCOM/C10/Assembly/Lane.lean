module

public import OAI.NumberTheory.BSD.RADCOM.C10.Assembly.Ends
public import OAI.NumberTheory.BSD.RADCOM.C10.Site.Defs

/-!
# Blends

Template endpoint pairs constructed by **blending** lanes, each
itself a narrow box of

1. active tip, namely the site joint of `R` pairs;
2. a passive interval.

Each lane has its own active placement inside the active slots.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10

variable {s : Kit} {D C R Λ : Type} [Fintype D] [Fintype C]
  [Fintype R] [Nonempty R] [Fintype Λ]

namespace Ends
variable {L : Type*}

/-- Sum endpoints of many lanes. -/
def mix [SemilatticeSup L] [OrderBot L] (v : Λ → Ends L) : Ends L :=
  ⟨Finset.univ.sup fun i => (v i).lo, Finset.univ.sup fun i => (v i).hi⟩

theorem mix_lo [SemilatticeSup L] [OrderBot L] (v : Λ → Ends L) :
    (mix v).lo = Finset.univ.sup fun i => (v i).lo := rfl

theorem mix_hi [SemilatticeSup L] [OrderBot L] (v : Λ → Ends L) :
    (mix v).hi = Finset.univ.sup fun i => (v i).hi := rfl

end Ends

/-- Sample mass of an endpoint pair. -/
def Stage.bias {Ω : Samples} {a : D → C} (S : Stage s Ω a)
    (v : Ends S.Tpl) (Z : HMat D) (ω : Ω) : ℝ :=
  v.hi.rk (S.cov Z ω) - v.lo.rk (S.cov Z ω)

namespace Root
variable {Y : s.N.Ob}

def Tip.ends {r : Root s} (t : r.Tip C) : Ends (r.Tpl C 1) := ⟨t.K, t.T⟩

def tile (r : Root s) {J : Type} [Fintype J] (e : D ⊕ J ≃ C)
    (u : Ends (r.Tpl D 1)) (v : Ends (r.Tpl J Y)) : Ends (r.Tpl C Y) :=
  u.box v (r.pair (Function.Embedding.inl.trans e.toEmbedding)
    (Function.Embedding.inr.trans e.toEmbedding))

end Root

namespace Site

variable (d : Site s) (a : D ↪ C) {Y : s.N.Ob}

/-- A lane box with its placement and weight (mass at zero). -/
structure Lane (p : R × Bool ≃ D) (w : ℝ) (v : Ends (d.r.Tpl C Y)) : Prop where
  mass : (d.r.stage a Y).mass v.lo v.hi 0 = w
  tile : ∃ (J : Type) (_ : Fintype J) (e : (R × Bool) ⊕ J ≃ C) (b : Ends (d.r.Tpl J Y)),
    (∀ i, a (p i) = e (.inl i)) ∧ b.lo ≤ b.hi ∧ v = d.r.tile e (d.joint R).ends b

variable (p : Λ → R × Bool ≃ D) (w : Λ → ℝ)

/-- Lanes for blending. Independence is lattice independence in
the **templates**. -/
structure Blend (v : Λ → Ends (d.r.Tpl C Y)) : Prop where
  lane (i) : d.Lane a (p i) (w i) (v i)
  disj : Finset.univ.SupIndep fun i => (v i).hi

def ratio (R : Type) [Fintype R] [Nonempty R] (c : ℝ) : ℝ := c / (d.joint R).mass 0

/-- Variation driver. -/
def driver (Z : HMat D) : HMat D :=
  ∑ i, d.ratio R (w i) • ((d.joint R).M (Z.select (p i))).pull (QMat.select (p i))

/-- Individual normalized lane slope matrix. -/
def shade (p : R × Bool ≃ D) : HMat D :=
  (d.P.diag R).pull (QMat.select p)

/-- Total slope matrix (before normalizing by mass). -/
def mac : HMat D :=
  ∑ i, w i • d.shade (p i)

/-- Total Hessian. -/
def hessian : QEuler D :=
  ∑ i, w i • QEuler.pull (QMat.select (p i)) (d.P.hess R)

end Site

end OAI.NumberTheory.BSD.RADCOM.C10
