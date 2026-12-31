module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DataJet.SecondRawBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.State
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv

/-!
# Rupture, spatial and snapshot regularity

See Raw.Splice.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
@[expose] public section
noncomputable section

open Aug Filter Topology
open Source (Config)
variable {c : Config}

namespace Aug.Play

variable (p : Play c)

/-- Singular part on the lab side, also cusp composed with inverse chart. -/
def rupture := p.g - p.tail ∘ p.psi

/-- Singular part in the linear decomposition on the lab side. This
includes an effect of moving the chart (differentiating the metric). -/
def linRupture (u : Feed ℝ) (v : Run c ℝ) :=
  v.g - (p.linTail u v) ∘ p.psi

end Aug.Play

namespace DataJet

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Spacetime C¹ with spatial derivative bounds on the full 1-jet. -/
structure First (G : Gauge) (k : ℕ∞) (h : ℋ (X 4 → E))
    (x : ℋ (X 4)) (L w : ℋ ℝ) : Prop where
  value : G.Sym k (fun y => h (X.cons (x 0) y)) (X.tail x) (fun _ => L) w
  pd (i : Fin 4) : G.Sym k (fun y => StableAttractors.pd i h (X.cons (x 0) y)) (X.tail x) (fun _ => L) w
  reg : Ev (CAt 1 h x)

/-- Sobolev regularity of a snapshot at one slice. -/
def Dated (G : Gauge) (k : ℕ) (p : ℋ (Play c)) (t : ℋ ℝ)
    (snap : ℋ (Snap c ℝ)) (w : ℋ ℝ) : Prop :=
  ∃ v : ℋ (State c),
    Ev (Snap.Agree (p.slice t) snap.ofReal v.decode ∧ (level c).Has k v) ∧
    G.Dom ((level c).norm k v) w

end DataJet

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
