module

public import OAI.NumberTheory.Langlands.LatticeModifications.Scorch
public import OAI.NumberTheory.Langlands.Sunken
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sparks.Bill.Ashpan

/-! Annual two-sided protocol: paired gears meet in EP. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Sparks

open Filter
open scoped Topology

variable {I : Type}

/-- limsup u ≤ x -/
def AtMost (U : UFrame I) (u : I → ℝ) (x : ℝ) :=
  ∀ y, x < y → ∀ᶠ i in U.f, u i ≤ y

lemma AtMost.of_limit {U : UFrame I} {u v x y}
    (t : Tendsto v U.f (𝓝 y)) (l : ∀ i, u i ≤ v i) (r : y ≤ x) :
    AtMost U u x :=
  fun _ e => (t.eventually (ge_mem_nhds (r.trans_lt e))).mono fun i a => (l i).trans a

lemma Bill.Echo.climb {U : UFrame I} {J : I → Type} {V : ∀ i, UFrame (J i)}
    {b : Bill U} {d : Bill (U.bind V)} (h : b.Echo d)
    {u : Sigma J → ℝ} {x : I → ℝ} (t : ∀ᶠ i in U.f, AtMost (V i) (fun j => u ⟨i,j⟩) (x i)) (k : b.Cheap x) :
    d.Cheap u := by
  intro ε p
  apply U.eventually_bind.mpr
  filter_upwards [U.eventually_bind.mp h,t,k _ (half_pos p)] with i h t k
  have e := (lt_div_iff₀' (b.pos i)).mpr ((div_lt_iff₀ (b.works i)).mp
    (k.trans_lt (half_lt_self p)))
  filter_upwards [t _ e,h] with j z ⟨a,r⟩
  rw [fee,a,r]
  exact (div_le_iff₀ (b.works i)).mpr ((le_div_iff₀' (b.pos i)).mp z)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Sparks

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard
open scoped Ac Topology
open LatticeModifications Coat Cloud PIT Filter

variable [Wires.ExtensionKit.{0,0}]

namespace Fleet
variable (q : Fleet) (w : Height)

abbrev Kindling (h) := Coal (q.gearD.v h)
abbrev Ash (h) := ∀ i, Coal ((q.gearA i).v h)

structure Squall {h} (d : q.Kindling h) (a : q.Ash h) : Prop where
  left : d.Good q.D.B.rank
  right (i) : (a i).Good q.A.B.rank
  rains : Sparks.AtMost q.U (fun i => (q.A.socket w).drought (a i) ⊤)
    (gap (q.rootHiA w h) (q.rootHiD w h))
  sparks {g k : Grade} (e : g + h = k)
      (H K) (S : q.FareA w g) (T : q.FareA w k) :
    Sparks.AtMost q.U (fun i =>
        (q.A.socket w).spark ((q.gearA i).mul e) (a i).ray (S i) (T i))
      (((q.D.socket w).spark (q.gearD.mul e) d.ray H K +
        gap (q.priceA w g S) (q.priceD w g H)) +
        gap (q.priceD w k K) (q.priceA w k T))

def Thunder := ∀ h, ∃ (d : q.Kindling h) (a : q.Ash h), q.Squall w d a

end Fleet
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard
