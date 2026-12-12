module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Transport.Restriction
import OAI.NumberTheory.Transcendence.Curves.PathTopology

/-!
# Tangential arithmetic transport, independent of thread
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi
open OAI.NumberTheory.Transcendence Analytic Groups Pink AG PurePeriod Matrix Set Filter _root_.Topology
open scoped Plot PointedDomain Matrix.Norms.Operator
open scoped Flank
open PeriodBounds.MarkedSystems

variable [DomainLaws] [PureDomainLaws] {s : Pink.System} {J : PointedDomain} {S B : Flank s}
  (E : IntermediateField ℚ ℂ) [FiniteDimensional ℚ E]
  (sng : JacobiPresentation s J S B) (k : GeometricPeriods B)

namespace Scene
variable {E sng k} (r : Scene E sng k)
open scoped unitInterval

open Tangent Jacobi.Dyadic

lemma thread (x) : ∃ a : r.Thread x, a.Tuned :=
  let ⟨_,h⟩ := LiftChart.rise (r := r) x
  ⟨_,h.self_of_nhds.tuned⟩

def wire (x) := (r.thread x).choose
lemma tuned (x) : (r.wire x).Tuned := (r.thread x).choose_spec

variable [Current]

/-- At this point our big-flank-valued transport.
Soon we will identify a much smaller group containing the image. -/
def ticket (x y) (p : r.Via x y) : group B.P :=
  (r.wire x).fare (r.wire y) p

lemma ticket_mem (x y p) : r.ticket x y p ∈ K B.P :=
  r.L.painted_big.mem (r.wire x).hit (r.wire y).hit _

lemma ticket_trans (x y z p q) :
    r.ticket x z (p.trans q) = r.ticket y z q * r.ticket x y p :=
  Thread.fare_trans ..

lemma continuous_ticket (x y) : Continuous (r.ticket x y) :=
  Thread.continuous_fare ..

lemma ticket_one (x) : r.ticket x x (.refl _) = 1 :=
  (r.wire x).still

lemma ticket_eq {x y} {a : r.Thread x} {b : r.Thread y} (t : a.Tuned) (s : b.Tuned)
    (p) : r.ticket x y p = a.fare b p := by
  rw [ticket, ← Site.FPath.refl_trans p, Thread.fare_trans _ a,
    (r.tuned x).still t,mul_one, ← Site.FPath.trans_refl p, Thread.fare_trans _ b,
    s.still (r.tuned y), one_mul]
  simp [Site.FPath.refl_trans,Site.FPath.trans_refl]

lemma ticket_dock {x y} (e : r.X.H.loc x = r.X.H.loc y)
    {g} (m : g ∈ sng.Γ) (h : J.act g (r.mast x) = r.mast y) :
    emb _ (r.ticket x y (r.X.H.dock e)) = sng.I g := by
  rw [r.ticket_eq (r.tuned x) ((r.tuned x).shift e m h)]
  exact Thread.fare_shift _ e (sng.I_mem m)

lemma ticket_sail : ∀ (x y) (p : Path.Homotopic.Quotient x y),
    r.ticket x y (r.X.H.sail (p.map r.X.H.loc)) = 1 := by
  apply Curves.path_induction
  · intro x y z p q h k
    rw [Curves.πpath.map_trans,Hall.sail_trans,r.ticket_trans x y,k,h,mul_one]
  · intro x
    obtain ⟨u,h⟩ := LiftChart.rise (r := r) x
    refine ⟨_,h,fun y z p m => ?_⟩
    have a : u.Good y := m ⟨_,p.source⟩
    have b : u.Good z := m ⟨_,p.target⟩

    rw [r.ticket_eq a.tuned b.tuned]
    exact a.sail b p (fun i => m ⟨i,rfl⟩)

end Scene
end OAI.AlgebraicGeometry.ZilberPink.Jacobi
