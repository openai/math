module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Transport.Ray
public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Transport.DyadicLift

/-!
# Fare between threads

ReindexedEntries Metric.Flight (Fare of varying nearby-markings and
transitivity/dock/inertia analysis).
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

section

variable {v w z : r.Star.Pt} {b d f : B.dom}
  (u : B.π b = r.L.big (r.proj.pt v))
  (m : B.π d = r.L.big (r.proj.pt w))
  (n : B.π f = r.L.big (r.proj.pt z))

include u m in
def markedTransport (p : r.Star.H.Route v w) : group B.P :=
  r.L.painted_big.ride u m (r.proj.send rfl rfl p)

lemma markedTransport_trans (p q) :
    r.markedTransport u n (p.trans q) = r.markedTransport m n q * r.markedTransport u m p := by
  rw [markedTransport,Hom.send_trans _ _ rfl,r.L.painted_big.trans u m n]; rfl

lemma continuous_markedTransport : Continuous (r.markedTransport u m) :=
  (r.L.painted_big.continuous_ride ..).comp (Hom.continuous_send ..)

lemma markedTransport_sail (p : Path v w) (q : Path b d)
    (e : ∀ i, B.π (q i) = r.L.big (r.proj.pt (p i))) :
    r.markedTransport u m (r.Star.H.sail ⟦p⟧) = 1 := by
  erw [markedTransport,Hom.send_sail]
  exact r.L.painted_big.sail u m (p.map r.proj.pt.continuous) q e

lemma markedTransport_dock (e : v = w) {g} (h : g ∈ B.Γ) (hq : B.act g b = d) :
    emb _ (r.markedTransport u m (r.Star.H.dock e)) = g := by
  rw [markedTransport,Hom.send_dock]
  exact r.L.painted_big.dock u m _ h hq

end

abbrev Via (x y) := r.X.H.Route (r.X.H.loc x) (r.X.H.loc y)

namespace Thread

variable {r} {x w z : r.X.H.Mark} (a : r.Thread x) (d : r.Thread w) (c : r.Thread z)

lemma hit : B.π (a.b 1) = r.L.big (r.proj.pt (a.v 1)) := a.lies zero_lt_one

variable [Current]

def fare (p : r.Via x w) := r.markedTransport a.hit d.hit (r.edge.up a.runs d.runs p)

lemma continuous_fare : Continuous (a.fare d) :=
  (r.continuous_markedTransport ..).comp (Edge.continuous_up ..)

lemma fare_trans (p q) :
    a.fare c (p.trans q) = d.fare c q * a.fare d p := by
  refine (congrArg (r.markedTransport a.hit c.hit) (r.edge.up_trans a.runs d.runs c.runs p q)).trans ?_
  exact r.markedTransport_trans a.hit d.hit c.hit _ _

lemma fare_shift (e : r.X.H.loc x = r.X.H.loc w) {g} (m : g ∈ B.Γ) :
    emb _ (a.fare (a.shift e m) (r.X.H.dock e)) = g := by
  erw [fare, r.edge.up_dock (U := r.Star.H) a.runs (a.shift e m).runs e rfl
    (a.ray_eq (a.shift e m) e (fun _ _ => rfl) (fun _ => rfl))]
  exact r.markedTransport_dock _ _ _ m rfl

lemma fare_sail (p : Path x w) (g : ∀ i, r.Thread (p i))
    (ga : (g 0).Same a) (gd : (g 1).Same d) (h : Family g) :
    a.fare d (r.X.H.sail ⟦p.map r.X.H.loc.continuous⟧) = 1 := by
  let P : Path (a.v 1) (d.v 1) := ⟨⟨_, h.cv.comp_continuous
    (continuous_id.prodMk continuous_const) (fun _ => (show (0:I) < 1 from zero_lt_one))⟩,
    ga.v _ zero_lt_one,gd.v _ zero_lt_one⟩
  let q : Path (a.b 1) (d.b 1) := ⟨⟨_, h.cb.comp_continuous
    (continuous_id.prodMk continuous_const) (fun _ => (show (0:I) < 1 from zero_lt_one))⟩,
    ga.b _ zero_lt_one,gd.b _ zero_lt_one⟩
  rw [fare, r.edge.up_hall_sail a.runs d.runs (p.map r.X.H.loc.continuous) P (fun i => (g i).ray)
    ((g 0).ray_eq a (by rw [p.source]) ga.v ga.y)
    ((g 1).ray_eq d (by rw [p.target]) gd.v gd.y)
    (fun i => (g i).runs) (h.family p.continuous)]
  exact r.markedTransport_sail _ _ P q (fun i => (g i).hit)

def Still (b : r.Thread x) := a.fare b (.refl _) = 1

lemma still_family (b : r.Thread x) (g : I → r.Thread x)
    (ga : (g 0).Same a) (gb : (g 1).Same b) (h : Family g) : a.Still b := by
  rw [Still, ← Hall.sail_refl]
  exact a.fare_sail b (.refl _) g ga gb h

lemma still : a.Still a := a.still_family a _ a.same a.same a.constant

variable {a}

lemma Still.trans {b c : r.Thread x} (h : a.Still b) (k : b.Still c) : a.Still c := by
  unfold Still at *
  have e := a.fare_trans b c (.refl _) (.refl _)
  rwa [Site.FPath.refl_trans,h,k,mul_one] at e

lemma Still.symm {b : r.Thread x} (h : a.Still b) : b.Still a := by
  have e := a.fare_trans b a (.refl _) (.refl _)
  rw [Site.FPath.refl_trans,h,a.still,mul_one] at e
  exact e.symm

end Thread
end Scene
end OAI.AlgebraicGeometry.ZilberPink.Jacobi
