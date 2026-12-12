module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.GrowthData.Lift
import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.SNCModelBasic

/-!
# Gliding in the broad cap

A cap is a germ, but continuation is unique on the loft.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi.GrowthData

open OAI.NumberTheory.Transcendence Analytic Geo AG Set Filter _root_.Topology

open Groups Pink PurePeriod Matrix
open scoped Plot PointedDomain Matrix.Norms.Operator Flank
open PeriodBounds.MarkedSystems

variable [DomainLaws] [PureDomainLaws] {s : System} {J : PointedDomain} {S B : Flank s} {sng : JacobiPresentation s J S B}
  {k : GeometricPeriods B} {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]

variable (r : Scene E sng k)

variable {r} {p q : r.X.Pt} {f g : k.Sheets → B.dom}

lemma LocalLiftBound.mem (hf : LocalLiftBound r p f) {y} (m : y ∈ loft r p) :
    k.C.p (f y) ∈ k.P.U := hf.down m ▸ roof_u ..

lemma LocalLiftBound.tilt (hf : LocalLiftBound r p f) {y} (m : y ∈ loft r p) :
    k.P.z (k.C.p (f y)) = tilt k (skyDown y) := by
  rw [hf.down m]
  exact roof_z r m

-- Compare IsSeparatedMap.eqOn_of_comp_eqOn
lemma LocalLiftBound.eq (hf : LocalLiftBound r p f) (hg : LocalLiftBound r q g)
    {y} (m : y ∈ loft r p ∩ loft r q) (e : f y = g y) :
    EqOn f g (loft r p ∩ loft r q) := by
  intro t mt
  have pc := ((loft_convex r p).inter (loft_convex r q)).isPreconnected
  refine (pc.induction₂ (fun a b => f a = g a ↔ f b = g b)
    ?_ (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm) m mt).mp e
  intro a ma
  have c := (hf.hol ma.1).continuousAt
  have d := (hg.hol ma.2).continuousAt
  by_cases h : f a = g a
  · have l := (k.P.chart (hf.mem ma.1)).coord.holIsoAt.comp (k.C.holIsoAt (f a))
    obtain ⟨U,u,i⟩ := l.holImmersionAt.injOn
    filter_upwards [mem_nhdsWithin_of_mem_nhds (c u),
      mem_nhdsWithin_of_mem_nhds (d (h ▸ u)), self_mem_nhdsWithin] with b fb gb mb
    exact iff_of_true h (i fb gb ((hf.tilt mb.1).trans (hg.tilt mb.2).symm))
  · have : T2Space B.dom := (fun {t : PureDomain} (_ : PeriodQuotient t) => t.t2) B.venue
    exact (((c.ne_iff_eventually_ne d).mp h).filter_mono nhdsWithin_le_nhds).mono fun _ => iff_of_false h

variable (r) {x : J.dom}

def glide (h : sng.π x = r.j p) := (hover_cap r h).choose
lemma float (h : sng.π x = r.j p) : LocalLiftBound r p (glide r h) := (hover_cap r h).choose_spec.1
lemma cap (h : sng.π x = r.j p) : (r.spot h).Cap (roof r p) (glide r h) :=
  (hover_cap r h).choose_spec.2

lemma glide_cont {X : Type} [TopologicalSpace X]
    {x : X → J.dom} {p : X → r.X.Pt} (h : ∀ a, sng.π (x a) = r.j (p a))
    (cx : Continuous x) (cp : Continuous p) {y : X → k.Sheets}
    (cy : Continuous y) (m : ∀ a, y a ∈ loft r (p a)) :
    Continuous (fun a => glide r (h a) (y a)) := by
  refine continuous_iff_continuousAt.mpr fun a => ?_
  refine (((float r (h a)).hol (m a)).continuousAt.comp cy.continuousAt).congr ?_
  have w := ((pole_cont r).comp cp).fst.continuousAt (x := a)
  filter_upwards [(cap r (h a)).near (y := fun b => r.spot (h b))
      cx.continuousAt w,
    cy.continuousAt ((loft_open _ _).mem_nhds (m a)),
    w.eventually (sky_near (loft_sky r (p a)))] with b same mab near
  obtain ⟨t,et,ta,tb⟩ := ((same.unique (cap r (h b))).and
    (eventually_mem_set.mpr near |>.and (eventually_mem_set.mpr (loft_sky r (p b))))).exists
  exact (float r (h a)).eq (float r (h b)) ⟨ta,tb⟩ et ⟨mab,m b⟩
