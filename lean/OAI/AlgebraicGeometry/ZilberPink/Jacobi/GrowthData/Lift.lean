module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.GrowthData.UniformRadius
import Mathlib.Analysis.Convex.Contractible
import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.TubeLift

/-!
# Lofty lifts

As in Tent.fly, Spot.cap: lift on a convex open and adjust by a
deck transformation.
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

def loft (p) := skyDown ⁻¹' room r p

lemma sky_hol (y : k.Sheets) : HolAt skyDown y :=
  regAt_fst.prodMk ((holAt_of_analyticAt analyticAt_e).comp regAt_snd)

lemma loft_open (p) : IsOpen (loft r p) :=
  Metric.isOpen_ball.preimage (continuous_iff_continuousAt.mpr fun y =>
    (sky_hol y).continuousAt)

lemma loft_sky (p : r.X.Pt) : loft r p ∈ sky (p ∘ r.w) :=
  sky_clear (Metric.isOpen_ball.mem_nhds (room_center r p))

lemma loft_convex (p) : Convex ℝ (loft r p) := by
  have e : loft r p = Metric.ball (p ∘ r.w) (reach r p) ×ˢ
      {z | -Real.log (reach r p) / (2*Real.pi) < z.im} := by
    ext y
    simp only [loft, skyDown, mem_preimage, mem_prod, room_pair, Metric.mem_ball, norm_e,
      ← Real.lt_log_iff_exp_lt (reach_pos ..), mem_ofPred_eq,
      div_lt_iff₀' (by positivity : 0 < 2*Real.pi)]
    exact and_congr_right fun _ => by constructor <;> intro <;> linarith
  rw [e]
  exact (convex_ball ..).prod (convex_halfSpace_gt Complex.imLm.isLinear _)

structure LocalLiftBound (p) (f : k.Sheets → B.dom) : Prop where
  hol {y} : y ∈ loft r p → HolAt f y
  down {y} : y ∈ loft r p → k.C.p (f y) = roof r p (skyDown y)

lemma hover (p) : ∃ f, LocalLiftBound r p f := by
  let : Nonempty B.venue.X := ⟨B.π B.pt⟩
  let g := Function.invFun k.C.u ∘ roof r p ∘ skyDown
  have eg {y} (m : y ∈ loft r p) : k.C.u (g y) = roof r p (skyDown y) :=
    Function.invFun_eq (roof_in r m (e_ne _))
  have hg y (m : y ∈ loft r p) : HolAt g y :=
    k.C.openImm.imm.regAt_comp_iff.mp (((roof_hol r m).comp (sky_hol y)).congr
      (eventually_of_mem ((loft_open r p).mem_nhds m) fun _ n => (eg n).symm))
  have := (loft_convex r p).contractibleSpace (nonempty_of_mem (loft_sky r p))
  have := (loft_open r p).locallyPathConnectedSpace
  obtain ⟨f,hf,ef⟩ := B.venue.lift (loft_open r p) hg
  exact ⟨f,hf _,fun m => (congrArg k.C.u (ef m)).trans (eg m)⟩

variable {x : J.dom} {p : r.X.Pt}

lemma hover_cap (h : sng.π x = r.j p) :
    ∃ f, LocalLiftBound r p f ∧ (r.spot h).Cap (roof r p) f := by
  obtain ⟨f,a⟩ := hover r p
  obtain ⟨c,g,b⟩ := (r.spot h).cap
  have eq : k.C.p ∘ f =ᶠ[sky (p ∘ r.w)] k.C.p ∘ g :=
    (EventuallyEq.trans (eventually_of_mem (loft_sky r p) (fun _ m => a.down m))
      (show roof r p ∘ skyDown =ᶠ[_] _ from
        (((roof_tent r p).unique b.tent).comp_tendsto sky_clear).trans b.fly.lies.symm))
  obtain ⟨γ,hγ,t⟩ := k.patch (fun _ => sky_connected)
    (eventually_of_mem (loft_sky r p) (fun _ m => (a.hol m).continuousAt))
    (b.fly.hol.mono fun _ v => v.continuousAt) eq
  have a' : LocalLiftBound r p (B.act γ ∘ f) :=
    ⟨fun m => (DomainLaws.hol_act B.toPointedDomain γ _).comp (a.hol m),
      fun m => (GeometricPeriods.down hγ _).trans (a.down m)⟩
  exact ⟨_,a', roof_tent r p,
    ⟨eventually_of_mem (loft_sky r p) (fun _ m => a'.hol m),
      eventually_of_mem (loft_sky r p) (fun _ m => a'.down m)⟩,
    (t.comp_tendsto (r.spot h).track).trans b.fits⟩
