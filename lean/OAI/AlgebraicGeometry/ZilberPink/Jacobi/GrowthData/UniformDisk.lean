module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Boundary.Data
public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.GrowthData.LocalInverse
import OAI.AlgebraicGeometry.ZilberPink.Jacobi.GrowthData.RadiusBound
import OAI.AlgebraicGeometry.ZilberPink.AG.SmoothAn

/-!
# The broad canopy

Enlarge a bidisc around every spot to polynomial radius, on the
sheet side first.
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

def pane (v : r.L.W.Pt) : k.W := v ∘ r.L.z
def pole (p : r.X.Pt) : k.Sheets := (p ∘ r.w,0)
def tilt (k : GeometricPeriods B) (y : k.Sheets) : k.W := fun i => y.2 ^ k.rate i * y.1 i

def silk (p : r.X.Pt) (y : k.Sheets) : r.L.W.Pt :=
  tap (H := r.L.W.H) (pane r) (r.v.pt p) (tilt k y)

def Clear (p : r.X.Pt) (y : k.Sheets) : Prop :=
  Picks r.L.W.H (pane r) (r.v.pt p) (tilt k y) (silk r p y) ∧
  ∀ i ∈ k.P.b, y.1 i ≠ 0

lemma tilt_hol (k : GeometricPeriods B) (y) : HolAt (tilt k) y :=
  RegAt.pi fun i => (regAt_snd.pow _).mul (regAt_fst.apply i)

lemma iso (v) : HolIsoAt (pane r) v := by
  have h := (k.P.chart (r.L.mem _)).coord.holIsoAt.comp (r.L.oc.holIsoAt v)
  exact h.congr (.of_forall fun x => (r.L.z_eq x).symm)

lemma tilt_pole (p) : pane r (r.v.pt p) = tilt k (pole r p) :=
  (r.L.z_eq _).trans (funext (r.side p).coord)

lemma silk_pole (p) : silk r p (pole r p) = r.v.pt p := by
  rw [silk,← tilt_pole]
  exact (picks_self (H := r.L.W.H) (iso r _)).tap_eq

variable {K : Set ℝ}

lemma pane_sa : SA K (pane r) := SA.pi fun _ => air_iff.mp SA.self _
lemma tilt_sa : SA K (tilt k) := by unfold tilt; sadef

lemma pole_sa : SA K (pole r) := by
  unfold pole
  exact (SA.pi fun i => air_iff.mp SA.self (r.w i)).prod_mk (by sadef)

lemma base_sa : SA K r.v.pt :=
  air_iff.mpr fun a => air_iff.mp SA.self (r.v.ψ a)

lemma silk_sa : SA K (fun t : r.X.Pt × k.Sheets => silk r t.1 t.2) :=
  (tap_sa (H := r.L.W.H) (pane_sa r)).comp
    (((base_sa r).comp SA.self.fst).prod_mk (tilt_sa.comp SA.self.snd))

lemma clear_sa : SA K (fun t : r.X.Pt × k.Sheets => Clear r t.1 t.2) := by
  unfold Clear
  exact ((picks_sa (H := r.L.W.H) (pane_sa r)).comp
    ((((base_sa r).comp SA.self.fst).prod_mk (tilt_sa.comp SA.self.snd)).prod_mk
      (silk_sa r))).and (by sadef)

lemma pole_cont : Continuous (pole r) :=
  (qmorph_hall_coord r.X.H _).morph.continuous.prodMk continuous_const

lemma clear_near (p : r.X.Pt) :
    ∀ᶠ t : r.X.Pt × k.Sheets in 𝓝 (p,pole r p), Clear r t.1 t.2 := by
  have h := (picks_self (H := r.L.W.H) (iso r (r.v.pt p))).near (iso r _)
  rw [tilt_pole] at h
  have a : ContinuousAt (fun t : r.X.Pt × k.Sheets => (r.v.pt t.1, tilt k t.2))
      (p,pole r p) :=
    (r.v.pt.continuous.continuousAt.comp continuousAt_fst).prodMk
      ((tilt_hol k _).continuousAt.comp continuousAt_snd)
  refine (a.eventually h.2).and ?_
  simp only [eventually_all]
  intro i m
  exact ((continuous_apply i).comp (continuous_fst.comp continuous_snd)).continuousAt.eventually_ne
    ((r.side p).unit i m)

lemma canopied : ∃ N : ℕ, ∀ p y,
    dist y (pole r p) < (pressure r.X.H p ^ N)⁻¹ → Clear r p y := by
  obtain ⟨N,h⟩ := weigh (P := fun p dy => Clear r p (dy + pole r p))
    (by sadef)
    ((clear_sa r).comp (SA.self.fst.prod_mk (SA.self.snd.add ((pole_sa r).comp SA.self.fst))))
    (pressure_sa r.X.H) (pressure_two _) (pressure_compact _)
    (fun x => by
      have c := continuous_fst.prodMk
        (continuous_snd.add ((pole_cont r).comp continuous_fst))
      have t := c.tendsto (x,0)
      simp only [Pi.add_apply,Function.comp_apply,zero_add] at t
      exact t.eventually (clear_near r x))
  refine ⟨N, fun p y e => ?_⟩
  rw [dist_eq_norm] at e
  simpa only [sub_add_cancel] using h p _ e
