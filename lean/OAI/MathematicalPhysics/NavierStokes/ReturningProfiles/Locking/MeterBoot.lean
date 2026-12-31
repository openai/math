module

public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.DeployExecution
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.SecantTheory
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.RenewTheory
import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.RenewReading

/-!
# Boosting the controls

Absolute regularity in one execution. Only needed for slots of
nonnegative birth.
-/

open OAI.Analysis
open AsymptoticField.SeparatedParameters AsymptoticField.Tropical Calculus.JetBounds
open OAI.MathematicalPhysics.NavierStokes.StableCascade
open scoped AsymptoticField.Hyperfinite NormEstimates VectorCalculus

public section
namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking

open Analysis.AsymptoticField StableCascade.PhysicalCascade StableCascade.Mesh

variable [Scale] [Params] [Width] [Calendar] [Engine] [Almanac] [Markers] [Cinema]

class Dialed (i : ℕ) : Prop where
  hot {p} {x : Execution i} : x.Sound p → ∀ b, Hot (x.row b)

class Tuned : Prop where
  good : Ev i, Dialed i

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking

end

/-! # One-slot restriction of history -/

@[expose] public noncomputable section
namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.History

open Analysis.AsymptoticField StableCascade.PhysicalCascade StableCascade.Calendar

variable [Params] {i : ℕ} (h : History i)

def chronicle (b : ℕ) : Chronicle :=
  ⟨h.film b, fun a => h.u (b + a) a⟩

theorem dated_spot (b a j : ℕ) : h.film b a j = h.spot (b + a) a j := by
  simp [spot]

theorem dated_raw (b a j : ℕ) : (h.film b).raw a j = h.ctrl (b + a) a j := by
  simp [ctrl]

variable [Scale] [Calendar] [Almanac] [Markers] [Cinema] {h} {p : GeoBudget}

theorem Good.book [Snapshots i] (g : h.Good p) (b) : (h.chronicle b).Book i p where
  cost := g.cost
  paid := g.pay _
  obs := by
    intro a j ha hj
    change ((h.film b).site i a j).Obs p a ((h.film b).raw a j) (h.u (b + a) a j)
    rw [Film.site, dated_spot, dated_raw]
    exact g.obs _ ha hj
  pause ha hj np := g.curl_pause _ ha hj np
  seam ha := g.curl_survive _ ha

theorem Good.sends (g : h.Good p) {b : ℕ} (r : relayed i (h.film b) (h.film ((b + 1 : ℕ) : ℤ))) :
    (h.chronicle b).Sends i (h.chronicle (b + 1)) where
  vort := by
    dsimp only [chronicle]
    rw [dated_spot]
    exact g.curl_issue b
  report := r

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.History

end

/-!
# High regularity bootstrapping (Paper V §§11, 13)

The console enforces only basic admissibility; it is not automatic
that measured controls pass the higher test `CtrlHigh`.

Truncate controls just before the knot in question. High through the
prefix plus a regular packet (from a hot predecessor) gives a movie
with high measurements. Its spot still agrees with the spot of the
actual run. Thus, in absolute calibration we have extra regularity of
the report even though we're trying to **prove** extra regularity
of the control.
-/

noncomputable section
namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.Meter

open Analysis.AsymptoticField StableCascade.PhysicalCascade StableCascade.Calendar Chronicle Engine
open scoped Analysis.VectorCalculus.FastVector

section
variable [Scale] [w : Params] [Calendar] [Almanac] [Markers] [Cinema]
variable {i a j : ℕ} {g : GeoBudget} {c : Chronicle}
variable [Separated w] [Funded i]
variable [Stamped i] [Reserves i] [Laid i] [Snapshots i] [Profile i]

lemma high_node (h : c.Book i g) (ha : a ≤ maxAge)
    (shared : j < K i → ∃ (P : Sec) (f : Film),
      P.Movie i a (fun _ => f) ∧ f a j = c.film a j) :
    CtrlHigh i a j (c.film.raw a j) where
  gust hj := by
    by_cases late : ¬ a ≤ active
    · rw [inactive late]
      exact fun _ _ => JetBoundAt.zero.weaken (by bank [])
    have young := not_not.mp late
    have r := h.reading ha hj.lt.le
    rw [r.vent_eq hj young]
    refine r.gust hj young le_rfl ?_
    obtain ⟨P, f, mov, same⟩ := shared hj.lt
    rw [← same]
    exact (mov.node hj.lt.le).q.base.weaken (by bank [])
  core hj hm x hx := by
    by_cases young : a ≤ active
    · have r := h.reading ha hj.lt.le
      rw [r.vent_eq hj young]
      exact (r.probe_price hj young hm hx).trans (by bank [])
    rw [inactive young, VectorCalculus.curl_op.zero, Pi.zero_apply, norm_zero]
    exact (Real.exp_pos _).le
  edits b hb := by
    obtain rfl := hb.1
    have r := h.reading ha hb.lt.le
    rw [r.correct (hb.port r)]
    refine r.jet_port (hb.port r) le_rfl ?_
    obtain ⟨P, f, mov, same⟩ := shared hb.lt
    rw [← same]
    exact (mov.live hb).base.weaken (by bank [])

open StableCascade.RegularStages StableCascade.Budget StableCascade.Mesh
open StableCascade.SlotShape (moment ctrlAt Stamp)
open scoped FastCol Fast Arrow.RawVS

variable [Width] [Engine] [Certified i] [Boostable i]

/-- One hot packet delivery keeps a slot hot at all ages. -/
lemma heat (h : c.Book i g) (x y : Row i)
    (hx : ‖x.1‖ ≤ Mesh.outer i) (hy : ‖y.1‖ ≤ Mesh.outer i)
    (xf : Hot x) (tie : y.1.b = (give x).b)
    (eq : c.film = movie y) :
    Hot y := by
  suffices ∀ t : ℕ ×ₗ SlotShape.Stamp, ∀ a ≤ maxAge, ∀ j, SlotShape.moment a (SlotShape.ctrlAt j) = t →
      CtrlHigh i a j (y.2 a j) from fun a ha j => this _ _ ha _ rfl
  intro t
  induction t using WellFoundedLT.induction with
  | ind t ih =>
    rintro a ha j rfl
    let z : Row i := (y.1, fun b k =>
      if SlotShape.moment b (SlotShape.ctrlAt k) < SlotShape.moment a (SlotShape.ctrlAt j) then y.2 b k else 0)
    have past : (shape i).Agree a (SlotShape.ctrlAt j) z y :=
      ⟨fun _ _ => rfl, fun _ _ lt => ite_eq_left lt⟩
    have hot : Hot z := by
      intro b hb k
      dsimp only [z]
      split
      · exact ih _ (by assumption) _ hb k rfl
      · exact CtrlHigh.zero ..
    obtain ⟨P, mov⟩ := Boostable.movie x z hx hy xf hot tie
    rw [← Certified.ctrl y, ← eq]
    exact high_node h ha fun hj =>
      ⟨P, movie z, mov a ha, by rw [eq]; exact Certified.now z y ha hj.le past⟩

lemma warm {x : Execution i} (s : x.Sound g) (b : ℕ) : Hot (x.row b) := by
  have nn : 0 ≤ Mesh.outer i := (scalePower_pos ..).le
  have small k := (s.norm k).trans (div_le_self nn (by norm_num))
  induction b with
  | zero =>
    refine heat (s.good.book 0) (shape i).padded _ ?_ (small _) ?_ s.first (s.film _)
    · change ‖(0 : Mesh.Port i)‖ ≤ _
      rwa [norm_zero]
    · exact fun _ _ _ => CtrlHigh.zero ..
  | succ b ih =>
    exact heat (s.good.book _) _ _ (small b) (small _) ih (s.tie b).b (s.film _)

end

public theorem tune :
    WStep (HarmonicTransfer.FarApart Classic Moored Outfitted Recorded Profiled Ready Secants)
      (: Tuned) := by
  filter_upwards
  intros
  constructor
  filter_upwards [Classic.good, Moored.good, Outfitted.good, Recorded.good,
    Profiled.good, Ready.good, Secants.good, eventually_funded]
    with i _ _ _ _ _ _ h _
  have := h.1
  exact ⟨fun s => warm s⟩

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.Meter
