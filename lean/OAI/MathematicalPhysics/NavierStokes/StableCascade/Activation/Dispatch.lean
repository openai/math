module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Activation.ActLaunch
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Weft
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Activation.Exposure
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Playbill
public import OAI.Analysis.PotentialTheory.BiotSavart.NearlyInternal.NearlyInternalCalculus
import OAI.Analysis.Fourier.RectangularTorus.Periodize

/-!
# Dispatch through both chambers

First, the single-scale stitching. Then the submission of a whole
sequence of booked trials, to use the Col comparison and pay for
the late requests. See `Mission.dispatch`.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.Tropical
open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Fourier.RectangularTorus
open OAI.Analysis.IncompressibleFlow.Vorticity OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

/-!
## Connecting chamber legs

Given a preparation and then rough chamber response, stitch
the full-life solution jet, record it through both ends and all
charges. Preserve solenoidal behavior, and combine tail
charges with some slack on each side.

The identities established here are also used in the sharp
comparison, which needs the rough response on *any* given
literal solution.
-/

namespace StableCascade.Activation

open Analysis.AsymptoticField PhysicalCascade LayerGeneration VortexLayer Main R Chamber Landing Set
open PressureFeedback ChamberPackets Cage
open scoped ContDiff FastVector FastVorticity

variable [Scale] [p : Params] [LayerGeneration.Premiere] [Almanac] [Scenery] [Cloud] [Downbeat]

section
variable [Castle] [Tests.Cuts]

/-- Fixed facts at late raw indices. -/
class Passage (i : ℕ) : Prop where
  sea : Seawall i
  cross : Crosswind i
  leaf : LeafGuard i
  radius : (Scenery.c i).radius = dRad i
  core (t) : EqOn ((afternoon i).w t) (Castle.ω i t) (region i)

lemma passage [Separated p] [Portico] [Guardline] [ReelClock] [Basin] [Fortified]
    [LayerGeneration.Cache] (hc : Ev i, Capital i) : Ev i, Passage i := by
  filter_upwards [hc, eventually_funded, Portico.good, Guardline.good, Fortified.bill]
    with i c _ suitable guard bill
  refine ⟨guard.1, guard.2.1, guard.2.2, suitable.radius, ?_⟩
  intro t x hx
  change periodize (score i).L (carry _ _) x = _
  rw [c.length, suitable.vorticity]
  have gap : cash 420 i < AmbientField.P i / 2 := by bank []
  exact periodize_of_coord (period i) (bill.support t) fun j =>
    (hx j).trans_lt (by linarith only [gap])
end

namespace Trial

variable [Screens] [LayerGeneration.Cache] {i : ℕ}
variable {z : Trial i} {Λ : Carriers} {l : Launch}

section

variable [Separated p] [Funded i] [SpeedTheory] [SpeedJetTheory]
    (v : z.Valid Λ l) (h : z.Forecast)
include v h

omit [Scenery] in
lemma Valid.transfer : Transfer (score i) l.scan z.A z.B z.C l.exhibit.C :=
  v.ready.transfer h.capital v.good.visc

lemma Valid.guest [KernelTheory] [PreserveCore] [Castle] [Tests.Cuts] [Passage i] [Stamped i] :
    Entry.Guest (Scenery.c i) (budget i) (score i) Λ 500 z.W z.ε l.scan l.echo l.exhibit :=
  ⟨h.rail.limit, v.echo,
    .of_good (right_mem_Icc.mpr h.capital.length_time) (by decide) v.good,
    v.ready.scan_tail h.capital v.good.visc Passage.sea Passage.radius⟩

end

/-- Both legs completed and agree at the join. -/
structure Response (z : Trial i) (Λ : Carriers) (l : Launch) (m : VX.Movie) : Prop where
  forecast : z.Forecast
  valid : z.Valid Λ l
  start : VX.Begins (afternoon i) l.exhibit.C m
  rough : VX.Revealed (bills i) (afternoon i) z.W z.loadout m

abbrev movie (z : Trial i) := run z.x z.e z.mist

/-- The literal fields track these responses. -/
structure Tracks (i) (l : Launch) (m : VX.Movie) (w u : Movie) : Prop where
  early : EqOn w l.exhibit.C.base (page i)
  early₁ : EqOn u l.exhibit.C.δ (page i)
  late : EqOn w m.w (rest i)
  late₁ : EqOn u m.w₁ (rest i)

/-- The stitched quadratic response. -/
structure Joined (z : Trial i) (l : Launch) (m : VX.Movie) (u v : Movie) : Prop
    extends Tracks i l m z.movie u where
  early₂ : EqOn v (half l.exhibit.C) (page i)
  late₂ : EqOn v m.w₂ (rest i)
  quadratic : Quadratic (AmbientField.P i) z.A z.movie z.B u z.C v (life i)
  initial₁ : u 0.18 = curl z.d.1 + z.j
  initial₂ : v 0.18 = 0

namespace Response

variable {m : VX.Movie} (r : z.Response Λ l m)
include r

lemma capital : Capital i := r.forecast.capital

variable [Separated p] [Funded i]

lemma join [SpeedTheory] [SpeedJetTheory] : ∃ u v, z.Joined l m u v := by
  have splice {f g : Movie} (he : g (Downbeat.stop i) = f (Downbeat.stop i)) :
      ∃ w, EqOn w f (page i) ∧ EqOn w g (rest i) := by
    classical
    refine ⟨_, piecewise_eqOn _ _ g, (eqOn_piecewise _).mpr ⟨?_, eqOn_refl ..⟩⟩
    intro t ht
    obtain rfl := ht.2.2.antisymm ht.1.1
    exact he.symm
  obtain ⟨w, a, b⟩ := splice r.start.base
  obtain ⟨u, a₁, b₁⟩ := splice (f := l.exhibit.C.δ) r.start.first
  obtain ⟨v, a₂, b₂⟩ := splice (f := half l.exhibit.C) r.start.second
  have tr := r.valid.transfer r.forecast
  have q : Quadratic (AmbientField.P i) z.A w z.B u z.C v (life i) := by
    have early := tr.quadratic
    rw [r.capital.length, r.capital.span] at early
    exact (early.congr a a₁ a₂).join (r.rough.quadratic.congr b b₁ b₂)
      r.forecast.near.visc r.forecast.reg r.forecast.reg₁ Forecast.reg₂
  have ht : 0.18 ∈ page i := left_mem_Icc.mpr r.capital.le_stop
  have e : EqOn z.movie w (life i) := (q.toSol.canonical (life_lt i).le
    ((a ht).trans (tr.initial.trans r.valid.initial))).symm
  exact ⟨u, v, ⟨(e.mono r.capital.page_sub).trans a, a₁, (e.mono r.capital.rest_sub).trans b, b₁⟩,
    a₂, b₂, q.congr e (eqOn_refl ..) (eqOn_refl ..),
    (a₁ ht).trans (tr.initial₁.trans r.valid.initial₁), (a₂ ht).trans tr.initial₂⟩

-- For sharp bounds we want to track a particular literal trajectory.
lemma tracks [SpeedTheory] [SpeedJetTheory] {w u : Movie}
    (h : Linearized (AmbientField.P i) z.A w z.B u (life i))
    (hi : w 0.18 = curl z.x.1 + z.e)
    (hi₁ : u 0.18 = curl z.d.1 + z.j) :
    Tracks i l m w u := by
  obtain ⟨_, _, j⟩ := r.join
  have e : EqOn w z.movie (life i) := h.toSol.canonical (life_lt i).le hi
  have e₁ := linearized_unique (life_lt i).le (h.congr e.symm (eqOn_refl ..))
    j.quadratic.toLinearized (hi₁.trans j.initial₁.symm)
  exact ⟨(e.mono r.capital.page_sub).trans j.early,
    (e₁.mono r.capital.page_sub).trans j.early₁,
    (e.mono r.capital.rest_sub).trans j.late,
    (e₁.mono r.capital.rest_sub).trans j.late₁⟩

/-! Life charges. -/

section

variable {u v : Movie} (j : z.Joined l m u v)
include j

lemma small {t} (ht : t ∈ page i) (x) :
    ‖z.movie t x‖ ≤ (big 599 i)⁻¹ := by
  rw [j.early ht]
  exact page_price r.capital r.valid.good.visc ht x

lemma breezy : Breezy i z.movie :=
  fun _ ht x => (r.small j ht x).trans (by bank [])

lemma sup {t} (ht : t ∈ life i) (x) : ‖z.movie t x‖ ≤ big 701 i := by
  rcases le_total t (Downbeat.stop i) with h | h
  · exact (r.small j ⟨ht.1, h⟩ x).trans (by bank [])
  · rw [j.late ⟨h, ht.2⟩]
    refine (r.rough.sup t ⟨h, ht.2⟩ x).trans ?_
    change big 700 i ^ (1.111:ℝ) ≤ _
    bank []

lemma stock {t} (ht : t ∈ life i) :
    bcNorm 20 (z.movie t) ≤ cap i ∧ bcNorm 20 (u t) ≤ cap i ∧ bcNorm 20 (v t) ≤ cap i := by
  rcases le_total t (Downbeat.stop i) with h | h
  · have ht' : t ∈ page i := ⟨ht.1, h⟩
    rw [j.early ht', j.early₁ ht', j.early₂ ht']
    exact ⟨(base_stock r.capital r.valid.good.visc ht' Landing.center).sup_le univ_nonempty,
      jet_prices r.capital r.valid.good.visc ht'⟩
  · have ht' : t ∈ rest i := ⟨h, ht.2⟩
    rw [j.late ht', j.late₁ ht', j.late₂ ht']
    have hs : (bills i).big 928.9 ≤ cap i := by
      rw [bills_big]
      bank []
    exact ⟨(r.rough.stock.cost _ ht').trans hs,
      (r.rough.first.cost _ ht').trans hs, (r.rough.second.cost _ ht').trans hs⟩

-- Bank tactic takes funding from context.
omit [Funded i] in
lemma returns : Returns i z.B u := by
  intro s hs hoff τ hτ hsmall t ht x
  have e : s ∈ (afternoon i).I := hs
  have hτ' : ((bills i).x 0.0000001)⁻¹ ≤ τ := by
    change (Real.exp (big 700 i ^ ((0.0000001:ℚ):ℝ)))⁻¹ ≤ _
    push_cast
    exact hτ
  rw [j.late₁ hs] at hsmall
  have b := r.rough.restart s e hoff τ hτ' hsmall t ht
  rw [bills_big] at b
  rw [j.late₁ ⟨hs.1.trans ht.1, ht.2⟩]
  have ht' : t ∈ rest i := ⟨hs.1.trans ht.1, ht.2⟩
  have per : SpatiallyPeriodic 5 (AmbientField.P i) (m.w₁ t) :=
    (r.rough.quadratic.cx₁.slice _ ht').of_le (by per_order)
  have n : 0 ≤ τ := (inv_pos.mpr (Real.exp_pos _)).le.trans hτ
  exact (per.norm_le (period i) x).trans (b.trans (by bank [n]))

lemma closed [SpeedTheory] [SpeedJetTheory] [KernelTheory] [PreserveCore] :
    Air i z.movie (life i) ∧ Air i u (life i) ∧ Air i v (life i) := by
  have ht : 0.18 ∈ page i := left_mem_Icc.mpr r.capital.le_stop
  have hi : coordDivergence (z.movie 0.18) = 0 ∧ coordDivergence
    (u 0.18) = 0 ∧ coordDivergence (v 0.18) = 0 := by
    rw [j.early ht, j.early₁ ht, j.early₂ ht]
    exact r.valid.ready.initial_div r.capital r.valid.good.visc
  have time := (life_lt i).le
  exact ⟨(j.quadratic.closed time hi.1).toClosedTwo,
    (j.quadratic.closed₁ time hi.1 hi.2.1).toClosedTwo,
    (j.quadratic.closed₂ time hi.1 hi.2.1 hi.2.2).toClosedTwo⟩

variable [Castle] [Tests.Cuts] [Passage i]

-- Bank tactic takes funding from context.
omit [Funded i] in
lemma flying : Flying i z.movie := by
  intro t ht x hx
  rw [j.late ht, ← Passage.core t hx]
  exact (r.rough.close t ht x).trans (by bank [r.forecast.rail.base])

omit [Castle] [Tests.Cuts] [Passage i] in
lemma sea {I} (hs : I ⊆ life i) : Sea i z.movie z.A I := by
  refine ⟨j.quadratic.toSol.mono hs, r.forecast.light hs, ?_⟩
  intro t ht
  have per : SpatiallyPeriodic 20 (AmbientField.P i) (z.movie t) :=
    (j.quadratic.cx.slice _ (hs ht)).of_le (by per_order)
  exact (per.bcNorm_mono (period i) (by decide)).trans (r.stock j (hs ht)).1

lemma tail [SpeedTheory] {t} (ht : t ∈ life i) :
    Tail i t 0.34 0.0134 (z.movie t) := by
  have early {s} (hs : s ∈ page i) : Tail i s 0.37 0.014 (z.movie s) := by
    rw [j.early hs]
    exact r.valid.ready.tail r.capital r.valid.good.visc Passage.sea s hs
  rcases le_total t (Downbeat.stop i) with h | h
  · exact fun x hx hie => (early ⟨ht.1, h⟩ x hx (hie.trans (by norm_num))).trans (by bank [])
  · exact Passage.cross.rest_tail (r.sea j r.capital.rest_sub) (r.flying j)
      (early (right_mem_Icc.mpr r.capital.le_stop)) t ⟨h, ht.2⟩

lemma fee : Fee i z.movie z.A := by
  have f := r.forecast
  have sea := r.sea j (Subset.refl _)
  exact ⟨Passage.leaf.fees sea (r.breezy j) (r.flying j), fun _ => r.small j,
    fun t _ => f.speed_band t, fun _ => f.visc_band, f.air.div,
    fun _ ht => ((f.bill ht).order (by decide)).sup_le univ_nonempty,
    fun _ ht => (r.stock j ht).1, fun _ => r.sup j,
    Passage.cross.wind sea (r.breezy j) (r.flying j)⟩

end

lemma granted [SpeedTheory] [SpeedJetTheory] [KernelTheory] [PreserveCore]
    [Castle] [Tests.Cuts] [Passage i] :
    Granted z.x z.d z.e z.j z.mist z.dmist := by
  obtain ⟨u, v, j⟩ := r.join
  obtain ⟨a, b, c⟩ := r.closed j
  exact ⟨⟨j.quadratic.toSol, r.fee j, a.div, fun _ => r.tail j,
      fun _ ht => ((r.forecast.bill ht).sup_le univ_nonempty).trans (by bank []),
      r.flying j⟩,
    r.forecast.dawn, u, v, j.quadratic, j.initial₁, j.initial₂,
    ⟨b.div, fun _ ht => (r.stock j ht).2.1⟩,
    ⟨c.div, fun _ ht => (r.stock j ht).2.2⟩,
    r.returns j⟩

end Response
end Trial
end StableCascade.Activation

/-!
## Dispatch

Send a sequence of booked trials through the solver. Return the
full charter charges and, on dry calls, the comparisons. Use the
solver on each leg with its required credentials; in particular,
before dispatching late, we have a Guest (including through-tail
prices) and sharp arrivals even with the mist. For a featured
comparison request, require just the pitch: response to an empty
launch, echo, or actual columns as specified.
-/

namespace StableCascade.Activation

open Analysis.AsymptoticField PhysicalCascade LayerGeneration Main Chamber ReturnCalibration Set
open PressureFeedback ChamberPackets Cage VX Entry
open scoped FastCol FastVector FastVorticity

variable [Scale]

private lemma nocturne [NearlyInternal.ColKernelTheory] (S : Stove) (F : Fire) :
    Lights S F darkSpark := by
  constructor
  · constructor
    · obtain ⟨x, hx⟩ := exists_lt S.s
      obtain ⟨y, hy⟩ := exists_gt S.f
      exact ⟨x, y, Icc_subset_Ioo hx hy, .const 0⟩
    · simp
    · simp
  · exact .const 0
  · simp
  · intro t _ y
    simp [dirDerivWithin_const, NearlyInternal.cLeray_op.zero]
    exact dirDerivWithin_const 0 _

section

omit [Scale] in
private lemma refile {p : ChamberPackets.CostBounds} {s : Schedule} {W : ℝ} {f g : Field} {r : Report}
    (h : Filed p s W f r) (he : EqOn g f s.I) :
    Filed p s W g r :=
  { h with
    peak := fun _ ht => (he ht).symm ▸ h.peak _ ht
    error := fun _ ht => (he ht).symm ▸ h.error _ ht }

end

variable [p : Params] [Screens] [Width]

/-- A sequence of trials with common voucher grade, echo tangent
key and light flag. -/
structure Mission where
  g : Grade
  v : Cue
  light : Prop
  X : ∀ i, R.Inp i
  Y : ∀ i, R.Inp i
  e : RepresentativeSequence (R3 → R3)
  j : RepresentativeSequence (R3 → R3)
  mist : RepresentativeSequence R.Movie
  dmist : RepresentativeSequence R.Movie

abbrev Mission.trial (c : Mission) (i) : Trial i :=
  ⟨c.X i, c.Y i, c.e i, c.j i, c.mist i, c.dmist i, c.g.reserve i, c.g.precision i, c.light⟩

variable [LayerGeneration.Cache] [LayerGeneration.Premiere]
  [Almanac] [Cloud] [Downbeat] [FourierSynthesis.Machine]

namespace Mission

variable (c : Mission)
variable {i : ℕ}

abbrev spectrum := FourierSynthesis.Machine.spectrum

-- The family to submit to the second solver. It includes the
-- preparation scans, echoes and exhibits.
abbrev call (l : RepresentativeSequence Trial.Launch) : Call where
  W := c.g.reserve
  ε := c.g.precision
  scan i := (l i).scan
  echo i := (l i).echo
  x i := (l i).exhibit
  l i := (c.trial i).loadout

section
variable [Scenery] {c} {l : Trial.Launch} {m : VX.Movie}
    (r : (c.trial i).Response (spectrum i) l m)
    {w u} (trk : Trial.Tracks i l m w u)
include r trk

private lemma shine : Shine c.g i w := by
  constructor
  · intro t ht x
    rw [← r.capital.afternoon_eq, trk.late ht]
    exact r.rough.close t ht x
  · intro t ht
    rw [← r.capital.afternoon_eq, trk.late ht]
    exact r.rough.velocity t ht

private lemma lamp : Lamp c.g i l.exhibit.E w u := by
  have early {f v} (h : LayerGeneration.EarlyMoments (budget i) (score i) f)
      (he : EqOn v f (R.page i)) : LayerGeneration.EarlyMoments (budget i) (score i) v := by
    have s := r.capital
    rw [← s.span] at he
    constructor
    · intro t ht
      rw [he ⟨ht.1, ht.2.trans (s.graph_le.trans s.deep_le)⟩]
      exact h.early t ht
    · intro t ht
      rw [he ⟨s.begin_le.trans ht.1, ht.2.trans s.deep_le⟩]
      exact h.late t ht
  have deep {f k v} (h : LayerGeneration.DeepMoments (score i) (c.g.precision i) f k)
      (he : EqOn v f (R.page i)) : LayerGeneration.DeepMoments (score i) (c.g.precision i) v k := by
    constructor
    · exact h.size
    · intro t ht
      rw [he (r.capital.deep_sub ht)]
      exact h.close t ht
  have g := r.valid.good
  exact ⟨⟨_, g.euler⟩, early g.early trk.early, early g.early_tangent trk.early₁,
    deep g.deep trk.early, deep g.deep_tangent trk.early₁⟩

end

abbrev Chords (c : Mission) := Ev i, (c.trial i).Forecast

/-- Comparison bookings on the preparation benefit schedule use
echoes of the engraved assignments. -/
def Bookings [Coupon] [Coins] (c : Mission) : Prop :=
  ∃ F G, Represents F Coins.ideal ∧ Represents G c.v ∧ (c.v = 0 → G = 0) ∧
    (Ev i, (c.trial i).Booked (spectrum i) (FourierSynthesis.Machine.target i (F i))
      (FourierSynthesis.Machine.target i (G i)))

variable [LayerGeneration.View] [Spotlight]

/-- A launch tuned to the mission. -/
structure Ready (l : RepresentativeSequence Trial.Launch) : Prop where
  valid : Ev i, (c.trial i).Valid (spectrum i) (l i)
  echo : Echoes score spectrum (c.call l).echo View.S Spotlight.fire
  solo (K : Spark) : c.light → Engraved View.S c.v K.ψ →
    Solo score spectrum (c.call l).echo View.S K 1
  cold : c.v = 0 → Cold spectrum (c.call l).echo
  quiet : c.light → Ev i, (l i).echo.tan.w = 0

private lemma ready [Separated p] [Coupon] [Coins] [LampHeld] [Classic] [R.Dispersal]
    (ch : c.Chords) (bk : c.Bookings) : ∃ l, c.Ready l := by
  obtain ⟨F, G, hf, hg, g0, hb⟩ := bk
  have ex : Ev i, ∃ l, (c.trial i).Valid (spectrum i) l ∧
      (c.trial i).Tuned (FourierSynthesis.Machine.target i (F i))
        (FourierSynthesis.Machine.target i (G i)) l := by
    filter_upwards [ch, hb, R.Dispersal.disperses,
      eventually_funded, Classic.good] with i h book _ _ _
    exact Trial.launch h book
  obtain ⟨l, hl⟩ := holds_exists.mp ex
  refine ⟨l, hl.mono fun _ h => h.1, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro X x hx mem
    refine (LampHeld.opens _ hf hx mem).congr (hl.mono fun i h => ?_)
    dsimp only [call]
    rw [h.2.base]
  · exact hl.mono fun _ h t _ => congrFun h.2.clear t
  · intro K light engraved
    constructor
    · intro X x hx mem
      refine (engraved _ hg hx mem).congr (hl.mono fun i h => ?_)
      dsimp only [call]
      rw [h.2.tangent, Pi.one_apply, one_smul]
    · exact hl.mono fun _ h t _ => congrFun (h.2.light light) t
  · intro hv
    refine hl.mono fun i h => ?_
    dsimp only [call]
    rw [h.2.tangent, g0 hv, Pi.zero_apply, map_zero]
    funext x
    simp [VortexLayer.profile]
  · exact fun light => hl.mono fun _ h => h.2.light light

variable {c} {l : RepresentativeSequence Trial.Launch} (h : c.Ready l)
include h

private lemma dark (lit : c.light) (hv : c.v = 0) : Dark score spectrum (c.call l).echo :=
  ⟨h.cold hv, (h.quiet lit).mono fun _ e t _ => congrFun e t⟩

private lemma dark_solo (lit : c.light) (hv : c.v = 0) :
    Solo score spectrum (c.call l).echo View.S darkSpark 1 := by
  have d := dark h lit hv
  refine ⟨?_, d.2⟩
  intro X x _ _
  refine Represents.zero.congr (d.1.mono fun i ep => ?_)
  simp [ep]

variable [Scenery]

-- On the echo side: compare Euler responses to the fixed Col fire
-- and requested tangent.
private lemma mirror [Scenery.Playbill] [NearlyInternal.ColKernelTheory]
    (warm : WarmTheorem) (ch : c.Chords) :
    Mirror c.v c.light (fun i => (l i).exhibit.E) := by
  obtain ⟨_, play⟩ := Scenery.Playbill.scene
  have bridge := warm budget
    (ch.mono fun _ hc => hc.capital.pin) score View.S play.seats
    _ play.burns _ _ h.echo 500 le_rfl (fun i => (l i).exhibit.E)
    (h.valid.mono fun _ hl => hl.good.euler)
  exact ⟨bridge.curl, bridge.velocity,
    fun lit hv => bridge.tangent _ _ (nocturne ..) .one (dark_solo h lit hv),
    fun _ lit lights engraved => bridge.tangent _ _ lights .one (h.solo _ lit engraved)⟩

-- Eligibility for the second solver.
private lemma admitted [Relay.Helm] [Theater] [Ward] [Separated p] [Castle] [Tests.Cuts]
    [Classic] [R.Dispersal]
    [SpeedTheory] [SpeedJetTheory] [KernelTheory] [PreserveCore]
    (pg : Ev i, Passage i) (ch : c.Chords) : Admitted Cloud.sky (c.call l) := by
  refine ⟨⟨?_, h.echo⟩, ?_⟩
  · filter_upwards [h.valid, ch, pg, eventually_funded, Classic.good] with i v f _ _ _
    exact v.guest f
  · filter_upwards [ch, R.Dispersal.disperses, eventually_funded, Ward.clearance] with i f _ _ cl
    exact f.eligible cl

variable [Relay.Helm] [Theater]

omit [Scenery] in
private lemma tone {q} (p : Pitch c.v c.light q) : Tone (c.call l) 1 q := by
  have with_col (q') (hp : c.light ∧ ∃ K, Column View.S c.v K q') :
      Plays (c.call l) 1 q' := by
    obtain ⟨lit, K, col⟩ := hp
    exact ⟨_, _, col, h.solo K lit col.engraved⟩
  cases q with
  | known | cast => exact with_col _ p
  | echo => exact h.cold p
  | _ => exact dark h p.1 p.2

-- Fine request, using also the draft.
private lemma request [Ward] [Separated p] [R.Dispersal] (ch : c.Chords)
    (hd : Ev i, c.dmist i = 0) {proxy q} (hp : Pitch c.v c.light q)
    (valid : q.Valid Theater.scene) (dr : Ev i, Draft c.g i (c.Y i).2.1.2 (proxy i))
    (wind : q.Winds Theater.scene Scenery.f proxy) :
    Request Cloud.sky (c.call l) 1 proxy q := by
  refine ⟨?_, ?_, valid, wind, tone h hp⟩
  · filter_upwards [eventually_funded] with i _
    rw [Pi.one_apply, abs_one, bills_a]
    bank []
  · filter_upwards [ch, R.Dispersal.disperses, eventually_funded, dr, hd, Ward.clearance]
      with i f _ _ draft dry cl
    rw [Pi.one_apply, one_smul]
    exact f.with_draft (g := c.g) rfl dry draft cl

def Follows (c : Mission) (w u : RepresentativeSequence R.Movie) : Prop :=
  Ev i, Linearized (AmbientField.P i) (c.trial i).A (w i) (c.trial i).B (u i) (R.life i) ∧
    w i 0.18 = curl (c.X i).1 + c.e i ∧ u i 0.18 = curl (c.Y i).1 + c.j i

/-- A complete response; also has the comparison against a specified
trajectory (if no tangent mist). -/
structure Solved [Tests.Cuts] [Castle] (c : Mission) : Prop where
  granted : Ev i, R.Granted (c.X i) (c.Y i) (c.e i) (c.j i) (c.mist i) (c.dmist i)
  sharp {w u} : (Ev i, c.dmist i = 0) → c.Follows w u →
    Engraving c.g c.v c.light (fun i => (c.Y i).2.1.2) w u

omit h in
theorem dispatch [Separated p]
    [Castle] [Tests.Cuts] [Classic] [R.Dispersal]
    [SpeedTheory] [SpeedJetTheory] [KernelTheory] [PreserveCore]
    [Coupon] [Coins] [LampHeld] [NearlyInternal.ColKernelTheory] [Scenery.Playbill] [Ward]
    (warm : WarmTheorem) (pg : Ev i, Passage i)
    (ch : c.Chords) (bk : c.Bookings) : c.Solved := by
  obtain ⟨l, h⟩ := ready _ ch bk
  -- Send through the second solver, then assemble coarse responses.
  obtain ⟨m, pf⟩ := Ward.licensed _ (admitted h pg ch)
  have responses : Ev i, (c.trial i).Response (spectrum i) (l i) (m i) := by
    filter_upwards [ch, h.valid, pf.begins, pf.coarse] with i f v begins rough
    refine ⟨f, v, ?_, ?_⟩
    · rw [f.capital.afternoon_eq]
      exact begins
    · rw [f.capital.afternoon_eq]
      exact rough
  constructor
  · filter_upwards [responses, pg, eventually_funded] with i r _ _
    exact r.granted
  -- For sharp comparison, match this trajectory onto the responses.
  intro w u dry follows
  have tracks : Ev i, Trial.Tracks i (l i) (m i) (w i) (u i) := by
    filter_upwards [responses, follows, eventually_funded] with i r s _
    exact r.tracks s.1 s.2.1 s.2.2
  refine ⟨⟨_, ?_, mirror h warm ch⟩, ?_, ?_⟩
  · filter_upwards [responses, tracks] with i r t
    exact lamp r t
  · filter_upwards [responses, tracks] with i r t
    exact shine r t
  intro q proxy hp valid dr wind
  obtain ⟨r, M, filed, fc, ag⟩ := pf.reports (request h ch dry hp valid dr wind)
    (represents_cpowN (Expo.visc * p.S c.g.voucher))
  have speck : c.g.speck = (‖cpowN (Expo.visc * p.S c.g.voucher)‖ ^ 2)⁻¹ := by
    rw [norm_cpowN, ← inv_pow, ← Real.exp_neg, ← mul_neg]
  refine ⟨r, M, ?_, speck.symm ▸ fc, speck.symm ▸ ag⟩
  filter_upwards [filed, tracks, ch] with i file t f
  rw [Pi.one_apply, one_smul] at file
  refine refile file ?_
  rw [← f.capital.afternoon_eq]
  exact t.late₁

end Mission
end StableCascade.Activation

end

end OAI.MathematicalPhysics.NavierStokes
