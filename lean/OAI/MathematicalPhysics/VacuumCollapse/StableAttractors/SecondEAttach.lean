module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondEMove
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Background.SecondEGood
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondEOptic
-- begin internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.Collar
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondSourceWeight
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondEVacuum
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondEMargin
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Background.SecondEDamp
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SecondERegBase
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthMarkAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonCompare
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthRate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthPersist
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConeCompareAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Passage.PersistAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthStowPullEq
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinBoundsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAuxBlockAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveRecipeEBlockAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.FIRCylinderExtension
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.LinearBlock.CylValid.FIRPeriod
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.QuasiCompactAt
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EO
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra

-- end internal

/-!
# Station perturbations (V E3)

* `Good.attach`: The regular/high jet perturbation theorem. Given
  the perturbed interior, build the exterior by nonlinear continuation
  and prove all the conditions of a good background. Geometric
  conditions persist, stability via V E2.
* `Good.finish`: a rougher perturbation theorem given both sides
  with geometry and stability as inputs. Also auxiliary estimates
  (`trial`, `uniform`).

Both routes must verify the setup, timelikeness and damping; this
doesn't take much convergence (even order zero in the interior if
we clear its gauge constraint first).
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

namespace Cyl

/-- Geometric consequence available even before establishing persistence. -/
public theorem StationOpt.biAttractor {c : Source.Config} [c.EReady]
    {L : ℝ} {g : Pair} {H : Side → Horizon} {m : Mark}
    (st : StationOpt c.M c.α L g H m) : BiAttractor g H := /-impl-/
  ⟨st.good.of_le (le_trans (by decide) Background.size_200),
   ⟨_, st.pos, fun s => ⟨st.periodic s, st.horPeriodic s⟩⟩,
   fun s => st.attractor (le_trans (by decide) Source.Config.EReady.large)
     c.α_pos (Source.Config.EReady.alpha_lt c) s (Nat.zero_le _)⟩

end Cyl

namespace Background
open scoped EO
open Set Filter Topology Cyl ER

variable {c : Source.Config} {b : Background} {b' : ℋ Background}

-- begin internal

/-! ## Stage with reference horizon -/

abbrev OnStage (c : Source.Config) (d : Background) :=
  StationOpt c.M c.α d.L d.G d.H d.mark

/-- Setup of the perturbed background d, relative to the *base*
horizon (so, before verifying goodness); by hypothesis we have
enough geometry (`StationOpt`) even for d. Both inside and outside
we can use the reduction (`Studio`) and wave (`Piece`) frameworks. -/
structure Stage (c : Source.Config) (b d : Background) : Prop where
  opt : OnStage c d
  ref : ∀ s, IsHorizon c.M s (b.G s) univ (b.H s)
  setup : Setup d.L b.H d.par
  reg : d.RegPar (4*c.M)

lemma Good.stage (h : b.Good c) : Stage c b b :=
  ⟨h.geometry.geo.toStationOpt, h.geometry.geo.horizon, h.setup, h.reg⟩

namespace Stage

variable {d : Background} (h : Stage c b d)
include h

lemma per (s : Side) : Periodic (d.g s) d.L :=
  CoreModel.per_field (h.opt.periodic s)

omit h in
def patch (b d : Background) : Side → Set (X 4)
  | .inner => room 0 d.L (b.H .inner)
  | .outer => tailRoom 0 d.L (b.H .outer)

lemma studio (s : Side) :
    Studio (4*c.M) s (d.par s) (patch b d s) d.L (d.g s) := by
  cases s with
  | inner =>
    exact h.setup.inner.studio h.opt.pos (h.setup.ell _) (h.ref _) (h.reg _)
      (h.opt.good.good _) (h.per _)
  | outer =>
    exact h.setup.cap.studio h.opt.pos (h.setup.ell _) (h.ref _) (h.reg _)
      (h.opt.good.good _) (h.per _)

lemma piece (s : Side) : Piece (4*c.M) s.boundary 1 0 d.L d.L (d.par s) (d.g s) := by
  cases s with
  | inner =>
    exact h.setup.inner.piece (zero_add _) h.opt.pos (h.ref _) (h.opt.good.side _)
      (h.per _) (h.studio _).field (h.reg _)
  | outer =>
    exact h.setup.cap.piece (zero_add _) h.opt.pos (h.ref _) (h.opt.good.side _)
      (h.per _) (h.studio _).field (h.reg _)

lemma per_a (s : Side) : Periodic (d.frozen s).a d.L :=
  congrFun (((h.studio s).periodic.rep_link 0 h.opt.pos).freeze
    (.of_eq (funext (h.per s)))).a.shift_eq

end Stage

abbrev DiesC (d : Background) :=
  Wave.Dies ((d.law .inner).cF (d.g .inner)) 30 .out (ball 1) 0 d.L

abbrev DiesX (d : Background) :=
  Wave.Dies ((d.law .inner).xF (d.g .inner)) 30 .out (ball 1) 0 d.L

abbrev DiesE (d : Background) :=
  Wave.Dies ((d.law .outer).linF (d.g .outer)) 30 .supp (ball 1) 0 d.L

lemma Stage.ic [c.EReady] {d : Background} (h : Stage c b d) (hs : d.Solved) (hi : DiesC d)
    {x : X 4} (hx : x ∈ tube 1) :
    (d.frozen .inner).C (d.g .inner) x = 0 :=
  ((h.studio .inner).inner_vacuum h.setup.inner (le_trans (by decide) size_200)
    (fun _ => hs .inner _) hi x hx).1

/-- Starter conditions before the acceptance test. Cover both
fixed settings and smooth resets. Don't commit yet to convergence of
the metric at a specific order. -/
structure Nearby (c : Source.Config) (b : Background) (b' : ℋ Background) : Prop where
  base : b.Good c
  period : Ev (b'.L = b.L)
  stage : Ev (Stage c b b')
  settings : ∀ s, SettingsCv 0 (tube 1) (b'.par s) (b.par s)
  margin : ∃ δ > 0, Ev (∀ x ∈ tsupport (b'.par .outer).f, gap (b.H .outer) x ≤ -δ)

lemma RegPar.to_zero {k : ℕ∞} (h : b.RegPar k) : b.RegPar 0 :=
  fun s => (h s).lower bot_le

lemma Good.near_move (h : b.Good c) (hl : Ev (b'.L = b.L)) (ho : Ev (OnStage c b'))
    {k : ℕ∞} (hm : b.SmoothMove k b'.par) : Nearby c b b' where
  base := h
  period := hl
  stage := by
    evt [hl, ho, hm.setup, hm.smooth] with hl ho hs hr
    exact ⟨ho, h.stage.ref, by rw [hl]; exact hs, fun s => (hr s).lower le_top⟩
  settings := cvSettings h.reg.to_zero hm.fixed
    (fun s => (hm.cv_b s).mono bot_le) (fun s => (hm.cv_f s).mono bot_le)
  margin := hm.margin

lemma Good.margin (h : b.Good c) :
    ∃ δ > 0, ∀ x ∈ tsupport (b.par .outer).f, gap (b.H .outer) x ≤ -δ :=
  h.setup.cap.margin (h.stage.ref _) h.stage.opt.pos (h.stage.opt.horPeriodic _)

lemma Good.near_fixed (h : b.Good c) (hl : Ev (b'.L = b.L)) (ho : Ev (OnStage c b'))
    (hf : Ev (b'.par = b.par)) : Nearby c b b' where
  base := h
  period := hl
  stage := by
    evt [hl, ho, hf]
    exact ⟨ho, h.stage.ref, by rw [hl, hf]; exact h.setup, fun s => by rw [hf]; exact h.reg s⟩
  settings := cvSettings h.reg.to_zero (hf.mono fun h => by rw [h]; intro; rfl)
    (fun s => (TubeCv.fixed (h.reg.to_zero s).b).congr (hf.mono fun h => by rw [h]))
    (fun s => (TubeCv.fixed (h.reg.to_zero s).f).congr (hf.mono fun h => by rw [h]))
  margin := by
    obtain ⟨δ, hd, hm⟩ := h.margin
    exact ⟨δ, hd, hf.mono fun h => by rw [h]; exact hm⟩

-- end internal

public theorem Good.smoothMove_refl (h : b.Good c) (hs : b.RegPar ⊤) :
    b.SmoothMove ⊤ b.par := /-impl-/
  let ⟨δ, hd, hm⟩ := h.margin
  ⟨Ev.all h.setup, Ev.all hs, Ev.all (fun _ => rfl), ⟨δ, hd, Ev.all hm⟩,
    fun s => TubeCv.fixed (hs s).b, fun s => TubeCv.fixed (hs s).f⟩

-- begin internal

def HorNear (b : Background) (b' : ℋ Background) :=
  ∀ s (x : ℋ (X 4)) y, Cv x y → 0 < rad y → Cv (b'.H s x) (b.H s y)

namespace Nearby

variable (h : Nearby c b b')
include h

/-- Transfer setup to the true perturbed horizon by
using convergence of the horizons and strict support margins. -/
lemma setup (hh : HorNear b b') : Ev (Setup b'.L b'.H b'.par) := by
  have bs := h.base.stage
  have close (s : Side) {ε : ℝ} (he : 0 < ε) : Ev (∀ x, |b'.H s x - b.H s x| ≤ ε) := by
    apply (bs.ref s).ev_close bs.opt.pos (bs.opt.horPeriodic s)
      (h.stage.mono fun hs => ⟨_, hs.opt.horizon s⟩) _ (hh s) he
    evt [h.period, h.stage] with hl hs
    rw [← hl]
    exact hs.opt.horPeriodic s
  obtain ⟨δ, hd, hm⟩ := h.margin
  obtain ⟨ε, he, hi⟩ := bs.setup.inner.near (bs.ref _)
  obtain ⟨η, he', ho⟩ := bs.setup.cap.near (bs.ref _) hd
  evt [hm, h.stage, h.period, (h.settings .inner).same, (h.settings .outer).same,
    close .inner he, close .outer he'] with hm hs hl si so ci co
  have hs := hs.setup
  rw [hl] at hs ⊢
  exact { hs with
    inner := hi _ ci _ si hs.inner
    cap := ho _ co _ so hs.cap hm }

lemma time {s : Side} (hg : TubeCv 0 (b'.g s) (b.g s)) :
    Ev (∀ x ∈ tube 1, Timelike (b'.G s x) dtCov ((b'.par s).T x)) := by
  refine ev_tube h.base.stage.opt.pos ?_ ?_
  · evt [h.stage, h.period] with hs hl
    rw [← hl]
    have pt : Periodic (b'.par s).T b'.L := congrFun (hs.studio s).periodic.T
    exact fun x => congrArg₂ (fun g T => Timelike g dtCov T)
      (hs.opt.periodic s x) (pt x)
  intro x hx y hy hc
  have cv : Cv (b'.G s x, (dtCov : X 4), (b'.par s).T x) (b.G s y, dtCov, (b.par s).T y) :=
    (hg.tensorCv x y hc hx).val.prodMk_nhds
      (tendsto_const_nhds.prodMk_nhds ((h.settings s).T x hx y hy hc).val)
  exact cv.eventually (h.base.time s y hy).eventually

lemma cv_a {s : Side} (hg : TubeCv 0 (b'.g s) (b.g s)) :
    TubeCv 0 (b'.frozen s).a (b.frozen s).a := by
  have st := h.base.stage.studio s
  obtain ⟨_, _, hs⟩ := st.seamed
  refine ((h.settings s).rep_a hs.aux st.rep_subset hg.jets le_top).tubeCv.congr ?_
  evt [h.period] with hp
  unfold frozen law
  rw [hp]

lemma uniform {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Background → X 4 → E)
    (hf : TubeCv 0 (f b') (f b))
    (hp : ∀ d, Stage c b d → Periodic (f d) d.L)
    {ε : ℝ} (he : 0 < ε) :
    Ev (∀ x ∈ tube 1, dist (f b' x) (f b x) ≤ ε) := by
  refine ev_tube h.base.stage.opt.pos ?_ ?_
  · evt [h.stage, h.period] with hs hl
    have hp' := hp b' hs
    rw [hl] at hp'
    exact fun x => congrArg₂ (fun v w => dist v w ≤ ε)
      (hp' x) (hp b h.base.stage x)
  intro x hx y _ hc
  have hjet := hf x y hc hx
  have hcv := hjet.val.dist (hc.post hjet.reg.continuousAt)
  rw [dist_self] at hcv
  exact hcv.eventually (ge_mem_nhds he)

abbrev Damp (d : Background) (s : Side) :=
  ∃ n, COn ⊤ n (tube 1) ∧ Periodic n d.L ∧
    ∀ x ∈ tube 1, (d.frozen s).Damped (d.g s) n x

/-- Uniform convergence data for damping. -/
def DNear (b : Background) (b' : ℋ Background) (s : Side) :=
  ∀ ε > 0,
    Ev (∀ x ∈ tube 1, dist (b'.g s x) (b.g s x) ≤ ε ∧
      dist ((b'.frozen s).a x) ((b.frozen s).a x) ≤ ε ∧
      dist ((b'.frozen s).C (b'.g s) x) ((b.frozen s).C (b.g s) x) ≤ ε)

lemma dNear_of {s : Side} (hg : TubeCv 0 (b'.g s) (b.g s))
    (hc : ∀ ε > 0, Ev (∀ x ∈ tube 1,
      dist ((b'.frozen s).C (b'.g s) x) ((b.frozen s).C (b.g s) x) ≤ ε)) :
    DNear b b' s := by
  intro ε he
  have hgu := h.uniform (fun d => d.g s) hg (fun _ hs => hs.per s) he
  have hau := h.uniform (fun d => (d.frozen s).a) (h.cv_a hg) (fun _ hs => hs.per_a s) he
  evt [hgu, hau, hc ε he] with hg ha hc
  exact fun x hx => ⟨hg x hx, ha x hx, hc x hx⟩

lemma dNear {s : Side} (hg : TubeCv 1 (b'.g s) (b.g s)) : DNear b b' s := by
  refine h.dNear_of (hg.mono bot_le) fun _ he =>
    h.uniform (fun d => (d.frozen s).C (d.g s)) ?_ (fun _ hs => (hs.studio s).per_C) he
  apply Wave.JetsCv.tubeCv
  intro x hx y hy hc
  exact Frozen.C_cvJet (hg x y hc hx) ((h.base.stage.studio s).temporal y hy)
    (h.cv_a (hg.mono bot_le) x y hc hx)

variable [c.EReady]

lemma damp_of {s : Side} (hd : DNear b b' s) : Ev (Damp b' s) := by
  have hb := h.base.cool
  obtain ⟨ε, he, hs⟩ := hb.robust
  evt [hd ε he, h.period] with hd hl
  exact ⟨_, hb.smooth s, hl.symm ▸ hb.periodic s,
    fun x hx => hs s x hx _ _ _ (hd x hx).1 (hd x hx).2.1 (hd x hx).2.2⟩

lemma damp {s : Side} (hg : TubeCv 1 (b'.g s) (b.g s)) :
    Ev (Damp b' s) := h.damp_of (h.dNear hg)

-- If only order zero is known for the interior, do not try to
-- get convergence of C from convergence of one derivative. Once
-- we satisfy solution and spectral conditions it vanishes anyway.

lemma accept (hg : Ev (b'.Geometry c)) (hs : Ev b'.Solved)
    (hi : Ev (DiesC b')) (ho : Ev (DiesE b')) (hh : HorNear b b')
    (hci : TubeCv 0 (b'.g .inner) (b.g .inner))
    (hco : TubeCv 1 (b'.g .outer) (b.g .outer)) :
    Ev (b'.Good c) := by
  have hd : Ev (Damp b' .inner) := by
    refine h.damp_of <| h.dNear_of hci fun _ he => ?_
    evt [hs, hi, h.stage] with hs hi st
    intro x hx
    rw [st.ic hs hi hx, h.base.stage.ic h.base.solved h.base.inner hx, dist_self]
    exact he.le
  evt [hg, hs, hi, ho, hd, h.stage, h.setup hh, h.time hci, h.time (hco.mono bot_le),
    h.damp hco] with hg hs hi ho hd st setup ti to_ de
  exact ⟨hg, setup, st.reg, hs, fun | .inner => ti | .outer => to_,
    fun | .inner => hd | .outer => de, hi, ho⟩

end Nearby

-- end internal

namespace Good

variable (h : b.Good c) [c.EReady]
include h

omit [c.EReady] in
/-- Uniform convergence data for damping. -/
public theorem uniform {b' : ℋ Background}
    (hfix : Ev (b'.L = b.L ∧ b'.par = b.par))
    (hg : Ev (b'.Good c))
    {s : Side} (hcv : TubeCv 1 (b'.g s) (b.g s))
    {ε : ℝ} (he : 0 < ε) :
    Ev (∀ x ∈ tube 1, dist (b'.g s x) (b.g s x) ≤ ε ∧
      dist ((b'.frozen s).a x) ((b.frozen s).a x) ≤ ε ∧
      dist ((b'.frozen s).C (b'.g s) x) ((b.frozen s).C (b.g s) x) ≤ ε) := /-impl-/
  (h.near_fixed (hfix.mono fun h => h.1) (hg.mono fun g => g.geometry.geo.toStationOpt)
    (hfix.mono fun h => h.2)).dNear hcv ε he

/-- Finishing a rough perturbation after geometrical acceptance, with
fixed settings and period. -/
public theorem finish {b' : ℋ Background}
    (hfix : Ev (b'.L = b.L ∧ b'.par = b.par))
    (hg : Ev (b'.Geometry c))
    (hs : Ev b'.Solved)
    (hi : Ev (Wave.Dies ((b'.law .inner).cF (b'.g .inner)) 30 .out (ball 1) 0 b'.L))
    (ho : Ev (Wave.Dies ((b'.law .outer).linF (b'.g .outer)) 30 .supp (ball 1) 0 b'.L))
    (hhor : ∀ s (x : ℋ (X 4)) y, Cv x y → 0 < rad y → Cv (b'.H s x) (b.H s y))
    (hci : TubeCv 0 (b'.g .inner) (b.g .inner))
    (hco : TubeCv 1 (b'.g .outer) (b.g .outer)) :
    Ev (b'.Good c) := /-impl-/
  (h.near_fixed (hfix.mono fun h => h.1) (hg.mono fun g => g.geo.toStationOpt)
    (hfix.mono fun h => h.2)).accept hg hs hi ho hhor hci hco

/-- Redshift and damping for trial metrics with fixed or smoothed settings. -/
public theorem trial {b' : ℋ Background}
    (hp : Ev (b'.L = b.L))
    (hg : Ev (StationOpt c.M c.α b'.L b'.G b'.H b'.mark))
    (hr : Ev (|b'.s - (c.r + 1/2)| < 1/10))
    (hm : TubeCv 1 (b'.g .inner) (b.g .inner))
    (hs : Ev (b'.par = b.par) ∨ b.SmoothMove 1 b'.par) :
    Ev ((b'.frozen .inner).Red (b'.g .inner) b'.L b'.v.κ c.r) := /-impl-/ by
  have hn : Nearby c b b' := hs.elim (h.near_fixed hp hg) (h.near_move hp hg)
  evt [hr, hn.stage, hn.damp hm] with hr st hd
  exact red_of st.opt hr (le_trans (by decide) size_200) (st.piece .inner)
    (st.setup.ell _) st.setup.inner.scale hd

end Good

-- begin internal

section Persist

/-! ## Spectral stability in regular perturbations -/

section
open Wave

variable {ι : Type} [Fintype ι] [DecidableEq ι]

-- Base energy-level stability + transport decay at 10 →
-- base stable at 10 → (quasi-compactness for converging blocks)
-- perturbed stable at 10 → perturbed Dies at 30.

lemma spectral {w : ℋ (LinearBlock ι)} {w₀ : LinearBlock ι}
    {bc : Boundary} {L : ℝ} {P : ℋ ℝ} {A : ℋ (LinearEq ι)}
    {F : ℋ ((X 4 → ι → ℝ) → X 4 → ι → ℝ)}
    (hp : Ev (P = L))
    (hv : w₀.CylValid ((200 : ℕ) : ℕ∞) bc (ball 1) 0 L)
    (hs : w₀.Stable 1 bc (ball 1) 0 L)
    (hd : w₀.CylDecay 100 (ball 1) 0 L 10)
    (h : Ev (Compiled ((200 : ℕ) : ℕ∞) bc 1 0 P w A F))
    (hc : BlockCv ((200 : ℕ) : ℕ∞) (cyl (ball 1) 0 L) w w₀) :
    Ev (Dies F 30 bc (ball 1) 0 P) := by
  have hw : Ev (w.CylValid ((200 : ℕ) : ℕ∞) bc (ball 1) 0 L) := by
    evt [h, hp]
    rw [← hp]; exact h.valid
  have st := hv.stable_of_stable le_rfl (by norm_num) (by norm_num) hd le_rfl (by norm_num) hs
  have qe := hv.quasi_at le_rfl (by norm_num) (by norm_num) hd hw hc
  have st : Ev (w.Stable 10 bc (ball 1) 0 L) := qe.eventually_isStable st
  evt [hw, st, hp, h]
  apply (h.dies_iff (by decide)).mp
  rw [hp]; exact hw.dies_of_stable le_rfl st

end

lemma Nearby.spectral_step [c.EReady] (h : Nearby c b b')
    (hg : ∀ s, TubeCv (4*c.M) (b'.g s) (b.g s))
    (hp : ∀ s, SettingsCv (4*c.M) (tube 1) (b'.par s) (b.par s)) :
    Ev (DiesC b' ∧ DiesE b' ∧ (b.Enhanced → DiesX b')) := by
  have sub : Wave.cyl (ball 1) 0 b.L ⊆ tube 1 := fun _ hx => hx.2
  have ck := unit_cylDomain.compact_cyl 0 b.L
  have hk : ((200 : ℕ) : ℕ∞) + 2 ≤ 4*c.M := size_200
  have p := h.base.piece
  have pc s := h.stage.mono fun st => st.piece s
  have sb (s) : Ev (BlockOK (4*c.M) (Wave.cyl (ball 1) 0 b.L) (b'.par s) (b'.g s)) := by
    evt [pc s, h.period] with pc hl
    rw [← hl]; exact pc.block
  have hg s := (hg s).jets.sub_low le_rfl sub
  have hp s := (hp s).mono le_rfl sub
  refine Ev.and ?_ (Ev.and ?_ (Ev.imp_iff.mpr fun he => ?_))
  · exact spectral h.period ((p .inner).c hk).valid h.base.c_stable
      (h.base.c_decay (by norm_num)) ((pc .inner).mono fun p => p.c hk)
      ((p .inner).block.c_cv hk ck (sb _) (hp _) (hg _))
  · exact spectral h.period ((p .outer).e hk).valid h.base.outer_stable
      (h.base.outer_decay (by norm_num) size_10) ((pc .outer).mono fun p => p.e hk)
      ((p .outer).block.e_cv hk ck (sb _) (hp _) (hg _))
  · exact spectral h.period ((p .inner).x hk).valid (h.base.x_stable (Ev.const_iff.mp he))
      (h.base.x_decay (by norm_num)) ((pc .inner).mono fun p => p.x hk)
      ((p .inner).block.x_cv hk ck (sb _) (hp _) (hg _))

/-! ## Exterior continuation -/

open Cyl.Collar

lemma Good.bound (h : b.Good c) (s : Side) (x : X 4) : b.H s x < 0.5 :=
  (h.stage.ref s).lt_half_univ x

def contender (b : Background) (p : Side → Settings) (m : Mark) (g v : TenF) : Background :=
  let f := sides g v
  ⟨⟨b.L, f, m, fun s => theHorizon s (tensor (f s))⟩, p⟩

namespace Good

variable {k : ℕ} {p : ℋ (Side → Settings)} {g : ℋ TenF} {m : ℋ Mark}
variable (hb : b.Good c) (r : b.Perturb k p g m)
include hb r

/-- The buffer solves the exterior equation: use the interior
equation and overlap correspondence. For correspondence we can wait
for temporality from openness, hence the last implication in
`Collar.Launch`. -/
lemma launch (two : 2 ≤ (k : ℕ∞)) {l : ℕ∞} (low : l ≤ k) :
    Ev (Launch l 0 b.L (p .outer) (b.H .outer) g) := by
  evt [r.move.setup, r.move.smooth, r.periodic, r.reg, r.solves] with hs hr hp hg solves
  refine ⟨hs.cap, hr _, hp, hg.lower low, ?_⟩
  intro t buf x hx
  have reg := hg.lower two
  have base s := (hr s).mono over_subset
  have eqn := hs.corresponds_over hb.stage.opt.pos hb.bound base le_top
    (fun y hy => reg y hy.2) (fun y hy => t y hy.2)
    (buffer_reg reg) buf (fun _ _ => rfl)
  have h := (eqn.F_zero hx).mpr (solves _ (cross_over hx).2)
  exact (hs.cap.F_over (hb.bound _) ((base _).ell.lower (by simp)) _ hx).symm.trans h

variable [c.EReady]

lemma exterior (field : b.Reg k) (settings : b.RegPar k)
    {j : ℕ} (hj : 300 ≤ j) (hjk : j + 40 ≤ k) (hk : k ≤ 2*c.r) :
    ∃ v : ℋ TenF, TubeCv j v (b.g .outer) ∧
      Ev (Finish j 0 b.L (p .outer) g v) := by
  let q := j + 10
  have hq : 300 ≤ q := by omega
  have hqk : ((q+30 : ℕ) : ℕ∞) ≤ (k : ℕ∞) := by enat_omega
  have cycle := hb.cycle_of_reg .outer ((field _).lower hqk) ((settings _).lower hqk)
  have dec (i : ℕ) (hi : 1 ≤ i) (hle : i ≤ q) :
      E5.Decay 1 0 b.L (b.par .outer) (b.g .outer) i := by
    rw [E5.Decay, zero_add]
    exact hb.outer_decay (lt_of_lt_of_le (by norm_num : (1 : ℝ)/2 < 1) (by exact_mod_cast hi))
      (by norm_cast; omega)
  have st : ((b.par .outer).eBlock (b.g .outer)).Stable q .supp (ball 1) 0 (0+b.L) := by
    have hv := (cycle.piece.e (l := ((q+28 : ℕ) : ℕ∞)) (by enat_omega)).valid
    apply hv.stable_of_stable (by omega) (by norm_cast; omega) (by norm_cast; omega)
      (dec _ (by omega) le_rfl) le_rfl (by norm_cast; omega)
    rw [zero_add]
    exact hb.outer_stable
  have ps := r.move.cvSettings settings .outer
  have two : 2 ≤ (k : ℕ∞) := by enat_omega
  obtain ⟨v, hc, he⟩ := weave (g := b.g) hq hb.stage.opt.good cycle st
    (dec _ (by omega) le_rfl) (dec _ (by omega) (by omega)) (fun _ _ => rfl)
    (ps.mono hqk (Subset.refl _)) (r.metric.mono hqk).jets
    (hb.bound _) (hb.launch r two hqk)
  rw [show q - 10 = j by omega] at hc he
  exact ⟨v, hc.tubeCv, he⟩

end Good

/-! ## Geometric persistence -/

variable [c.EReady]

/-- Transfer the optional center-cones condition and the required
escape and rates window, once station geometry has been transferred. -/
lemma Good.persist_extra (h : b.Good c)
    (hl : Ev (b'.L = b.L))
    (geo : Ev (StationGeo c.M c.α b'.L b'.G b'.H b'.mark))
    (cmp : ∀ s, MetCmp 2 (b'.G s) 0 (b.G s))
    (rates : Cv b'.v b.v)
    (mark : Cv (b'.mark.a 0) (b.mark.a 0)) :
    Ev (b'.Geometry c ∧ (b.Central → b'.Central)) := by
  have bs := h.stage.opt
  have bt := bs.biAttractor
  have bi := geo.mono fun h => h.toStationOpt.biAttractor
  have per : Ev (∃ L ∈ Ioc 0 b.L, ∀ s, Periodic (b'.G s) L) := by
    evt [hl, geo]
    exact ⟨_, ⟨geo.pos, hl.le⟩, geo.periodic⟩
  have cones : Ev (b.Central → b'.Central) := by
    rw [Ev.imp_iff]
    intro hc
    exact ((CenterCones.tube (Ev.const_iff.mp hc) bt).transfer
      le_rfl bi ⟨_, per⟩ cmp).mono fun h => h.center le_rfl
  have wf (s) := MetCmp.weak (cmp s) (bi.mono fun h => (h.good.of_le (by decide)).side s)
    ((bt.good.of_le (by decide)).side s)
  have fr (s) := MetCmp.freezes (cmp s) (bi.mono fun h => h.good.side s)
    ⟨_, per.mono fun ⟨L, lp, p⟩ => ⟨L, lp, p s⟩⟩ (bt.attractor s)
  have ray : Cv (Ray.dir (b'.mark.orbit.p 0)) (Ray.dir (b.mark.orbit.p 0)) := by
    change Cv (Ray.dir (Ray.dil _ _)) (Ray.dir (Ray.dil _ _))
    simp only [Ray.dir_dil (Real.exp_pos _)]
    exact (mark.post continuous_fst.continuousAt).post (Ray.dir_reg (bs.mark.ne _)).continuousAt
  obtain ⟨_, poles, _⟩ := bs.ns
  have esc := h.geometry.escape.transfer bt poles.north.sol poles.liftN bi
    (geo.mono fun h => h.ns.choose_spec.1.north.sol)
    (geo.mono fun h => h.ns.choose_spec.1.liftN)
    (fun _ => Corr.id) fr
    (Ev.all (fun _ => ⟨1, zero_lt_one, Corr.periodic_id _⟩))
    0 ray (wf _) (by simp only [neg_zero]; exact wf _) (.inl rfl)
  have window := rates.ev (Rates.window bs.rates.pos h.geometry.rates)
  evt [geo, cones, esc, window]
  exact ⟨⟨geo, esc, window⟩, cones⟩

end Persist

open Cyl.Collar

-- end internal

/-! ## Complete attachment -/

namespace Good

variable (h : b.Good c) [c.EReady]
include h

/-- Regular perturbation. Implant `Perturb` data — smooth reset
of settings, nearby interior solution, mark — in good backgrounds
by attaching an exterior solution; preserve enhancement. Allow for
some loss of regularity but retain 3/4 of the derivatives (rounded
down), with convergence. -/
public theorem attach {k : ℕ} (hk : 100 * c.M ≤ k) (hk' : k ≤ c.r/2)
    (hr : b.Reg k) (hp : b.RegPar k)
    {p : ℋ (Side → Settings)} {g : ℋ TenF} {w : ℋ Mark} (hm : b.Perturb k p g w) :
    ∃ b' : ℋ Background,
      Ev (b'.Good c ∧ b'.Post ∧ b'.L = b.L ∧ b'.par = p ∧ b'.g .inner = g ∧
        b'.mark = w ∧ b'.Reg ↑(3*k / 4 : ℕ) ∧ (b.Enhanced → b'.Enhanced)) ∧
      TubeCv ↑(3*k / 4 : ℕ) (b'.g .outer) (b.g .outer) := /-impl-/ by
  have := Source.Config.EReady.large (c := c)
  let j := 3*k / 4
  have down : (j : ℕ∞) ≤ k := by enat_omega
  have high : 4*c.M ≤ (j : ℕ∞) := by norm_cast; omega
  -- Nonlinear exterior solver
  obtain ⟨v, hc, ho⟩ := h.exterior hm hr hp (j := j) (by omega) (by omega) (by omega)
  let d : ℋ Background := b.contender p w g v
  refine ⟨d, ?_, hc⟩
  have good : Ev (Cyl.Good (4*c.M) d.G) := ho.mono fun f => f.good.of_le high
  have per : Ev (∀ s, Periodic (d.G s) d.L) := by
    evt [ho, hm.periodic] with f per
    exact fun | .inner => per_tensor per | .outer => per_tensor f.per
  have sol : Ev d.Solved := by
    evt [ho, hm.solves] with f sol
    exact fun | .inner => sol | .outer => f.solves
  have cv : ∀ s, TubeCv (4*c.M) (d.g s) (b.g s)
    | .inner => hm.metric.mono (high.trans down)
    | .outer => hc.mono high
  have cmp (i : ℕ∞) (hi : i ≤ 200) (s) : MetCmp i (d.G s) 0 (b.G s) :=
    ((cv s).mono (le_trans (le_trans hi (by decide)) size_200)).met
  -- Station geometry + extra geometry
  have both := h.geometry.geo.perturb
    (le_trans (by decide) Source.Config.EReady.large) c.α_pos (Source.Config.EReady.alpha_lt c)
    good per hm.mark hm.rates (cmp 11 (by decide))
  have extra := h.persist_extra (b' := d) (Ev.all rfl) both.1
    (cmp 2 (by decide)) hm.rates (hm.squad _ _ cv_const)
  have hor : HorNear b d := fun s => HorCmp.cv (both.2 s)
  -- Spectral stability before the final acceptance
  have near := h.near_move (b' := d) (Ev.all rfl)
    (both.1.mono fun g => g.toStationOpt) hm.move
  have sp := near.spectral_step cv fun s =>
    (hm.move.cvSettings hp s).mono (high.trans down) (Subset.refl _)
  have gd := near.accept (extra.mono fun h => h.1) sol
    (sp.mono fun h => h.1) (sp.mono fun h => h.2.1) hor
    ((cv .inner).mono bot_le) ((cv .outer).mono (le_trans (by decide) size_200))
  evt [extra, sp, gd, ho, hm.reg] with extra sp gd f reg
  have post : d.Post := by
    obtain ⟨_, lt, eq⟩ := f.collar
    intro x _ hx
    exact (congrArg unpack (eq x (lt.le.trans hx))).trans (tensor_pullTen _ _ _)
  have hi : d.Reg j := fun | .inner => reg.lower down | .outer => f.reg
  exact ⟨gd, post, rfl, rfl, rfl, rfl, hi,
    fun he => ⟨extra.2 he.central, sp.2.2 he⟩⟩

end Good
end Background

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
