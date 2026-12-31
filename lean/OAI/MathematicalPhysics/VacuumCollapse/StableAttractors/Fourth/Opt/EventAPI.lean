module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Macro
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Region.ThirdKitRulings
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Sweep.Sweep
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Event.Cross -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Front.OfficeAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Event.Chart -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthXBandLine -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.Exits -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondReadyAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CoreModel.SecondWideAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFoundrySpecs -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit.Descends -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConeLagLinear -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Infinitesimal -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonRegion -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowPack -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLog -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcJetError -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstSym -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice

-- internal

/-!
# Compact optical front construction

We provide apertures (small but of inverse-subpower width) for
short regular crossings, and for sweeps reaching through a nonfocal
piece of a ruling with a compact limit.

Both cases
use the looms of Engine and Chart. The short construction is in Cross;
here we do the sweep. An `Arc` of the sweep has a compact limiting
certificate with patches; we reduce to a single patch with limiting
nonfocal data (`Poster`), mount it on a loom (`Print`), and feed that
to Chart.
-/

-- begin internal

/-!
# Sweeps on arcs with a compact limit

Limit the arc to a portion of a through-ray with a certificate for aiming.
On a nonfocal patch, transport a screen in a Lagrangian in that limit.
We can realize that screen in the limit with our quadratic seeding
procedure. Thus through a whole patch (even padded a little), screen
immersion holds in the compact regime. This allows weaving.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt

set_option autoImplicit false

noncomputable section
namespace Event
open scoped Dominance Price VDom
open scoped Accelerate
open Front Gauge Ep Kit Ray Cyl Set Filter Topology

/-! ## Preparing a screen in the limit -/

/-- Screening through a nonfocal interval. -/
structure Screen (g : GField) (z : Phase 3) (a b : ℝ) (w : X 2 →L[ℝ] Phase 3) : Prop where
  momentum : z.2 ≠ 0
  contact (v) : z.2 ⬝ᵥ (w v).1 = 0
  perp (v) : (w v).2 ⬝ᵥ z.2 = 0
  isotropic (v v') : (w v).2 ⬝ᵥ (w v').1 = (w v').2 ⬝ᵥ (w v).1
  span (t) (ht : t ∈ Icc a b) (s : Flows g 0 a t z) (v) (hv : v ≠ 0) :
    (fderiv ℝ (Ray.flow g 0 a t) z (w v)).1 ≠ 0

lemma screen {g : GField} {z : ℝ → Phase 3} {a b : ℝ}
    (hz : (z a).2 ≠ 0) (h : Passage.ClearLag g z a b) :
    ∃ w, Screen g (z a) a b w := by
  obtain ⟨L, lag, rank⟩ := h
  -- Cut the Lagrangian with a momentum level constraint.
  let E := L ⊓ level (z a)
  let w : X 2 ≃ₗ[ℝ] E := LinearEquiv.ofFinrankEq _ _ (by simp [X, E, lag.level_dim hz])
  refine ⟨(E.subtype.comp w.toLinearMap).toContinuousLinearMap, hz,
    fun v => lag.contact _ (w v).property.1,
    fun v => (dotProduct_comm ..).trans (w v).property.2,
    fun v v' => sub_eq_zero.mp (lag.isotropic _ (w v).property.1 _ (w v').property.1), ?_⟩
  intro t ht s v hv eq
  -- By nonfocality the only vectors projecting to zero are radial.
  have h := (prop_iff s lag).mp (rank t ht) _ (w v).property.1 eq
  exact hv (w.map_eq_zero_iff.mp (Subtype.ext (axial_zero h (w v).property.2)))

/-! ## Taking limits of subdivision times -/

/-- Normalize a patch subdivision by repetitions at left endpoints. -/
lemma subdivide {P : ℝ → ℝ → Prop} {n : ℕ} {a b : ℝ}
    (left : ∀ a b, a ≤ b → P a b → P a a)
    (le : a ≤ b) (p : Passage.Patches P n a b) :
    ∃ t : ℕ → ℝ, Monotone t ∧ t 0 = a ∧ t (n+1) = b ∧
      ∀ i, i < n+1 → P (t i) (t (i+1)) := by
  induction n generalizing a with
  | zero =>
    exact ⟨fun i => Nat.casesOn i a (fun _ => b),
      monotone_nat_of_le_succ (by rintro (_ | _); exact le; exact le_rfl),
      rfl, rfl, by intro i hi; obtain rfl : i = 0 := Nat.lt_one_iff.mp hi; exact p⟩
  | succ n ih =>
    obtain ⟨c, hc, first, rest⟩ : ∃ c ∈ Icc a b, P a c ∧ Passage.Patches P n c b := by
      rcases p with one | many
      · exact ⟨a, ⟨le_rfl, le⟩, left a b le one, by cases n; exact one; exact .inl one⟩
      · exact many
    obtain ⟨t, m, e, f, h⟩ := ih hc.2 rest
    subst c
    exact ⟨fun i => Nat.casesOn i a t,
      monotone_nat_of_le_succ (by rintro (_ | _); exact hc.1; exact m (Nat.le_succ _)),
      rfl, f, by rintro (_ | _) i; exact first; exact h _ (Nat.lt_of_succ_lt_succ i)⟩

/-- Align such a subdivision with the arc in the sequence: just
use the same intermediate time differences (from the left), clipped. -/
lemma align {n : ℕ} {t : ℕ → ℝ} {s e A : ℋ ℝ}
    (m : Monotone t) (left : Cv (s - A) (t 0)) (right : Cv (e - A) (t (n+1)))
    (le : Ev (s ≤ e)) :
    ∃ u : ℋ (ℕ → ℝ), Ev (Monotone u ∧ u 0 = s ∧ u (n+1) = e) ∧
      ∀ i ≤ n+1, Cv (u i - A) (t i) := by
  refine ⟨fun i => if i ≤ n then min e (s + (t i - t 0)) else e, ?_, ?_⟩
  · evt [le] with h
    refine ⟨fun i j ij => ?_, by simp [h], by simp⟩
    dsimp only
    split_ifs
    · gcongr
      exact m ij
    · exact min_le_left _ _
    · omega
    · exact le_rfl
  · intro i hi
    rcases hi.eq_or_lt with rfl | lt
    · simpa
    simp only [ite_eq_left (Nat.le_of_lt_succ lt), ← min_sub_sub_right]
    have l : Cv (s + (t i - t 0) - A) (t i) := by
      simp only [add_sub_right_comm]
      simpa using left.add_const (t i - t 0)
    simpa [min_eq_right (m hi)] using right.min l

lemma cv_between {l u x : ℋ ℝ} {a b : ℝ}
    (m : Ev (x ∈ Icc l u)) (left : Cv l a) (right : Cv u b) :
    ∃ y ∈ Icc a b, Cv x y := by
  obtain ⟨y, cy⟩ := (show ordinary.Dom x 1 by
    vdom [left.dom, right.dom, m.mono fun i => And.intro i.1 i.2]).exists_cv
  exact ⟨y, ⟨le_of_tendsto_of_tendsto left cy (m.mono fun i => i.1),
    le_of_tendsto_of_tendsto cy right (m.mono fun i => i.2)⟩, cy⟩

lemma limits {l u p q : ℋ ℝ} {x y : ℝ}
    (left : Cv l x) (right : Cv u y)
    (m : Ev (l ≤ p ∧ p ≤ q ∧ q ≤ u)) :
    ∃ a b, Cv p a ∧ Cv q b ∧ a ≤ b ∧ x ≤ a ∧ b ≤ y := by
  have mp : Ev (p ∈ Icc l u) := m.mono fun t => ⟨t.1, t.2.1.trans t.2.2⟩
  have mq : Ev (q ∈ Icc l u) := m.mono fun t => ⟨t.1.trans t.2.1, t.2.2⟩
  obtain ⟨a, ha, ca⟩ := cv_between mp left right
  obtain ⟨b, hb, cb⟩ := cv_between mq left right
  exact ⟨a, b, ca, cb, le_of_tendsto_of_tendsto ca cb (m.mono fun i => i.2.1), ha.1, hb.2⟩

/-! ## Reduction to a patch -/

/-- Background for sweeps near regular pieces. -/
class Museum [Epoch] : Prop where
  descent : Descent
  openDoors : Openings
  flat : Cyl.Good 3 flatStation.wide
  wide : Ev (∀ s, EqOn (station.wide s) (station.G s) (tube 1))
  enters : Ev (∀ i : Kit.Lens, i.Ok → ∀ t ∈ (i.ruling .annulus).times,
    (i.ruling .annulus).pt t ∈ Region.annulus.safe → i.t ≤ t)

lemma station_short [Epoch] [cfg.Ready] {S : Station cfg} (h : S.Good) :
    Cyl.Good (↑(3 : ℕ)) S.G := by
  exact h.bg.geometry.geo.good.of_le (by
    have n : 10^20 ≤ cfg.M := Source.Config.Ready.large
    norm_cast
    omega)

lemma museum : Usually Museum := by
  have stations := flatStation_good.and (station_good.and xArc)
  refine (descent.and (openings.and (ready.and stations))).mono ?_
  rintro _ ⟨d, o, r, f, s, C, -, x⟩
  have g := f.bg.geometry.geo
  refine ⟨d, o, CoreModel.wide_good (station_short f) g.pos g.periodic,
    s.mono fun h =>
      CoreModel.wide_eq (station_short h) h.bg.geometry.geo.pos h.bg.geometry.geo.periodic,
    x.mono fun a i ok t m safe => ?_⟩
  by_contra! lt
  exact absurd (safe.2.1.trans ((a i ok).1.inlet _ m lt.le)) (by norm_num)

variable [Epoch]

/-- Hypotheses on the arc of interest, apart from one restriction
on the initial time in the interior. -/
structure Arc (R : Region) (i : ℋ Kit.Lens) (w : ℋ Ruling)
    (T : ℋ (X 4 → ℝ)) (s e δ : ℋ ℝ) : Prop where
  ok : Ev i.Ok
  rule : Ev (w = i.ruling R)
  order : Ev (s ≤ e)
  times : Ev (Icc s e ⊆ w.times)
  room : Bad.Room δ
  safe : Ev (Bad.tube w s e δ ⊆ R.safe)
  dial : Bad.Dial R w s e δ T

variable {R : Region} {i : ℋ Kit.Lens} {w : ℋ Ruling}
  {T : ℋ (X 4 → ℝ)} {s e δ : ℋ ℝ}

lemma Arc.sub (h : Arc R i w T s e δ) {a b r : ℋ ℝ}
    (sub : Ev (Icc a b ⊆ Icc s e)) (le : Ev (a ≤ b)) (less : Ev (r ≤ δ)) (room : Bad.Room r) :
    Arc R i w T a b r := by
  have t : Ev (Bad.tube w a b r ⊆ Bad.tube w s e δ) := by
    evt [sub, less]
    rintro x ⟨y, m, d⟩
    exact ⟨y, sub m, d.trans less⟩
  refine ⟨h.ok, h.rule, le, by evt [sub, h.times] with m f; exact m.trans f, room,
    by evt [t, h.safe] with m f; exact m.trans f, ?_⟩
  rcases h.dial with d | ⟨ne, tilt⟩
  · exact .inl d
  obtain ⟨c, p, f⟩ := tilt.forward
  refine .inr ⟨ne, ?_, ?_, ?_, c, p, ?_⟩
  · evt [tilt.smooth, t] with m t
    exact fun x d => m x (t d)
  · exact fun x h => tilt.low _ (by evt [t, h]; exact t h)
  · exact fun x h => tilt.high _ (by evt [t, h]; exact t h)
  · evt [sub, f]
    exact fun x d => f x (sub d)

abbrev gallery (R : Region) := flatStation.wide R.rulingSide
abbrev shift (R : Region) := echoTime R.rulingSide

/-- A single patch with a limiting screen. -/
structure Poster (R : Region) (i : ℋ Kit.Lens) (w : ℋ Ruling) (s e : ℋ ℝ)
    (n : ℋ ℤ) (z : Phase 3) (a b : ℝ) (wave : X 2 →L[ℝ] Phase 3) : Prop
    extends Screen (gallery R) z a b wave where
  left : Cv (s - shift R n) a
  right : Cv (e - shift R n) b
  pos : Cv (w.x s) z.1
  dir : Cv (w.dir s) (Ray.dir z).2
  bend : ordinary.Dom (i.t - mark n) 1
  ruling (t : ℋ ℝ) (v : ℝ) : Cv (t - shift R n) v → ordinary.Drift 2 w.pt t (fun _ => 1) 1

namespace Arc
variable [Museum] (h : Arc R i w T s e δ)
include h

/-- For a cleared point in the annulus, we must be past the
bend. Thus also on the inner leg the arc is uniformly compact in
recentered time (given the interior hypothesis). -/
lemma before (caseI : R = .interior → ∃ c : ℝ, Ev (i.t - c ≤ s))
    (eq : R.rulingSide = .inner) : ∃ c : ℝ, Ev (i.t - c ≤ s) := by
  cases R with
  | exterior => cases eq
  | interior => exact caseI rfl
  | annulus =>
    refine ⟨0, ?_⟩
    evt [h.rule, h.safe, h.room.1, h.times, h.order, h.ok, Museum.enters] with r f p d l o ent
    rw [r] at f d
    have m : s ∈ Icc s e := ⟨le_rfl, l⟩
    rw [sub_zero]
    exact ent i o s (d m) (f ⟨s, m, by simpa using p.le⟩)

open Passage
variable {n : ℋ ℤ} {k : Leg} {z : Phase 3} {stop : ℝ}

/-- Enclose both arc endpoints between times with good limits
(`limits`) and limit the arc into the through-ray certificate. -/
lemma limit_patches (caseI : R = .interior → ∃ c : ℝ, Ev (i.t - c ≤ s))
    (d : Lens.Descends i n k z stop) :
    ∃ a b, Cv (s - shift R n) a ∧ Cv (e - shift R n) b ∧ a ≤ b ∧
      (∀ t ∈ Icc a b, Cyl.Window flatStation.wide R.rulingSide k.t t z) ∧
      Patches (ClearLag (gallery R) (fun t => through flatStation.wide R.rulingSide k.t t z))
        (nStar + 1) a b := by
  obtain ⟨T', lt, aim⟩ := d.aim
  have se : Ev (s ∈ i.lineTimes R.rulingSide ∧ e ∈ i.lineTimes R.rulingSide) := by
    evt [h.rule, h.times, h.order] with eq f l
    rw [eq] at f
    exact ⟨f ⟨le_rfl, l⟩, f ⟨l, le_rfl⟩⟩
  unfold shift gallery
  cases eq : R.rulingSide with
  | inner =>
    obtain ⟨c, bound⟩ := h.before caseI eq
    rw [eq] at se
    obtain ⟨a, b, ca, cb, le, -, hi⟩ := limits (p := s - mark n) (q := e - mark n)
      (d.time.sub_const c) d.finish (by
        evt [bound, h.order, se] with f l p
        rw [sub_right_comm]
        exact ⟨tsub_le_tsub_right f _, tsub_le_tsub_right l _, tsub_le_tsub_right p.2 _⟩)
    exact ⟨a, b, ca, cb, le, fun t m => m.2.trans hi, aim.innerPatches _ _ le hi⟩
  | outer =>
    simp only [echoTime, sub_neg_eq_add]
    rw [eq] at se
    obtain ⟨a, b, ca, cb, le, lo, hi⟩ := limits (p := s + mark n) (q := e + mark n)
      d.entry d.stop (by
        evt [h.order, se] with l p
        exact ⟨add_le_add_left p.1.1 _, add_le_add_left l _, add_le_add_left p.2.2 _⟩)
    exact ⟨a, b, ca, cb, le, fun t m => lo.trans m.1, aim.outerPatches _ _ le lo (hi.trans lt.le)⟩

lemma poster (d : Lens.Descends i n k z stop)
    {a b : ℝ} (ca : Cv (s - shift R n) a) (cb : Cv (e - shift R n) b)
    (win : Cyl.Window flatStation.wide R.rulingSide k.t a z)
    (lag : ClearLag (gallery R) (fun t => through flatStation.wide R.rulingSide k.t t z) a b) :
    ∃ z' w', Poster R i w s e n z' a b w' := by
  have mom := (d.exits.good Museum.flat win).snd_ne
  obtain ⟨wave, sc⟩ := screen mom lag
  have f {t : ℋ ℝ} {v : ℝ} := Museum.descent.jet d.time d.z d.exits R.rulingSide (t := t) (t₀ := v)
  refine ⟨_, wave, sc, ca, cb, ?_, ?_, d.time.dom, ?_⟩
  · exact Cv.congr_ev (f ca).val.fst_nhds (by evt [h.rule] with eq; rw [eq]; rfl)
  · exact Cv.congr_ev ((f ca).val.post (dir_reg mom).continuousAt).snd_nhds
      (by evt [h.rule] with eq; rw [eq]; rfl)
  intro t v cv
  have put : ordinary.Drift 2 (fun r => (i.t, r, i.z)) t (fun _ => 1) 1 :=
    (Drift.const _).prodMk (Drift.id.prodMk (.const _))
  have path : ordinary.Drift 2 (i.line R.rulingSide) t (fun _ => 1) 1 :=
    (f cv).sym.drift.comp (f := fun r => (i.t, r, i.z)) put.fits_one
  suffices r : ordinary.Drift 2 (i.ruling R).pt t (fun _ => 1) 1 from
    r.congr (h.rule.mono fun e => by rw [e])
  exact (Drift.id.prodMk path.fst).clm (X.consEquiv 3).toContinuousLinearEquiv.toContinuousLinearMap

/-- Lift a limiting nonfocal subdivision back and reduce to one such patch. -/
lemma chain (caseI : R = .interior → ∃ c : ℝ, Ev (i.t - c ≤ s))
    (ps : List Rough.Probe) (N : ℕ)
    (mount : ∀ (s e : ℋ ℝ), Arc R i w T s e δ → ∀ n z a b wave,
      Poster R i w s e n z a b wave → Sweep.Single R w T s e ps N) :
    Sweep.Chain R w T s e ps N := by
  obtain ⟨n, k, z, stop, d⟩ := Museum.descent.lens h.ok
  obtain ⟨a, b, ca, cb, le, win, patches⟩ := h.limit_patches caseI d
  obtain ⟨t, mono, rfl, rfl, screen⟩ := subdivide
    (fun x y l ⟨L, e, m⟩ => ⟨L, e, fun t ht => m t ⟨ht.1, ht.2.trans l⟩⟩) le patches
  obtain ⟨u, order, cv⟩ := align mono ca cb h.order
  refine ⟨u, order, fun j hj => ?_⟩
  have sub : Arc R i w T (u j) (u (j+1)) δ := by
    refine h.sub ?_ (order.mono fun p => p.1 (Nat.le_succ _)) (.all le_rfl) h.room
    evt [order] with p
    rw [← p.2.1, ← p.2.2]
    exact Icc_subset_Icc (p.1 (Nat.zero_le _)) (p.1 hj)
  obtain ⟨z', wave, p⟩ := sub.poster d (cv j hj.le) (cv (j+1) hj)
    (win _ ⟨mono (Nat.zero_le _), mono hj.le⟩) (screen j hj)
  exact mount _ _ sub _ _ _ _ _ p

end Arc

/-! ## Mounting a patch -/

section
omit [Epoch]

/-- Cut back any room radius to a margin. -/
lemma room_cut (p : Bad.Room δ) : Margin (min δ 1) :=
  ⟨by dominance only [p.1, p.2], by dominance only [p.1]⟩

lemma choose_aperture {δ r : ℋ ℝ} (d : Margin δ) (m : Margin r) :
    ∃ ρ : ℋ ℝ, Margin ρ ∧
      ¬ ordinary.Dom (1 : ℋ ℝ) (Real.sqrt ρ) ∧
      ¬ ordinary.Dom δ (Real.sqrt ρ) ∧
      ¬ ordinary.Dom r (Real.sqrt ρ) := by
  have c : Cv (Real.log K.val)⁻¹ 0 := K.log_tendsto.inv_tendsto_atTop
  have p : Ev (0 < Real.log K.val) := .all (Real.log_pos K.one_lt)
  rw [cv_zero_iff] at c
  refine ⟨(min δ (min r 1) * (Real.log K.val)⁻¹)^2, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · dominance only [K.log_mag, d.1, d.2, m.1, m.2]
  all_goals dominance only [p, c, d.2, m.2]

lemma cv_dot {x y : ℋ (X 3)} {a b : X 3} (h : Cv x a) (k : Cv y b) :
    Cv (x ⬝ᵥ y) (a ⬝ᵥ b) :=
  Cv.post (f := fun z => z.1 ⬝ᵥ z.2) (h.prodMk_nhds k) (by fun_prop)

lemma cv_lower {x : ℋ ℝ} {r : ℝ} (h : Cv x r) (n : r ≠ 0) :
    ordinary.Dom (1 : ℋ ℝ) x := by
  by_contra lt
  exact n (tendsto_nhds_unique h (cv_zero_iff.mpr (by dominance only [lt])))

/-- Read a lower bound from convergence on columns. -/
lemma screen_bound (A : ℋ (X 2 →L[ℝ] X 3))
    (h : ∀ y : ℋ (X 2), ∀ y₀, Cv y y₀ → y₀ ≠ 0 → ∃ x, Cv (A y) x ∧ x ≠ 0)
    (v : ℋ (X 2)) : ordinary.Dom v ‖A v‖ := by
  by_cases vz : Ev (v = 0)
  · exact Dom.zero.congr (vz.mono fun h => h.symm)
  have vp : Ev (0 < ‖v‖) := (Ev.not_iff.mpr vz).mono fun h => norm_pos_iff.mpr h
  have norm : Ev (‖v‖⁻¹ • v ∈ Metric.sphere 0 1) := by
    evt [vp]
    simpa [Metric.mem_sphere, norm_smul] using inv_mul_cancel₀ vp.ne'
  obtain ⟨y₀, m, c⟩ := exists_cv_mem (isCompact_sphere _ _) norm
  obtain ⟨x, cx, nz⟩ := h _ y₀ c (by rintro rfl; simp at m)
  have r := cv_lower cx.norm (norm_ne_zero_iff.mpr nz)
  simp only [map_smul, norm_smul] at r
  dominance only [r, vp]

end

/-- Data for mounting a compressed patch in a permitted venue.
The wave and normal are taken from the limiting screen. -/
structure Print (l : ℋ Loom) (o : Office R .sweep) (v : ℋ Site)
    (i : ℋ Kit.Lens) (w : ℋ Ruling) (δ r : ℋ ℝ) (n : ℋ ℤ) (z : Phase 3)
    (a b : ℝ) (wave : X 2 →L[ℝ] Phase 3) : Prop
    extends Arc R i w l.clock l.s l.e δ, Poster R i w l.s l.e n z a b wave where
  valid : Valid o
  live : Regular.Live o i w δ r v
  margin : Margin r
  aperture : Margin l.ρ
  thin : ¬ ordinary.Dom (1 : ℋ ℝ) l.pad
  thin_δ : ¬ ordinary.Dom δ l.pad
  thin_m : ¬ ordinary.Dom r l.pad
  heights : Ev (l.lag = l.clock (w.pt l.s) ∧ l.span = l.clock (w.pt l.e) - l.lag)
  normal : Ev (l.b = z.2)
  screen : Ev (l.wave = wave)
  charge : Ev (l.μ = freq z / freq (v.ray 0 l.s))
  axis : Ev (l.axis = fun u => dil l.μ (v.ray u l.s))

variable {l : ℋ Loom} {o : Office R .sweep} {v : ℋ Site} {r : ℋ ℝ}
  {n : ℋ ℤ} {z : Phase 3} {a b : ℝ} {wave : X 2 →L[ℝ] Phase 3}

namespace Print
variable (p : Print l o v i w δ r n z a b wave)
include p

lemma short : Cv l.pad 0 := cv_zero_iff.mpr (by dominance only [p.thin])

lemma compact {t : ℋ ℝ} (ht : Ev (t ∈ l.J)) :
    ∃ u ∈ Icc a b, Cv (t - shift R n) u := by
  have ca : Cv (l.s - shift R n - l.pad) a := by simpa using p.left.sub p.short
  have cb : Cv (l.e - shift R n + l.pad) b := by simpa using p.right.add p.short
  apply cv_between _ ca cb
  evt [ht]
  exact ⟨by rw [sub_right_comm]; exact tsub_le_tsub_right ht.1 _,
    by rw [← add_sub_right_comm]; exact tsub_le_tsub_right ht.2 _⟩

lemma regular : Ev (l.J ⊆ Regular.times R w δ r) := by
  have le : Ev (l.pad ≤ r) := by dominance only [p.thin_m, p.margin.2]
  evt [p.order, p.times, p.safe, le] with se tm safe le
  intro t m
  obtain ⟨u, hu, d⟩ := Loom.clip se m
  exact ⟨u, tm hu, fun _ q => safe ⟨_, hu, q⟩, (Real.dist_eq ..).trans_le (d.trans le)⟩

lemma mild (u t : ℋ ℝ) (hu : Ev (Front.range u)) (ht : Ev (t ∈ l.J)) : MildAxis v ordinary u t := by
  refine (p.live.axis u t hu (by evt [p.regular, ht] with f ht; exact f ht)).2 ?_
  obtain ⟨s, -, cs⟩ := p.compact ht
  rintro rfl
  have h : ordinary.Dom (t - mark n) 1 := cs.dom
  simpa using h.sub p.bend

lemma start : Ev (l.s ∈ l.J) := p.order.mono fun m => (l.ends m).1

lemma gain :
    Ev (0 < l.μ) ∧ ordinary.Dom l.μ 1 ∧ ordinary.Dom (1 : ℋ ℝ) l.μ := by
  obtain ⟨b, lo, pos⟩ := mild_freq (p.mild 0 l.s Clamp.zero_range p.start)
  have pz := freq_pos.mpr p.momentum
  refine ⟨?_, ?_, ?_⟩ <;> dominance only [p.charge, b, lo, pos, pz]

lemma normal_cv : Cv l.b z.2 :=
  Cv.congr_ev tendsto_const_nhds (p.normal.mono fun h => h.symm)

lemma cross_ne : z.2 ⬝ᵥ z.2 ≠ 0 := dotProduct_self_eq_zero.not.mpr p.momentum

variable [Ladder]

omit p in
lemma close_cv {x y : ℋ (X 3)} {r : X 3} (d : K.g.Dom (x-y) shutter) (c : Cv y r) :
    Cv x r := by
  have a : Cv (x-y) 0 := cv_zero_iff.mpr (fun h => shutter_tiny (Gives.std h |>.trans d.norm))
  simpa using a.add c

/-- Matching frequency means the central seed converges to the
prescribed phase. -/
lemma converges : Cv (l.axis 0) z := by
  obtain ⟨x, m⟩ := p.live.track 0 l.s Clamp.zero_range
    (by evt [p.regular, p.start] with f s; exact f s)
  have mom : Cv (freq z • (Ray.dir (v.ray 0 l.s)).2) z.2 := by
    rw [show z.2 = freq z • (Ray.dir z).2 from congrArg Prod.snd (dil_dir z).symm]
    exact (close_cv m p.dir).const_smul _
  refine Cv.congr_ev ((close_cv x p.pos).prodMk_nhds mom) ?_
  evt [p.axis, p.charge] with h c
  rw [h, c]
  simp [Ray.dir, dil, smul_smul, div_eq_mul_inv]

lemma cross_cv : Cv ((l.axis 0).2 ⬝ᵥ l.b) (z.2 ⬝ᵥ z.2) :=
  cv_dot p.converges.snd_nhds p.normal_cv

/-- Now we have an active loom; we'll get the loft once we show immersion. -/
lemma stretch : Stretch l o i w δ r v := by
  obtain ⟨pos, up, lo⟩ := p.gain
  have dur : Cv (l.e - l.s) (b - a) := by simpa using p.right.sub p.left
  have pitch : Cv (freq (l.axis 0)) (freq z) :=
    Cv.post p.converges.snd_nhds continuous_len.continuousAt
  exact {
    order := p.order
    compact := dur.dom
    room := p.aperture
    thin := p.thin
    weaken := Gives.std
    charge := lo
    positive := pos
    mu := up
    b := p.normal_cv.dom
    wave := (Dom.const wave).congr (p.screen.mono fun e => e.symm)
    isotropic := by evt [p.screen] with e; rw [e]; exact p.isotropic
    perp := by evt [p.screen, p.normal] with e f; rw [e, f]; exact p.perp
    tune := ⟨pitch.dom, cv_lower pitch (freq_pos.mpr p.momentum).ne'⟩
    transverse := cv_lower p.cross_cv p.cross_ne
    plain := .inr rfl
    valid := p.valid
    live := p.live
    margin := p.margin
    thin_m := p.thin_m
    times := p.regular
    axis := p.axis
    mild := p.mild
    short := .inl rfl
    dial := p.dial
    room_δ := p.room.1
    thin_δ := p.thin_δ
    ruling := fun t ht => by obtain ⟨u, -, c⟩ := p.compact ht; exact p.ruling t u c
    heights := p.heights }

/-! ### Immersion by compact convergence -/

/-- Seed columns at the center converge to prescribed screen columns.
The position correction tends to zero by contact. -/
lemma seed_cv {y : ℋ (X 2)} {y₀ : X 2} (c : Cv y y₀) :
    Cv (l.bend (l.axis 0).2 y) (wave y₀) := by
  unfold Loom.bend
  have col : Cv (l.wave y) (wave y₀) :=
    (c.post wave.continuous.continuousAt).congr_ev (by evt [p.screen] with e; rw [e])
  have d : Cv (((l.axis 0).2 ⬝ᵥ (l.wave y).1) / ((l.axis 0).2 ⬝ᵥ l.b)) 0 := by
    simpa [p.contact] using! (cv_dot p.converges.snd_nhds col.fst_nhds).div p.cross_cv p.cross_ne
  simpa [Prod.mk_zero_zero] using
    col.sub ((d.smul p.normal_cv).prodMk_nhds (tendsto_const_nhds (x := (0 : X 3))))

variable [Engine]

/-- Over the entire trip, flows exist and we remain in the interior
where we can compare metrics. -/
lemma segment {t : ℋ ℝ} (ht : Ev (t ∈ l.J)) :
    Ev (Ray.Segment (host R) l.s t (l.axis 0) (interior (tube 1))) := by
  have pass := p.stretch.pass
  have c : Ev (Flows (host R) 0 l.s t (l.axis 0)) := by
    simpa only [Loom.seed_center, slot_put] using (pass.trip (pass.center ht)).flows
  have m : Ev (∀ u ∈ uIcc l.s t, event u (flow R l.s u (l.axis 0)) ∈ interior (tube 1)) := by
    refine evOn fun u hu => ?_
    have h : Ev (u ∈ l.J) := by
      evt [p.start, ht, hu] with hs ht hu
      exact ordConnected_Icc.uIcc_subset hs ht hu
    obtain ⟨_, _, pos, halo⟩ := (pass.venue.permit _ (pass.visits _ (pass.center h))).stencil
    have vm := (halo _ (pos.mono fun h => (dist_self _).trans_le h.le) (l.pre R (put 0 u 0))
      (by apply Scale.Negl.congr .zero; evt []; rw [pass.plain.place]; simp)).1
    simpa only [Loom.pre, Loom.ray, Loom.seed_center, slot_put] using vm
  exact (c.and m).mono fun h => ⟨h.1, h.2⟩

end Print

variable [Ladder] [Engine] [Museum]

open ER

/-- After recentering, metric jet convergence on the interior of
the unit cylinder. -/
lemma metric_cv {x : ℋ (X 4)} {y : X 4}
    (cx : Cv (x - X.cons (shift R n) 0) y) (m : Ev (x ∈ interior (tube 1))) :
    CvJet 2 (host R) x (gallery R) y := by
  have model : CvJet 2 (station.wide R.rulingSide) x (gallery R) y :=
    (Museum.descent.metric _ cx).lower (by decide)
  have base : CvJet 2 (station.G R.rulingSide) x (gallery R) y := by
    refine model.congr ?_ .rfl
    evt [m, Museum.wide] with m w
    exact (w _).symm.eventuallyEq_of_mem (mem_interior_iff_mem_nhds.mp m)
  have k : (2 : ℕ∞) ≤ Ep.Fill.temperOrder := by
    norm_cast; unfold Ep.Fill.temperOrder; price only
  have est : Ep.H.g.Sym 2 (host R - station.G R.rulingSide) x (fun _ => 1)
      (1 * Ep.H.val ^ (-0.03 : ℝ)) :=
    (((temper R).match_host x (m.mono fun h => interior_subset h)).clm unpackCLM).lower k
  exact base.perturb_scale est (by dominance only)

namespace Print
variable (p : Print l o v i w δ r n z a b wave)
include p

lemma flow_cv {t : ℋ ℝ} {u : ℝ} (ht : Ev (t ∈ l.J)) (c : Cv (t - shift R n) u) :
    Flows (gallery R) 0 a u z ∧
    CvJet 1 (fun q => flow R q.1 q.2.1 q.2.2) (l.s, t, l.axis 0)
      (fun q => Ray.flow (gallery R) 0 q.1 q.2.1 q.2.2) (a, u, z) := by
  have g : GoodSide 2 R.rulingSide (gallery R) := (Museum.flat.side _).of_le (by decide)
  obtain ⟨seg, jet, -⟩ := segment_region (k := 1) (interior (tube 1))
    (.all (by intro; exact interior_subset)) (fun cx m => metric_cv (R := R) (n := n) cx m) g
    p.left c p.converges p.momentum (p.segment ht)
  exact ⟨seg.flows, jet⟩

/-- Screen immersion throughout the padded interval. Flow derivatives
on the seed columns converge to columns with independent positions. -/
lemma clear : Clear ordinary R l := by
  have fire := p.stretch.pass.toHearth
  refine ⟨fire, fun t ht y =>
    Dom.trans (screen_bound ((X.tailL _).comp (l.spanAt R (put 0 t 0))) ?_ y)
      (Dom.self_norm.clm (X.tailL _)).norm⟩
  intro y y₀ cy ne
  obtain ⟨u, iu, c⟩ := p.compact ht
  obtain ⟨flows, jet⟩ := p.flow_cv ht c
  have col := ((jet.fderiv_cv le_rfl).clm_apply ((cv_const (a := 0)).prodMk_nhds
    ((cv_const (a := 0)).prodMk_nhds (p.seed_cv cy)))).fst_nhds
  rw [flows.fderiv_all, zero_smul, zero_smul, zero_add, sub_zero] at col
  refine ⟨_, Cv.congr_ev col ?_, p.span _ iu flows y₀ ne⟩
  evt [fire.screen_flow t ht y, p.segment ht] with e f
  change _ = X.tail (l.spanAt R (put 0 t 0) y)
  rw [f.flows.fderiv_all, zero_smul, zero_smul, zero_add, sub_zero, e, X.tail_cons]

end Print

/-! ### Conclusion -/

/-- Mount a patch: we now just have to pick up the office, choose
the aperture, and read off the result. -/
lemma mount (h : Arc R i w T s e δ) (p : Poster R i w s e n z a b wave)
    (ps : List Rough.Probe) (N : ℕ) : Sweep.Single R w T s e ps N := by
  let d : ℋ ℝ := min δ 1
  have md := room_cut h.room
  have arc : Arc R i w T s e d := h.sub (.all id) h.order (.all (min_le_left ..))
    ⟨md.2, md.1.2⟩
  obtain ⟨o, valid, _, line, _, sites⟩ := Museum.openDoors.regular R .sweep (.inr rfl)
  obtain ⟨_, r, m, use⟩ := sites d md
  obtain ⟨ρ, aperture, thin, thinD, thinR⟩ := choose_aperture md m
  let gain : ℋ ℝ := freq z / freq ((line i).ray 0 s)
  let l : ℋ Loom := {
    s := s
    e := e
    ρ := ρ
    axis := fun u => dil gain ((line i).ray u s)
    μ := gain
    b := z.2
    wave := wave
    clock := T
    lag := T (w.pt s)
    span := T (w.pt e) - T (w.pt s) }
  have frame : Print l o (line i) i w d r n z a b wave :=
    ⟨arc, p, valid, use i w h.ok h.rule, m, aperture, thin, thinD, thinR,
      .all ⟨rfl, rfl⟩, .all rfl, .all rfl, .all rfl, .all rfl⟩
  exact frame.stretch.single frame.clear ps N

end Event
end

-- end internal

public section
noncomputable section
set_option autoImplicit false

open Set Rough Bad

/-- Macro crossings of a ruling and dummy crossings. -/
theorem good_builders :
    Usually (∀ R : Region, ∃ b, Builders.Good R R.rulings b) := /-impl-/
  Event.crossings

/-- A sweep arc close to the bend or in an outer region.
Here we use the nonfocal decomposition. -/
theorem sweep_compact :
    Usually (∀ (R : Region) (i : ℋ Kit.Lens) (l : ℋ Ruling)
      (T : ℋ (X 4 → ℝ)) (s e δ : ℋ ℝ) (ps : List Probe) (N : ℕ),
      Ev i.Ok → Ev (l = i.ruling R) →
      Ev (s ≤ e) → Ev (Icc s e ⊆ l.times) →
      Bad.Room δ → Ev (tube l s e δ ⊆ R.safe) → Dial R l s e δ T →
      (R = .interior → ∃ c : ℝ, Ev (i.t - c ≤ s)) →
      Sweep.Chain R l T s e ps N) := /-impl-/ by
  refine (ladder.and (Event.engine.and Event.museum)).mono ?_
  rintro _ ⟨lad, eng, m⟩ R i w T s e δ ps N ok rule se tm d safe dial compact
  have h : Event.Arc R i w T s e δ := ⟨ok, rule, se, tm, d, safe, dial⟩
  exact h.chain compact ps N (fun _ _ a _ _ _ _ _ p => Event.mount a p ps N)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt
