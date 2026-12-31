module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.Parabolic.Junction
import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.ArrReg
import OAI.MathematicalPhysics.NewtonianGravity.Two.FromEscape
import OAI.MathematicalPhysics.NewtonianGravity.Triple.BasicProps
import OAI.MathematicalPhysics.NewtonianGravity.TriplePass
import OAI.MathematicalPhysics.NewtonianGravity.GeographicAnalytic
import OAI.MathematicalPhysics.NewtonianGravity.Three.Parabolic.ClockNC
import OAI.MathematicalPhysics.NewtonianGravity.Three.Parabolic.Layout
import OAI.MathematicalPhysics.NewtonianGravity.NC.At
import OAI.MathematicalPhysics.NewtonianGravity.CAt
import OAI.MathematicalPhysics.NewtonianGravity.Symp.Basic

/-!
# Anchoring a parabolic match and constructing the route

Bring the parabolic seam onto anchor cuts of the excursion engine
(one on each side, actually the same cut both times), using a fixed
continuation on each wing. This gives a sheet in the pair of anchor
cuts, transverse to the pair of continued plaques. And it is
a parametrized pointwise limit of excursion endpoints, via the legs lemma
and the invariant supplied in the single-wing argument.

Here we compare only at the reference parameters.

## Anchor on a parabolic seam — single wing

Choose one sufficiently late apocenter as anchor. This chooses
the starting dyadic scale (possibly different on the two wings).
Propagate the matching sheet to the anchor simply by a fixed
continuation atom from the root; the continuation must still be at
a late time on the parabolic escape, by composition of passages.

Supply also the limiting-data condition required by the
legs lemma. The invariant used there is being on that escape
at a (progressively) late time. Hence the required uniform radial
control follows immediately from the parabolic wave property on the
shore, and for each fixed input the angular record converges.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity

noncomputable section
open scoped OAI.MathematicalPhysics.NewtonianGravity.FastNormed
    OAI.MathematicalPhysics.NewtonianGravity.FastBox OAI.MathematicalPhysics.NewtonianGravity.FastCoord

namespace Three.Parabolic.Moor

open Two Final Triple Metric Filter Topology

variable {d : ℕ}

/-- Parameters at infinity (two phases and common limiting center). -/
abbrev ParamSea (d : ℕ) := Ports (Center d)

/-- Port label on the matching sheet. Throughout this file, `b` uses
the **wing** convention (false sending; true receiving). -/
def label (b : Bool) (s : ParamSea d) : Port d :=
  (s.2, 0, s.t (!b))

/-- Continuing along an atom (oriented from root cut to anchor cut). -/
structure Along (C S : EpochCut) (b : Bool) (a : Atom d) (x : Loc d) : Prop where
  legit : a.Legit
  src : (bif b then a.dst else a.src) = C
  dst : (bif b then a.src else a.dst) = S
  entry : Wing.entry b a x ∈ interior a.core
  reg : (Wing.along b a).Reg (epochPrim d) (epochPrim d) x

/-- Single wing input. -/
structure Bank (d : ℕ) where
  p : Param
  s : ParamSea d
  k : ℕ
  c : Cycle d
  C : EpochCut
  H : Harbor
  b : Bool
  root : ParamSea d → PC d
  fee : ParamSea d → Pair

namespace Bank
variable (D : Bank d)

def launch (s : ParamSea d) : Loc d := (D.p, D.root s)
def dir := Match.side D.b
def shore (s : ParamSea d) := Match.shore D.b D.H D.p (label D.b s)
def safe (s : ParamSea d) := Match.safe D.H D.p (label D.b s)
def reaches (s : ParamSea d) :=
  Match.Reaches D.C D.b D.H (D.launch s) (label D.b s) (D.fee s)

structure Valid : Prop where
  dim : d = 2 ∨ d = 3
  epoch : EpochCut.API d
  passage : PassageAPI d
  cycle : D.c.Ready D.k D.p D.s.2
  para : D.H.IsPara
  split : D.H.split = .B
  root : ContDiffAt ℝ 2 D.root D.s
  fee : ContinuousAt D.fee D.s
  reaches : ∀ᶠ s in 𝓝 D.s, D.reaches s

def good := Good (D.c.e.c D.p) D.s.2 D.c.δ (D.c.e.c D.p)
def loc (j : ℕ) := D.c.e.loc (!D.b) (dy j) D.p

/-- Single wing anchor and limiting-data condition. -/
structure SetOut (ρ tol : ℝ) (a : Atom d) (J : ℕ)
    (y : ParamSea d → Knot (Center d)) : Prop where
  along : Along D.C D.c.cut D.b a (D.launch D.s)
  eq : ∀ᶠ s in 𝓝 D.s, (Wing.along D.b a).eval (D.launch s) = D.loc J (y s)
  small : dy J < D.c.δ
  start : (y D.s).1 ∈ Set.Icc (1 / 8) 1
  good : D.good (y D.s)
  near : y D.s ∈ ball ((y D.s).1, D.s.2, 0) ρ
  smooth : ContDiffAt ℝ 2 y D.s
  seam : ∀ᶠ s in 𝓝 D.s, ∃ I,
    Seam D.c.e D.p D.s.2 D.c.δ tol (!D.b) J (y s) s.2 I

theorem direction (b) (t) : (Match.side b).time t = orient (!b) t := by
  cases b <;> rfl

theorem oadd (b) (t l) : orient b (t + l) = orient b t + orient b l := by
  cases b
  · exact neg_add _ _
  · rfl

theorem continuous_orient (b) : Continuous (orient b) := by
  cases b
  · exact continuous_neg
  · exact continuous_id

/-! ### Angular record at an anchor -/

open Geographic

theorem angle (hd : d = 2 ∨ d = 3) {j : ℝ} {z : Center d}
    (hz : ReducedOK j z) (θ : ℝ) {x : Rays d}
    (hx : x = reduced θ j z) (hl : LongitudeOK 0 x.1.1) :
    (fullInv 0 x).2 = z := by
  subst x
  rw [fullInv_snd hd (geoOK_reduced hd hz _) hl, readZ_reduced hd hz]

/-- Hop to an apocenter cut: readings at the realized ordinary point,
including center when longitude allows. -/
theorem observe {cut : EpochCut} {p : Param} {u : Port d}
    {z : RPt d} {f : Pair} (hd : d = 2 ∨ d = 3) (ep : EpochCut.API d)
    (hb : cut.split = .B)
    (ha : cut.At (packed p u))
    (hh : Hop p.mass (-1 / 2) z (cut.station (packed p u)) f) :
    ∃ y, Split.B.IsApo p.mass y ∧
      Pass p.mass (-1 / 2) z (Split.B.ord p.mass y) f.1 ∧
      outerRad y = u.2 ∧
      (LongitudeOK 0 (rays y).1.1 → (EpochCut.read 0 y).1 = u.1) := by
  have hm : p.mass.Pos := ha.param.2
  let v := EpochCut.vars (-1 / 2, packed p u)
  have hv : v.2.2.2 = u := pcRead_write hd u
  have g : cut.Good v := ha
  have r := ep.regular g
  have iso := (isRot_azimuth hd f.2).isOrth.norm_map

  rw [← hb]
  refine ⟨_, r.apo.map iso, ?_, ?_, ?_⟩
  · rw [← cut.split.mapR_ord hm iso]
    exact hh.pass
  · rw [outerRad_mapPt iso, r.outer, hv]
  · have ok : ReducedOK p.1 u.1 := by
      rw [← hv]
      exact fun _ => g.adm.area.trans_le (le_abs_self _)
    intro hl
    refine angle hd ok f.2 ?_ hl
    rw [rays_mapPt iso, r.rays, hv, reduced_azimuth hd f.2]
    rfl

def late (s : ParamSea d) :=
  apoFilter .B D.p.mass (-1 / 2) (D.shore s) D.dir

namespace Valid
variable {D} (h : D.Valid) {s : ParamSea d}
include h

theorem base : D.reaches D.s := h.reaches.self_of_nhds

theorem params : D.p.Valid := h.base.src.param

theorem center : D.safe D.s := h.base.dst

theorem esc (hs : D.safe s) :
    Escape .B D.p.mass (-1 / 2) (D.shore s) D.dir 0 (ray D.p s.2) := by
  rw [← h.split]
  exact h.para.escape hs D.dir

theorem area (hs : D.safe s) : |Center.area d s.2| < D.p.1 := by
  have := Harbor.area_pos hs h.params.1
  exact this

theorem red (hs : D.safe s) : ReducedOK D.p.1 s.2 :=
  fun _ => (h.area hs).trans_le (le_abs_self _)

theorem lon (hs : D.safe s) :
    ∀ᶠ y in D.late s, LongitudeOK 0 (rays y).1.1 :=
  (h.esc hs).apo_rays.fst_nhds.fst_nhds.eventually
    (longitudeOK_reduced h.dim (h.red hs) _).eventually

theorem tends (hs : D.safe s) :
    Tendsto (fun y => (EpochCut.read 0 y).1) (D.late s) (𝓝 s.2) := by
  have hl := longitudeOK_reduced h.dim (h.red hs) 0
  have a : AnalyticAt ℝ (fullInv 0) (ray D.p s.2) :=
    AnalyticAt.ngFullInv h.dim analyticAt_const analyticAt_id
      (geoOK_reduced h.dim (h.red hs) _) hl
  have e : (fullInv 0 (ray D.p s.2)).2 = s.2 :=
    angle h.dim (h.red hs) 0 rfl hl
  have t := a.continuousAt.snd.tendsto.comp (h.esc hs).apo_rays
  rw [e] at t
  exact t

end Valid

/-! ### Radial record at an anchor -/

/-- At apocenters sufficiently far along the escape. -/
def After (s : ParamSea d) (T : ℝ) (P : Pt d → Prop) : Prop :=
  ∀ t ≥ T, ∀ y, Split.B.IsApo D.p.mass y →
    Pass D.p.mass (-1 / 2) (D.shore s) (Split.B.ord D.p.mass y) (D.dir.time t) →
      P y

def speed (y : Pt d) :=
  orient (!D.b) (outerRad y).2 * √(outerRad y).1

def limit := √(2 * D.c.e.κ D.p)

def Radial (tol : ℝ) (x : Pair) :=
  |x.1 * x.2 ^ 2 / 2 - D.c.e.κ D.p| ≤ tol

theorem late_iff (s : ParamSea d) (P : Pt d → Prop) :
    (∀ᶠ y in D.late s, P y) ↔ ∃ T, D.After s T P := by
  rw [late, eventually_apoFilter, eventually_atTop]
  rfl

theorem odist (b) (x r v : ℝ) :
    dist (orient b x * r) v = |x * r - orient b v| := by
  rw [Real.dist_eq]
  cases b
  · change |-x * r - v| = |x * r - -v|
    rw [neg_mul, sub_neg_eq_add, ← neg_add', abs_neg]
  · rfl

namespace Valid
variable {D} (h : D.Valid)
include h

theorem speed_bound {ε : ℝ} (hp : 0 < ε) :
    ∃ T, ∀ᶠ s in 𝓝 D.s, D.After s T (fun y => dist (D.speed y) D.limit < ε) := by
  have u := h.para.uniform h.center D.dir
  rw [h.split] at u
  obtain ⟨T, hT⟩ := u 0 (ε / 2) (half_pos hp)
  have g (b : Bool) : Continuous (fun s : ParamSea d => (s.2, s.t b)) := by
    cases b
    · exact continuous_snd.prodMk continuous_fst.snd
    · exact continuous_snd.prodMk continuous_fst.fst
  refine ⟨T, ?_⟩
  filter_upwards [(g (!D.b)).continuousAt.eventually (eventually_map.mp hT)] with s hu
  intro t ht y hy he
  have hs := (hu t ht y hy he).2
  rw [dir, direction] at hs
  rw [speed, odist, limit, h.cycle.kappa]
  exact hs.trans_lt (half_lt_self hp)

theorem tends_speed :
    Tendsto D.speed (D.late D.s) (𝓝 D.limit) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hp
  obtain ⟨T, hT⟩ := h.speed_bound hp
  exact (D.late_iff _ _).mpr ⟨T, hT.self_of_nhds⟩

theorem radial {tol} (hp : 0 < tol) :
    ∃ T, ∀ᶠ s in 𝓝 D.s, D.After s T (fun y => D.Radial tol (outerRad y)) := by
  have v : ContinuousAt (fun x => x ^ 2 / 2) D.limit := by fun_prop
  obtain ⟨ε, he, g⟩ := Metric.continuousAt_iff.mp v tol hp
  obtain ⟨T, hT⟩ := h.speed_bound he
  refine ⟨T, ?_⟩
  filter_upwards [hT] with s hs
  intro t ht y hy ho
  have hx := g (hs t ht y hy ho)
  have hr : 0 ≤ (outerRad y).1 := norm_nonneg _
  have hk := h.cycle.ready.k_pos
  rw [speed, mul_pow, Real.sq_sqrt hr, orient_sq,
    limit, Real.sq_sqrt (mul_pos two_pos hk).le,
    mul_div_cancel_left₀ _ two_ne_zero, Real.dist_eq, mul_comm] at hx
  exact hx.le

end Valid

/-! ### Invariant: following the parabolic escape -/

/-- Visit to the anchor cut along the escape at oriented time > T. -/
def Visit (s : ParamSea d) (T : ℝ) (x : Loc d) :=
  D.c.cut.At x ∧ ∃ f,
    Hop D.p.mass (-1 / 2) (D.shore s) (D.c.cut.station x) f ∧
    T < orient (!D.b) f.1

def inv (s : ParamSea d) (T : ℝ) (n : ℕ) (u : Port d) :=
  D.Visit s (T + n * D.c.low) (packed D.p u)

namespace Valid
variable {D} (h : D.Valid) {s : ParamSea d} {T : ℝ}
include h

theorem visit {P : Pt d → Prop} (hP : D.After s T P)
    {u} (hu : D.Visit s T (packed D.p u)) :
    ∃ y, P y ∧ outerRad y = u.2 ∧
      (LongitudeOK 0 (rays y).1.1 → (EpochCut.read 0 y).1 = u.1) := by
  obtain ⟨ha, f, hh, hf⟩ := hu
  obtain ⟨y, hy, hpass, hrest⟩ := observe h.dim h.epoch h.cycle.split ha hh
  have he := hP _ hf.le y hy
  rw [dir, direction, orient_orient] at he
  exact ⟨y, he hpass, hrest⟩

omit h in
theorem weaken {x} (hx : D.Visit s T x) {S} (hS : S ≤ T) :
    D.Visit s S x := by
  obtain ⟨ha, f, hh, hf⟩ := hx
  exact ⟨ha, f, hh, hS.trans_lt hf⟩

/-- Along increasing step counts the invariant forces convergence of center. -/
theorem lim_inv (hs : D.safe s) (T) (η) (hp : 0 < η) :
    ∀ᶠ n in atTop, ∀ u : Port d, D.inv s T n u → dist u.1 s.2 < η := by
  obtain ⟨S, hS⟩ := (D.late_iff _ _).mp
    ((h.lon hs).and ((h.tends hs).eventually (ball_mem_nhds _ hp)))
  have t : Tendsto (fun n : ℕ => T + n * D.c.low) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const h.cycle.low)
  filter_upwards [t.eventually (eventually_ge_atTop S)] with n hn
  intro u hu
  obtain ⟨y, ⟨hl, he⟩, _, hr⟩ := h.visit hS (weaken hu hn)
  rw [← hr hl]
  exact he

theorem go {n} {u v : Port d} {t l}
    (hu : D.inv s T n u)
    (hor : OnOrbit D.c.cut D.c.cut (packed D.p u) (packed D.p v) t l)
    (ht : D.c.low ≤ orient (!D.b) t) : D.inv s T (n + 1) v := by
  obtain ⟨_, f, hf, hv⟩ := hu
  have hg := (h.passage.iff_hop hor.start hor.finish rfl).mp hor
  refine ⟨hor.finish, _, hf.trans hg h.params.2 h.dim, ?_⟩
  rw [Prod.fst_add, oadd, Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← add_assoc]
  exact add_lt_add_of_lt_of_le hv ht

theorem small : dist D.p D.p < D.c.δ :=
  (dist_self _).trans_lt h.cycle.pos

theorem seam (hs : D.safe s) {J} (he : dy J < D.c.δ)
    {tol} (hr : D.After s T (fun y => D.Radial tol (outerRad y)))
    {y} (hv : D.Visit s T (D.loc J y)) :
    Seam D.c.e D.p D.s.2 D.c.δ tol (!D.b) J y s.2 (D.inv s T) := by
  refine ⟨?_, ?_, ?_, h.lim_inv hs T⟩
  · rw [inv, Nat.cast_zero, zero_mul, add_zero]
    exact hv
  · intro j hj z hz _ n hu
    have q := h.cycle.physical (!D.b) h.small ⟨dy_pos j, (dy_antitone hj).trans_lt he⟩ hz
    exact h.go hu q.orbit q.time.1
  · intro n u hu
    have hp : T ≤ T + n * D.c.low :=
      le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) h.cycle.low.le)
    obtain ⟨w, hw, he', _⟩ := h.visit hr (weaken hu hp)
    rw [he'] at hw
    exact hw

/-! ### Choosing the anchor -/

/-- Select the starting dyadic index so the anchor reads as an initial knot:
for any sufficiently late apocenter one can put it in units so
its clock is between 1/8 and 1 and its radial energy is small. -/
theorem level {ρ} (hp : 0 < ρ) (n : ℕ) :
    ∀ᶠ x in D.late D.s, ∃ j ≥ n, ∃ y : Knot (Center d),
      D.good y ∧ y.1 ∈ Set.Icc (1 / 8) 1 ∧ y ∈ ball (y.1, D.s.2, 0) ρ ∧
      D.loc j y = packed D.p (EpochCut.read 0 x) := by
  let r := min ρ D.c.δ
  have hr : 0 < r := lt_min hp h.cycle.pos
  have u := eventually_exists_level (x := EpochCut.read 0) (b := !D.b)
    h.cycle.ready.k_pos h.cycle.ready.c_pos hr n
    ((h.esc h.center).outer_radius.mono_left apoFilter_le_tail) h.tends_speed
  filter_upwards [u, (h.tends h.center).eventually (ball_mem_nhds _ hr)] with x hx hz
  obtain ⟨j, hj, y, hreg, ht, he, hxy⟩ := hx
  rw [← hxy] at hz
  have hd : dist y (y.1, D.s.2, 0) < r := by
    rw [Prod.dist_eq]
    refine max_lt ((dist_self _).trans_lt hr) ?_
    rw [Prod.dist_eq]
    exact max_lt hz ((Real.dist_0_eq_abs _).trans_lt he)
  have hc := div_neg_of_neg_of_pos (critical_neg h.cycle.ready.c_pos)
    (by norm_num : (0 : ℝ) < 4)
  have hm : (y.1, D.s.2, 0) ∈ profile (D.c.e.c D.p) D.s.2 :=
    ⟨⟨ht.1, ht.2.trans (by norm_num)⟩, rfl, hc.le, le_rfl⟩
  rw [← hxy]
  exact ⟨j, hj, y, ⟨⟨_, hm, (lt_min_iff.mp hd).2⟩, hreg⟩, ht, (lt_min_iff.mp hd).1, rfl⟩

theorem anchor (T) {ρ} (hp : 0 < ρ) (n : ℕ) :
    ∃ j ≥ n, dy j < D.c.δ ∧ ∃ y : Knot (Center d),
      D.good y ∧ y.1 ∈ Set.Icc (1 / 8) 1 ∧ y ∈ ball (y.1, D.s.2, 0) ρ ∧
      D.Visit D.s T (D.loc j y) := by
  obtain ⟨m, hm⟩ := eventually_atTop.mp
    (tendsto_dy.eventually (eventually_lt_nhds h.cycle.pos))
  have e := h.esc h.center
  have r := e.apo_radius
  rw [zero_pow two_ne_zero, zero_div, sub_zero] at r
  obtain ⟨S, hS⟩ := (D.late_iff _ _).mp <|
    ((h.epoch.eventually_readable e (h.area h.center)).and
     (r.eventually (isOpen_Ioo.mem_nhds h.cycle.bracket))).and
      (h.level hp (max n m))
  obtain ⟨t, ht, x, ha, ho⟩ := e.exists_apo (max S (T + 1))
  obtain ⟨hst, htt⟩ := max_le_iff.mp ht
  obtain ⟨⟨hr, hb⟩, j, hj, y, hg, hs, hn, he⟩ := hS t hst x ha ho
  obtain ⟨hj, hjm⟩ := max_le_iff.mp hj
  have hd := hm j hjm

  refine ⟨j, hj, hd, y, hg, hs, hn, ?_⟩
  have hv : D.c.cut.At (D.loc j y) :=
    (h.cycle.physical (!D.b) h.small ⟨dy_pos j, hd⟩ hg).orbit.start
  rw [he] at hv ⊢
  have hf := h.epoch.read_facts_pass h.params hr ha ho
    (D.H.slice h.center D.dir).regJ_eq
  refine ⟨hv, _, hf.hop h.dim h.cycle.split ⟨hv, hb⟩ ho, ?_⟩
  dsimp only
  rw [dir, direction, orient_orient]
  exact (lt_add_one _).trans_le htt

end Valid

/-! ### Carrying the matching sheet to the anchor -/

theorem atom (p : PassageAPI d) (b) {C S} {x y : Loc d} {t l}
    (ho : OnOrbit C S x y t l) (ht : 0 < orient (!b) t) :
    ∃ a, Along C S b a x ∧ (Wing.along b a).eval x = y ∧
      ∃ f : Loc d → ℝ, ContinuousAt f x ∧ f x = t ∧
        ∀ᶠ z in 𝓝 x, ∃ l, OnOrbit C S z ((Wing.along b a).eval z) (f z) l := by
  cases b
  · obtain ⟨a, ha, rfl, rfl, hx, h⟩ := p.atom ho ht
    obtain ⟨e, r, _⟩ := h.self_of_nhds ho
    have hm := interior_subset hx
    have hr := ha.valid.2 x hm
    refine ⟨a, ⟨ha, rfl, rfl, hx, hr⟩, e, a.duration, hr.analytic_clock.continuousAt, r, ?_⟩
    exact (ha.physical x hm).mono fun _ h => ⟨_, h⟩
  · obtain ⟨a, ha, rfl, rfl, hy, h⟩ := p.atom (p.reverse ho) ht
    obtain ⟨e, r, _⟩ := h.self_of_nhds (p.reverse ho)
    change a.map.eval y = x at e
    subst x
    have eq := a.map.eval_inv_eval y
    have hm := interior_subset hy
    have hr := ha.valid.2 y hm
    have hv := hr.inv.analytic_eval.continuousAt.tendsto
    rw [eq] at hv
    refine ⟨a, ⟨ha, rfl, rfl, ?_, hr.inv⟩, eq, fun z => -a.duration (a.map⁻¹.eval z), ?_, ?_, ?_⟩
    · change a.map⁻¹.eval _ ∈ _
      rwa [eq]
    · dsimp only [ContinuousAt]
      rw [eq]
      exact (hr.analytic_clock.continuousAt.tendsto.comp hv).neg
    · change a.duration y = -t at r
      dsimp only
      rw [eq, r, neg_neg]
    · filter_upwards [hv.eventually (ha.physical y hm)] with z hz
      rw [Arr.eval_eval_inv] at hz
      exact ⟨_, p.reverse hz⟩

def endpoint (a : Atom d) : ParamSea d → Loc d :=
  (Wing.along D.b a).eval ∘ D.launch

namespace Valid

variable {D} (h : D.Valid)
include h

theorem launch : ContDiffAt ℝ 2 D.launch D.s :=
  contDiffAt_const.prodMk h.root

/-- Passage continuation to the anchor. Composing from shore (even
though we use passage continuation from the root) still gives a late visit. -/
theorem propagate {T} {x : Loc d} (hp : x.1 = D.p)
    (hv : D.Visit D.s (max T 0) x) :
    ∃ a, Along D.C D.c.cut D.b a (D.launch D.s) ∧ D.endpoint a D.s = x ∧
      ∀ᶠ s in 𝓝 D.s, D.Visit s T (D.endpoint a s) := by
  obtain ⟨hx, f, hf, ht⟩ := hv
  have g := h.base
  have ho : OnOrbit D.C D.c.cut (D.launch D.s) x (D.fee D.s + f).1 (D.fee D.s + f).2 :=
    (h.passage.iff_hop g.src hx hp).mpr (g.hop.trans hf h.params.2 h.dim)
  obtain ⟨a, ha, e, u, cu, eu, hu⟩ := atom h.passage D.b ho (by
    have v := g.strict
    rw [direction] at v
    rw [Prod.fst_add, oadd]
    exact add_pos v ((max_lt_iff.mp ht).2))
  refine ⟨a, ha, e, ?_⟩
  have cn : Tendsto (fun s => -(D.fee s).1 + u (D.launch s)) (𝓝 D.s) (𝓝 f.1) := by
    have q := h.fee.fst.tendsto.neg.add (cu.tendsto.comp h.launch.continuousAt)
    rwa [eu, Prod.fst_add, neg_add_cancel_left] at q
  have cp := (continuous_orient (!D.b)).continuousAt.tendsto.comp cn
  filter_upwards [cp.eventually (eventually_gt_nhds (max_lt_iff.mp ht).1),
    h.reaches, h.launch.continuousAt.eventually hu] with s ht hs hu
  obtain ⟨l, hl⟩ := hu
  have hh := (h.passage.iff_hop hl.start hl.finish hl.params).mp hl
  exact ⟨hl.finish, _, (hs.hop.symm h.params.2 h.dim).trans hh h.params.2 h.dim, ht⟩

/-- Anchor on one shore, with the seam condition. -/
theorem setOut {ρ tol} (hp : 0 < ρ) (ht : 0 < tol) (n : ℕ) :
    ∃ J ≥ n, ∃ a y, D.SetOut ρ tol a J y := by
  obtain ⟨T, hT⟩ := h.radial ht
  obtain ⟨j, hj, hd, x, hx, hs, hn, hv⟩ := h.anchor (max T 0) hp n
  obtain ⟨a, ha, e, hu⟩ := h.propagate rfl hv

  let y s := (D.c.e.load (!D.b) (dy j) (D.endpoint a s)).2
  have c := h.cycle.ready.chart h.dim hx.2 (!D.b) j
  change D.endpoint a D.s = D.c.e.chart (!D.b) (dy j) (D.p, x) at e
  have ce : ContDiffAt ℝ 2 (D.endpoint a) D.s :=
    ha.reg.analytic_eval.contDiffAt.comp _ h.launch
  have eq : ∀ᶠ s in 𝓝 D.s, D.endpoint a s = D.loc j (y s) := by
    have q := c.right_inv
    rw [← e] at q
    exact (ce.continuousAt.eventually q).mono fun _ h => h.symm
  have ye : y D.s = x := by
    dsimp only [y]
    rw [e, c.left_inv.self_of_nhds]

  refine ⟨j, hj, a, y, ha, eq, hd, by rwa [ye], by rwa [ye], by rwa [ye], ?_, ?_⟩
  · have q := c.read
    rw [← e] at q
    exact (q.analyticAt.contDiffAt.comp _ ce).snd
  · filter_upwards [eq, hT, h.reaches, hu] with s he hr hg hv
    rw [he] at hv
    exact ⟨_, h.seam hg.dst hd hr hv⟩

end Valid
end Bank
end Three.Parabolic.Moor

/-! ## A transport lemma -/

namespace Three.Parabolic

open Two Final Triple Filter Topology

namespace Moor

variable {d : ℕ}

open Module

/-- Transport transversality by readings. `a, b`: two sheets.
`u`: the seam equations; `v`: coordinates along the seam. -/
theorem transport
    {X Z Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    (hd : finrank ℝ (X × Z) = finrank ℝ Y)
    {a : X → Y} {b : Z → Y} {u v : Y → Z} {x : X} {z : Z}
    (he : a x = b z)
    (ha : DifferentiableAt ℝ a x)
    (hb : DifferentiableAt ℝ b z)
    (hu : DifferentiableAt ℝ u (b z))
    (hv : DifferentiableAt ℝ v (b z))
    (hr : Match.Regular (u ∘ a) x)
    (hz : u ∘ b =ᶠ[𝓝 z] fun _ => 0)
    (hi : v ∘ b =ᶠ[𝓝 z] id) :
    Match.Regular (fun w => a w.1 - b w.2) (x, z) := by
  have l : HasFDerivAt (a ∘ Prod.fst) _ (x, z) :=
    ha.hasFDerivAt.comp (f := Prod.fst) _ hasFDerivAt_fst
  have r : HasFDerivAt (b ∘ Prod.snd) _ (x, z) :=
    hb.hasFDerivAt.comp (f := Prod.snd) _ hasFDerivAt_snd
  change Match.Regular (a ∘ Prod.fst - b ∘ Prod.snd) (x, z)
  refine ⟨(l.sub r).differentiableAt, ?_⟩
  rw [(l.sub r).fderiv]
  refine Symp.isInvertible_of_injective ((injective_iff_map_eq_zero _).mpr ?_) hd
  rintro ⟨p, q⟩ h
  have eq : fderiv ℝ a x p = fderiv ℝ b z q := sub_eq_zero.mp h
  have g : fderiv ℝ (u ∘ b) z q = 0 := by
    rw [hz.fderiv_eq, fderiv_const_apply]
    rfl
  have hp : p = 0 := by
    have hu' : DifferentiableAt ℝ u (a x) := he.symm ▸ hu
    apply hr.2.injective
    rw [fderiv_comp _ hu' ha, map_zero, ContinuousLinearMap.comp_apply, he, eq]
    rw [fderiv_comp _ hu hb] at g
    exact g
  refine Prod.ext hp ?_
  have g : fderiv ℝ (v ∘ b) z q = 0 := by
    rw [fderiv_comp _ hv hb, ContinuousLinearMap.comp_apply, ← eq, hp, map_zero, map_zero]
  rw [hi.fderiv_eq, fderiv_id] at g
  exact g

theorem sizes (hd : d = 2 ∨ d = 3) :
    finrank ℝ (PC d × ParamSea d) = finrank ℝ (PC d × PC d) := by
  rw [finrank_prod (M' := PC d), finrank_prod, add_right_inj, (pcEquiv hd).toLinearEquiv.finrank_eq]
  exact (LinearEquiv.prodComm ℝ Pair (Center d)).finrank_eq

/-! ## The match at infinity -/

/-- A match with its branches and local sheet. -/
structure Pairing (d : ℕ) where
  P : Plant d
  H : Harbor
  A : Bool → Match.Branch d
  X : PC d
  s : ParamSea d
  root : Bool → ParamSea d → PC d

namespace Pairing
variable (D : Pairing d)

def tip (b : Bool) (z : PC d) :=
  (D.A b).tip (D.P.p, z)

def fee (b : Bool) (s : ParamSea d) :=
  (D.A b).fee (D.P.p, D.root b s)

def onRoot (b : Bool) (z : PC d) :=
  Match.plaque D.P b (pick b z)

/-- Seaming error after going from narrows to both ports. -/
def raised (z : PC d) : ParamSea d :=
  Match.seam (D.tip false (D.onRoot false z)) (D.tip true (D.onRoot true z))

structure Good : Prop where
  dim : d = 2 ∨ d = 3
  rootOK : Match.RootOK D.P
  order : Monotone D.P.p.mass
  para : D.H.IsPara
  split : D.H.split = .B
  branch (b) : (D.A b).OnPlaque D.P b D.H (pick b D.X)
  reg : Match.Regular D.raised D.X
  center (b) : D.root b D.s = D.onRoot b D.X
  lift (b) : D.tip b ∘ D.root b =ᶠ[𝓝 D.s] label b
  diff (b) : ContDiffAt ℝ 2 (D.root b) D.s
  spin : 0 < ‖(Geographic.stereo D.s.2).2‖

theorem exists_lift {P : Plant d} {b} {A : Match.Branch d} {H} {X}
    (hv : A.OnPlaque P b H X) {s : ParamSea d}
    (he : A.read P b X = label b s) :
    ∃ r : ParamSea d → PC d, r s = Match.plaque P b X ∧
      (fun z => A.tip (P.p, r z)) =ᶠ[𝓝 s] label b ∧ ContDiffAt ℝ 2 r s := by
  let x := Match.plaque P b X
  let f z := A.tip (P.p, z)
  have co : ContDiffAt ℝ 2 (fun z => (P.p, z)) x :=
    contDiffAt_const.prodMk contDiffAt_id
  have c : ContDiffAt ℝ 2 f x :=
    (hv.2.smooth.of_le (by decide)).comp (f := fun z => (P.p, z)) x co
  obtain ⟨g, gx, cg, hg, _⟩ := (ContDiffAt.cAt c (by decide)).exists_inverse (by decide) hv.2.jac.2
  change f x = _ at he
  rw [he] at gx cg hg
  have l : ContDiffAt ℝ 2 (label b) s := by
    cases b
    · exact contDiffAt_snd.prodMk (contDiffAt_const.prodMk contDiffAt_fst.fst)
    · exact contDiffAt_snd.prodMk (contDiffAt_const.prodMk contDiffAt_fst.snd)
  exact ⟨g ∘ label b, gx, l.continuousAt.eventually hg, cg.contDiffAt.comp _ l⟩

def recover (x y : Port d) : ParamSea d :=
  ((x.2.2, y.2.2), x.1)

theorem eq_labels {x y : Port d} (h : Match.seam x y = 0) :
    x = label false (recover x y) ∧ y = label true (recover x y) := by
  have e := congrArg Prod.fst h
  have s : y.1 = x.1 := sub_eq_zero.mp (congrArg Prod.snd h)
  have a := congrArg Prod.fst e
  have b := congrArg Prod.snd e
  exact ⟨Prod.ext rfl (Prod.ext a rfl), Prod.ext s (Prod.ext b rfl)⟩

/-- Take the match at the B wall and lift both phases and common center
back to data on the two root cuts. -/
theorem of_rich {P : Plant d} {K ε}
    (hd : d = 2 ∨ d = 3) (ho : Monotone P.p.mass) (h : Match.Rich P K ε) :
    ∃ D : Pairing d, D.P = P ∧ D.Good := by
  obtain ⟨H, a, c, x, y, q⟩ := h.para (show Split.B ≠ .C by decide) zero_lt_one
  let A (b : Bool) := bif b then c else a
  have v (b) : (A b).OnPlaque P b H (pick b (x, y)) := by
    cases b
    · exact q.send.valid
    · exact q.recv.valid
  let s := recover (a.read P false x) (c.read P true y)
  have e (b) : (A b).read P b (pick b (x, y)) = label b s := by
    cases b
    · exact (eq_labels q.eqn).1
    · exact (eq_labels q.eqn).2
  choose r rc rl rd using fun b => exists_lift (v b) (e b)
  exact ⟨⟨P, H, A, (x, y), s, r⟩, rfl, hd, h.source.rootOK, ho, q.port, q.split,
    v, q.fixed, rc, rl, rd, q.admissible.1⟩

def lift (b) (s : ParamSea d) := (D.P.p, D.root b s)

def bank (k : ℕ) (c : Cycle d) (b : Bool) : Bank d :=
  ⟨D.P.p, D.s, k, c, D.P.cut, D.H, b, D.root b, D.fee b⟩

namespace Good

variable {D} (h : D.Good)
include h

theorem valid (b) :
    (D.A b).Valid D.P.cut b D.H (D.lift b D.s) := by
  rw [Pairing.lift, h.center]
  exact (h.branch b).2

theorem continuous_lift (b) : ContinuousAt (D.lift b) D.s :=
  continuousAt_const.prodMk (h.diff b).continuousAt

theorem reaches (b) :
    ∀ᶠ s in 𝓝 D.s,
      Match.Reaches D.P.cut b D.H (D.lift b s) (label b s) (D.fee b s) := by
  filter_upwards [(h.continuous_lift b).eventually (h.valid b).reaches, h.lift b]
    with s hr he
  rw [← he]
  exact hr

theorem profile : Profile D.P.p D.s.2 := by
  have hr := (h.reaches false).self_of_nhds
  have hs : Match.safe D.H D.P.p (label false D.s) := hr.dst
  have p := h.rootOK.params
  have area := Harbor.area_pos hs p.1
  refine ⟨p, area, ?_, h.spin, h.order⟩
  have e := (h.para.escape hs .future).noncirc
  rw [h.split, zero_pow two_ne_zero, zero_div, sub_zero] at e
  exact e

theorem bank_valid (ep : EpochAPI) (pp : PassageSpec)
    {k} {c : Cycle d} (hc : c.Ready k D.P.p D.s.2) (b) :
    (D.bank k c b).Valid := by
  have u := (h.valid b).cost.continuousAt.tendsto.comp (h.continuous_lift b)
  exact ⟨h.dim, ep.atDim h.dim, pp h.dim, hc, h.para, h.split, h.diff b, u, h.reaches b⟩

end Good

/-! ## Transport to anchor cuts preserves transversality -/

variable (a : Bool → Atom d)

def carry (b : Bool) : Equiv.Perm (PC d) :=
  (Wing.along b (a b)).red D.P.p

def ep (b : Bool) (s : ParamSea d) :=
  D.carry a b (D.root b s)

def bothEp (s : ParamSea d) := (D.ep a false s, D.ep a true s)

def bothPlaque (x : PC d) := both fun b => D.carry a b (D.onRoot b x)

def back (b : Bool) (y : PC d) : Port d :=
  D.tip b ((D.carry a b).symm y)

def seam (y : PC d × PC d) :=
  Match.seam (D.back a false y.1) (D.back a true y.2)

def coords (y : PC d × PC d) :=
  recover (D.back a false y.1) (D.back a true y.2)

theorem undo (b) (x) : D.back a b (D.carry a b x) = D.tip b x :=
  congrArg _ ((D.carry a b).symm_apply_apply x)

theorem pull : D.seam a ∘ D.bothPlaque a = D.raised := by
  funext x
  simp only [Function.comp_apply, bothPlaque, both, seam, undo, raised]

theorem _root_.OAI.MathematicalPhysics.NewtonianGravity.DifferentiableAt.feedHere
    {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {x} {f : E → F} (hf : DifferentiableAt ℝ f x)
    {g : F → G} (hg : DifferentiableAt ℝ g (f x)) :
    DifferentiableAt ℝ (g ∘ f) x := hg.comp x hf

namespace Good

variable {D} (h : D.Good)
include h

theorem eq : D.bothPlaque a D.X = D.bothEp a D.s := by
  simp only [bothPlaque, both, bothEp, ep, h.center]

theorem project :
    ∀ᶠ s in 𝓝 D.s,
      D.seam a (D.bothEp a s) = 0 ∧ D.coords a (D.bothEp a s) = s := by
  filter_upwards [h.lift false, h.lift true] with s hf hg
  dsimp only [seam, bothEp, ep, coords]
  simp only [Function.comp_apply] at hf hg
  rw [undo, undo, hf, hg]
  exact ⟨Prod.ext rfl (sub_self s.2), rfl⟩

theorem diff_tip (b) : DifferentiableAt ℝ (D.tip b) (D.root b D.s) := by
  have g : DifferentiableAt ℝ (fun z => (D.P.p, z)) (D.root b D.s) :=
    (differentiableAt_const _).prodMk differentiableAt_id
  exact DifferentiableAt.feedHere g ((h.valid b).smooth.differentiableAt (by decide))

theorem diff_plaque (b) : DifferentiableAt ℝ (D.onRoot b) D.X := by
  have g : DifferentiableAt ℝ (fun x => (D.P.p, (0 : Rn d), pick b x)) D.X := by
    refine (differentiableAt_const _).prodMk ((differentiableAt_const _).prodMk ?_)
    cases b
    · exact differentiableAt_fst
    · exact differentiableAt_snd
  have q := DifferentiableAt.feedHere g ((h.rootOK.smooth b (h.branch b).1).differentiableAt (by decide))
  exact q.snd

/-- Regularity of the equation comparing (both) plaques and the sheet,
carried to anchor cuts. Follows directly from the regularity of the seaming
error in plaque narrows, by using branch readings back to infinity in
the transversality criterion `transport`. -/
theorem reg_at {cut} (hal : ∀ b, Along D.P.cut cut b (a b) (D.lift b D.s)) :
    Match.Regular (fun x => D.bothPlaque a x.1 - D.bothEp a x.2) (D.X, D.s) := by
  have f b : DifferentiableAt ℝ (D.carry a b) (D.root b D.s) :=
    (hal b).reg.analytic_red.differentiableAt
  have g b : DifferentiableAt ℝ (D.back a b) (D.ep a b D.s) := by
    have gi : DifferentiableAt ℝ (D.carry a b).symm (D.ep a b D.s) :=
      (hal b).reg.inv.analytic_red.differentiableAt
    refine DifferentiableAt.feedHere (g := D.tip b) gi ?_
    rw [ep, Equiv.symm_apply_apply]
    exact h.diff_tip b
  have e b := DifferentiableAt.feedHere ((h.diff b).differentiableAt (by decide)) (f b)
  have p (b) : DifferentiableAt ℝ (D.carry a b ∘ D.onRoot b) D.X := by
    refine DifferentiableAt.feedHere (h.diff_plaque b) ?_
    rw [← h.center]
    exact f b

  have q := h.project a
  have q₁ : DifferentiableAt ℝ (D.back a false ∘ Prod.fst) (D.bothEp a D.s) :=
    DifferentiableAt.feedHere differentiableAt_fst (g false)
  have q₂ : DifferentiableAt ℝ (D.back a true ∘ Prod.snd) (D.bothEp a D.s) :=
    DifferentiableAt.feedHere differentiableAt_snd (g true)

  refine transport (X := PC d) (Z := ParamSea d) (Y := PC d × PC d)
    (u := D.seam a) (v := D.coords a) (sizes h.dim) (h.eq a)
    ((p false).prodMk (p true)) ((e false).prodMk (e true)) ?_ ?_ ?_
    (q.mono fun _ h => h.1) (q.mono fun _ h => h.2)
  · exact (q₁.snd.fst.prodMk q₂.snd.fst).prodMk (q₂.fst.sub q₁.fst)
  · exact (q₁.snd.snd.prodMk q₂.snd.snd).prodMk q₁.fst
  · rw [pull]
    exact h.reg

end Good

end Pairing

/-! ## Excursions at our anchors -/

abbrev ShoreKnots (d : ℕ) := Bool → ParamSea d → Knot (Center d)

/-- Inputs to a tour: anchor clocks and limiting angular record. -/
def feed (y : ShoreKnots d) (s : ParamSea d) : ParamSea d :=
  (((y false s).1, (y true s).1), s.2)

theorem feed_time (y : ShoreKnots d) (s) (b) :
    (feed y s).t (!b) = (y b s).1 := by cases b <;> rfl

def flip {E : Type} (f : Bool → E) (b : Bool) := f (!b)

structure Packet (d : ℕ) where
  c : Cycle d
  ρ : ℝ
  tol : ℝ
  J : Bool → ℕ
  a : Bool → Atom d
  y : ShoreKnots d
  tours : ℕ → Tour Param (Center d)

namespace Pairing

variable (D : Pairing d) (F : Packet d)

def route : Route d :=
  ⟨D.P.p, feed F.y D.s, fun b => F.y (!b) D.s, flip F.J, F.c, F.tours⟩

def sheet : Sheet d :=
  ⟨D.s, feed F.y, D.ep F.a⟩

structure Ready (k : ℕ) : Prop where
  cycle : F.c.Ready k D.P.p D.s.2
  pos : 0 < F.ρ
  out (b) : (D.bank k F.c b).SetOut F.ρ F.tol (F.a b) (F.J b) (F.y b)
  exc : Excursions F.c.e D.P.p (feed F.y D.s) F.c.δ F.ρ F.tol (flip F.J) F.tours

variable {D F} {k : ℕ}

/-- Apply the legs principle with the step engine for this match. The
anchoring works for however large a starting level it requires. -/
theorem Good.packet (h : D.Good) (epoch : EpochAPI) (pp : PassageSpec)
    (cy : CycleTheorem) (ex : ExcursionPrinciple) (k : ℕ) :
    ∃ F, D.Ready F k := by
  obtain ⟨c, hc⟩ := cy h.dim k h.profile
  obtain ⟨ρ, hp, tol, ht, n, hn⟩ := ex _ _ _ hc.ready _ hc.pos
  have single b := (h.bank_valid epoch pp hc b).setOut hp ht n
  choose J hJ a y ho using single
  have hs : (feed y D.s).IsCenter := by
    intro b
    cases b
    · exact (ho true).start
    · exact (ho false).start
  obtain ⟨t, g⟩ := hn (flip J) (fun _ => hJ _) _ hs rfl
  exact ⟨⟨c, ρ, tol, J, a, y, t⟩, hc, hp, ho, g⟩

namespace Ready
variable (p : D.Ready F k)
include p

theorem along (b) : Along D.P.cut F.c.cut b (F.a b) (D.lift b D.s) :=
  (p.out b).along

theorem knots (b) : ContDiffAt ℝ 2 (F.y b) D.s :=
  (p.out b).smooth

theorem smooth : ContDiffAt ℝ 2 (feed F.y) D.s :=
  ((p.knots false).fst.prodMk (p.knots true).fst).prodMk contDiffAt_snd

/-- The excursion ends converge when parametrized by the anchor clocks
and the limiting center from the seam. -/
theorem conv (b) :
    ∀ᶠ s in 𝓝 D.s,
      Tendsto (fun K => (F.tours K).endpt (!b) (D.P.p, feed F.y s)) atTop (𝓝 (F.y b s)) := by
  have hb : F.y b D.s ∈ Metric.ball ((feed F.y D.s).t (!b), D.s.2, 0) F.ρ := by
    rw [feed_time]
    exact (p.out b).near
  have g := (p.knots b).continuousAt (Metric.isOpen_ball.mem_nhds hb)
  have u := p.smooth.continuousAt (Metric.ball_mem_nhds _ p.pos)
  filter_upwards [(p.out b).seam, g, u] with s h hs hu
  obtain ⟨I, hI⟩ := h
  refine p.exc.converges _ hu _ _ I ?_ (feed_time ..).symm hs
  rw [flip, Bool.not_not]
  exact hI

theorem route : (D.route F).Ready k := by
  refine ⟨p.cycle, fun b => (p.out (!b)).small, ⟨_, p.pos, _, p.exc⟩,
    fun b => (p.out (!b)).good, ?_⟩
  intro b
  have h := (p.conv (!b)).self_of_nhds
  rw [Bool.not_not] at h
  exact h

theorem convergence (h : D.Good) (b) :
    ∀ᶠ s in 𝓝 D.s,
      Tendsto (fun K => (D.route F).ep (!b) K (D.P.p, feed F.y s)) atTop
        (𝓝 (D.ep F.a b s)) := by
  have g : NC.NCAt (F.c.e.chart (!b) (dy (F.J b))) (D.P.p, F.y b D.s) :=
    (p.cycle.ready.chart h.dim (p.out b).good.2 (!b) (F.J b)).write
  have c : ContinuousAt (fun s => (D.P.p, F.y b s)) D.s :=
    continuousAt_const.prodMk (p.knots b).continuousAt
  filter_upwards [p.conv b, c.eventually g.eventually, (p.out b).eq] with s t hg e
  have v := hg.continuousAt.tendsto.comp (tendsto_const_nhds.prodMk_nhds t)
  change _ = F.c.e.chart (!b) (dy (F.J b)) (D.P.p, F.y b s) at e
  rw [← e] at v
  unfold Route.ep Route.ε Pairing.route
  simp only [flip, Bool.not_not]
  exact v.snd_nhds

theorem anchored (h : D.Good) (hp : D.P.p ∈ interior D.P.patch) {l u}
    (hl : ∀ b, l b ∈ Wing.choices D.P b)
    (hw : ∀ b, Wing.wide D.P (l b) (pick b u)) :
    Anchored k D.P l u F.a D.X (D.route F) (D.sheet F) := by
  refine ⟨(p.along false).dst, (p.along true).dst, ?_, p.route, rfl, p.smooth,
    ?_, h.reg_at F.a p.along, eventually_all.mpr (p.convergence h)⟩
  · intro b
    have e := p.along b
    refine ⟨⟨hl b, hp, (h.branch b).1, hw b⟩, e.legit, e.src, ?_⟩
    rw [Pairing.lift, h.center] at e
    exact e.entry
  · exact sub_eq_zero.mpr (h.eq F.a)

end Ready

end Pairing
end Moor

/-- Anchor theorem for the parabolic excursion. -/
public theorem anchor (epoch : EpochAPI) (pp : PassageSpec)
    (cy : CycleTheorem) (ex : ExcursionPrinciple) : AnchorTheorem := by
  intro d hd k P hp ho K ε hr l u hl hw
  obtain ⟨D, rfl, h⟩ := Moor.Pairing.of_rich hd ho hr
  obtain ⟨F, p⟩ := h.packet epoch pp cy ex k
  exact ⟨_, _, _, _, p.anchored h hp hl hw⟩

end Three.Parabolic

end

end OAI.MathematicalPhysics.NewtonianGravity
