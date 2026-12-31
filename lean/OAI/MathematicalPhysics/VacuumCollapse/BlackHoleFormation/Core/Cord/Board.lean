module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Cord.Persistence
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.HorizonBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WorldFlashAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.EdgeAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.HorizonSolverEdge
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Lite
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX

/-!
# Persistence via lifted sheets and local kicks
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Cord

set_option autoImplicit false
noncomputable section

open SmoothBranching SmoothBranching.Ultra.Extensions

open Set Filter SmoothBranching.Geometry SmoothBranching.Graph SmoothBranching.Bichar SmoothBranching.World
open scoped Topology ContDiff Matrix.Norms.Elementwise

/-!
## All windows and intrinsic orientation

Pass from epoch windows to all windows. Then get a candidate sheet
from the inherited strict high comparison solver. By tracking, the
sheet stays strictly inside the shell and positively facing. The
remaining obligation for intrinsic identification is finite past.
-/

section
open SmoothBranching.Extensions

open SmoothBranching.Ultra

variable {k : ℕ} {g₀ : Met} {h₀ : Sheet}
variable {g : Hy Met} {guide : Hy Sheet} {τ : Hy ℝ}

section All

variable [Lor.PathTheory] [Sheet.RayAPI]

lemma slide_edge (e : h₀.Edge g₀ rim stop) (a : ℝ) :
    (h₀.shift a).Edge (shift a g₀) rim stop where
  toValid := e.toValid.shift a
  bounds s x := e.bounds (s+a) x
  face s x := e.face (s+a) x
  finite y hy := by
    rw [Sheet.shift_gap] at hy
    obtain ⟨T, bound⟩ := e.finite _ hy
    refine ⟨T - a, fun x c => sub_le_iff_le_add.mpr ?_⟩
    have z := bound _ (Travel.shift_iff.mp c)
    rwa [Pi.add_apply, tx_zero] at z

lemma Station.slide (s : Station k g₀ h₀) (a : ℝ) :
    Station k (shift a g₀) (h₀.shift a) :=
  ⟨s.nice.slide a, slide_edge s.edge a, s.period.imp fun _ h => h.shift a,
    s.strict.shift s.edge.toValid.raw a⟩

lemma Frame.slide (f : Frame k g τ g₀ h₀) {a : Hy ℝ} {a₀ : ℝ} (ha : Near (𝓝 a₀) a) :
    Frame k g (a+τ) (shift a₀ g₀) (h₀.shift a₀) where
  station := f.station.slide a₀
  tends p _ := by
    simpa only [shift_shift] using (tends_shift f.tends ha.tendsto p trivial)

lemma all_windows {P : ℝ} (hp : 0 < P)
    (epoch : ∀ n : Hy ℤ, ∃ g₀ h₀,
      Frame k g (n*P) g₀ h₀ ∧ Sheet.Locates guide (n*P) h₀) (τ : Hy ℝ) :
    ∃ g₀ h₀, Frame k g τ g₀ h₀ ∧ Sheet.Locates guide τ h₀ := by
  obtain ⟨n, _, _, ha, rfl⟩ := split_time hp @τ
  obtain ⟨_, _, f, loc⟩ := epoch n
  exact ⟨_, _, f.slide ha, loc.shift ha⟩

end All

lemma Frame.model (f : Frame k g τ g₀ h₀) (safe : Ev (Nice (k+3) g))
    (loc : Sheet.Locates guide τ h₀) :
    Sheet.Model k True g Corr.unit guide τ g₀ h₀ univ where
  valid := f.station.edge.toValid
  inside := fun _ _ _ => trivial
  periodic := f.station.period
  locates := loc
  regular _ _ := by
    filter_upwards [tendsto_fst.eventually safe] with z hz
    let : UIdx := z.1
    exact ⟨(hz.slide τ).high.contDiffAt, Corr.regular_unit _ _⟩
  higher _ := ⟨f.tends, Ev.of_forall fun {_} => rfl⟩
  weak := by
    have t := TendsCOn.of_le f.tends (show 2 ≤ _ by norm_cast; omega)
    have bl := baseLimit_of_sliced isOpen_univ t
      (fun p _ => f.station.nice.sliced p)
      (fun _ _ => (tendsto_fst.eventually safe).mono fun _ h => h.sliced _)
    exact (plus_of_tends bl t).toWeak

lemma inside {h : Hy Sheet} (hv : Ev (h.Valid g))
    (window : ∀ τ : Hy ℝ, ∃ g₀ h₀,
      Frame k g τ g₀ h₀ ∧ Sheet.Tracks k h τ h₀) :
    Ev (h.InShell rim stop) := by
  suffices Ev (∀ t x, h.r t x ∈ Ioo rim stop ∧ 0 < h.facing t x) from
    this.mono fun z => ⟨fun t x => (z t x).1, fun t x => (z t x).2⟩
  refine ev_forall.mpr fun τ => ev_forall.mpr fun x => ?_
  obtain ⟨_, h₀, f, tr⟩ := window τ
  obtain ⟨x₀, hx₀, hx⟩ := (isCompact_rad_eq 1).exists_near (x := angle x)
    (Ev.of_forall fun {_} => rad_angle _)
  have near : Near (𝓝 (h₀.state (0, x₀))) (h.state (τ, x)) :=
    (tr.near hx₀ (s := 0) tendsto_const_nhds hx).congr
      (hv.mono fun v => by rw [zero_add]; exact v.canonical _ _)
  have face : Near (𝓝 (h₀.facing 0 x₀)) (h.facing τ x) := by
    unfold Sheet.facing
    rw [angle_eq hx₀]
    exact near.snd.tendsto.dotProduct hx.tendsto
  exact ev_and.mpr
    ⟨near.fst.mem (isOpen_Ioo.mem_nhds (f.station.edge.bounds ..)),
      face.ev_pos (f.station.edge.face ..)⟩

lemma locate [Lor.PathTheory] [Sheet.RayAPI] [Sheet.QuotientAPI] {P : ℝ}
    (hk : 2 ≤ k) (safe : Ev (Nice (k+3) g)) (hp : 0 < P)
    (epoch : ∀ n : Hy ℤ, ∃ g₀ h₀,
      Frame k g (n*P) g₀ h₀ ∧ Sheet.Locates guide (n*P) h₀) :
    ∃ h : Hy Sheet, Found k g h ∧
      ∀ {τ : Hy ℝ} {h₀}, Sheet.Canonical h₀ → Sheet.Locates guide τ h₀ → Sheet.Tracks k h τ h₀ := by
  obtain ⟨h, hv, hr, -, track⟩ := Sheet.Framing.strict_high (g := g) (c := Corr.unit)
    (guide := guide) hk abs_one fun τ => by
      obtain ⟨_, _, f, loc⟩ := all_windows hp epoch τ
      exact ⟨_, _, _, f.model safe loc, f.station.strict⟩
  have win (τ : Hy ℝ) : ∃ g₀ h₀, Frame k g τ g₀ h₀ ∧ Sheet.Tracks k h τ h₀ := by
    obtain ⟨_, _, f, loc⟩ := all_windows hp epoch τ
    exact ⟨_, _, f, track f.station.edge.canonical loc⟩
  have hi := inside hv win
  exact ⟨h, ⟨hk, safe, (hv.and hi).mono (fun z => ⟨z.1, z.2.face⟩), hi, hr, win⟩, @track⟩

end

/-!
Duration bounds for trips ending strictly pre.

For fixed standard depth the proof is by causal closure in translated
windows (compare `Graph.SceneFar`). For arbitrarily small depth we
iterate kicks, with bounds that may deteriorate.
-/

section

open SmoothBranching.Ultra

/-- Duration bound at endpoints a fixed depth below. -/
def Short (g : Met) (h : Sheet) (d : ℝ) : Prop :=
  ∃ D : ℝ, ∀ x y, Travel g x y → h.gap y ≤ -d → y 0 - x 0 ≤ D

section window

variable {g : Hy Met} {h : Hy Sheet} {k : ℕ} {τ : Hy ℝ}

lemma near_gap {h₀ : Sheet} (tr : Sheet.Tracks k h τ h₀)
    {y : Hy (V 4)} {y₀ : V 4} (y₀_ok : y₀ ∈ shell rim stop) (near : Near (𝓝 y₀) y) :
    Near (𝓝 (h₀.gap y₀)) (h.gap (y + tx τ 0)) := by
  have spatial := near.map (continuous_sp.tendsto y₀)
  have nz := rad_pos_iff.mp (rim_pos.trans_le y₀_ok.1)
  have base := near.map ((RadGraph.cd_base (k := 1) nz).continuousAt.tendsto)
  have radius := (tracks_ext tr _ trivial).near base
  rw [← h₀.ext_gap]
  refine ((spatial.map (continuous_rad.tendsto _)).sub radius).congr ?_
  filter_upwards with i
  change (h.shift τ).extGraph.gap y = _
  rw [Sheet.ext_gap, Sheet.shift_gap]

variable [TubeAPI]

lemma no_long (f : Found k g h) {d : ℝ} (hd : 0 < d)
    {x y : Hy (V 4)} (end_time : Ev (y 0 = 0))
    (deep : Ev (h.gap (y + tx τ 0) ≤ -d))
    (early : Near atBot (x 0)) (path : Ev (Travel (shift τ g) x y)) :
    False := by
  have yc : Ev (y ∈ chamber (Icc 0 0)) := by
    filter_upwards [path, end_time] with i p e using ⟨⟨e.ge, e.le⟩, p.right_mem⟩
  obtain ⟨y₀, hy₀, ny⟩ := (compact_box isCompact_Icc).exists_near yc
  obtain ⟨g₀, h₀, frame, tr⟩ := f.window τ
  obtain ⟨T, bound⟩ := frame.station.edge.finite y₀
    ((le_of_tendsto (near_gap tr hy₀.2 ny).tendsto deep).trans_lt (neg_lt_zero.mpr hd))
  obtain ⟨s, hs⟩ := exists_lt (min T 0)
  obtain ⟨lt, neg⟩ := lt_min_iff.mp hs
  have ev : Ev (∃ z, z 0 = s ∧
      (Lor.ofSlice (shift τ g)).Causal (chamber (Icc s 0)) z y) := by
    filter_upwards [path, end_time, early.ev (eventually_le_atBot s), f.nice] with i p e le n
    obtain ⟨z, ez, -, c⟩ := p.cut ⟨le, neg.le.trans e.ge⟩
    exact ⟨z, ez, c.slice (n.slide τ).toSafe ordConnected_Icc
      (ez.symm ▸ left_mem_Icc.mpr neg.le)
      (by rw [e]; exact right_mem_Icc.mpr neg.le)⟩
  obtain ⟨z, hz⟩ := ev_exists.mp ev
  have c := compact_box (isCompact_Icc (a := s) (b := 0))
  obtain ⟨z₀, -, nz⟩ := c.exists_near (hz.right.mono fun p => p.left_mem)
  have time := le_of_tendsto (nz.map ((continuous_apply 0).tendsto z₀)).tendsto
    (hz.left.mono fun e => e.le)
  have path₀ := TubeAPI.causal_closed c
    (fun p _ => frame.station.nice.regular p)
    (f.nice.mono fun n p _ => (n.slide τ).regular p)
    ((TendsCOn.mono frame.tends (subset_univ _)).tendstoLocallyUniformlyOn)
    hz.right nz.tendsto ny.tendsto
  exact lt.not_ge ((bound z₀ (path₀.mono fun _ hp => hp.2)).trans time)

lemma Found.short [Lor.PathTheory] (f : Found k g h) {d : ℝ} (hd : 0 < d) : Ev (Short g h d) := by
  obtain ⟨L, hL⟩ := exists_near (atTop : Filter ℝ)
  suffices Ev (∀ x y, Travel g x y → h.gap y ≤ -d → y 0 - x 0 ≤ L) from
    this.mono fun b => ⟨_, b⟩
  refine ev_forall.mpr fun x => ev_forall.mpr fun y => ev_imp.mpr fun p =>
    ev_imp.mpr fun deep => ?_
  by_contra miss
  exact no_long f hd
    (y := y - tx (y 0) 0) (by filter_upwards; simp)
    (by simpa)
    (tendsto_atBot.mpr fun a => by
      filter_upwards [ev_not.mpr miss, hL.ev (eventually_ge_atTop (-a))] with i w lo
      rw [Pi.sub_apply, tx_zero]
      linarith only [w, lo])
    (p.mono fun c => c.slide (y 0))

end window

variable {g : Met} {h : Sheet} {d ε : ℝ}

lemma Short.mono (s : Short g h d) (le : d ≤ ε) : Short g h ε := by
  obtain ⟨D, b⟩ := s
  exact ⟨D, fun x y p hy => b x y p (hy.trans (neg_le_neg le))⟩

lemma Short.push (s : Short g h (2 * ε)) (kick : Kick g h d) (ok : Safe g)
    (he : 0 < ε) (le : ε ≤ d) : Short g h ε := by
  obtain ⟨B, b⟩ := s
  refine ⟨max 0 B + d⁻¹, fun x y p gap => ?_⟩
  obtain ⟨D, ⟨lo, hi⟩, dbl⟩ := kick (y 0)
  rcases le_total (y 0 - D) (x 0) with early|late
  · linarith only [early, hi, le_max_left 0 B]
  obtain ⟨z, ez, p₁, p₂⟩ := p.cut ⟨late, sub_le_self _ (zero_le_one.trans lo)⟩
  have deeper := dbl ε ⟨he, le⟩ g ok
    (Close.refl (mul_nonneg (he.le.trans le) he.le)) z y p₂ ez rfl gap
  linarith only [b x z p₁ deeper, ez, hi, le_max_right 0 B]

lemma Short.all (s : Short g h d) (kick : Kick g h d) (ok : Safe g)
    (he : 0 < ε) : Short g h ε := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (d/ε) one_lt_two
  rw [div_lt_iff₀ he] at hn
  induction n generalizing ε with
  | zero => exact s.mono (by simpa using hn.le)
  | succ n ih =>
    rcases le_total d ε with hi|lo
    · exact s.mono hi
    rw [pow_succ, mul_assoc] at hn
    exact (ih (by positivity) hn).push kick ok he lo

lemma Short.brief (s : Short g h d) (kick : Kick g h d) (ok : Safe g) :
    h.extGraph.BriefPast g univ := by
  intro _ _ ε he
  obtain ⟨D, b⟩ := s.all kick ok he
  exact ⟨D, fun y x p _ gap => b x y (p.mono fun _ hp => hp.2) (h.ext_gap ▸ gap)⟩

lemma Short.finite (s : Short g h d) (kick : Kick g h d) (ok : Safe g) :
    h.FinitePast g rim stop := by
  intro y hy
  obtain ⟨D, b⟩ := s.all kick ok (neg_pos.mpr hy)
  exact ⟨y 0 - D, fun x p => sub_le_comm.mp (b x y p (by simp))⟩

end

/-!
## Persistence

Put together all-windows solution, local doubling, and causal
closure. Identify the found sheet with the intrinsic one.
-/

section

open SmoothBranching.Ultra

variable [Lor.PathTheory] [Sheet.RayAPI] [Gust]
variable {k : ℕ} {g : Hy Met} {h : Hy Sheet}

lemma Found.kick (f : Found k g h) :
    ∃ d : ℝ, 0 < d ∧ Ev (Kick g h d) := by
  suffices H : ∀ d : Hy ℝ, Near (𝓝[>] 0) d → Ev (Kick g h d) by
    obtain ⟨s, hs, ev⟩ := exists_set_of_near (Kick g h) H
    obtain ⟨d, mem, pos⟩ := Filter.nonempty_of_mem (inter_mem hs self_mem_nhdsWithin)
    exact ⟨d, pos, ev.mono fun h => h _ mem⟩
  intro d hd
  unfold Kick
  refine ev_forall.mpr fun τ => ?_
  obtain ⟨_, _, frame, tr⟩ := f.window τ
  have front : Ev ((h.shift τ).Front (shift τ g)) :=
    f.front.mono fun b => ⟨b.toValid.shift τ, fun s x => b.face (s+τ) x⟩
  obtain ⟨D, lo, dbl⟩ := Gust.window frame.station front
    (TendsCOn.of_le frame.tends (by norm_cast; omega))
    (TendsCOn.of_le (tracks_ext tr) (by have := f.order; norm_cast; omega))
  have hi : Ev (D ≤ d⁻¹) := hd.ev
    (tendsto_inv_nhdsGT_zero.eventually (eventually_ge_atTop _))
  filter_upwards [hi, dbl d hd] with i hi kick
  exact ⟨D, ⟨lo, hi⟩, fun ε he => (kick ε he).of_shift⟩

variable [TubeAPI] [EdgeFacts] [Sheet.QuotientAPI]

public theorem persist : Persistence where
  persists {k g P} guide hk safe hp epoch := by
    obtain ⟨h, f, track⟩ := locate hk safe hp epoch
    obtain ⟨d, pos, kick⟩ := f.kick
    have both : Ev (Filled k g ∧ h = hull g) := by
      filter_upwards [safe, f.front, f.inside, f.high, f.short pos, kick] with i n fr hi hr sh kick
      have e : h.Edge g rim stop := ⟨fr.toValid, hi, sh.finite kick n.toSafe⟩
      have brief := sh.brief kick n.toSafe
      have eq : h = hull g := e.eq_edge
      rw [eq] at e hr brief
      exact ⟨⟨⟨n.of_le (by omega), e, hr⟩, brief⟩, eq⟩
    refine ⟨both.left, ⟨d, pos, ?_⟩, ?_⟩
    · filter_upwards [both.right, kick] with i eq ok
      rwa [eq] at ok
    intro τ h₀ canonical loc x hx
    refine (track canonical loc x hx).congr ?_ .rfl
    filter_upwards [tendsto_fst.eventually both.right] with z eq
    let : UIdx := z.1
    change (h.shift τ).state z.2 = _
    rw [eq]

scoped[OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Assembly.Core] attribute [instance] BlackHoleFormation.Core.Cord.persist

end

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Cord
