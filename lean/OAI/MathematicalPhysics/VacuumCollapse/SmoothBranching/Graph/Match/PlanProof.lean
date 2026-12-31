module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.Scene.Plan
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.Scene.SceneAj
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.Build
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.Match.Modulation
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODESphereSmooth
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManLinear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManAscoli
import Mathlib.Tactic.ScopedNS

/-!
# Selection and matching of openings

Select any valid horizon achieving prescribed compact tests of maximal
rank. For continuity we compare such horizons, using the anchor in the
would-be higher horizon and a generator in the other one. On each full
block we use the stability inequality of Modulation. Accumulation due
to errors in the metrics themselves is made negligible, since we only
compare on an arbitrarily long but fixed finite interval. The (otherwise
uncontrolled) difference between horizons at the remote end poses no
problem: its weight in the test starts at zero and the firm timelikeness
margin pays for increasing this weight. At the present end its weight
is extremely large.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.Match

set_option autoImplicit false

noncomputable section

open Set Filter World RadGraph
open scoped Matrix.Norms.Elementwise ContDiff NNReal Topology
open scoped FastInstances FastInstances.Elementwise
open HJ (seam shift)

/-! ## Selection -/

structure Goal where
  model : NSModel
  k : ℕ
  o : ℝ
  T : ℝ
  lo : ℝ
  L : ℝ≥0
  gate : RadGraph
  cap : RadGraph

namespace Goal

open Classical
local instance : Nonempty Horizon := ⟨⟨⟨0⟩, 0, 0, 0⟩⟩

variable (w : Goal)
abbrev Valid (g : Met) (h : Horizon) :=
  h.Valid w.k w.o w.T w.lo w.L w.gate w.cap w.model g

def box (n : ℕ) := Icc (-(n : ℝ)) w.o ×ˢ Metric.closedBall (0 : V 3) 4
def wins (g : Met) (n : ℕ) (h : Horizon) :=
  w.Valid g h ∧ ∀ j, Near (1 / (n + 1)) w.k (shift (seam w.T j) h.r) w.model.r.r (w.box n)

def tier (i : ℕ) (g : Met) := Nat.findGreatest (fun n => ∃ h, w.wins g n h) i
def pick (i : ℕ) (g : Met) := epsilon (w.wins g (w.tier i g))

lemma selected [GaugeAPI] [HJ.Solver] {g : ℕ → Met}
    (hin : Input w.k w.o w.T w.lo w.L w.gate w.cap w.model g)
    (ho : w.o < w.T) :
    Output w.k w.o w.T w.lo w.L w.gate w.cap w.model g (fun i => w.pick i (g i)) ∧
    ∀ {t x}, t < w.o → ‖x‖ < 4 →
      TendsCAt w.k (comap Prod.fst atTop) (fun ij =>
        shift (seam w.T ij.2) (w.pick ij.1 (g ij.1)).r) w.model.r.r (t, x) := by
  obtain ⟨h, out, cv⟩ := solve_open hin
  let N (i) := w.tier i (g i)
  have key (n : ℕ) :
      ∀ᶠ i in atTop, n ≤ N i ∧ w.wins (g i) (N i) (w.pick i (g i)) := by
    have hnear := ev_near (K := w.box n) (by
      rintro ⟨t, x⟩ ⟨⟨_, (h : t ≤ w.o)⟩, hx⟩
      apply cv (h.trans_lt ho)
      have : ‖x‖ ≤ 4 := by simpa using hx
      exact this.trans_lt (by norm_num))
      (isCompact_Icc.prod (isCompact_closedBall ..))
      (show (0 : ℝ) < 1 / (n + 1) by positivity)
    filter_upwards [out.valid, eventually_comap.mp hnear, eventually_ge_atTop n]
      with i hi near le
    have ex : ∃ h, w.wins (g i) n h := ⟨h i, hi, fun j => near (i, j) rfl⟩
    exact ⟨Nat.le_findGreatest le ex, epsilon_spec
      (Nat.findGreatest_spec (P := fun n => ∃ h, w.wins (g i) n h) le ex)⟩
  have dt : Tendsto N atTop atTop :=
    tendsto_atTop.2 fun n => (key n).mono fun _ => And.left
  have new {t x} (ht : t < w.o) (hx : ‖x‖ < 4) :
      TendsCAt w.k (comap Prod.fst atTop) (fun ij =>
        shift (seam w.T ij.2) (w.pick ij.1 (g ij.1)).r) w.model.r.r (t, x) := by
    refine near_tends (K := fun ij => w.box (N ij.1))
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (dt.comp tendsto_comap)) ?_ ?_
      (cv (ht.trans ho) (hx.trans (by norm_num))).contDiffAt
    · exact (tendsto_comap.eventually (key 0)).mono fun ij hh => hh.2.2 ij.2
    filter_upwards [((tendsto_natCast_atTop_atTop.comp dt).comp
      (tendsto_comap.comp tendsto_fst)).eventually (eventually_ge_atTop (1 - t)),
      (continuousAt_fst.tendsto.comp tendsto_snd).eventually
        (Icc_mem_nhds (show t - 1 < t by linarith) ht),
      (continuousAt_snd.norm.tendsto.comp tendsto_snd).eventually (ge_mem_nhds hx)]
      with ⟨⟨i, j⟩, t', x'⟩ (hN : 1 - t ≤ (N i : ℝ)) ⟨(ht' : t - 1 ≤ t'), u⟩ (hx' : ‖x'‖ ≤ 4)
    exact ⟨⟨show -(N i : ℝ) ≤ t' by linarith, u⟩, by simpa using hx'⟩
  refine ⟨⟨out.model_good, (key 0).mono (fun _ h => h.2.1), ?_⟩, new⟩
  intro t x ht hx
  exact new ht ((norm_le_rad x).trans_lt (by rw [hx]; norm_num))

end Goal

open SphereField

variable {s : Scene} {k n : ℕ} {T : ℝ}

lemma exists_base [Scene.AjAPI] [SpeedAPI] (hs : s.Local k)
    (he : T = n * s.P) (ht : 0 < T) :
    ∃ (m : Block) (a : ℕ), m.s = s ∧ m.B = a * T ∧ m.Base := by
  obtain ⟨L, D, hg⟩ := Scene.AjAPI.gauge hs
  have hn : n ≠ 0 := by rintro rfl; simp [he] at ht
  have tm : Tendsto (fun a => a * n) atTop atTop :=
    tendsto_atTop_mono (fun a => Nat.le_mul_of_pos_right a (Nat.pos_of_ne_zero hn)) tendsto_id
  obtain ⟨a, ha, hj⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    ((hs.dynamics.src_jac.comp tm).eventually
      (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)))).exists
  let f x := φ s.B (-(a * T), dir x)
  have hj' : ‖fderiv ℝ f s.src‖ < 1 / 2 := by
    simp only [Function.comp_apply, Nat.cast_mul, mul_assoc, ← he] at hj
    exact hj
  have hx := hs.dynamics.rad_src
  have hx' : rad (dir s.src) = 1 := by rwa [dir_eq hx]
  have hne : s.src ≠ 0 := rad_pos_iff.mp (by rw [hx]; norm_num)
  have cd : ContDiffAt ℝ 1 f s.src :=
    (hs.field.one.cd_φ (mem_univ _) hx').comp s.src (f := fun x => (_, dir x))
      (contDiffAt_const.prodMk (contDiffAt_dir hne))
  have hj'' : ‖fderiv ℝ f s.src‖₊ < 1 / 2 :=
    NNReal.coe_lt_coe.mp (by simpa using hj')
  obtain ⟨U, hU, hf⟩ := (cd.hasStrictFDerivAt (by simp)).exists_lipschitzOnWith_of_nnnorm_lt _ hj''
  have le : (3 : ℕ∞ω) ≤ (k + 5 : ℕ) := by exact_mod_cast (show 3 ≤ k + 5 by omega)
  refine ⟨⟨_, L, D, s⟩, a, rfl, rfl, ⟨⟨k, hs⟩,
    { hg with L_cd := hg.L_cd.of_le le, D_cd := hg.D_cd.of_le le },
    mul_pos (by exact_mod_cast ha) ht, ?_⟩⟩
  filter_upwards [prod_mem_nhds hU hU] with ⟨x, y⟩ h (hx : rad x = 1) (hy : rad y = 1)
  simpa [Block.back, f, dir_eq hx, dir_eq hy, div_eq_inv_mul] using
    hf.dist_le_mul x h.1 y h.2

variable {h : Horizon} {g G : Met} {o t : ℝ} {x : V 3}

lemma speed_null [SpeedAPI] (b : h.Basic 1 (Iio o)) (hn : h.Null g (Iio o))
    (hs : ∀ p, Sliced (g p)) (ht : t < o) (hx : rad x = 1) :
    speed g (h.jet (t, x)) = 0 := by
  apply le_antisymm ((outflow_iff b.reg (fun _ _ _ => hs _)).mp hn.outflow (t, x) ht hx)
  let y := h.label (t, x)
  have hy : rad y = 1 := b.rad_label ht hx
  have eq : h.pt (t, x) = h.cyl (t, y) := by
    simp only [y, Horizon.cyl, b.flow_label ht hx]
  have hsupp := (speed_le_iff (q := (t, x)) hx (b.reg.pos ht hx)
    ((b.reg.cd ht hx).differentiableAt one_ne_zero) (hs _)).mp le_rfl
  rw [eq] at hsupp
  have ineq := hsupp _ (hn.causal ht hy)
  rwa [b.deriv_cyl_time one_ne_zero ht hy, mul_one,
    b.deriv_gap_cyl one_ne_zero isOpen_Iio.uniqueDiffOn ht hy, neg_nonpos] at ineq

lemma causal_right (A : ℝ → V 4) (hc : Continuous A)
    (hv : ∀ t, ∃ v, HasDerivWithinAt A v (Ici t) t ∧ (Cone.ofSlice (g (A t))).causal v) :
    (Lor.ofSlice g).CausalOn A univ := by
  refine ⟨hc.continuousOn, ?_⟩
  intro f a b hab _ hf
  change V 4 → ℝ at f
  have hd t (ht : t ∈ Icc a b) : DifferentiableAt ℝ f (A t) :=
    ((cdAt_iff_contDiffAt (flat 4) line).mp (hf t ht).cdAt).differentiableAt one_ne_zero
  choose v dv cv using hv
  refine image_le_of_deriv_right_le_deriv_boundary
    (f := fun _ => f (A a)) continuousOn_const
    (fun t _ => (hasDerivAt_const ..).hasDerivWithinAt)
    (B := f ∘ A) le_rfl (fun t ht =>
      ((hd t ht).continuousAt.comp hc.continuousAt).continuousWithinAt)
    (fun t ht => (hd t (Ico_subset_Icc_self ht)).hasFDerivAt.comp_hasDerivWithinAt t (dv t))
    ?_ (right_mem_Icc.mpr hab)
  intro t ht
  have h := (hf _ (Ico_subset_Icc_self ht)).nonneg _ (cv t)
  rw [jac_mulVec] at h
  exact h

/-! ## The test on a row -/

namespace Block
open SmoothBranching.Extensions

variable {m : Block} {c δ : ℝ}

def opening (r : RadGraph) (y : V 3) := r.r (0, angle y)
def collar := {y : V 3 | rad y ∈ Icc (1 / 2) 2}

def graph (h : Horizon) (S : ℝ) : RadGraph := ⟨shift S h.r⟩
def met (g : Met) (S : ℝ) (p : V 4) := g (tx S 0 + p)

def μ (c t : ℝ) := c / (1 + |t|)

structure Anchor (m : Block) (c δ : ℝ) (g : Met) (A : ℝ → V 4) : Prop where
  time (t : ℝ) : A t 0 = t
  mem (t : ℝ) : sp (A t) ∈ annulus
  near (t : ℝ) : dist (sp (A t)) (sp (m.s.pinPt t)) ≤ δ
  cont : Continuous A
  causal (t : ℝ) : ∃ v, HasDerivWithinAt A v (Ici t) t ∧ v 0 = 1 ∧
    bil (g (A t)) v v ≤ -μ c t

structure Row (m : Block) (c δ o : ℝ) (k : ℕ) (g : Met) (h : Horizon) : Prop where
  pos : 0 < c
  basic : h.Basic 1 (Iio o)
  sliced : ∀ p, Sliced (g p)
  opening_near : Near 1 k (opening h.toRadGraph) (opening m.s.Γ) collar
  valid (j : ℕ) : m.Valid o δ (graph h (seam m.B j)) (met g (seam m.B j))
  causal {t : ℝ} {x : V 3} : t < o → rad x = 1 →
    (Cone.ofSlice (g (h.cyl (t, x)))).causal (deriv (fun s => h.cyl (s, x)) t)
  anchor : ∃ A, m.Anchor c δ g A ∧ ∀ t, t < o → 0 ≤ h.gap (A t)

lemma μ_pos (hc : 0 < c) (t : ℝ) : 0 < μ c t := div_pos hc (by positivity)

def Conformal (G g : Met) := ∀ p, ∃ a > (0 : ℝ), G p = a • g p

lemma Conformal.sliced (e : Conformal G g) (hs : ∀ p, Sliced (g p)) (p) : Sliced (G p) := by
  obtain ⟨a, ha, h⟩ := e p
  rw [h]; exact (hs p).smul ha

lemma Conformal.causal (e : Conformal G g) (hs : ∀ p, Sliced (g p)) {p v} :
    (Cone.ofSlice (G p)).causal v ↔ (Cone.ofSlice (g p)).causal v := by
  obtain ⟨a, ha, h⟩ := e p
  rw [(e.sliced hs p).causal_iff, (hs p).causal_iff, h, smul_bil]
  have ee : a * bil (g p) v v ≤ 0 ↔ bil (g p) v v ≤ 0 := by
    simpa using (mul_le_mul_iff_right₀ ha (b := bil (g p) v v) (c := 0))
  rw [ee]

lemma Anchor.gap {A} (a : m.Anchor c δ g A) (hc : 0 < c) (e : Conformal G g)
    (hs : ∀ p, Sliced (g p)) (fin : h.FinitePast G (Iio o)) (ht : t < o) :
    0 ≤ h.gap (A t) := by
  have causal : (Lor.ofSlice G).CausalOn A univ := causal_right A a.cont fun s => by
    obtain ⟨v, d, v0, hv⟩ := a.causal s
    exact ⟨v, d, (e.causal hs).mpr ((hs _).causal_iff.mpr
      ⟨hv.trans (neg_nonpos.mpr (μ_pos hc _).le), by rw [v0]; norm_num⟩)⟩
  have mem {s} (hs : s ≤ t) : A s ∈ chamber (Iio o) :=
    ⟨by rw [a.time]; exact hs.trans_lt ht, a.mem _⟩
  by_contra! neg
  obtain ⟨u, hu⟩ := fin _ (mem le_rfl) neg
  obtain ⟨z, hz⟩ := exists_lt (min u t)
  have ⟨hzu, hzt⟩ := lt_min_iff.mp hz
  have h := hu (A z) ((causal.mono (subset_univ _)).causal hzt.le (fun _ h => mem h.2))
  rw [a.time] at h
  exact hzu.not_ge h

lemma pin_period [SpeedAPI] (hs : s.Local k) :
    Function.Periodic (fun t => sp (s.pinPt t)) s.P := by
  intro t
  dsimp only
  rw [hs.pinPt_shift]
  change sp (s.pinPt t) + sp (tx s.P 0) = _
  rw [sp_tx, add_zero]

lemma ev_anchor [SpeedAPI] (hs : m.s.Local k) {G : ℕ → Met} {c : ℕ → ℝ}
    (hf : Expansion.Firm G (fun t => sp (m.s.pinPt t)) c) (hd : 0 < δ) :
    ∀ᶠ i in atTop, ∃ A, m.Anchor (c i) δ (G i) A := by
  let pin t := sp (m.s.pinPt t)
  have hc : Continuous pin := by
    refine ((txCLE 3).symm.continuous.snd).comp (f := m.s.pinPt) ?_
    exact continuous_iff_continuousAt.mpr fun t =>
      (hs.reg.cd_pt (mem_univ _) (hs.rad_pin t)).continuousAt.comp
        (f := fun t => (t, m.s.pin t)) (continuousAt_id.prodMk (hs.hasDerivAt_pin t).continuousAt)
  have K : IsCompact (range pin) := by
    rw [← (pin_period hs).image_Icc hs.P_pos 0]
    exact isCompact_Icc.image hc
  have sub : range pin ⊆ rad ⁻¹' Ioo rim stop := by
    rintro _ ⟨t, rfl⟩
    change rad (sp (m.s.Γ.pt (t, m.s.pin t))) ∈ Ioo rim stop
    rw [hs.reg.rad_pt (mem_univ _) (hs.rad_pin t)]
    exact hs.bounds _ (hs.rad_pin t)
  obtain ⟨ε, hε, U⟩ := K.exists_thickening_subset_open (isOpen_Ioo.preimage continuous_rad) sub
  obtain ⟨_, a, ha, ev⟩ := hf
  have near := ha.eventually (gt_mem_nhds (lt_min hd hε))
  filter_upwards [ev, (eventually_deeper.mp near).1] with i h hi
  refine ⟨fun t => tx t (a i t), ⟨fun _ => rfl, ?_, ?_, (txCLE 3).continuous.comp
    (continuous_id.prodMk h.1), ?_⟩⟩
  · intro t
    rw [sp_tx]
    have hm := U (Metric.mem_thickening_iff.mpr ⟨pin t, mem_range_self _,
      (lt_min_iff.mp (hi t)).2⟩)
    exact ⟨hm.1.le, hm.2.le⟩
  · intro t
    rw [sp_tx]
    exact (lt_min_iff.mp (hi t)).1.le
  intro t
  obtain ⟨v, d, hv⟩ := h.2 t
  refine ⟨tx 1 v, (txCLE 3).hasFDerivAt.comp_hasDerivWithinAt t
    ((hasDerivAt_id t).hasDerivWithinAt.prodMk d), rfl, ?_⟩
  rw [μ, ← neg_div]; exact hv.le

lemma compact_collar : IsCompact collar :=
  (isCompact_closedBall (0 : V 3) 2).of_isClosed_subset
    (isClosed_Icc.preimage continuous_rad)
    (fun x hx => by simpa using (norm_le_rad x).trans hx.2)

lemma shifted_null {S : ℝ} (q : Q) :
    speed (met g S) ((graph h S).jet q) = speed g (h.jet (S + q.1, q.2)) := by
  have eh (x : Q) : h.r (x + (S, 0)) = (graph h S).r x := by
    cases x
    simp [graph, shift, add_comm]
  rw [← speed_shift (P := S) (g := g) (fun p => by rw [add_comm]; rfl),
    ← jet_shift eh]
  cases q
  simp [add_comm]

lemma ev_rows [SpeedAPI] (hs : m.s.Local k) (hk : 3 ≤ k)
    {lo radius : ℝ} {L : ℝ≥0} {gate cap : RadGraph} {g G : ℕ → Met} {H : ℕ → Horizon}
    (fit : m.s.Fit k o T lo L gate cap g G)
    (out : Output k o T lo L gate cap (m.s.model radius) G H)
    (cv : ∀ {t x}, t < o → ‖x‖ < 4 →
      TendsCAt k (comap Prod.fst atTop) (fun ij =>
        shift (seam T ij.2) (H ij.1).r) m.s.Γ.r (t, x))
    {c : ℕ → ℝ} (firm : Expansion.Firm g (fun t => sp (m.s.pinPt t)) c)
    {a : ℕ} (ha : m.B = a * T) (he : T = n * m.s.P)
    (pos : 0 < m.B) (hd : 0 < δ) :
    ∀ᶠ i in atTop, m.Row (c i) δ o k (g i) (H i) := by
  have box (o) : IsCompact (m.hBox o) :=
    isCompact_Icc.prod (isCompact_closedBall ..)
  have ho := fit.times.1
  have op : ∀ᶠ i in atTop,
      Near 1 k (opening (H i).toRadGraph) (opening m.s.Γ) collar := by
    refine ev_near (fun x hx => ?_) compact_collar zero_lt_one
    have hp : 0 < rad x := (show (0 : ℝ) < 1 / 2 by norm_num).trans_le hx.1
    have cp : ContDiffAt ℝ k (fun y => ((0 : ℝ), angle y)) x :=
      contDiffAt_const.prodMk (contDiffAt_angle (rad_pos_iff.mp hp))
    have hh := (cv ho ((norm_le_rad (angle x)).trans_lt (by rw [rad_angle]; norm_num))).reindex
      (show Tendsto (fun i => (i, 0)) atTop _ from tendsto_comap_iff.mpr tendsto_id)
    simp only [seam, Nat.cast_zero, zero_mul, neg_zero, HJ.shift_zero] at hh
    exact cp.tendsCAt.andThen hh
  have k3 : (3 : ℕ∞ω) ≤ k := by exact_mod_cast hk
  have near := eventually_comap.mp <| ev_near (k := 3) (by
      rintro ⟨t, x⟩ ⟨⟨_, (ht : t ≤ o / 2)⟩, hx⟩
      have : ‖x‖ ≤ 2 := by simpa using hx
      exact (cv (t := t) (ht.trans_lt (half_lt_self ho)) (this.trans_lt (by norm_num))).of_le k3)
    (box o) hd
  have k2 : (2 : ℕ∞ω) ≤ (k + 5 : ℕ) := by exact_mod_cast (show 2 ≤ k + 5 by omega)
  have ng := (eventually_deeper.mp <| ev_near (k := 2) (fun x _ => (fit.tends x).of_le k2)
    (show IsCompact m.gBox from (box 2).image (txCLE 3).continuous) hd).1
  filter_upwards [fit.slicedN, fit.conformal, out.valid, firm.1, ev_anchor hs firm hd,
    op, near, ng] with i sl (e : Conformal (G i) (g i)) v hc ⟨A, hA⟩ op near ng
  have b := v.basic.of_le (show (1 : ℕ∞ω) ≤ k from le_trans (by decide) k3)
  refine ⟨hc, b, sl, op, fun j => ?_, fun ht hx =>
    (e.causal sl).mp (v.null.causal ht hx), ⟨A, hA, fun _ => hA.gap hc e sl v.brief.finitePast⟩⟩
  have time {t} (ht : t ∈ m.window) : seam m.B j + t < o :=
    (add_nonpos (HJ.seam_nonpos pos.le _) ht.2).trans_lt ho
  refine ⟨?_, ?_, ?_, ?_, fun _ => sl _⟩
  · rw [show seam m.B j = seam T (j * a) by simp [ha, seam, mul_assoc]]
    exact near (i, j * a) rfl
  · let z : ℤ := -(j * a * n)
    rw [show seam m.B j = z * m.s.P by simp [ha, he, z, seam, mul_assoc]]
    exact ng z
  · intro t x ht hx
    have d := b.reg.cd (time ht) hx
    exact (HJ.shift_contDiffAt (q := (t, x)) d).differentiableAt one_ne_zero
  intro t x ht hx
  rw [shifted_null, ← speed_conformal e]
  exact speed_null b v.null (e.sliced sl) (time ht) hx

/-! ## Block iteration -/

def rel (S : ℝ) (x : V 4) := x - tx S 0

variable {S : ℝ} {p q : V 4}

lemma time_rel : rel S p 0 = p 0 - S := rfl
lemma time_rel' (hp : p 0 = S + t) : rel S p 0 = t := by rw [time_rel, hp, add_sub_cancel_left]

lemma sp_rel : sp (rel S p) = sp p := by
  change sp p - sp (tx S 0) = _
  rw [sp_tx, sub_zero]

lemma th_rel : th (rel S p) = th p := congrArg angle sp_rel
lemma met_rel : met g S (rel S p) = g p := by simp [met, rel]
lemma gap_rel : (graph h S).gap (rel S p) = h.gap p := by
  simp [gap, base, sp_rel, time_rel, graph, shift]

def Aligned (m : Block) := ∃ n : ℕ, m.B = n * m.s.P
variable {j : ℕ} {z : ℝ}

lemma Aligned.mult (e : m.Aligned) (j : ℕ) : ∃ z : ℤ, seam m.B j = z * m.s.P := by
  obtain ⟨n, h⟩ := e
  exact ⟨-(j * n), by simp [seam, h, mul_assoc]⟩

lemma height_rel (b : m.Base) (e : m.Aligned) :
    m.height (graph h (seam m.B j)) (rel (seam m.B j) p) = m.height h.toRadGraph p := by
  obtain ⟨z, hz⟩ := e.mult j
  have he : base (rel (seam m.B j) p) = base p + (-z) • (m.s.P, (0 : V 3)) := by
    simp [base, time_rel, sp_rel, hz, sub_eq_add_neg]
  rw [height, height, disc, disc, gap_rel, he, b.gauge.L_period.zsmul, b.gauge.D_period.zsmul]

def invariant (m : Block) (z : ℝ) (h : Horizon) (r : ℝ) (p q : V 4) : Prop :=
  0 ≤ m.height h.toRadGraph q * Real.exp (z * (m.B * dist (th p) (th q))) +
    r * m.height h.toRadGraph p

lemma test_rel [SpeedAPI] (b : m.Base) (e : m.Aligned) (ht : t = -m.B ∨ t = 0)
    (hp : p 0 = seam m.B j + t) {r : ℝ} :
    m.test z (graph h (seam m.B j)) r (rel (seam m.B j) p) (rel (seam m.B j) q) ↔
    m.invariant z h r p q := by
  rw [test, invariant, height_rel b e, height_rel b e, time_rel' hp, th_rel, th_rel]
  rcases ht with rfl|rfl
  · rw [b.d_left (show rad (th p) = 1 from rad_angle _) (show rad (th q) = 1 from rad_angle _)]
  rw [d_zero]

lemma gap_bound (v : m.Valid o δ (graph h S) g) (ho : 0 < o)
    (hp : h.gap p = 0) (ht : rel S p 0 ∈ m.window) :
    |m.s.Γ.gap (rel S p)| ≤ δ := by
  have eqn : rad (sp (rel S p)) = (graph h S).r (base (rel S p)) :=
    sub_eq_zero.mp (gap_rel.trans hp)
  rw [gap, eqn, ← Real.dist_eq]
  have hb : base (rel S p) ∈ m.hBox o := by
    refine ⟨⟨(sub_one_lt _).le.trans ht.1, ht.2.trans (half_pos ho).le⟩, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (norm_le_rad _).trans (by simp [base, rad_angle])
  simpa only [iteratedFDeriv_zero_eq_comp, Function.comp_apply, LinearIsometryEquiv.dist_map]
    using (v.near_h _ hb).2 0 (Nat.zero_le _)

lemma shift_right {Y : ℝ → V 4} {v : V 4}
    (d : HasDerivWithinAt Y v (Ici (S + t)) (S + t)) :
    HasDerivWithinAt (fun s => rel S (Y (S + s))) v (Ici t) t := by
  have h := d.scomp t ((hasDerivAt_id t).const_add S).hasDerivWithinAt
    (show MapsTo (fun s => S + s) (Ici t) _ from
      fun s hs => add_le_add_right (show t ≤ s from hs) _)
  rw [one_smul] at h
  exact h.sub_const _

def ramp (c U t : ℝ) := c * (Real.log (1 - U) - Real.log (1 - t))

lemma ramp_deriv (c U : ℝ) (ht : t ≤ 0) : HasDerivAt (ramp c U) (μ c t) t := by
  have hp : 0 < 1 - t := sub_pos.mpr (ht.trans_lt zero_lt_one)
  have d := ((((hasDerivAt_id' t).const_sub 1).log hp.ne').const_sub (Real.log (1 - U))).const_mul c
  unfold ramp
  simpa [μ, abs_of_nonpos ht, sub_eq_add_neg, div_eq_mul_inv] using d

lemma ramp_nn (hc : 0 < c) {U : ℝ} (ht : t ∈ Icc U 0) : 0 ≤ ramp c U t :=
  mul_nonneg hc.le (sub_nonneg.mpr (Real.log_le_log
    (sub_pos.mpr (ht.2.trans_lt zero_lt_one)) (sub_le_sub_left ht.1 _)))

def Close (c δ U : ℝ) (g g' : Met) : Prop :=
  ∀ p ∈ chamber (Icc U 0), ∀ v : V 4, v 0 = 1 → bil (g' p) v v ≤ 0 →
    ramp c U (p 0) * bil (g p) v v ≤ δ * μ c (p 0)

namespace Stable

variable [SpeedAPI] (b : m.Stable z o δ) (e : m.Aligned) (ho : 0 < o)
variable {g' : Met} {h' : Horizon} {A : ℝ → V 4}
variable (hi : m.Row c δ o k g h) (lo : m.Row c δ o k g' h')
variable (a : m.Anchor c δ g A) (ag : ∀ t, t < o → 0 ≤ h.gap (A t))
variable (hx : rad x = 1)

include b ho

omit [SpeedAPI] in
lemma time (j : ℕ) (ht : t ∈ m.window) : seam m.B j + t < o :=
  (add_nonpos (HJ.seam_nonpos b.pos.le _) ht.2).trans_lt ho

include e lo a hx

lemma pair (j : ℕ) (ht : t ∈ m.window) :
    m.Pair δ (rel (seam m.B j) (h'.cyl (seam m.B j + t, x)))
      (rel (seam m.B j) (A (seam m.B j + t))) := by
  have tx : rel (seam m.B j) (h'.cyl (seam m.B j + t, x)) 0 = t := time_rel' rfl
  have ty := time_rel' (a.time (seam m.B j + t))
  have hs := b.time ho j ht
  refine ⟨⟨tx.symm ▸ ht, ?_⟩, ⟨ty.symm ▸ ht, ?_⟩, ty.trans tx.symm,
    gap_bound (lo.valid j) ho (lo.basic.gap_cyl hs hx) (by rw [tx]; exact ht), ?_⟩
  · rw [sp_rel]
    exact (lo.basic.cyl_mem hs hx).2
  · rw [sp_rel]
    exact a.mem _
  rw [sp_rel, ty]
  obtain ⟨k', base⟩ := b.scene
  have eq : sp (m.s.pinPt (seam m.B j + t)) = sp (m.s.pinPt t) := by
    obtain ⟨n, hn⟩ := e.mult j
    rw [hn, add_comm]
    exact (pin_period base).int_mul n t
  rw [← eq]
  exact a.near _

include hi ag

lemma step {U : ℝ} (cl : Close c δ U g g') (hj : U ≤ seam m.B (j + 1))
    (left : m.invariant z h (ramp c U (seam m.B (j + 1)))
      (h'.cyl (seam m.B (j + 1), x)) (A (seam m.B (j + 1)))) :
    m.invariant z h (ramp c U (seam m.B j)) (h'.cyl (seam m.B j, x)) (A (seam m.B j)) := by
  let S := seam m.B j
  have he : seam m.B (j + 1) = S + -m.B :=
    eq_sub_of_add_eq (HJ.seam_succ ..)
  rw [he] at hj left
  let X t := rel S (h'.cyl (S + t, x))
  let Y t := rel S (A (S + t))
  let R t := ramp c U (S + t)
  have time {t} (ht : t ∈ m.window) : S + t < o := b.time ho j ht
  have interval {t} (ht : t ∈ m.window) : S + t ∈ Icc U 0 :=
    ⟨hj.trans (add_le_add_right ht.1 _), add_nonpos (HJ.seam_nonpos b.pos.le _) ht.2⟩
  have dr {t} (ht : t ∈ m.window) : HasDerivAt R (μ c (S + t)) t :=
    (ramp_deriv _ _ (interval ht).2).comp_const_add _ _
  rw [← add_zero (seam m.B j)]
  apply (test_rel b.toBase e (.inr rfl) (j := j) rfl).mp
  refine b.propagate (hi.valid j) X Y R (fun _ => b.pair e ho lo a hx j)
    ?_ ?_ ?_ (fun _ ht => (dr ht).continuousAt) ?_
    ((test_rel b.toBase e (.inl rfl) rfl).mpr left)
  · intro t ht
    exact b.height_nonneg (by unfold Y S; rw [gap_rel]; exact ag _ (time ht))
  · intro t ht
    exact ((lo.basic.diff_cyl one_ne_zero (time ht) hx).continuousAt.comp
      (f := (S + ·)) (continuousAt_const.add continuousAt_id)).sub continuousAt_const
  · intro t _
    exact (a.cont.continuousAt.comp (f := (S + ·))
      (continuousAt_const.add continuousAt_id)).sub continuousAt_const
  intro t ht
  obtain ⟨v, d, tv, hv⟩ := a.causal (S + t)
  have dx := (lo.basic.diff_cyl one_ne_zero (time ht) hx).hasDerivAt
  have tx := lo.basic.deriv_cyl_time one_ne_zero (time ht) hx
  refine ⟨_, v, _, shift_right dx.hasDerivWithinAt, shift_right d, (dr ht).hasDerivWithinAt,
    tx, tv, ramp_nn hi.pos (interval ht), μ_pos hi.pos _, ?_, ?_⟩
  · unfold X S
    rw [met_rel]
    exact cl (h'.cyl (S + t, x)) ⟨interval ht, (lo.basic.cyl_mem (time ht) hx).2⟩
      _ tx (lo.causal (time ht) hx).1
  unfold Y S
  rw [met_rel]
  exact hv

omit a ag

lemma compare (N : ℕ) (cl : Close c δ (seam m.B N) g g') :
    -1 ≤ ramp c (seam m.B N) 0 * (h'.r (0, x) - h.r (0, x)) := by
  obtain ⟨A, a, ag⟩ := hi.anchor
  have chain (j : ℕ) (hj : j ≤ N) : m.invariant z h (ramp c (seam m.B N) (seam m.B j))
      (h'.cyl (seam m.B j, x)) (A (seam m.B j)) := by
    induction hj using Nat.decreasingInduction with
    | self =>
      have nneg := b.height_nonneg (ag _ ((HJ.seam_nonpos b.pos.le N).trans_lt ho))
      rw [invariant, ramp, sub_self, mul_zero, zero_mul, add_zero]
      exact mul_nonneg nneg (Real.exp_pos _).le
    | of_succ j hj ih =>
      exact b.step e ho hi lo a ag hx cl (neg_le_neg (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr hj) b.pos.le)) ih
  have pair := b.pair e ho lo a hx 0 (right_mem_Icc.mpr (neg_nonpos.mpr b.pos.le))
  have hh := chain 0 (Nat.zero_le _)
  rw [← add_zero (seam m.B 0)] at hh
  have hlow := b.bound (hi.valid 0) pair
    ((test_rel b.toBase e (.inr rfl) rfl).mpr hh)
  rw [gap_rel, add_zero, show seam m.B 0 = 0 by simp [seam],
    Horizon.cyl, lo.basic.zero hx, gap, lo.basic.reg.rad_pt ho hx,
    lo.basic.reg.base_pt ho hx] at hlow
  exact hlow

end Stable

/-! ## Row continuity -/

lemma ev_close (hc : 0 < c) (hd : 0 < δ) (hs : ∀ p, Sliced (g p)) (U : ℝ) {H L : ℕ → Met}
    (h : ∀ p, TendsCAt 0 atTop H g p) (l : ∀ p, TendsCAt 0 atTop L g p) :
    ∀ᶠ i in atTop, Close c δ U (H i) (L i) := by
  unfold Close
  refine (compact_chamber isCompact_Icc).eventually_all fun p hp => ?_
  obtain ⟨C, _, speed⟩ := (hs p).eventually_speed_abs
  let F := (atTop : Filter ℕ) ×ˢ 𝓝 p
  have check : ∀ᶠ z in F, ∀ v ∈ Metric.closedBall 0 C, bil (L z.1 z.2) v v ≤ 0 →
      ramp c U (z.2 0) * bil (H z.1 z.2) v v ≤ δ * μ c (z.2 0) := by
    refine (isCompact_closedBall ..).eventually_all fun v _ => ?_
    have tv : Tendsto Prod.snd (F ×ˢ 𝓝 v) (𝓝 v) := tendsto_snd
    rcases lt_or_ge 0 (bil (g p) v v) with hv|hv
    · exact ((((l p).tendsto.comp tendsto_fst).bil tv tv).eventually
        (lt_mem_nhds hv)).mono fun _ gt le => (not_lt.mpr le gt).elim
    have lt : ramp c U (p 0) * bil (g p) v v < δ * μ c (p 0) :=
      (mul_nonpos_of_nonneg_of_nonpos (ramp_nn hc hp.1) hv).trans_lt (mul_pos hd (μ_pos hc _))
    have t : Tendsto (fun z => z.1.2 0) (F ×ˢ 𝓝 v) (𝓝 (p 0)) :=
      ((continuous_apply 0).continuousAt.tendsto).comp (tendsto_snd.comp tendsto_fst)
    have lhs := ((ramp_deriv c U hp.1.2).continuousAt.tendsto.comp t).mul
      (((h p).tendsto.comp tendsto_fst).bil tv tv)
    have cont : Continuous (μ c) :=
      continuous_const.div (continuous_const.add continuous_id.abs) (fun t => by positivity)
    have rhs := tendsto_const_nhds (x := δ) |>.mul (cont.continuousAt.tendsto.comp t)
    exact (lhs.eventually_lt rhs lt).mono fun _ h _ => h.le
  filter_upwards [(l p).tendsto.eventually speed, check] with z vz hz
  intro v tv hv
  exact hz v (by simpa [tv] using vz v hv) hv

lemma ramp_large (hc : 0 < c) (hb : 0 < m.B) :
    Tendsto (fun N => ramp c (seam m.B N) 0) atTop atTop := by
  have t : Tendsto (fun N : ℕ => 1 + (N : ℝ) * m.B) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const hb)
  simpa [ramp, seam, Function.comp_def] using (Real.tendsto_log_atTop.comp t).const_mul_atTop hc

lemma Stable.cont [SpeedAPI] (b : m.Stable z o δ) (e : m.Aligned) (ho : 0 < o) (hk : 1 ≤ k)
    (target : m.Row c δ o k g h) {H : ℕ → Horizon} {v : ℕ → Met}
    (ev : ∀ᶠ i in atTop, m.Row c δ o k (v i) (H i))
    (cv : ∀ p, TendsCAt 0 atTop v g p) (hx : rad x = 1) :
    TendsCAt (k - 1 : ℕ) atTop (fun i => opening (H i).toRadGraph) (opening h.toRadGraph) x := by
  let f := opening h.toRadGraph
  have xc : collar ∈ 𝓝 x :=
    continuous_rad.continuousAt.preimage_mem_nhds
      (Icc_mem_nhds (by rw [hx]; norm_num) (by rw [hx]; norm_num))
  have cd : ContDiffAt ℝ k f x := (target.opening_near x (mem_of_mem_nhds xc)).1
  let C := jnorm k f x + 1
  have bound : ∀ᶠ y in 𝓝 x, ∀ j : ℕ, j ≤ k → ‖iteratedFDeriv ℝ j f y‖ < C := by
    apply (eventually_all_finite (finite_le_nat k)).mpr
    intro j hj
    have lt := (jnorm_le_iff.mp (le_refl (jnorm k f x)) j hj).trans_lt (lt_add_one _)
    exact (cd.continuousAt_iteratedFDeriv (Nat.cast_le.mpr hj)).norm.eventually (gt_mem_nhds lt)
  refine TendsCAt.ascoli_of_pointwise (B := 1 + (1 + C)) ?_ (Eventually.of_forall fun y => ?_)
  · filter_upwards [tendsto_fst.eventually ev, tendsto_snd.eventually bound,
      tendsto_snd.eventually xc] with ⟨i, y⟩ hi hb hy
    rw [← Nat.cast_add_one, Nat.sub_add_cancel hk]
    refine ⟨(hi.opening_near y hy).1, jnorm_le_iff.mpr fun j hj => ?_⟩
    have d1 := (hi.opening_near y hy).2 j hj
    have d2 := (target.opening_near y hy).2 j hj
    rw [dist_comm] at d2
    rw [← dist_zero_right]
    exact (dist_triangle ..).trans (add_le_add d1
      ((dist_triangle ..).trans (add_le_add d2 (by rw [dist_zero_right]; exact (hb j hj).le))))
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨N, hN⟩ := ((ramp_large target.pos b.pos).eventually (eventually_gt_atTop (1 / ε))).exists
  let S := seam m.B N
  let R := ramp c S 0
  have hr : 0 < R := (one_div_pos.mpr hε).trans hN
  have mul : 1 < R * ε := (div_lt_iff₀ hε).mp hN
  have fix : ∀ p, TendsCAt 0 atTop (fun _ : ℕ => g) g p :=
    fun p => (cv p).contDiffAt.tendsCAt
  filter_upwards [ev, ev_close target.pos b.threshold target.sliced S cv fix,
    ev_close target.pos b.threshold target.sliced S fix cv] with i hi cl cl'
  have hi₁ := b.compare e ho hi target (rad_angle y) N cl
  have hi₂ := b.compare e ho target hi (rad_angle y) N cl'
  rw [Real.dist_eq, abs_lt, neg_lt, neg_sub]
  constructor
  · exact lt_of_mul_lt_mul_left (lt_of_le_of_lt (by
      rw [← neg_le_neg_iff, ← mul_neg, neg_sub]; exact hi₂) mul) hr.le
  exact lt_of_mul_lt_mul_left (lt_of_le_of_lt (by
    rw [← neg_le_neg_iff, ← mul_neg, neg_sub]; exact hi₁) mul) hr.le

end Block

/-! ## The plan -/

public theorem makePlanAPI [SpeedAPI] [Scene.AjAPI] [GaugeAPI] [HJ.Solver] :
    Scene.PlanAPI := by
  constructor
  intro s k o T lo L gate cap radius n hs hk he hr
  obtain ⟨m, a, rfl, ha, b⟩ := exists_base hs he hr.good.T_pos
  let w : Goal := ⟨m.s.model radius, k, o, T, lo, L, gate, cap⟩
  let h i (_ : Met) := w.pick i
  by_cases ho : 0 < o
  · obtain ⟨z, hz⟩ := b.exists_good
    obtain ⟨δ, st⟩ := hz.stable ho
    have aligned : m.Aligned := ⟨a * n, by rw [ha, he, Nat.cast_mul, mul_assoc]⟩
    refine ⟨⟨h, fun c i g G => m.Row c δ o k g (h i g G)⟩, ?_, ?_, ?_⟩
    · intro _ _ fit
      exact (w.selected (hr.input fit) fit.times.2).1
    · intro _ _ _ fit firm
      obtain ⟨out, cv⟩ := w.selected (hr.input fit) fit.times.2
      exact Block.ev_rows hs hk fit out cv firm ha he b.pos st.threshold
    intro c i g G v V tg ev cv x hx
    exact st.cont aligned ho hs.k_pos tg (H := fun j => h i (v j) (V j)) ev cv hx
  exact ⟨⟨h, fun _ _ _ _ => False⟩, fun fit => (ho fit.times.1).elim,
    fun fit => (ho fit.times.1).elim, fun bad => False.elim bad⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Graph.Match.makePlanAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.Match
