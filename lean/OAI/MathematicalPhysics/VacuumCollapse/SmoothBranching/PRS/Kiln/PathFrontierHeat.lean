module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Kiln.PathFrontierKiln
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Replay.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Circuit.Reader
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Jets

/-!
# Charging a world from a calibration

At an unlimited segment, the ordinary warranties issue all the external
estimates we need. We pay costs in the level-one budget, except for the long
waiting times. Test challenges then come from reading the badge and replaying
the solution.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Kiln

set_option autoImplicit false

noncomputable section

section
open scoped Ultra.Grow

open Filter Ultra Cyl
open scoped unitInterval Topology ContDiff

local notation "tier" => Budget.level 1

/-! ## Timing and costs -/

section Timing

open Real

private structure Current (n : ℕ) (K : ℝ) : Prop where
  bounds {wait : ℕ} : Timed n K wait →
    10 ≤ wait ∧ 0.98 * (√n * log K) ≤ wait ∧ (wait : ℝ) ≤ 1.02 * (√n * log K)

/-- All the accrued horizons are comparable, including at joins. -/
private lemma timing_bounds {n : ℕ} {K : ℝ}
    (hn : 100 ≤ (n : ℝ)) (hK : 2 ≤ K) (hl : 100 ≤ log K) :
    Current n K := by
  constructor
  intro wait ht
  obtain ⟨m, K', hm, habs, rfl⟩ := ht
  obtain ⟨hm₁, hm₂⟩ : (n : ℝ) ≤ m + 1 ∧ (m : ℝ) ≤ n := by
    exact_mod_cast (show n ≤ m + 1 ∧ m ≤ n by omega)
  obtain ⟨h₁, h₂⟩ := abs_le.mp habs
  have hK' : 0 < K' := by linarith only [h₁, hK]
  have hK₀ : 0 < K := by linarith only [hK]
  have hl₂ : log 2 ≤ 1 := (log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  have hs : 1000 ≤ √n * log K := calc
    _ = 10 * 100 := by norm_num
    _ ≤ _ := mul_le_mul (le_sqrt_of_sq_le (by linarith only [hn])) hl (by norm_num) (by positivity)
  have hl₀ : 0 ≤ log K := by linarith only [hl]
  have hlo : (0.99 * √n) * (0.99 * log K) ≤ √m * log K' := by
    refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
    · apply le_sqrt_of_sq_le
      rw [mul_pow, sq_sqrt (by positivity)]
      linarith only [hm₁, hn]
    · have h : log K ≤ log (K' * 2) := log_le_log hK₀ (by linarith only [hK, h₁])
      rw [log_mul hK'.ne' (by norm_num)] at h
      linarith only [hl₂, hl, h]
  have hhi : √m * log K' ≤ √n * (1.01 * log K) := by
    have h : log K' ≤ log (K * 2) := log_le_log hK' (by linarith only [hK, h₂])
    rw [log_mul hK₀.ne' (by norm_num)] at h
    apply mul_le_mul (sqrt_le_sqrt hm₂) (by linarith only [hl₂, hl, h]) ?_ (by positivity)
    exact log_nonneg (by linarith only [hK, h₁])
  have low : 0.98 * (√n * log K) ≤ delay m K' :=
    le_trans (by linarith only [hs, hlo]) (Nat.le_ceil _)
  refine ⟨?_, low, (Nat.ceil_lt_add_one ?_).le.trans ?_⟩
  · exact_mod_cast (show (10 : ℝ) ≤ delay m K' by linarith only [hs, low])
  · linarith only [hs, hlo]
  · linarith only [hs, hhi]

private lemma current {n : Hy ℕ} {K : Hy ℝ} (hn : ¬ Std 0 n) (hK : Huge 1 K) :
    Ev (Current n K) := by
  filter_upwards [huge_natCast_iff.mpr hn 100 (.const _),
    hK 2 (.const _), hK.log 100 (.const _)] with i hn hK hl
  exact timing_bounds hn.le hK.le hl.le

private lemma Current.compare {n i j : ℕ} {K : ℝ} (h : Current n K)
    (hi : Timed n K i) (hj : Timed n K j) :
    Cyl.shift i ≤ 1.1 * Cyl.shift j := by
  have a : 0 ≤ (i : ℝ) := Nat.cast_nonneg i
  have b : (i : ℝ) ≤ 1.1 * j := by linarith only [a, (h.bounds hi).2.2, (h.bounds hj).2.1]
  simp only [Cyl.shift, Int.cast_natCast, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right b (log_nonneg (by norm_num))

private lemma age {n wait : Hy ℕ} {K : Hy ℝ}
    (hn : ¬ Std 0 n) (hs : Std 1 n) (hK : Huge 1 K) (ht : Ev (Timed n K wait)) :
    log K ≺ Cyl.shift wait ∧ Cyl.shift wait ≲[tier] log K ∧
    ∀ k, Flight.cap (k+n) * Cyl.shift wait ≺ log K := by
  have bound : Ev (0.98 * (√n * log K) ≤ wait ∧ (wait : ℝ) ≤ 1.02 * (√n * log K)) := by
    filter_upwards [current hn hK, ht] with i h ht using (h.bounds ht).2
  have hn' := huge_natCast_iff.mpr hn
  have hn₀ : 1 ≺ ↑n := by
    ugrow [hn'.one_strict_level]
  have hn₁ := (hs.map (fun n => (n : ℝ))).level_bound
  have hlog := hK.log.pos
  have shift : Cyl.shift wait ≐ √n * log K := by
    simp only [Cyl.shift, Int.cast_natCast]
    ugrow [bound.left, bound.right, hn'.pos, hlog, log_pos (show (1 : ℝ) < 2 by norm_num)]
  refine ⟨?_, ?_, fun k => ?_⟩
  · ugrow [shift, hn'.pos, hlog, hn₀]
  · ugrow [shift, hn'.pos, hn₁]
  · simp only [Flight.cap, Nat.cast_add]
    ugrow [shift, hn'.pos, hlog, hn₀, Nat.cast_nonneg (α := ℝ) k]

private lemma late_iff {n : Hy ℕ} : ¬ Std 0 n ↔ Near atTop n := by
  rw [near_atTop, not_std_iff]
  refine ⟨fun h m => (h m (.const _)).mono Nat.le_of_lt, fun h m hm => ?_⟩
  obtain ⟨k, he⟩ := std_zero_iff.mp hm
  filter_upwards [he, h (k+1)] with _ he hi
  omega

private lemma cap_small {n : Hy ℕ} (hn : ¬ Std 0 n) (k : ℕ) : Flight.cap (k+n) ≺ 1 := by
  have h := huge_natCast_iff.mpr hn
  simp only [Flight.cap, Nat.cast_add]
  ugrow [h.one_strict_level, h.pos, Nat.cast_nonneg (α := ℝ) k]

private lemma std_pair {f : Hy (Bool → ℕ)} {n : Hy ℕ}
    (hn : Std 1 n) (hf : Ev (∀ b, f b ≤ n+1)) : Std 1 f :=
  Std.of_mem_finite
    (hn.map fun n => Set.univ.pi fun _ : Bool => Set.Iic (n+1))
    (.of_forall (Set.Finite.pi fun _ => Set.finite_Iic _))
    (hf.mono fun h i _ => h i)

private lemma comparable {x : Hy ℝ} (h : Std 1 x) (hp : Ev (0 < x)) : x ≐[tier] 1 := by
  ugrow [h.level_bound, (h.map (·⁻¹)).level_bound, hp]

/-- Aperture / knob separation at an unlimited segment.
Allow either segment at a join, independently per sibling. -/
private lemma apertures {n : Hy ℕ} {w r : ℕ → ℝ}
    (pw : ∀ v, 0 < w v) (pr : ∀ v, 0 < r v)
    (bw : ∀ v, w v ≤ 1 / (v + 1 : ℝ)) (br : ∀ v, r v ≤ w v ^ 4 / (v + 1 : ℝ))
    (hn : ¬ Std 0 n) (hs : Std 1 n) {x y : Hy ℝ}
    (he : Ev (∃ v, (v = n ∨ v = n-1) ∧ x = w v ∧ y = r v)) :
    (Ev (0 < x) ∧ x ≺ 1 ∧ x ≐[tier] 1) ∧
    (Ev (0 < y) ∧ y ≺ x ^ 2 ∧ y ≐[tier] 1) := by
  obtain ⟨v, he⟩ := ev_exists.mp he
  have hv : Std 1 v := hs.of_le (he.mono fun h => by rcases h.1 with h | h <;> omega)
  have hvl : ¬ Std 0 v := fun h => hn ((h.map (· + 1)).of_le (he.mono fun e => by
    rcases e.1 with e | e <;> omega))
  have vx := (hv.map w).congr (he.mono fun h => h.2.1.symm)
  have vy := (hv.map r).congr (he.mono fun h => h.2.2.symm)
  have est : Ev (0 < x ∧ 0 < y ∧ x ≤ 1 / (v + 1 : ℝ) ∧ y ≤ x ^ 4 / (v + 1 : ℝ)) := by
    filter_upwards [he] with _ h
    rw [h.2.1, h.2.2]
    exact ⟨pw _, pr _, bw _, br _⟩
  have H := huge_natCast_iff.mpr hvl
  refine ⟨⟨est.left, ?_, comparable vx est.left⟩,
    est.right.left, ?_, comparable vy est.right.left⟩
  · ugrow [est.left, est.right.right.left, H.pos, H.one_strict_level]
  · ugrow [est.left, est.right.left, est.right.right.left, est.right.right.right,
      H.pos, H.one_strict_level]

end Timing

/-- Cost of a segmentwise continuous field at the moving station,
by comparison with the level-one shadow. -/
private lemma cost {f : Hy (I → ℝ)} {t t₀ : Hy I} (hf : Std 1 f)
    (hc : Ev (Continuous f)) (ht : Std 1 t₀) (hs : NearAt 1 (𝓝 t₀) t) :
    f t ≲[tier] 1 := by
  have h : NearAt 1 (𝓝 (f t₀)) (f t) := hs.map hf (hc.mono fun h => h.tendsto _)
  ugrow [(nearAt_real_iff (hf.app ht)).mp h, (hf.app ht).level_bound]

private lemma pay {a : Schedule} {f : Cards ℝ} {n : Hy ℕ} {i : Hy UnitID} {t t₀ : Hy I}
    (hf : f.Match a (fun _ => id))
    (hn : Std 1 n) (ht : Std 1 t₀) (hs : NearAt 1 (𝓝 t₀) t) (hi : Ev (i.Active n)) :
    f n t i ≲[tier] 1 := by
  let j : Hy UnitID := i.reduce (a.ticks n)
  have hj : Std 1 j := Std.of_mem_finite
    (hn.map fun n => (UnitID.roster n (a.ticks n) : Set UnitID))
    (.of_forall (Finset.finite_toSet _))
    (hi.mono fun hi => UnitID.mem_roster.mpr ⟨(show j.Active n from hi), i.reduce_home (a.pos _)⟩)
  have e : Ev (f n t i = f n t j) := by
    filter_upwards [hi] with k hi
    calc
      _ = f n t (j.shift (i.epoch (a.ticks n) * a.ticks n)) :=
        congrArg (f n t) (i.shift_reduce _).symm
      _ = _ := hf.echo n t (i := j) hi _
  have h : f n t j ≲[tier] 1 := cost
    (hn.map₂ hj fun n j t => f n t j)
    (hi.mono fun hi => hf.cont n (i := j) hi) ht hs
  ugrow [h, e]

/-- Even for packets with unbounded time label, the vertex locations
pass to the shadow uniformly. -/
private lemma track {a : Schedule} {f : Cards Stab.Port.Node}
    {n : Hy ℕ} {i : Hy UnitID} {t t₀ : Hy I} (hf : f.Match a Stab.Port.Node.shift)
    (hn : Std 1 n) (ht : Std 1 t₀) (hs : NearAt 1 (𝓝 t₀) t) (hi : Ev (i.Active n)) :
    dist (f n t i) (f n t₀ i) ≺[tier] 1 := by
  apply Budget.infinitesimal_level_iff.mpr
  intro ε hε hp
  have h : Ev (∀ i : UnitID, i.Active n → dist (f n t i) (f n t₀ i) < ε) :=
    hs.ev (p := fun t => ∀ i : UnitID, i.Active n → dist (f n t i) (f n t₀ i) < ε)
      (by ustd [hn, ht, hε]) (hp.mono fun hp => hf.uniform node_shift_iso n t₀ hp)
  filter_upwards [hi, h] with _ hi h
  rw [abs_of_nonneg dist_nonneg]
  exact h _ hi

section Inputs

/-! ## Entering the calibrated station -/

variable {k : ℕ} {a : Road} {m : Manifest} {box : ℕ → I → House.Box}
  {c : Calib} {h : Calib.High} {n : Hy ℕ} {t : Hy I} {s : Hy Site}
  (hc : Calib.Success c h k a m) (hs : Fuel k a m c n t s)

include hs

private lemma ticks : Ev (s.ticks = a.pitch n) :=
  hs.fits.mono fun hf => hf.ticks

private lemma regular : Ev s.Regular := by
  filter_upwards [hs.fits, hs.cd_g, hs.cd_T] with _ hf hg hd
  exact hf.toPlain.regular hg hd

private lemma height_std : Std 1 s.height :=
  std_pair hs.std (hs.fits.mono fun hf => hf.height)

private lemma active {i : Hy UnitID} (hi : Ev (s.has i)) : Ev (i.Active n) :=
  (hs.fits.and hi).mono fun hf => hf.1.toPlain.active hf.2

private lemma maturate {i : Hy UnitID} (hi : Ev (s.has i)) :
    Ev (Timed n s.K (s.wait i)) :=
  (hs.timed.and hi).mono fun h => h.1 _ h.2

include hc

private lemma widths {i : Hy UnitID} (hi : Ev (s.has i)) :
    (Ev (0 < s.w i) ∧ s.w i ≺ 1 ∧ s.w i ≐[tier] 1) ∧
    (Ev (0 < s.width i) ∧ s.width i ≺ s.w i ^ 2 ∧ s.width i ≐[tier] 1) := by
  apply apertures hc.w_pos hc.knob_pos hc.w_le hc.knob_le hs.late hs.std
  filter_upwards [hs.fits, hi] with _ hf hi
  obtain ⟨v, hv, he⟩ := hf.params i.sib
  exact ⟨v, hv, he i hi rfl⟩

private lemma fair : (hs.world box).Fair where
  regular := regular hs
  ticks := (hs.std.map a.pitch).congr ((ticks hs).mono Eq.symm)
  height := height_std hs
  w _ hi := (widths hc hs hi).1
  width _ hi := (widths hc hs hi).2
  amplitude i hi := by
    change s.amplitude i ≲[tier] 1
    obtain ⟨h₀, he⟩ := stationShadow_spec t
    have hw := pay hc.match_wage hs.std h₀ he (active hs hi)
    have ha : Ev (|s.amplitude i - c.wage n t i| ≤ c.tol n) :=
      (hs.fits.and hi).mono fun h => h.1.amplitude i h.2
    ugrow [hw, ha, (hs.std.map c.tol).level_bound]
  age _ hi := by
    have e := age hs.late hs.std hs.huge (maturate hs hi)
    exact ⟨e.1, e.2.1⟩
  tent := by
    filter_upwards [current hs.late hs.huge, hs.timed] with _ h ht i j hi hj
    exact h.compare (ht i hi) (ht j hj)

private lemma high : Near atTop (h.j n) := (late_iff.mp hs.late).map hc.high

private lemma warranty :
    Ev (Way.Warranty (h.δ n) (h.wayCost n) (Flight.cap (k+n)) (h.j n) s.way) :=
  hs.fits.mono fun hf => hc.way hf

private lemma climate [Way.WarrantyAPI] [Control.Bank.TinyAPI] :
    (hs.world box).Climate where
  toFair := fair hc hs
  rig := by
    apply Way.WarrantyAPI.toSpec.readRig (warranty hc hs) hs.cd_g
      (hs.std.map h.wayCost).level_bound (cap_small hs.late k)
      (huge_natCast_iff.mpr (late_iff.mpr (high hc hs))) hs.huge
    intro i hi
    constructor
    · exact ((fair (box := box) hc hs).H_slim hi).1.mono (hs.world box).scale.slim_le
    · exact (age hs.late hs.std hs.huge (maturate hs hi)).2.2 k
  tiny := by
    apply Control.Bank.TinyAPI.tiny (near_atTop.mp (late_iff.mp hs.late))
      (near_atTop.mp (high hc hs))
    filter_upwards [hs.fits, hs.cd_g, hs.cd_T] with _ hf hg hd
    exact hc.tiny hf hg hd

private lemma clearance :
    Ev (∀ n' : ℕ, n ≤ n'+1 → n' ≤ n+1 → s.way.Centered (m.δ n')) := by
  filter_upwards [warranty hc hs] with _ hw n' hl hr i hi x hx
  exact (hw.centered i hi x hx).trans_le (hc.δ_le hl hr)

omit hc hs

/-
The rough station at the shadow has no carrier and does not need any long
tests. We retrieve a second (sweep safety) geometry there. Recreate the
metadata at the shadow rather than perturbing a ready world.
-/

private def mirror (a : Road) (m : Manifest) (c : Calib) (n : ℕ) (t : I)
    (height v : Bool → ℕ) : Site where
  ticks := a.pitch n
  g := a.raw n t
  T := m.d n t
  node := c.nodes n t
  w i := c.w (v i.sib)
  wait _ := 0
  height := height
  K := 0
  amplitude := c.wage n t
  width i := c.knob (v i.sib)

include hc

private lemma mirror_fits (ha : Road.Good k a) (hm : Manifest.Edges k a m)
    (n : ℕ) (t : I) (height v : Bool → ℕ)
    (hh : ∀ b, height b ≤ n+1)
    (hv : ∀ b, v b = n ∨ v b = n-1) :
    c.Fits k a m n t (mirror a m c n t height v) where
  sim := by
    change Calib.Sim k a m n t (a.raw n t) (m.d n t) (c.tol n)
    refine {
      echo_g := (ha.course n t).echo
      echo_T := hm.d_echo n t
      cd_g := CdBall.isCd (ha.mem n t).choose_spec
      cd_T := CdBall.isCd (hm.d_mem n t).choose_spec
      approx_g := ?_
      approx_T := ?_
    } <;> rw [sub_self] <;>
      exact (cdGauge_valid _).mono (cdGauge_valid _).zero (hc.tol_pos _).le
  ticks := rfl
  height := hh
  echo := by
    have hi {i} (hi : (mirror a m c n t height v).has i) : i.Active n :=
      Nat.le_of_lt_succ (lt_of_lt_of_le hi (hh _))
    exact {
      node := fun _ h => hc.match_node.echo _ _ (hi h)
      w := fun _ _ _ => rfl
      wait := fun _ _ _ => rfl
      width := fun _ _ _ => rfl
      amplitude := fun _ h => hc.match_wage.echo _ _ (hi h)
    }
  node i _ := (dist_self (c.nodes n t i)).le.trans (hc.tol_pos _).le
  amplitude i _ := by
    change |c.wage n t i - c.wage n t i| ≤ _
    rw [sub_self, abs_zero]; exact (hc.tol_pos _).le
  params b := ⟨v b, hv b, fun i _ he => by subst b; exact ⟨rfl, rfl⟩⟩

include hs

private lemma shadow (ha : Road.Good k a) (hm : Manifest.Edges k a m) :
    (hs.world box).Shadow := by
  obtain ⟨ht, he⟩ := stationShadow_spec t
  have hv : Ev (∃ v : Bool → ℕ,
      (∀ b, v b = n ∨ v b = n-1) ∧ ∀ i, s.has i → c.w (v i.sib) = s.w i) := by
    filter_upwards [hs.fits] with _ hf
    choose v h₁ h₂ using hf.params
    exact ⟨v, h₁, fun i hi => (h₂ _ i hi rfl).1.symm⟩
  obtain ⟨v, hv⟩ := ev_exists.mp hv
  have hv' : Std 1 v := std_pair hs.std (hv.mono fun h b => by rcases h.1 b with h | h <;> omega)
  refine ⟨(mirror a m c n (stationShadow t) s.height v).way, ?_⟩
  refine {
    std := by ustd [hs.std, ht, height_std hs, hv']
    safe := ?_
    raw := .of_forall rfl
    ticks := (ticks hs).mono Eq.symm
    has := .of_forall rfl
    width := hv.right
    node := ?_
  }
  · filter_upwards [hs.fits, hv] with _ hf hv
    exact (hc.way (mirror_fits hc ha hm _ _ _ _ hf.height hv.1)).safe
  · intro i hi
    change dist (c.nodes n (stationShadow t) i) (s.node i) ≺[tier] 1
    have h₁ := hs.vertex i hi
    have h₂ := track hc.match_node hs.std ht he (active hs hi)
    have e : Ev (|dist (c.nodes n (stationShadow t) i) (s.node i)| ≤
        dist (s.node i) (c.nodes n t i) + dist (c.nodes n t i) (c.nodes n (stationShadow t) i)) :=
      .of_forall (by intro; rw [abs_of_nonneg dist_nonneg, dist_comm]; exact dist_triangle ..)
    ugrow [e, h₁, h₂]

private lemma full [Way.WarrantyAPI] [Control.Bank.TinyAPI]
    (ha : Road.Good k a) (hm : Manifest.OK k a m box) : (hs.world box).Full := by
  obtain ⟨ht, he⟩ := stationShadow_spec t
  obtain ⟨cert, extra⟩ :=
    hm.loaded n s.K t (stationShadow t) s.ticks s.g s.T
      hs.late hs.std hs.huge ht ((nearAt_nhds_iff ht).mp he) (ticks hs)
      ((regular hs).mono Site.Regular.echo_g)
      ((regular hs).mono Site.Regular.echo_T)
      hs.cd_g hs.cd_T hs.near_g hs.near_T
  refine ⟨⟨climate hc hs, ?_, cert⟩, extra, shadow hc hs ha hm.toEdges⟩
  filter_upwards [clearance hc hs] with _ h i hi x hx
  exact (h n n.le_succ n.le_succ i hi x hx).trans_le (hm.δ_le n t)

/-! ## Test challenges -/

open Circuit

private lemma badge :
    Ev (Badge n t (h.j n) (c.D n t) (h.fee n) s) := by
  filter_upwards [hs.fits, hs.cd_g, hs.cd_T, hs.timed, current hs.late hs.huge]
    with _ hf hg hd ht hc'
  exact hc.link hf hg hd fun i hi => (hc'.bounds (ht i hi)).1

private lemma air (side : Bool) :
    Ev (Signal.Air (h.j n) (h.waveJets n) (h.airCost n) (h.speed n)
      (gout side s.g) (Boiler.Pof side s.g s.T)) := by
  filter_upwards [hs.fits, hs.cd_g, hs.cd_T] with _ hf hg hd
  exact hc.air hf hg hd side

section
open scoped VacuumCollapse.Extensions.Matrix

open Stab.Port.Control
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

sb_fix_matrix

private lemma tame (side : Bool) : Tame (hs.world box).scale.sub (Boiler.Pof side s.g s.T) := by
  have ha := air hc hs side
  refine ⟨ha.mono (fun h => h.smooth), fun x i => ⟨?_, ?_⟩⟩
  · exact ha.mono fun h => (h.smooth.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
  · refine Budget.Bound.mono (Budget.Bound.trans ?_ (hs.std.map h.airCost).level_bound)
      (hs.world box).level_le_sub
    refine Budget.Bound.of_le (.of_forall (jnorm_nonneg ..)) ?_
    filter_upwards [ha, near_atTop.mp ((late_iff.mp hs.late).map hc.high_wave) i]
      with _ ha hi
    exact (jnorm_mono hi).trans (ha.jets _)

end

private lemma test_bounds {d : Hy (Bool → ℝ)} {border : Bool} {z : Hy ℂ}
    (ht : Ev (Test n s.ticks t (c.D n t) s.height d border z)) :
    Ev (Real.exp (m.toll n * s.period) ≤ ‖z‖ ∧
      Real.exp (2 * h.speed n * s.period) ≤ ‖z‖) ∧ ‖z‖ ≲[tier] 1 := by
  constructor
  · filter_upwards [ht, regular hs] with _ ht hr
    have hh := hc.speed_hi n
    have hl := le_max_left (h.speed n) (m.toll n)
    have hu := le_max_right (h.speed n) (m.toll n)
    have hlo := ht.period_lower hr.ticks (by linarith only [hh, hl]) (hc.D_large n t)
    constructor <;> refine le_trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_
      (zero_le_one.trans hr.one_le_period))) hlo
    · linarith only [hh, hl, hu]
    · linarith only [hh, hl]
  · obtain ⟨ht₀, he⟩ := stationShadow_spec t
    have hD : c.D n t ≲[tier] 1 :=
      cost (hs.std.map c.D) (.of_forall (hc.D_cont n)) ht₀ he
    have htick : Std 1 s.ticks := (hs.std.map a.pitch).congr ((ticks hs).mono Eq.symm)
    have hu : (2.5 * c.D n t) ^ (2 * s.ticks) ≲[tier] 1 :=
      Budget.level_pow (htick.map (2 * ·)) (by ugrow [hD])
    refine Budget.Bound.trans (Budget.Bound.of_le (.of_forall (norm_nonneg _)) ?_) hu
    filter_upwards [ht, regular hs] with _ ht hr
    exact ht.norm_upper hr.ticks ((Real.exp_pos _).le.trans (hc.D_large n t))

/-- Border data for all tests. In particular the band for a bordered
test, once selected, works throughout the entire multiplier interval. -/
private def Challenges (w : Theater) (n : Hy ℕ) (t : Hy I) (D : Hy ℝ) : Prop :=
  ∀ (d : Hy (Bool → ℝ)) (side border : Bool),
    ∃ b : Hy Replay.Band, Ev (b.active = border) ∧
      ∀ z : Hy ℂ, Ev (Test n w.site.ticks t D w.site.height d border z) →
        ∃ q : Hy ℂ, w.Challenge w.anchor.toll d side z b q ∧
          Ev (b.active → Margin w.site.ticks D z q)

private lemma challenges [ReaderAPI] [Replay.API] (hw : (hs.world box).Online) :
    Challenges (hs.world box) n t (c.D n t) := by
  let w := hs.world box
  intro d side border
  have tame' := tame (box := box) hc hs side
  have fee := ((hs.std.map h.fee).level_bound).mono w.level_le_sub
  obtain ⟨b, hb, hb'⟩ :=
    ReaderAPI.reader w d side border n t (h.j n) (c.D n t) (h.fee n)
      hw tame' (badge hc hs) (high hc hs) fee
  refine ⟨b, hb, fun z ht => ?_⟩
  obtain ⟨hl, hu⟩ := test_bounds hc hs ht
  have echo : Ev (∀ x, Boiler.Pof side s.g s.T (x + tx s.period 0) =
      Boiler.Pof side s.g s.T x) := by
    filter_upwards [hs.fits, hs.cd_g, hs.cd_T] with _ hf hg hd
    exact hc.echo hf hg hd side
  obtain ⟨q, hq, hm⟩ :=
    Replay.API.replay w d side z b (Margin s.ticks (c.D n t) z) (h.j n) (h.speed n)
      hw tame' echo (high hc hs) ((air hc hs side).mono Signal.Air.toVolley)
        (hu.mono w.level_le_sub) (.of_forall (le_trans (by norm_num) (hc.speed_hi _))) hl.right
        (hb' z ht)
  exact ⟨q, ⟨hl.left, hu, hq⟩, hm⟩

end Inputs

open Circuit

variable {n : Hy ℕ} {t : Hy I}

/-! ## Circle and jump -/

variable {w : Theater} {D : Hy ℝ} {d : Hy (Bool → ℝ)}

private lemma circle_of (h : Challenges w n t D) {β : Hy ℝ}
    (hok : Ev (∀ z : ℂ, ‖z‖ = Real.exp (β * w.site.period) →
      Test n w.site.ticks t D w.site.height d false z)) :
    w.ClearCircle w.anchor.toll d β := by
  constructor
  intro side z hz
  obtain ⟨b, hb, hb'⟩ := h d side false
  obtain ⟨_, hc, _⟩ := hb' z ((hok.and hz).mono fun h => h.1 z h.2)
  exact ⟨hc.lower, hc.upper, hc.replay.inactive_blank hb⟩

private lemma circle (h : Challenges w n t D) {β : Hy ℝ}
    (hp : Ev (0 < D)) (hd : Ev (MildSplit n w.site.height d))
    (hb : Ev (|β - beta D| ≤ 0.1)) :
    w.ClearCircle w.anchor.toll d β := by
  apply circle_of h
  filter_upwards [hp, hd, hb] with _ hp hd hb z hz
  left
  refine ⟨hd, ?_⟩
  rw [Upper, hz]
  exact big_circle _ hp hb

private lemma jump (h : Challenges w n t D) {β γ : Hy ℝ}
    (hp : Ev (0 < D)) (ticks : Ev (2 ≤ w.site.ticks))
    (hd : Ev (Solo n w.site.height d)) (ht : Ev (t = 1))
    (rates : Ev (β = beta D ∧ γ = beta (D/4))) :
    w.ClearJump w.anchor.toll d β γ where
  ordered := by
    filter_upwards [hp, rates] with _ hp hr
    rw [hr.1, hr.2, beta_div_four hp]
    exact sub_le_self _ (by norm_num)
  upper := by
    apply circle h hp (hd.mono Solo.split)
    filter_upwards [rates] with _ hr
    rw [hr.1, sub_self, abs_zero]
    norm_num
  lower := by
    apply circle_of h
    filter_upwards [hp, hd, ht, rates] with _ hp hd ht hr z hz
    right
    refine ⟨hd, ht, ?_⟩
    rw [Lower, hz, hr.2]
    exact small_circle _ hp
  between side := by
    obtain ⟨b, hb, hb'⟩ := h d side true
    let x : Hy ℝ := left w.site.ticks D
    let y : Hy ℝ := right w.site.ticks D
    have xy : Ev (x ≤ y) := hp.mono fun hp => left_le_right _ hp.le
    have ok (z : Hy ℝ) (hz : Ev (z ∈ Set.Icc x y)) :
        Ev (Test n w.site.ticks t D w.site.height d true z) := by
      filter_upwards [hd, ht, hz] with _ hd ht hz
      exact ⟨hd, ht, rfl, hz⟩
    refine ⟨x, y, b, hb, xy, ?_, ?_⟩
    · intro z hz
      obtain ⟨u, hu, _⟩ := hb' z (ok z hz)
      refine ⟨?_, u, hu⟩
      filter_upwards [ticks, hp, hz, rates] with _ hw hp hz hr
      rw [hr.1, hr.2]
      exact between_circles hw hp hz
    · obtain ⟨u, hu, hu'⟩ := hb' x (ok x (xy.mono fun e => ⟨le_rfl, e⟩))
      obtain ⟨v, hv, hv'⟩ := hb' y (ok y (xy.mono fun e => ⟨e, le_rfl⟩))
      have lo : Ev (u.re ≤ -(7/8)) := by
        filter_upwards [hp, hb, hu'] with _ hp hb hu
        exact (hu hb).re_left hp
      have hi : Ev (3/8 ≤ v.re) := by
        filter_upwards [hp, hb, hv'] with _ hp hb hv
        exact (hv hb).re_right hp
      refine ⟨u, v, hu, hv, ?_, ?_, ?_⟩ <;> ugrow [lo, hi]

/-! ## Conclusion -/

public theorem heatAPI [Way.WarrantyAPI] [Control.Bank.TinyAPI] [ReaderAPI] [Replay.API] :
    API := by
  constructor
  intro k a m box c h n t s ha hm hc hs
  have hw := full hc hs ha hm
  have tests := challenges hc hs hw.online
  have hp : Ev (0 < c.D n t) := .of_forall ((Real.exp_pos _).trans_le (hc.D_large n t))
  refine ⟨hw, clearance hc hs, fun _ _ => circle tests hp, ?_⟩
  intro d ht solo
  apply jump tests hp ((regular hs).mono Site.Regular.ticks) solo ht
  filter_upwards [ht] with _ ht
  rw [ht, rate, rate, hc.D_join]
  exact ⟨rfl, rfl⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Kiln.heatAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Kiln
