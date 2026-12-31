module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.Run.Score
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRSBlocksSpecRunMute
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# High-frequency normalization

PRS I.C.4; SB Rb7. The problem is now `High`, exclusion of silent
profiles for large frequency. The convergence argument works on the
fixed radial interval 0 < r < 2 with potential x = r².

* `Key`: the background.
* `Track`: kernel-type profile on it.
* Normalization, using only the weighted bounds of the Euler theory,
  not horizon smoothness.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.Run.Piccolo

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Ultra.Extensions
open scoped RealArith

open Set Filter Function Ultra Wing Polaris Sphere
open scoped Topology ContDiff FastInstances FastInstances.Normed Tempo Presto Allegro

variable {m : ℕ}

structure Key where
  p : Pair
  i : Bool
  hp : p.Valid

abbrev I : Set ℝ := Ioo 0 2

namespace Key

variable (k : Key) {r : ℝ}

def g := k.p.rad k.i
def y (r : ℝ) := k.p.yOf k.i (r^2)
def slope (r : ℝ) := k.g.k (k.y r)
def par (r : ℝ) := params k.g (k.y r)

/-- Positive, so y' = -r * speed. -/
def speed (r : ℝ) := -2 / k.slope r

theorem le (r : ℝ) : k.y r ≤ k.p.c k.i := k.hp.yOf_le k.i (sq_nonneg _)
theorem q (r : ℝ) : k.g.q (k.y r) = -(r^2) := k.hp.q_yOf k.i (sq_nonneg _)
theorem neg (r : ℝ) : k.slope r < 0 := k.hp.k_neg _ _ (k.le r)
theorem pos (r : ℝ) : 0 < k.speed r := div_pos_of_neg_of_neg (by norm_num) (k.neg r)

theorem valid_y (r : ℝ) : k.y r < k.p.Y - k.p.c (!k.i) :=
  (k.le _).trans_lt (k.hp.c_lt _)

theorem frozen (r : ℝ) : k.g.FrozenAt (k.y r) := k.hp.frozen _ _ (k.valid_y _)

theorem interior (hr : r ∈ I) : k.y r ∈ Ioo (-4) (k.p.c k.i) :=
  Lens.primary k.hp k.i ⟨pow_pos hr.1 _, by rarith [(show r < 2 from hr.2) *
    (show 0 < r+2 by rarith [hr.1])]⟩

theorem q_ne (hr : r ∈ I) : k.g.q (k.y r) ≠ 0 := (k.hp.q_neg _ _ (k.interior hr).2).ne

theorem deriv (r : ℝ) : HasDerivAt k.y (- k.speed r * r) r := by
  apply ((k.hp.deriv_yOf k.i (sq_nonneg r)).comp_of_eq r (hasDerivAt_pow 2 r) rfl).congr_deriv
  change (k.slope r)⁻¹ * _ = _
  rw [speed]; norm_num; ring

theorem zero : k.y 0 = k.p.c k.i := by rw [y, zero_pow (by decide), k.hp.yOf_zero]
theorem two : k.y 2 = -4 := by rw [y]; norm_num; exact Lens.center_x k.hp k.i

theorem covers : Ioo (-4) (k.p.c k.i) ⊆ k.y '' I :=
  k.two ▸ k.zero ▸ intermediate_value_Ioo' (by norm_num)
    (fun _ _ => (k.deriv _).continuousAt.continuousWithinAt)

theorem enters : Tendsto k.y (𝓝[<] 2) (𝓝[>] (-4)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨k.two ▸ (k.deriv 2).continuousAt.continuousWithinAt, ?_⟩
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 2 by norm_num)] with r hr using (k.interior hr).1

abbrev J := Ioo (0 : ℝ) 1

theorem sq (hr : r ∈ J) : r^2 ∈ J := ⟨pow_pos hr.1 _, pow_lt_one₀ hr.1.le hr.2 (by decide)⟩
theorem sub (hr : r ∈ J) : r ∈ I := ⟨hr.1, hr.2.trans (by norm_num)⟩

theorem deck (hr : r ∈ J) : Deck k.p k.i (k.y r) := Lens.deck k.hp k.i (sq hr)

end Key

export Key (J)

theorem clock : Tendsto (fun r => r^2) (𝓝[>] 0) (𝓝[>] (0 : ℝ)) := by
  rw [tendsto_nhdsWithin_iff]
  exact ⟨by simpa using ((hasDerivAt_pow 2 (0 : ℝ)).continuousAt.mono_left
    (nhdsWithin_le_nhds (s := Ioi 0))),
    (eventually_mem_nhdsWithin.mono fun _ hr => pow_pos (mem_Ioi.mp hr) _)⟩

/-- Once on r-coordinates, the data we keep for a kernel witness. -/
structure Track (seed : Seed m) extends Key where
  lam : ℂ
  hre : 0 ≤ lam.re
  v : Polar m
  P : Profile m
  center : Tendsto (fun r => P.state (toKey.y r)) (𝓝[<] 2) (𝓝 (seed lam (v, 0)))
  red : ∀ r ∈ I, ReducedAt toKey.g lam 1 0 P (toKey.y r)
  full : ∀ r ∈ I, FullAt toKey.g lam 0 P (toKey.y r)
  terminal : Tendsto (fun r => (P.state (toKey.y r)).1) (𝓝[>] 0) (𝓝 0)
  quiet : ∀ e ∈ K,
    Tendsto (fun r => pack tr toKey.g P (toKey.y r) e) (𝓝[>] 0) (𝓝 0)

/-- Extended regular variables. -/
abbrev Line (m : ℕ) := Speed m × TF m

namespace Track

variable {seed : Seed m} (t : Track seed) {r : ℝ}

def centerM := seed t.lam (t.v, 0)
def M (r : ℝ) := t.P.state (t.y r)
def gas (r z : ℝ) := t.P.gas (t.y r) z
def u (r : ℝ) := (t.M r).1
def w (r : ℝ) := (t.M r).2.1
def d (r : ℝ) := (t.M r).2.2
def X (r : ℝ) : Line m := (fast t.lam (t.M r), knot t.g t.lam t.P (t.y r))
def D (r : ℝ) := (r : ℂ) • t.d r

def ψ (w : Wing) (r : ℝ) := pack w t.g t.P (t.y r)

def S (r : ℝ) := total t.g 0 t.P (t.y r)
def G (r : ℝ) := drive (t.par r) (t.u r, t.w r, (t.S r).2.2)
def dw (r : ℝ) := (deriv t.P.state (t.y r)).2.1

theorem S_eq (r : ℝ) : t.S r = stress t.g (t.y r) (t.u r) (t.gas r) := add_zero _

theorem evo (hr : r ∈ I) : Evolution t.g t.lam 0 t.P (t.y r) :=
  (t.red _ hr).evo (t.q_ne hr)

theorem dP (hr : r ∈ I) :
    HasDerivAt t.P.state (deriv t.P.state (t.y r)) (t.y r) :=
  ((t.red _ hr).reg.differentiableAt le_rfl).hasDerivAt

theorem X_eq (r : ℝ) :
    t.X r = ((t.u r, t.w r, -t.lam • (t.u r).1.1),
      t.lam • (t.u r).2 + (r : ℂ)^2 • t.d r) := by
  rw [X, fast_apply, knot, t.q, Complex.ofReal_neg, neg_neg, Complex.ofReal_pow]
  rfl

theorem fstX (r : ℝ) : (t.X r).1.1 = t.u r := by rw [X_eq]
theorem sndX (r : ℝ) : (t.X r).1.2.1 = t.w r := by rw [X_eq]

/-- Measurement used for normalization; sampled on r ∈ I, z > 0. -/
def sample (r z : ℝ) := (t.v, (r : ℂ) • t.X r, t.D r, (r : ℂ) • t.gas r z)

/-- Normalized to supremum one (only need ≤1 and a sample >1/2). -/
def Normal : Prop :=
  (∀ r ∈ I, ∀ z, 0 < z → ‖t.sample r z‖ ≤ 1) ∧
  ∃ r ∈ I, ∃ z, 0 < z ∧ 1/2 < ‖t.sample r z‖

theorem deafen (h : ∀ r ∈ I, ∀ z, 0 < z → t.sample r z = 0) :
    t.v = 0 ∧ ∀ y ∈ Ioo (-4) (t.p.c t.i), t.P.IsAt y 0 := by
  refine ⟨congrArg Prod.fst (h 1 ⟨by norm_num, by norm_num⟩ 1 zero_lt_one), fun y hy => ?_⟩
  obtain ⟨r, hr, rfl⟩ := t.covers hy
  have nz : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.1.ne'
  have g := h r hr 1 zero_lt_one
  have a : t.X r = 0 :=
    (smul_eq_zero_iff_right nz).mp (congrArg (fun x => x.2.1) g)
  have d : t.d r = 0 :=
    (smul_eq_zero_iff_right nz).mp (congrArg (fun x => x.2.2.1) g)
  rw [X_eq] at a
  exact ⟨Prod.ext (congrArg (fun x => x.1.1) a) (Prod.ext (congrArg (fun x => x.1.2.1) a) d),
    fun z hz => (smul_eq_zero_iff_right nz).mp (congrArg (fun x => x.2.2.2) (h _ hr z hz))⟩

/-! ## Scalar multiplication -/

private theorem scale_equations (c : ℂ) (hr : r ∈ I) :
    ReducedAt t.g t.lam 1 0 (c • t.P) (t.y r) ∧ FullAt t.g t.lam 0 (c • t.P) (t.y r) := by
  have reg := (t.red r hr).reg
  have dd : deriv (c • t.P).state (t.y r) = c • deriv t.P.state (t.y r) :=
    ((t.dP hr).const_smul c).deriv
  have st : (c • t.P).state (t.y r) = c • t.P.state (t.y r) := rfl
  have gas : (c • t.P).gas (t.y r) = c • t.P.gas (t.y r) := rfl
  have full : FullAt t.g t.lam 0 (c • t.P) (t.y r) := by
    rw [FullAt, curvature, total, dd, st, gas, Prod.smul_fst, stress_smul,
      Fields.state_zero, Pi.zero_apply, add_zero]
    refine Eq.trans ?_ (congrArg (c • ·) (t.S_eq r))
    rw [Prod.smul_snd, S,
      ← t.full r hr, curvature, ← map_smul]
    rfl
  refine ⟨⟨⟨reg.state.const_smul c, fun z hz => (reg.gas z hz).const_smul c,
    fun z hz e => by rw [gas, Pi.smul_apply, reg.band z hz e, smul_zero]⟩, fun _ =>
      full.evolution ?_ ?_⟩, full⟩
  · rw [dd, st, Prod.smul_fst, (t.evo hr).du, map_smul]
  intro z hz
  change _ = 0
  have d : fderiv ℝ (uncurry (c • t.P).gas) (t.y r, z) =
      c • fderiv ℝ (uncurry t.P.gas) (t.y r, z) :=
    (((reg.gas z hz).differentiableAt (by decide)).hasFDerivAt.const_smul c).fderiv
  rw [vlasov, d, gas, Pi.smul_apply, st, smul_apply,
    map_smul, map_smul, smul_comm _ c, smul_comm z c, ← smul_sub, ← smul_add, ← smul_sub]
  change c • vlasov .. = _
  rw [(t.evo hr).gas z hz, Fields.gas_zero, Pi.zero_apply, Pi.zero_apply, smul_zero]

private def scale (c : ℂ) : Track seed where
  toKey := t.toKey
  lam := t.lam
  hre := t.hre
  v := c • t.v
  P := c • t.P
  red _ hr := (t.scale_equations c hr).1
  full _ hr := (t.scale_equations c hr).2
  center := by
    rw [show (c • t.v, (0 : Data m)) = c • (t.v, 0) by symm; rw [Prod.smul_mk, smul_zero],
      map_smul]
    exact t.center.const_smul c
  terminal := by
    simpa only [smul_zero] using! t.terminal.const_smul c
  quiet e he := by
    rw [← show c • (0 : Gas m) = 0 from smul_zero _]
    refine ((t.quiet e he).const_smul c).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
    let d := ((t.deck hr).both tr).chart he
    rw [pack_chart (t.red _ (Key.sub hr)).reg d, pack_chart (t.scale_equations c (Key.sub hr)).1.reg d]
    rfl

private theorem scale_sample (c : ℂ) (r z : ℝ) :
    (t.scale c).sample r z = c • t.sample r z := by
  have x : (t.scale c).X r = c • t.X r := by
    rw [X, X, Prod.smul_mk]
    refine Prod.ext (map_smul (fast t.lam) c (t.M r)) ?_
    change t.lam • (c • _) + _ • (c • _) = c • knot ..
    rw [smul_comm _ c, smul_comm _ c, ← smul_add]
    rfl
  unfold sample
  rw [x]
  exact Prod.ext rfl (Prod.ext (smul_comm _ _ _) (Prod.ext (smul_comm _ _ _) (smul_comm _ _ _)))

end Track

/-! ## Energy band -/

def pitch (r z : ℝ) := Radial.energy (-(r^2)) z

def span (r : ℝ) := Icc (r^2/2) 4

section

variable {r z : ℝ}

theorem span_pos (hr : r ∈ I) (hz : z ∈ span r) : 0 < z :=
  (half_pos (pow_pos hr.1 _)).trans_le hz.1

theorem pitch_mul (r : ℝ) (hz : 0 < z) : pitch r z * z = z^2/2 + r^2 := by
  rw [pitch, Radial.energy_mul _ hz.ne', sub_neg_eq_add]

theorem pitch_pos (r : ℝ) (hz : 0 < z) : 0 < pitch r z :=
  pos_of_mul_pos_left (by rw [pitch_mul r hz]; positivity) hz.le

theorem bounds (hz : 0 < z) (he : pitch r z ∈ K) :
    r < 3/2 ∧ z ∈ span r := by
  have u : pitch r z ≤ 2 := he.2.trans (by norm_num)
  have a := pitch_mul r hz
  constructor
  · by_contra! h
    rarith [a, h, sq_nonneg (r-3/2), sq_nonneg (z-2), u*hz]
  · exact ⟨by rarith [a, sq_nonneg z, u*hz], by rarith [a, sq_nonneg r, sq_nonneg (z-4), u*hz]⟩

theorem Track.support {seed : Seed m} (t : Track seed) (hr : r ∈ I) (hz : 0 < z)
    (he : pitch r z ∉ K) : t.gas r z = 0 := by
  apply (t.red r hr).reg.band _ hz
  rw [t.q, ← pitch, abs_of_pos (pitch_pos r hz)]
  exact fun h => he (Ioo_subset_Icc_self h)

end

/-! ## Interior hyperpoints -/

/-- A point on the interval in r. -/
def Spot (r : Hy ℝ) : Prop := Ev (r ∈ I)

/-- Interior regime: appreciable r (can approach the center). -/
structure Warm (r : Hy ℝ) : Prop where
  spot : Spot r
  thick : ¬Tiny r

/-- Horizon regime: infinitesimal r. -/
structure Cold (r : Hy ℝ) : Prop where
  tiny : Tiny r
  pos : Ev (0 < r)

section

variable {r z : Hy ℝ}

theorem Spot.mem (h : Spot r) : Ev (r ∈ I) := h
theorem Spot.pos (h : Spot r) : Ev (0 < r) := h.mem.mono fun h => h.1

theorem Cold.halo (h : Cold r) : Near (𝓝[>] 0) r := h.tiny.near.within h.pos

theorem Cold.small (h : Cold r) : Ev (r ∈ J) := h.halo.mem (Ioo_mem_nhdsGT zero_lt_one)

theorem Cold.spot (h : Cold r) : Spot r := h.small.mono Key.sub

theorem Spot.split (h : Spot r) : Cold r ∨ Warm r :=
  (em (Tiny r)).imp (⟨·, h.pos⟩) (⟨h, ·⟩)

theorem Spot.loose (h : Spot r) : Loose r :=
  ⟨2, h.mem.mono fun h => (abs_of_pos h.1).trans_le h.2.le⟩

theorem Warm.near (h : Warm r) : ∃ x ∈ Ioc (0 : ℝ) 2, Near (𝓝 x) r := by
  obtain ⟨x, n⟩ := h.spot.loose.near
  obtain ⟨p, q⟩ := n.closed isClosed_Icc (h.spot.mem.mono fun h => Ioo_subset_Icc_self h)
  exact ⟨_, ⟨p.lt_of_ne (by rintro rfl; exact h.thick n), q⟩, n⟩

theorem Warm.inv (h : Warm r) : Loose r⁻¹ :=
  h.spot.loose.inv h.thick

theorem Warm.peel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (h : Warm r) {u : Hy E} (lo : Loose ((r : ℂ) • u)) : Loose u :=
  (h.inv.ofReal.smul lo).congr (h.spot.pos.mono fun p => by
    rw [Complex.ofReal_inv, inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr p.ne')])

theorem Warm.pitch (h : Warm r) (hz : Ev (z ∈ span r)) :
    ∃ Z, 0 < Z ∧ Near (𝓝 Z) z := by
  obtain ⟨_, ⟨p, _⟩, n⟩ := h.near
  obtain ⟨Z, _, w⟩ := isCompact_Icc.exists_near
    ((h.spot.mem.and hz).mono fun h => show z ∈ Icc 0 4 from ⟨(span_pos h.1 h.2).le, h.2.2⟩)
  exact ⟨_, (half_pos (pow_pos p _)).trans_le (((n.pow 2).div (Near.const _) (by norm_num)).le w
    (hz.mono fun g => g.1)), w⟩

end

namespace Track

variable {seed : Seed m} (t : Track seed)

theorem pack_at {r : ℝ} (hr : r ∈ J) (w : Wing) {e : ℝ} (he : e ∈ K) :
    t.ψ w r e = t.gas r (w.z (-(r^2)) e) := by
  rw [← t.q]
  exact pack_chart (t.red _ (Key.sub hr)).reg (((t.deck hr).both w).chart he)

theorem pack_cmp {r z : ℝ} (hr : r ∈ J) (hz : 0 < z) (c : ℂ) :
    ‖c • t.gas r z‖ ≤ max ‖c • t.ψ tr r‖ ‖c • t.ψ ta r‖ := by
  rw [norm_smul, norm_smul, norm_smul, ← mul_max_of_nonneg _ _ (norm_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact norm_gas (t.red _ (Key.sub hr)).reg (t.deck hr).base hz
    (fun | .tr => le_max_left .. | .ta => le_max_right ..)

/-! ## Initial boundedness for a single track -/

private theorem warm {r z : Hy ℝ} (hr : Warm r) (hz : Ev (0 < z)) :
    Loose (t.M r) ∧ Loose (t.gas r z) := by
  obtain ⟨R, ⟨p, b⟩, n⟩ := hr.near
  have ny := n.map_nhds (t.deriv R).continuousAt
  constructor
  · rcases b.lt_or_eq with b | eq
    · exact (ny.map_nhds (t.red _ ⟨p, b⟩).reg.state.continuousAt).loose
    subst R
    exact ((n.within (hr.spot.mem.mono fun h => h.2)).map t.center).loose
  by_cases he : Ev (pitch r z ∈ K)
  · have k := (hz.and he).mono fun h => bounds h.1 h.2
    obtain ⟨Z, zp, w⟩ := hr.pitch (k.mono And.right)
    have b := n.le (Near.const (3/2)) (k.mono fun g => g.1.le)
    exact ((ny.prodMk w).map_nhds
      ((t.red _ ⟨p, b.trans_lt (by norm_num)⟩).reg.gas Z zp).continuousAt).loose
  · exact Loose.zero.congr (((hr.spot.mem.and hz).and (ev_not.mpr he)).mono
      fun h => (t.support h.1.1 h.1.2 h.2).symm)

open Lens

private theorem norm_small {r : ℝ} (hr : r ∈ J) :
    ‖small (r^2) ^ 50‖ = r := by
  apply (sq_eq_sq₀ (norm_nonneg _) hr.1.le).mp
  rw [← norm_pow, ← pow_mul, show 50*2 = 100 from rfl, small_pow, Complex.norm_real,
    Real.norm_of_nonneg (sq_nonneg _)]

private theorem small_le {r : ℝ} (hr : r ∈ J) {n : ℕ} (hn : n ≤ 50) :
    ‖(r : ℂ)‖ ≤ ‖small (r^2) ^ n‖ := by
  rw [Complex.norm_of_nonneg hr.1.le, norm_pow]
  have a := norm_small hr
  rw [norm_pow] at a
  have l : ‖small (r^2)‖ ≤ 1 := le_of_not_gt fun h =>
    (one_lt_pow₀ h (by decide)).not_ge (a.trans_le hr.2.le)
  exact a.ge.trans (pow_le_pow_of_le_one (norm_nonneg _) l hn)

private theorem tighten {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {u : Hy E} {r : Hy ℝ} (hr : Cold r) {n : ℕ} (hn : n ≤ 50)
    (l : Loose (small (r^2)^n • u)) :
    Loose ((r : ℂ) • u) := by
  apply l.norm.dominates
  filter_upwards [hr.small] with _ hr
  rw [norm_smul, norm_smul]
  exact mul_le_mul_of_nonneg_right (small_le hr hn) (norm_nonneg _)

private theorem initial (out : Listens t.p t.i t.P 0)
    {r z : Hy ℝ} (hr : Spot r) (hz : Ev (0 < z)) :
    Loose ((r : ℂ) • t.M r) ∧ Loose ((r : ℂ) • t.gas r z) := by
  have w := hr.loose.ofReal
  rcases hr.split with h | h
  · obtain ⟨_, m⟩ := out.bounded
    have v : Loose (view t.p t.i t.P (r^2)) := ⟨_, (h.halo.map clock).ev m⟩
    simp only [view, weight_apply] at v
    have tr : Loose ((r : ℂ) • t.ψ tr r) := w.smul v.snd.fst
    have ta : Loose ((r : ℂ) • t.ψ ta r) := tighten h (show 10 ≤ _ by decide) v.snd.snd
    exact ⟨(w.smul v.fst.fst).pair ((tighten h (by decide) v.fst.snd.fst).pair
      (tighten h le_rfl v.fst.snd.snd)), (tr.norm.max ta.norm).dominates
      ((h.small.and hz).mono fun g => t.pack_cmp g.1 g.2 _)⟩
  · obtain ⟨a, b⟩ := t.warm h hz
    exact ⟨w.smul a, w.smul b⟩

private theorem sample_loose (out : Listens t.p t.i t.P 0)
    {r z : Hy ℝ} (hr : Spot r) (hz : Ev (0 < z)) :
    Loose (t.sample r z) := by
  obtain ⟨m, g⟩ := t.initial out hr hz
  have d := m.snd.snd
  have w := hr.loose.ofReal
  have knot := ((Loose.const t.lam).smul m.fst.snd).add ((w.mul w).smul d)
  refine (Loose.const t.v).pair (Loose.pair ?_ (d.pair g))
  refine (((Loose.const (fast t.lam)).apply m).pair knot).congr (.of_forall ?_)
  intro
  symm
  rw [X, Spec.knot, Prod.smul_mk, map_smul, t.q, Complex.ofReal_neg, neg_neg,
    Complex.ofReal_pow, sq, smul_add, smul_comm _ t.lam,
    smul_comm (r : ℂ) ((r : ℂ) * r)]
  rfl

private theorem normalize (out : Listens t.p t.i t.P 0)
    (live : ¬(t.v = 0 ∧ ∀ y ∈ Ioo (-4) (t.p.c t.i), t.P.IsAt y 0)) :
    ∃ c, (t.scale c).Normal := by
  let S := (fun p : ℝ × ℝ => ‖t.sample p.1 p.2‖) '' (I ×ˢ Ioi 0)
  obtain ⟨_, _, k⟩ := Loose.uniform (fun p => p ∈ I ×ˢ Ioi 0)
    (fun p => t.sample p.1 p.2) fun _ h =>
      t.sample_loose out (h.mono fun g => g.1) (h.mono fun g => g.2)
  have bound : BddAbove S := ⟨_, by rintro _ ⟨_, h, rfl⟩; exact ev_const.mp k _ h⟩
  have j (r : ℝ) (hr : r ∈ I) (z : ℝ) (hz : 0 < z) :
      ‖t.sample r z‖ ≤ sSup S := le_csSup bound ⟨(r, z), ⟨hr, hz⟩, rfl⟩
  have pos : 0 < sSup S := lt_of_not_ge fun h => live (t.deafen
    (fun r hr z hz => norm_le_zero_iff.mp ((j r hr z hz).trans h)))
  have nonempty : S.Nonempty :=
    ⟨_, (1, 1), ⟨show (1 : ℝ) ∈ I from ⟨by norm_num, by norm_num⟩, (show (0 : ℝ) < 1 from zero_lt_one)⟩, rfl⟩
  obtain ⟨_, ⟨⟨r, z⟩, ⟨hr, hz⟩, rfl⟩, w⟩ := exists_lt_of_lt_csSup nonempty (half_lt_self pos)
  refine ⟨(Complex.ofReal (sSup S))⁻¹, fun r hr z hz => ?_, r, hr, z, hz, ?_⟩
  · rw [scale_sample, norm_smul, norm_inv, Complex.norm_of_nonneg pos.le, inv_mul_le_iff₀ pos, mul_one]
    exact j r hr z hz
  · rw [scale_sample, norm_smul, norm_inv, Complex.norm_of_nonneg pos.le, lt_inv_mul_iff₀ pos, mul_one_div]
    exact w

private theorem obtain_track (p : Pair) (i : Bool) (lam : ℂ) (bad : ¬Clear p i lam seed) :
    ∃ t : Track seed, t.p = p ∧ t.i = i ∧ t.lam = lam ∧ t.Normal := by
  obtain ⟨v, bad⟩ := not_forall.mp bad
  obtain ⟨P, bad⟩ := not_forall.mp bad
  obtain ⟨s, live⟩ := Classical.not_imp.mp bad
  let k : Key := ⟨p, i, s.valid⟩
  have j := s.out.outputs.2.comp clock
  let t : Track seed :=
    { toKey := k
      lam := lam
      hre := s.re
      v := v
      P := P
      center := s.inb.1.comp k.enters
      red := fun _ hr => (s.inb.2 _ (k.interior hr)).mono (by decide)
      full := fun _ hr => s.full _ (k.interior hr)
      terminal := s.out.outputs.1.comp clock
      quiet := fun e _ => by
        have z := ((Packet.eval e).continuous.tendsto _).comp j
        simpa only [Prod.snd_zero, map_zero, Function.comp_def, Packet.eval_apply] using! z }
  obtain ⟨c, h⟩ := t.normalize s.out live
  exact ⟨_, rfl, rfl, rfl, h⟩

end Track

/-! ## High-frequency contradiction setup -/

/-- A hyperfamily of backgrounds in an arc chart. -/
def Circle (k : Hy Key) : Prop :=
  ∃ (E : Pair.Arc.Ext) (A : Set ℂ) (a₀ : ℝ) (a : Hy ℝ), ∃ ρ > 0, ∃ ε > 0,
    E.Good A ρ ε ∧ IsOpen A ∧ (a₀ : ℂ) ∈ A ∧ Near (𝓝 a₀) a ∧
    Ev (E.Realizes k.i k.p a)

private theorem circle_arc {G : ℝ → Pair} {i : Bool} {L : ℝ}
    (arc : Pair.Arc G i L) {k : Hy Key} {a : Hy ℝ}
    (fit : Ev (a ∈ Icc 0 L ∧ k.p = G a ∧ k.i = i)) :
    Circle k := by
  obtain ⟨a₀, p, n⟩ := isCompact_Icc.exists_near (fit.mono And.left)
  obtain ⟨r, hr, ρ, hρ, ε, hε, E, g, s⟩ := arc.extension a₀ p
  refine ⟨E, _, a₀, a, ρ, hρ, ε, hε, g, Metric.isOpen_ball, Metric.mem_ball_self hr, n, ?_⟩
  filter_upwards [fit, n.cofReal.mem (Metric.ball_mem_nhds _ hr)] with _ f mem
  rw [f.2.1, f.2.2]
  exact s _ mem

variable {seed : Seed m}

structure Loud (t : Hy (Track seed)) : Prop where
  seeds : Seeds m seed
  circle : Circle t.toKey
  normal : Ev t.Normal
  high : Near atTop ‖t.lam‖

theorem high_of_quiet
    (done : ∀ (m : ℕ) (seed : Seed m) (t : Hy (Track seed)), ¬Loud t) :
    High := by
  intro G i L arc m seed seeds
  by_contra! bad
  obtain ⟨R, n⟩ := exists_near (atTop : Filter ℝ)
  have q : Ev (∃ (a : ℝ) (t : Track seed),
      (a ∈ Icc 0 L ∧ t.p = G a ∧ t.i = i) ∧ t.Normal ∧ R < ‖t.lam‖) := by
    refine .of_forall ?_
    intro
    obtain ⟨a, g, lam, lt, b⟩ := bad R
    obtain ⟨_, p, h, e, w⟩ := Track.obtain_track _ _ _ b
    exact ⟨a, _, ⟨g, p, h⟩, w, e.symm ▸ lt⟩
  obtain ⟨a, q⟩ := ev_exists.mp q
  obtain ⟨t, q⟩ := ev_exists.mp q
  apply done m seed t
  exact ⟨seeds, circle_arc arc (q.mono And.left), q.mono (fun h => h.2.1),
    tendsto_atTop_mono' _ (q.mono fun h => h.2.2.le) n⟩

namespace Loud

variable {t : Hy (Track seed)} (h : Loud t) {r z : Hy ℝ}
include h

theorem huge (c : ℝ) : Ev (c < ‖t.lam‖) := h.high.ev (eventually_gt_atTop _)

theorem nz : Ev (t.lam ≠ 0) := (h.huge 0).mono fun g => norm_pos_iff.mp g

theorem tiny : Tiny t.lam⁻¹ := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simp only [norm_inv]
  exact h.high.tendsto.inv_tendsto_atTop

theorem sample (hr : Spot r) (hz : Ev (0 < z)) : Loose (t.sample r z) :=
  ⟨1, (h.normal.and (hr.mem.and hz)).mono fun g => g.1.1 _ g.2.1 _ g.2.2⟩

theorem roughX (hr : Spot r) : Loose ((r : ℂ) • t.X r) :=
  (h.sample hr (.of_forall zero_lt_one)).snd.fst

theorem roughD (hr : Spot r) : Loose (t.D r) :=
  (h.sample hr (.of_forall zero_lt_one)).snd.snd.fst

theorem roughM (hr : Spot r) : Loose ((r : ℂ) • t.M r) := by
  have x := (h.roughX hr).fst
  simp only [Track.X_eq, Prod.smul_mk] at x
  exact x.fst.pair (x.snd.fst.pair (h.roughD hr))

theorem roughGas (hr : Spot r) (hz : Ev (0 < z)) :
    Loose ((r : ℂ) • t.gas r z) :=
  (h.sample hr hz).snd.snd.snd

theorem warmX (hr : Warm r) : Loose (t.X r) := hr.peel (h.roughX hr.spot)
theorem warmd (hr : Warm r) : Loose (t.d r) := hr.peel (h.roughD hr.spot)

theorem warmGas (hr : Warm r) (hz : Ev (0 < z)) :
    Loose (t.gas r z) :=
  hr.peel (h.roughGas hr.spot hz)

theorem roughPacket (hr : Ev (r ∈ J)) (w : Wing) (e : Hy ℝ) (he : Ev (e ∈ K)) :
    Loose ((r : ℂ) • t.ψ w r e) := by
  have p : Ev (0 < w.z (-(r^2)) e) := by
    filter_upwards [hr, he] with _ hr he
    rw [← t.q]; exact (((t.deck hr).both w).chart he).pos
  apply (h.roughGas (hr.mono Key.sub) p).congr
  filter_upwards [hr, he] with _ hr he
  rw [t.pack_at hr w he]

theorem impossible
    (v : Tiny t.v)
    (x : ∀ r : Hy ℝ, Spot r → Tiny (t.X r))
    (d : ∀ r : Hy ℝ, Spot r → Tiny (t.D r))
    (g : ∀ r z : Hy ℝ, Spot r → Ev (0 < z) → Tiny (t.gas r z)) :
    False := by
  obtain ⟨r, j⟩ := ev_exists.mp (h.normal.mono fun n => n.2)
  have p : Spot r := j.mono And.left
  obtain ⟨z, k⟩ := ev_exists.mp (j.mono And.right)
  have w := p.loose.ofReal
  have b : Tiny (t.sample r z) :=
    v.pair ((w.smulT (x _ p)).pair ((d _ p).pair (w.smulT (g _ _ p (k.mono And.left)))))
  have a := b.lt (show (0 : ℝ) < 1/2 by norm_num)
  exact ev_const.mp ((a.and k).mono fun g => lt_asymm g.1 g.2.2)

end Loud

/-! ## Metric dynamics -/

/-- RHS of X' (in y). -/
def response (p : Params) : (Line m × TF m × Source m) →L[ℂ] Line m :=
  let x := via fstL fstL
  let dr := joinL (via fstL x) (joinL (via fstL (via sndL x))
    (via sndL (via sndL (via sndL sndL))))
  joinL (via (rapid p) (joinL x sndL))
    ((-p.l) • via sndL fstL + via (drive p) dr - via fstL sndL)

theorem cont_response : Continuous (response (m := m)) := by
  apply Differentiable.continuous (𝕜 := ℂ)
  intro p
  unfold response
  refine Lens.joint (Lens.link ((contDiff_rapid.differentiable (by decide)) p)
    (differentiableAt_const _))
    ((DifferentiableAt.fun_add
      (DifferentiableAt.fun_smul ?_ (differentiableAt_const _))
      (Lens.link (contDiff_drive.differentiable (by decide) p)
        (differentiableAt_const _))).sub (differentiableAt_const _))
  exact differentiableAt_id.snd.snd.fst.neg

theorem response_eq (p : Params) (x : Line m) (d : TF m) (s : Source m) :
    response p (x, d, s) =
      (rapid p (x.1, d, s), (-p.l) • x.2 + drive p (x.1.1, x.1.2.1, s.2.2) - d) := rfl

namespace Track

variable (t : Track seed) {r : ℝ}

/-- Regular RHS. -/
def R (r : ℝ) :=
  ((r : ℂ) * t.speed r) • response (t.par r) (t.X r, t.d r, t.S r)

theorem derivX (hr : r ∈ I) : HasDerivAt t.X (-t.R r) r := by
  apply ((((t.red r hr).fast (t.full _ hr) le_rfl (t.q_ne hr)).prodMk
    ((t.red _ hr).knot (t.frozen _) le_rfl (t.q_ne hr))).scomp r (t.deriv r)).congr_deriv
  rw [R, response_eq, t.fstX, t.sndX, ← Complex.coe_smul, Complex.ofReal_mul,
    Complex.ofReal_neg, neg_mul, mul_comm, neg_smul]
  rfl

theorem derivU (hr : r ∈ I) :
    HasDerivAt t.u
      ((-(t.speed r : ℂ)) • du (t.par r).l ((r : ℂ) • t.M r)) r := by
  apply ((deriv_fst (t.dP hr)).scomp r (t.deriv r)).congr_deriv
  rw [(t.evo hr).du, map_smul, smul_smul, ← Complex.coe_smul, Complex.ofReal_mul, Complex.ofReal_neg]
  rfl

theorem dw_eq (hr : r ∈ I) :
    (t.g.q (t.y r) : ℂ) • t.dw r =
      (r : ℂ) • (-(t.speed r : ℂ)⁻¹) • (t.R r).1.2.1 := by
  have h := deriv_fst (deriv_snd (deriv_fst (t.derivX hr)))
  simp_rw [t.sndX] at h
  have e := h.unique ((deriv_fst (deriv_snd (t.dP hr))).scomp r (t.deriv r))
  have eq : (t.R r).1.2.1 = (t.speed r * (r : ℂ)) • t.dw r := by
    rw [Prod.fst_neg, Prod.snd_neg, Prod.fst_neg, ← Complex.coe_smul, Complex.ofReal_mul,
      Complex.ofReal_neg, neg_mul, neg_smul] at e
    exact neg_inj.mp e
  rw [t.q, Complex.ofReal_neg, Complex.ofReal_pow, eq, neg_smul, neg_smul,
    mul_smul, inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr (t.pos _).ne'), sq, mul_smul, smul_neg]

end Track

def Key.rate (k : Key) (r : ℝ) := k.speed r / r

namespace Track

variable (t : Track seed) {r : ℝ}

def follow (r : ℝ) :=
  (t.rate r : ℂ) • (alpha 0 (t.par r) • t.d r - t.G r)

theorem derivd (hr : r ∈ I) :
    HasDerivAt t.d ((t.lam * t.rate r) • t.d r + t.follow r) r := by
  apply (((deriv_snd (deriv_snd (t.dP hr))).scomp r (t.deriv r))).congr_deriv
  have e : (-(t.speed r : ℂ)) * r = -(t.rate r : ℂ) * (-(t.g.q (t.y r) : ℂ)) := by
    rw [Key.rate, t.q, Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_pow]
    have nr : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.1.ne'
    field_simp
  rw [← Complex.coe_smul, Complex.ofReal_mul, Complex.ofReal_neg, e, mul_smul, (t.evo hr).dd]
  change _ • (-alpha t.lam (t.par r) • t.d r + t.G r) = _
  rw [show alpha t.lam (t.par r) = t.lam + alpha 0 (t.par r) by unfold alpha; ring, follow]
  module

def gamma (r : ℝ) :=
  (1 + t.speed r * (t.lam + alpha 0 (t.par r))) / (r : ℂ)

theorem derivD (hr : r ∈ I) :
    HasDerivAt t.D (t.gamma r • t.D r - (t.speed r : ℂ) • t.G r) r := by
  have j : HasDerivAt (fun r : ℝ => (r : ℂ)) 1 r := by
    simpa only [Complex.ofReal_one] using (hasDerivAt_id' r).ofReal_comp
  apply (j.smul (t.derivd hr)).congr_deriv
  have nr : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.1.ne'
  rw [D, gamma, smul_smul, div_mul_cancel₀ _ nr, follow,
    smul_add, smul_smul, mul_comm t.lam, ← mul_assoc, smul_smul,
    Key.rate, Complex.ofReal_div, mul_div_cancel₀ _ nr]
  module

theorem hush
    (l : ∃ x, Tendsto t.X (𝓝[>] 0) (𝓝 x))
    (s : Tendsto (fun r => (t.S r).2.1) (𝓝[>] 0) (𝓝 0))
    (q : Tendsto (fun r => (t.g.q (t.y r) : ℂ) • t.dw r) (𝓝[>] 0) (𝓝 0))
    (d : Tendsto (fun r : ℝ => (r : ℂ)^2 • t.d r) (𝓝[>] 0) (𝓝 0)) :
    Tendsto t.X (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨x, l⟩ := l
  have w := l.fst_nhds.snd_nhds.fst_nhds
  simp_rw [t.sndX] at w
  have a : Tendsto t.y (𝓝[>] 0) (𝓝 (t.p.c t.i)) := by
    rw [← t.zero]
    exact (t.deriv 0).continuousAt.continuousWithinAt
  have h : ∀ᶠ y in map t.y (𝓝[>] 0), FullAt (t.p.rad t.i) t.lam 0 t.P y :=
    eventually_map.mpr ((eventually_mem_set.mpr
      (Ioo_mem_nhdsGT (show (0 : ℝ) < 2 by norm_num))).mono t.full)
  have wt := limit_watch t.hp a h (tendsto_map'_iff.mpr t.terminal)
    (w := x.1.2.1) (t := 0) (tendsto_map'_iff.mpr w) (tendsto_map'_iff.mpr s)
    (tendsto_map'_iff.mpr q)
  rw [watch_zero t.hp t.hre _ wt] at w
  have v : Tendsto t.u (𝓝[>] 0) (𝓝 0) := t.terminal
  rw [funext t.X_eq]
  simpa only [Prod.fst_zero, Prod.snd_zero, smul_zero, add_zero] using!
    ((v.prodMk_nhds (w.prodMk_nhds (v.fst_nhds.fst_nhds.const_smul (-t.lam)))).prodMk_nhds
      ((v.snd_nhds.const_smul t.lam).add d))

def startX : Line m :=
  let c := t.centerM
  ((c.1, c.2.1, -t.lam • c.1.1.1), t.lam • c.1.2 + (4 : ℂ) • c.2.2)

theorem entersX : Tendsto t.X (𝓝[<] 2) (𝓝 t.startX) := by
  rw [funext t.X_eq]
  have r := (show Tendsto id (𝓝[<] (2 : ℝ)) (𝓝 2) from
    tendsto_id.mono_left nhdsWithin_le_nhds).ofReal.pow 2
  norm_num at r
  have u := t.center.fst_nhds
  exact (u.prodMk_nhds (t.center.snd_nhds.fst_nhds.prodMk_nhds
    (u.fst_nhds.fst_nhds.const_smul (-t.lam)))).prodMk_nhds
      ((u.snd_nhds.const_smul t.lam).add (r.smul t.center.snd_nhds.snd_nhds))

theorem entersD : Tendsto t.D (𝓝[<] 2) (𝓝 ((2 : ℂ) • t.centerM.2.2)) := by
  have r := (show Tendsto id (𝓝[<] (2 : ℝ)) (𝓝 2) from
    tendsto_id.mono_left nhdsWithin_le_nhds).ofReal
  norm_num at r
  exact r.smul t.center.snd_nhds.snd_nhds

end Track

/-- High-frequency center-column estimate recovers the remaining
data once the regular variables are tiny. -/
theorem Loud.recover {t : Hy (Track seed)} (h : Loud t)
    (x : ∀ r : Hy ℝ, Spot r → Tiny (t.X r)) :
    Tiny t.v ∧ Tiny t.centerM.2.2 := by
  obtain ⟨r, hr, near⟩ := cadential (.of_forall fun [_] => t.entersX)
    (.of_forall (show (0 : ℝ) < 2 by norm_num))
  have u : Tiny t.startX := (x r hr).unadd (by simpa using near.neg)
  obtain ⟨C, p, k⟩ := h.seeds.high
  have e := (Loose.const C).mulT ((u.fst.fst.norm.add u.fst.snd.snd.norm).add u.snd.norm)
  suffices Tiny (‖t.v‖ + ‖t.centerM.2.2‖) from
    ⟨this.dominates (.of_forall (le_add_of_nonneg_right (norm_nonneg _))),
      this.dominates (.of_forall (le_add_of_nonneg_left (norm_nonneg _)))⟩
  apply e.of_le
  filter_upwards [h.huge C, h.huge 1] with _ hc h1
  constructor
  · exact add_nonneg (norm_nonneg _) (norm_nonneg _)
  · dsimp only [Track.startX]
    rw [norm_smul, norm_neg]
    exact (add_le_add_left (le_mul_of_one_le_left (norm_nonneg _) h1.le) _).trans
      (k t.lam t.hre hc t.v)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.Run.Piccolo
