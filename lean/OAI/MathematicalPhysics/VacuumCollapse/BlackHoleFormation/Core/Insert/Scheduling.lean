module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Insert.Script
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Reed.API
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Symphony.SphereCycles
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.GasPaceAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Rowing.Trial
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.EdgeFacts

/-!
# Effective scheduling

Proof of the Symphony cycles API:

* periodic refinement criterion and its proof, and
* scheduling of steady loops to which refinement applies.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Insert

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

/-!
## Periodic refinements of entire families

Turn steady loops `Cycles` into loops of periodic geometries finite but
arbitrarily long (family `Accent`), hitting the angular return goal
at every member at the end of the homotopy.

The following specifies suitable inputs to this last effective construction.
The steady geometries are sampled from a Reed family. The cycle peaks at
full volume, starts at volume zero. This volume parameter also serves as
a fade-in for message modulation: the anchor stays exactly constant.
Gain is the positive rate `μ` for the background radial fields.

Script degrees are written `p.n`, `p.m` etc. The bare letters m n l k
in map regularity budgets refer to different quantities. Our station
inputs have high budget m. We take GasPace from compatible compact
slabs, using pace control at l and receiving output at n. This n is
adequate at E edge budget J (this may be higher than requested j) and
high enough to receive the geometry later at the desired budget k.
-/

section
open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix
open Set Filter
open scoped ContDiff Topology
open SmoothBranching.Geometry SmoothBranching.Bichar
open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
sb_fix_matrix
open SmoothBranching.Ultra SmoothBranching.World SmoothBranching.Sphere SmoothBranching.Cyl SmoothBranching.Render Symphony
open scoped SmoothBranching.Render.ModuleShortcut

def settings (c : Cycles) := range (Function.uncurry c.setting)

lemma setting_mem (c : Cycles) (r u) : c.setting r u ∈ settings c := ⟨(r, u), rfl⟩

lemma start_mem (c : Cycles) : c.start ∈ settings c := setting_mem ..

def volume (x : Steer.Par) := x.2.1 3
def gain (x : Steer.Par) := x.2.2^2

structure Loaded (p : Script) (Q : Stat.Target) (m J : ℕ) (F : Reed.Song p.depth)
    (c : Cycles) : Prop where
  large : 24 ≤ J
  budget : p.depth ≤ J
  compact : IsCompact (settings c)
  valid : F.Valid m J p.n
  member : ∀ x ∈ settings c, F.Plays m J p.n x
  seed : c.seed = F.base.seed
  idle : ∀ x ∈ settings c, x.2.1 2 = 0
  clipped : ∀ x ∈ settings c, p.Good Q (gain x)
  start : volume c.start = 0
  peak (u) : volume (c.setting 0 u) = 1

/-- The periodic refinement task at these high and low budgets. -/
def Refinement (m k J : ℕ) : Prop :=
  ∀ {p : Script} {Q : Stat.Target} {F : Reed.Song p.depth} {c : Cycles},
    Loaded p Q m J F c →
    ∀ B, ∀ δ > (0 : ℝ), ∃ a, Accent Q B c k J δ a

/-!
## Playing the periodic implant

* Choose a sufficiently high stationary seed budget for the desired gas
  output budget, by the gas pacing lemma.
* At log-time seam `T i = i log(2)`, send messages at phase
  `-T i / T q` for echo count `q`. Set the spatial scale `d` so that
  `d^m = (T q)⁻¹`. Then messages change by `O(d^(gap+m))` per step;
  this is at least order `depth+1`, and at that order we get approximation
  on local windows centered on the seam, between periodic output and ideal stationary input.
* In an ultra-limit this suffices for the periodic implant criterion:
  at every window the geometry locally shadows a nearby stationary input
  to high order, after dividing errors by `d^depth`; the message
  phase is also right in the limit.
-/

namespace Pacing
open SmoothBranching.Extensions SmoothBranching.Ultra.Extensions

open SmoothBranching.Stat (Album)
local notation "α" => cut 0.206
local notation "T" => Cyl.shift

variable {p : Script}

def msg (p : Script) (χ d : ℝ) (q : ℕ) (i : ℤ) :=
  p.send χ d (-T i / T q)

lemma msg_period {χ d : ℝ} {q : ℕ} (h : 0 < T q) : Function.Periodic (msg p χ d q) (q : ℤ) := by
  intro i
  rw [msg, shift_add, neg_add, ← sub_eq_add_neg, sub_div, div_self h.ne']
  exact (p.periodic_send χ d).sub_eq _

lemma tick_le_one : T 1 ≤ 1 := by
  simpa [Cyl.shift, show (2 : ℝ)-1=1 by norm_num] using
    Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ)<2)

lemma bounds (p : Script) :
    ∃ B C : ℝ, ∀ {χ d : ℝ} {q : ℕ}, χ ∈ Icc (-1) 1 → d ∈ Icc 0 1 → T q = (d^p.m)⁻¹ →
      ∀ i, ‖msg p χ d q i‖ ≤ B * max |χ| d ∧
        dist (msg p χ d q (i+1)) (msg p χ d q i) ≤ C * d^(p.depth+1) := by
  have hk : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨B, hb⟩ := p.cd_send.contDiffOn.exists_lipschitzOnWith (by decide)
    ((convex_Icc ..).prod ((convex_Icc ..).prod (convex_Icc ..)))
    (show IsCompact (Icc (-1 : ℝ) 1 ×ˢ _) from isCompact_Icc.prod hk)
  obtain ⟨C, hc⟩ := p.cd_quiet.contDiffOn.exists_lipschitzOnWith (by decide)
    ((convex_Icc ..).prod (convex_Icc ..)) hk
  refine ⟨B, C, fun {χ d q} hχ hd hq i => ?_⟩
  let t := -T i / T q
  let r := Int.fract t
  have hr : 0 ≤ r := Int.fract_nonneg t
  have hr' : r ≤ 1 := (Int.fract_lt_one t).le
  let a := T 1 / T q
  have ea : a = T 1 * d^p.m := by unfold a; rw [hq, div_inv_eq_mul]
  have ha : 0 ≤ a := ea ▸ mul_nonneg (shift_pos zero_lt_one).le (pow_nonneg hd.1 _)
  have ha' : a ≤ d^p.m := by
    rw [ea]
    refine mul_le_of_le_one_left (pow_nonneg hd.1 _) ?_
    exact tick_le_one
  have hr₀ : r ∈ Icc (-1) 1 := ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans hr, hr'⟩
  have hr₁ : r-a ∈ Icc (-1) 1 :=
    ⟨neg_le_sub_iff_le_add.mpr
      ((ha'.trans (pow_le_one₀ hd.1 hd.2)).trans (le_add_of_nonneg_left hr)),
      (sub_le_self _ ha).trans hr'⟩
  have e₀ := (p.periodic_send χ d).sub_zsmul_eq (x := t) ⌊t⌋
  have e₁ := (p.periodic_send χ d).sub_zsmul_eq (x := t-a) ⌊t⌋
  rw [zsmul_eq_mul, mul_one] at e₀ e₁
  rw [sub_right_comm] at e₁
  rw [msg, ← e₀, msg, shift_add, neg_add, ← sub_eq_add_neg, sub_div, ← e₁]
  constructor
  · have h := hb.dist_le_mul (χ, d, r) ⟨hχ, hd, hr₀⟩ (0, 0, r)
      ⟨⟨by norm_num, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩, hr₀⟩
    change dist (p.send χ d r) (p.send 0 0 r) ≤ _ at h
    simpa only [p.send_zero, dist_zero_right, Prod.dist_eq, Real.norm_eq_abs,
      dist_self, abs_of_nonneg hd.1, max_eq_left hd.1] using! h
  · have h := hc.dist_le_mul (d, r-a) ⟨hd, hr₁⟩ (d, r) ⟨hd, hr₀⟩
    rw [Prod.dist_eq (x := (d, _)), dist_self, max_eq_right dist_nonneg, Real.dist_eq,
      sub_right_comm, sub_self, zero_sub, abs_neg, abs_of_nonneg ha] at h
    rw [dist_eq_norm, p.send_sub, norm_smul, ← dist_eq_norm,
      Real.norm_of_nonneg (pow_nonneg hd.1 _)]
    have hdegree : p.depth+1 ≤ p.gap+p.m := by
      have := p.large
      unfold Script.depth Script.gap Script.m Bill.z Bill.b Bill.m
      omega
    refine (mul_le_mul_of_nonneg_left
      (h.trans (mul_le_mul_of_nonneg_left ha' C.coe_nonneg)) (pow_nonneg hd.1 _)).trans ?_
    rw [mul_left_comm, ← pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hd.1 hd.2 hdegree) C.coe_nonneg

/-!
### Matching the tempo to the price objective

Choose placement L high and index j high as requested. We need
`L ≤ χ/d^e ≤ 2L`, or equivalently `(L/χ)^50 ≤ T ≤ (2L/χ)^50`.
Since our discretization of T has mesh less than one this is easy.
-/

lemma allocate {x : ℝ} (hx : 1 ≤ x) :
    ∃ q : ℕ, 0 < q ∧ x ≤ T q ∧ T q ≤ 2*x := by
  have h := shift_pos zero_lt_one
  have xp := one_pos.trans_le hx
  let q := ⌈x / T 1⌉₊
  refine ⟨q, Nat.ceil_pos.mpr (div_pos xp h), ?_⟩
  rw [show T q = q * T 1 by simp [Cyl.shift]]
  refine ⟨(div_le_iff₀ h).mp (Nat.le_ceil _), ?_⟩
  have le : (q : ℝ) ≤ x / T 1 + 1 := (Nat.ceil_lt_add_one (div_pos xp h).le).le
  refine (mul_le_mul_of_nonneg_right le h.le).trans ?_
  rw [add_mul, one_mul, div_mul_cancel₀ _ h.ne', two_mul]
  exact add_le_add le_rfl (tick_le_one.trans hx)

def width (p : Script) (q : ℕ) := T q ^ (-(p.m : ℝ)⁻¹)

lemma m_pos (p : Script) : 0 < p.m := Nat.mul_pos (by decide) p.large

lemma metronome (p : Script) (B : Challenge) (n : ℕ) :
    ∃ q : ℕ, ∃ z : Tune,
      let d := width p q
      0 < q ∧ B.chases z.L z.j ∧ z.Valid (T q) ∧ z.β = d^p.e * T q ∧
      n ≤ z.j ∧ n ≤ T q ∧ T q = (d^p.m)⁻¹ ∧ n ≤ z.χ / d^p.e := by
  obtain ⟨L, f, hL, hn⟩ :=
    (B.often.and ((eventually_ge_atTop 1).and (eventually_ge_atTop (n : ℝ)))).exists
  obtain ⟨j, hit, hj, hjn⟩ :=
    (f.and_eventually ((eventually_ge_atTop 1).and (eventually_ge_atTop n))).exists
  let χ := 1 / (200 * j : ℝ)
  have hden : 1 ≤ (200 * j : ℝ) := one_le_mul_of_one_le_of_one_le
    (by norm_num) (by exact_mod_cast hj)
  have hχ : 0 < χ := one_div_pos.mpr (one_pos.trans_le hden)
  have hx : L ≤ L/χ := by
    rw [show χ = 1 / (200 * j : ℝ) from rfl, one_div, div_inv_eq_mul]
    exact le_mul_of_one_le_right (zero_le_one.trans hL) hden
  have hX : L/χ ≤ (L/χ)^50 := le_self_pow₀ (hL.trans hx) (by decide)
  obtain ⟨q, hq, ha, hb⟩ := allocate ((hL.trans hx).trans hX)
  have t := shift_pos (show (0 : ℤ) < q by exact_mod_cast hq)
  let d := width p q
  have hd : 0 < d^p.e := pow_pos (Real.rpow_pos_of_pos t _) _
  have per : T q = (d^p.m)⁻¹ := by
    unfold d width
    rw [Real.rpow_neg t.le, inv_pow, Real.rpow_inv_natCast_pow t.le (m_pos p).ne', inv_inv]
  have per' : T q = (1 / d^p.e)^50 := by
    rw [one_div, inv_pow, ← pow_mul, show p.e*50 = p.m by
      unfold Script.e Script.m Bill.m; omega]
    exact per
  have lo : L/χ ≤ 1 / d^p.e :=
    le_of_pow_le_pow_left₀ (by decide) (one_div_pos.mpr hd).le (ha.trans_eq per')
  have hi : 1 / d^p.e ≤ (2*L)/χ := by
    rw [mul_div_assoc]
    refine le_of_pow_le_pow_left₀ (by decide : 50 ≠ 0)
      (mul_nonneg (by norm_num) (zero_le_one.trans (hL.trans hx))) ?_
    rw [← per', mul_pow]
    exact hb.trans (mul_le_mul_of_nonneg_right
      (le_self_pow₀ (by norm_num) (by decide))
      (zero_le_one.trans ((hL.trans hx).trans hX)))
  rw [div_le_div_iff₀ hχ hd, one_mul] at lo
  rw [div_le_div_iff₀ hd hχ, one_mul] at hi
  refine ⟨q, ⟨j, L, d^p.e * T q⟩, hq, hit, ⟨hj, hL, ?_⟩, rfl, hjn,
    (((hn.trans hx).trans hX).trans ha), per, hn.trans ((le_div_iff₀ hd).mpr lo)⟩
  show χ * T q ≤ 2 * (d^p.e * T q) * L
  exact (mul_le_mul_of_nonneg_right hi t.le).trans_eq (by ring)

lemma tempo (p : Script) (B : Challenge) :
    ∃ (q : Hy ℕ) (d : Hy ℝ) (z : Hy Tune),
      Ev (0 < q) ∧
      Ev (B.chases z.L z.j ∧ z.Valid (T q) ∧ z.β = d^p.e * T q) ∧
      Tempo p d (T q) z.χ := by
  choose q z good using metronome p B
  have hj : Tendsto (fun i => (z i).j) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun i => (good i).2.2.2.2.1) tendsto_id
  have quiet : Tendsto (fun i => (z i).χ) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop.comp hj).const_mul_atTop (by norm_num))
  have dur : Tendsto (fun i => T (q i)) atTop atTop :=
    tendsto_atTop_mono (fun i => (good i).2.2.2.2.2.1) tendsto_natCast_atTop_atTop
  have ratio : Tendsto (fun i => (z i).χ / width p (q i)^p.e) atTop atTop :=
    tendsto_atTop_mono (fun i => (good i).2.2.2.2.2.2.2) tendsto_natCast_atTop_atTop
  let i : Hy ℕ := UIdx.index
  have h : Near atTop i := near_atTop.mpr ev_index
  have tiny : Near (𝓝 0) (width p (q i)) :=
    (h.map dur).map (tendsto_rpow_neg_atTop (inv_pos.mpr (Nat.cast_pos.mpr (m_pos p))))
  refine ⟨q i, width p (q i), z i, .of_forall (good i).1, .of_forall ?_,
    tiny.within ?_, h.map dur, .of_forall (good i).2.2.2.2.2.2.1, h.map quiet, h.map ratio⟩
  · intro inst
    exact ⟨(good i).2.1, (good i).2.2.1, (good i).2.2.2.1⟩
  · exact ((h.map dur).ev (eventually_gt_atTop 0)).mono fun ht => Real.rpow_pos_of_pos ht _

/-! ### Pacing kit -/

open SmoothBranching.Render.GasPace

variable {m l n k J : ℕ} {F : Reed.Song p.depth} {c : Cycles}
  {Q : Stat.Target} (w : Loaded p Q m J F c)

def fade {j : ℕ} (a : Steer.Par × Message j) := (a.1, volume a.1 • a.2)

lemma cd_volume : ContDiff ℝ ∞ volume :=
  (contDiff_apply ℝ ℝ _).comp (contDiff_fst.comp contDiff_snd)

def pad {j : ℕ} (F : Reed.Song j) (a : Steer.Par × Message j) :=
  F.station (fade a)

lemma angle : α ∈ Ioo 0 1 := ⟨cut_pos _, cut_lt_one (by norm_num)⟩

def slab (p : Script) (c : Cycles) (r : ℝ) : Set (Steer.Par × Message p.depth) :=
  settings c ×ˢ Metric.closedBall 0 r

structure Slab (p : Script) (F : Reed.Song p.depth) (c : Cycles) (l n : ℕ)
    (r D : ℝ) : Prop where
  pos : 0 < r
  cost : 0 < D
  lip ⦃a b⦄ : a ∈ slab p c r → b ∈ slab p c r →
    scale α l (pad F a - pad F b) (D * dist a b)
  kit : Kit α l n (pad F '' slab p c r)

include w

lemma pad₀ (x) : pad F (x, 0) = c.seed x := by
  rw [w.seed]; simpa only [pad, fade, smul_zero] using w.valid.zero x

lemma exists_slab [Damping.TransferAPI] [UpgradeAPI] (hn : coreLevel ≤ n)
    (hl : n + loss 1 + 100 ≤ l) (hm : gasBudget l + 1 ≤ m) :
    ∃ r D, Slab p F c l n r D := by
  have hr := le_gasBudget l
  let G (a) := SeedAt 1 m (pad F) a ∧ ∃ κ, Tuneful m κ (pad F a)
  have germ (x) (hx : x ∈ settings c) : ∀ᶠ a in 𝓝 (x, 0), G a := by
    have v := w.member x hx
    have cd (a : Steer.Par × Message p.depth) : ContDiffAt ℝ m fade a :=
      contDiffAt_fst.prodMk (((cd_volume.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt.comp _
        contDiffAt_fst).smul contDiffAt_snd)
    have hs := v.smooth.stable_tuneful (by omega) continuousAt_const
      (by rw [w.valid.zero]; exact v.base.tuned)
    have ct : Tendsto fade (𝓝 (x, (0 : Message p.depth))) (𝓝 (x, 0)) := by
      simpa only [fade, smul_zero] using (cd (x, 0)).continuousAt.tendsto
    filter_upwards [ct.eventually hs, ct.eventually v.exact,
      ct.eventually (v.smooth.eventually one_ne_zero)] with a h he hc
    exact ⟨hc.comp (cd _), _, h he⟩
  have reg : ∀ᶠ z in 𝓝 0, ∀ x ∈ settings c, G (x, z) :=
    w.compact.eventually_all fun x hx =>
      (tendsto_snd.prodMk_nhds tendsto_fst).eventually (germ x hx)
  obtain ⟨r, hpos, good⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp reg
  have hs : IsCompact (slab p c r) := w.compact.prod (isCompact_closedBall ..)
  have hg (a) (ha : a ∈ slab p c r) : G a := good ha.2 _ ha.1
  obtain ⟨D, hd, lip⟩ := SeedAt.lip one_ne_zero hs fun a ha =>
    (hg a ha).1.of_le (show l + 1 ≤ m by omega)
  refine ⟨r, D, hpos, hd, ?_, .mk (.inl angle) hn hl ?_ ?_ ?_⟩
  · intro a b ha hb
    obtain ⟨h, h'⟩ := lip a ha b hb
    rw [dist_eq_norm]
    exact ⟨h, (by intro e; cases e), h'⟩
  · have cd (a) (ha : a ∈ slab p c r) := (hg a ha).1.of_le (show l ≤ m by omega)
    exact Gauge.compact_image hs (fun a ha => (cd a ha).mem_gas _) (fun a ha ε he =>
      ((cd a ha).tendsto_gas _ ε he).filter_mono nhdsWithin_le_nhds)
  · rintro _ ⟨a, ha, rfl⟩
    obtain ⟨_, ht⟩ := (hg a ha).2
    exact ht.reg
  · rintro _ ⟨a, ha, rfl⟩
    obtain ⟨_, ht⟩ := (hg a ha).2
    exact ht.gentle.of_le (by omega)

omit w

/-! ### Rendering -/

def input (p : Script) (F : Reed.Song p.depth) (χ d : ℝ) (q : ℕ) (x : Steer.Par) (i : ℤ) :=
  pad F (x, msg p χ d q i)

/-- The new periodic album `a` is anchored, close globally and
much closer still when recentered and compared with the current station. -/
structure Rendition (p : Script) (F : Reed.Song p.depth) (c : Cycles) (n : ℕ)
    (δ χ d C : ℝ) (q : ℕ) (a : Album) : Prop where
  period : a.p = q
  range : a.K = settings c
  anchor : a.a₀ = c.start
  angle : a.α = cut 0.206
  good : a.Good n
  fixed : a.σ c.start = c.seed c.start
  close ⦃x⦄ : x ∈ settings c → cdGauge n (a.g x - (c.seed x).1) δ
  shadow ⦃x⦄ : x ∈ settings c → ∀ i z, z ≠ 0 →
    cnorm n (recenter i (a.g x) - (input p F χ d q x i).1) z ≤
      C * (1 + |ell z|) * d^(p.depth+1)

include w

lemma rend_single {δ χ d : ℝ} {q : ℕ} (hq : 0 < q)
    {r D ε B L S : ℝ} {P : (ℤ → Seed) → Seed}
    (s : Slab p F c l n r D)
    (g : GasPace.Good α l n (pad F '' slab p c r) P ε B)
    (h : ∀ i, ‖msg p χ d q i‖ ≤ L ∧ dist (msg p χ d q (i+1)) (msg p χ d q i) ≤ S * d^(p.depth+1))
    (hr : L ≤ r) (he : D * (L+L) ≤ ε) (hs : D * (S * d^(p.depth+1)) ≤ ε)
    (hc : B * (D * L) ≤ δ) :
    ∃ a, Rendition p F c n δ χ d (B * D * S) q a := by
  let K := pad F '' slab p c r
  let f := input p F χ d q
  let a : Album := ⟨α, q, settings c, fun x => P (f x), c.start⟩
  have mem {x} (hx : x ∈ settings c) (i) : (x, msg p χ d q i) ∈ slab p c r :=
    ⟨hx, by rw [Metric.mem_closedBall, dist_zero_right]; exact (h i).1.trans hr⟩
  have base {x} (hx : x ∈ settings c) : (x, 0) ∈ slab p c r :=
    ⟨hx, Metric.mem_closedBall_self s.pos.le⟩
  have seed {x} (hx : x ∈ settings c) : c.seed x ∈ K :=
    ⟨_, base hx, pad₀ w _⟩
  have rapid {x} (hx : x ∈ settings c) : Slow α l K (D * (S * d^(p.depth+1))) (f x) := by
    refine ⟨fun i => ⟨_, mem hx i, rfl⟩, fun i => ?_⟩
    refine seedC_solid.valid.mono (s.lip (mem hx (i+1)) (mem hx i)) ?_
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
    exact mul_le_mul_of_nonneg_left (h i).2 s.cost.le
  have slow {x} (hx : x ∈ settings c) : Slow α l K ε (f x) := (rapid hx).mono hs
  have tube {x} (hx : x ∈ settings c) : Tube α l ε (f x) := by
    intro i j
    refine seedC_solid.valid.mono (s.lip (mem hx i) (mem hx j)) (le_trans ?_ he)
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
    exact mul_le_mul_of_nonneg_left
      ((dist_le_norm_add_norm ..).trans (add_le_add (h i).1 (h j).1)) s.cost.le
  refine ⟨a, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · refine ⟨w.compact, start_mem _, ?_, ?_, fun _ hx => ⟨_, g.bound (slow hx)⟩,
      _, mul_pos g.Bpos s.cost, ?_⟩
    · intro x hx
      refine g.period (slow hx) hq ?_
      exact fun i => congrArg (fun m => pad F (x, m))
        (msg_period (shift_pos (by exact_mod_cast hq)) i)
    · intro x hx
      refine (g.gentle (slow hx)).of_le (le_trans ?_ (le_gasBudget l))
      have := s.kit.room
      omega
    · intro x hx y hy
      rw [mul_assoc]
      refine g.lip_tube (slow hx) (slow hy) (tube hx) (tube hy) (fun i => ?_)
      have est := s.lip (mem hx i) (mem hy i)
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg] at est
      exact est
  · show P (f c.start) = _
    have e : f c.start = fun _ => c.seed c.start := by
      funext i
      show F.station (_, volume c.start • _) = _
      rw [w.start, zero_smul, w.seed]
      exact w.valid.zero _
    rw [e, g.const (seed (start_mem _))]
  · intro x hx
    have z : scale α l (c.seed x - c.seed x) ε := by
      rw [sub_self]
      exact seedC_solid.valid.mono seedC_solid.valid.zero g.εpos.le
    have const : Slow α l K ε (fun _ => c.seed x) := ⟨fun _ => seed hx, fun _ => z⟩
    have close : scale α n (a.σ x - c.seed x) (B * (D * L)) := by
      rw [← g.const (seed hx)]
      refine g.lip_tube (slow hx) const (tube hx) (fun _ _ => z) fun i => ?_
      rw [← pad₀ w]
      refine seedC_solid.valid.mono (s.lip (mem hx i) (base hx)) ?_
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_zero_right]
      exact mul_le_mul_of_nonneg_left (h i).1 s.cost.le
    exact (cdGauge_valid _).mono close.1 hc
  · intro x hx i z hz
    exact (g.shadow_tube hs (rapid hx) (tube hx) i z hz).trans_eq (by ring)

variable {δ C : ℝ} {χ d : Hy ℝ} {q : Hy ℕ} {a : Hy Album}

lemma rend [Damping.TransferAPI] [UpgradeAPI] [GasPaceAPI] (hn : coreLevel ≤ n)
    (hl : n + loss 1 + 100 ≤ l) (hm : gasBudget l + 1 ≤ m) (hp : 0 < δ)
    (hq : Ev (0 < q)) (t : Tempo p d (T q) χ) :
    ∃ C, ∃ a : Hy Album, Ev (Rendition p F c n δ χ d C q a) := by
  obtain ⟨r, D, s⟩ := exists_slab w hn hl hm
  obtain ⟨P, ε, B, g⟩ := GasPaceAPI.make s.kit
  obtain ⟨A, S, bd⟩ := bounds p
  let L : Hy ℝ := A * max |χ| d
  have dz := t.tiny.of_within
  have h : Near (𝓝 0) L := by
    have l : Tendsto _ uf _ := t.quiet
    simpa using! (tendsto_const_nhds (x := A)).mul (l.abs.max dz)
  have h₁ : Near (𝓝 0) (D * (L+L)) := by simpa using (Near.const D).mul (h.add h)
  have h₂ : Near (𝓝 0) (D * (S * d^(p.depth+1))) := by
    simpa using (Near.const D).mul ((Near.const S).mul (dz.pow (p.depth+1)))
  have h₃ : Near (𝓝 0) (B * (D * L)) := by
    simpa using (Near.const B).mul ((Near.const D).mul h)
  refine ⟨B * D * S, ev_exists.mp ?_⟩
  filter_upwards [hq, t.period, t.tiny.ev (Ioo_mem_nhdsGT zero_lt_one),
    t.quiet.mem (Icc_mem_nhds (by norm_num : (-1 : ℝ)<0) zero_lt_one),
    h.mem (ge_mem_nhds s.pos), h₁.mem (ge_mem_nhds g.εpos), h₂.mem (ge_mem_nhds g.εpos),
    h₃.mem (ge_mem_nhds hp)] with i hi ht hd hχ h h₁ h₂ h₃
  exact rend_single w hi s g (bd hχ ⟨hd.1.le, hd.2.le⟩ ht) h h₁ h₂ h₃

omit w

/-! ### Window estimates -/

open SmoothBranching.Sphere.Rowing
local notation "translate" => Bichar.shift

/-- Localize and divide a cylindrical norm estimate. -/
lemma divide {f : Hy Fabric} {j : ℕ} (hd : Near (𝓝[>] 0) d)
    (cd : Ev (IsCd n f))
    (bd : Ev (∀ z, z ≠ 0 → cnorm n f z ≤ C * (1 + |ell z|) * d^(j+1))) :
    Rowing.Local n ((d^j)⁻¹ • f) 0 := by
  have z : Rowing.Local n (fun [UIdx] => 0) 0 := fun _ _ => tendsCAt_const tendsto_const_nhds
  refine z.shadow (.of_forall IsCd.zero) (cd.mono fun h => h.const_smul _) ?_
  rintro x ⟨x₀, hx₀, hx⟩
  have lim := (((Near.const C).mul ((Near.const 1).add
    (hx.map_nhds (contDiffAt_ell (m := 0) hx₀).continuousAt.abs))).mul hd.of_within)
  rw [mul_zero] at lim
  refine squeeze_zero' (.of_forall fun _ => cnorm_nonneg ..) ?_ lim
  filter_upwards [cd, bd, hx.open isOpen_X hx₀, hd.mem_of_within] with i hc hb hx hi
  change cnorm n ((d^j)⁻¹ • f - 0) x ≤ C * (1 + |ell x|) * d
  have pos := pow_pos (show 0 < d from hi) j
  rw [sub_zero, cnorm_const_smul _ hc hx, abs_of_pos (inv_pos.mpr pos),
    inv_mul_le_iff₀ pos, mul_left_comm, ← pow_succ]
  exact hb x hx

lemma compose (i : ℤ) (τ r : ℝ) (g : Fabric) {f : Fabric} (hf : IsCSS f) :
    zoom (τ - T i) (r • (recenter i g - f)) = r • (zoom τ g - f) := by
  funext x
  change r • (zoom (τ - T i) (recenter i g) x - zoom (τ - T i) f x) =
    r • (zoom τ g x - f x)
  rw [zoom_fixed hf]
  change r • (g (_ • (_ • x)) - _) = r • (g (_ • x) - _)
  rw [← exp_shift, smul_smul, ← Real.exp_add, add_sub_cancel]

lemma e_translate (τ) (g : Fabric) : ge (zoom τ g) = translate τ (ge g) := by
  funext x
  simpa only [Ch.sgn, one_mul] using! (back_shift .e g x τ).symm

lemma window {i : Hy ℤ} {f g : Hy Fabric} {r τ : Hy ℝ} {s : ℝ}
    (seam : Near (𝓝 s) (τ - T i))
    (css : Ev (IsCSS f))
    (h : Rowing.Local n (r • (recenter i g - f)) 0) :
    TendsCOn n uf (fun _ => r • (translate τ (ge g) - ge f)) 0 univ := by
  have t : Rowing.Local n (r • (zoom τ g - f)) 0 :=
    (h.move seam).replace (css.mono fun hc => compose _ _ _ _ hc)
  have u := tendsCOn_back (WithTop.coe_le_coe.mpr le_top) t .e
  have z : back .e 0 = 0 := by simpa using back_sub .e 0 0
  rw [z] at u
  simpa only [back_smul, back_sub, ← e_translate] using! u

lemma unscale {j : ℕ} (hd : Near (𝓝[>] 0) d) {u v : Hy Met} {v₀ : Met}
    (h : TendsCOn n uf (fun _ => (d^j)⁻¹ • (u - v)) 0 univ)
    (t : TendsCOn n uf (fun _ => v) v₀ univ) :
    TendsCOn n uf (fun _ => u) v₀ univ := by
  intro x hx
  refine (((tendsCAt_const (hd.of_within.pow j)).smul (h x hx)).add (t x hx)).congr ?_ ?_
  · filter_upwards [tendsto_fst.eventually hd.mem_of_within] with ⟨i, z⟩ hi
    change d^j • ((d^j)⁻¹ • (u z - v z)) + v z = u z
    rw [smul_inv_smul₀ (pow_pos hi _).ne', sub_add_cancel]
  · exact .of_forall fun _ => by simp only [Pi.zero_apply, smul_zero, zero_add]

lemma phase {i : Hy ℤ} {τ : Hy ℝ} {s t : ℝ}
    (ht : Tick (T q) (-τ) t) (hq : Near atTop (T q))
    (seam : Near (𝓝 s) (τ - T i)) :
    ∃ u : Hy ℝ, Near (𝓝 t) u ∧ Ev (p.send χ d u = msg p χ d q i) := by
  obtain ⟨b, hb⟩ := ht
  refine ⟨-T i / T q - b, ?_, .of_forall (by
    intro
    simpa only [zsmul_eq_mul, mul_one] using!
      (p.periodic_send χ d).sub_zsmul_eq (x := -T i / T q) b)⟩
  have l : Near (𝓝 0) ((τ - T i) / T q) := seam.tendsto.div_atTop hq
  have h := hb.add l
  rw [add_zero] at h
  refine h.congr (.of_forall ?_)
  intro
  change -τ / T q - b + (τ - T i) / T q = -T i / T q - b
  rw [sub_add_eq_add_sub, ← add_div, ← add_sub_assoc, neg_add_cancel, zero_sub]

lemma Rendition.mem {χ d : ℝ} {q : ℕ} {a : Album} (r : Rendition p F c n δ χ d C q a)
    {x} (hx : x ∈ settings c) : x ∈ a.K := r.range.symm ▸ hx

/-! ### Sampling and application of playback criterion -/

section
variable (hm : n ≤ m) (t : Tempo p d (T q) χ) (r : Ev (Rendition p F c n δ χ d C q a))
    {x : Hy Steer.Par} {x₀ : Steer.Par} (hx : Ev (x ∈ settings c)) (hx₀ : x₀ ∈ settings c)
    (close : Near (𝓝 x₀) x)
include w hm t r hx hx₀ close

lemma sample {τ : Hy ℝ} {s : ℝ} (hs : Tick (T q) (-τ) s) :
    TendsCOn n uf (fun _ => translate τ (ge (a.g x))) (ge (F.g x₀)) univ ∧
    (0.95 ≤ volume x₀ → ∃ b : Hy Met, ∃ u : Hy ℝ, Near (𝓝 s) u ∧
      Ev (Reed.Pitch p.m p.n (F.radius x) (F.coeff x) (volume x) (gain x)
        (volume x • p.send χ d u) b) ∧
      TendsCOn n uf (fun _ => (d^p.depth)⁻¹ • (translate τ (ge (a.g x)) - b)) 0 univ) := by
  obtain ⟨i, z, seam⟩ := EdgePass.seam (Real.log_pos (by norm_num : (1 : ℝ) < 2)) τ
  obtain ⟨u, hu, eq⟩ := phase (p := p) (χ := χ) (d := d) hs t.large seam
  let y : Hy (Steer.Par × Message p.depth) := fade (x, msg p χ d q i)
  have he : Ev (volume x • p.send χ d u = y.2) :=
    eq.mono fun h => congrArg _ h
  have hv := close.map_nhds cd_volume.continuous.continuousAt
  have my : Near (𝓝 (x₀, 0)) y := by
    have l := (t.quiet.prodMk (t.tiny.of_within.prodMk hu)).map_nhds
      p.cd_send.continuous.continuousAt
    change Near (𝓝 (p.send 0 0 s)) _ at l
    rw [p.send_zero] at l
    have h := hv.smul l
    rw [smul_zero] at h
    exact close.prodMk (h.congr he)
  have v := w.member x₀ hx₀
  have smooth := (v.smooth.of_le hm).fst
  let f : Hy Fabric := (input p F χ d q x i).1
  have hs := my.ev smooth.eventually
  have ts : TendsCOn n uf (fun _ => ge f) (ge (F.g x₀)) univ := by
    have t₀ := smooth.tends_cd
    change TendsCOn _ _ _ (F.station (x₀, 0)).1 _ at t₀
    rw [w.valid.zero] at t₀
    exact tendsCOn_back (WithTop.coe_le_coe.mpr le_top) (fun z hz => (t₀ z hz).reindex my) .e
  have dif : TendsCOn n uf
      (fun _ => (d^p.depth)⁻¹ • (translate τ (ge (a.g x)) - ge f)) 0 univ := by
    refine window seam (hs.mono fun h => h.css) (divide (C := C) t.tiny ?_ ?_)
    · filter_upwards [r, hx, hs] with _ r hx h
      exact ((r.good.cd (r.mem hx)).recenter _).sub h.isCd
    · exact (r.and hx).mono fun h => h.1.shadow h.2 _
  refine ⟨unscale t.tiny dif ts, fun loud => ⟨ge f, u, hu, ?_, dif⟩⟩
  have lo := hv.ev (le_mem_nhds ((by norm_num : (0.9 : ℝ) < 0.95).trans_le loud))
  filter_upwards [my.ev v.pitch, lo, hx, he] with _ pitch lo hx he
  show Reed.Pitch p.m p.n (F.radius x) (F.coeff x) (volume x) (gain x) (volume x • p.send χ d u) _
  rw [he]
  exact pitch (w.idle _ hx) ⟨lo, (w.member _ hx).volume.2⟩

lemma current (hn : J+5 ≤ n) :
    Current p Q J d (T q) χ (gain x) (volume x) (F.coeff x) (F.radius x)
      (gain x₀) (volume x₀) (F.coeff x₀) (F.radius x₀) (ge (F.g x₀)) (ge (a.g x)) := by
  have v := w.member x₀ hx₀
  have b := v.base.tuned.gentle.base
  refine
    { t with
      budget := w.budget
      strength := close.snd.snd.pow 2
      good := w.clipped _ hx₀
      volume := close.map_nhds cd_volume.continuous.continuousAt
      low := hx.mono fun h => (w.member _ h).volume.2
      coeff := close.map_nhds w.valid.coeff.continuousAt
      radius := close.map_nhds w.valid.continuous.continuousAt
      center := v.radius
      sliced := fun _ hz => b.sliced_e (le_trans (by norm_num [rim]) hz.1)
      deck := v.deck
      tends := ?_
      setup := ?_
      sample := ?_ }
  · intro τ z _
    obtain ⟨_, hs⟩ := exists_tick (T q) (-τ)
    exact ((sample w hm t r hx hx₀ close hs).1 z trivial).of_le
      (Nat.cast_le.mpr hn)
  · filter_upwards [r, hx] with _ r hx
    have h := r.mem hx
    have g := r.good.of_le hn
    change EdgeSetup _ (T q) _ _ _
    rw [← r.period]
    exact edgeSetup (g.gentle h).base (shift_pos (by exact_mod_cast g.hp)) (g.echo h)
      (fun _ hz => ((g.cd h).contDiffAt hz).contDiffWithinAt) w.large
  · intro loud τ s hs
    obtain ⟨_, _, hu, pitch, tc⟩ := (sample w hm t r hx hx₀ close hs).2 loud
    exact ⟨_, _, hu, pitch, fun z hz => (tc z hz).of_le (Nat.cast_le.mpr hn)⟩

end

/-! ### Periodic refinement -/

lemma latitude {d : ℝ} (hd : d ∈ Ioo (0 : ℝ) (1/2)) :
    -Listen.height d ∈ Ioo (-1 : ℝ) (-1/2) := by
  have hi : d^2 < (1/2 : ℝ)^2 := pow_lt_pow_left₀ hd.2 hd.1.le (by decide)
  have lo := pow_pos hd.1 2
  have mid : (1/2 : ℝ)^2 < 1 - d^2 := by linarith only [hi]
  have a := Real.lt_sqrt_of_sq_lt mid
  have b : Listen.height d < 1 :=
    (Real.sqrt_lt' zero_lt_one).mpr (by rw [one_pow]; exact sub_lt_self _ lo)
  rw [neg_div]
  exact ⟨neg_lt_neg b, neg_lt_neg a⟩

include w in
lemma accent [CurrentAPI] (hn : J+5 ≤ n) (hm : n ≤ m) (hk : k ≤ n)
    {B : Challenge} {z : Hy Tune}
    (hz : Ev (B.chases z.L z.j ∧ z.Valid (T q) ∧ z.β = d^p.e * T q))
    (t : Tempo p d (T q) z.χ) (r : Ev (Rendition p F c n δ z.χ d C q a)) :
    Ev (Accent Q B c k J δ a) := by
  have loud : Ev (∀ v u, let x := c.setting v u
      Finish p Q J d (T q) z.χ (volume x) (ge (a.g x))) := by
    refine ev_forall.mpr fun v => ev_forall.mpr fun u => ?_
    have hx : Ev (c.setting v u ∈ settings c) := .of_forall (setting_mem ..)
    obtain ⟨x₀, hx₀, close⟩ := w.compact.exists_near hx
    exact (current w hm t r hx hx₀ close hn).finish
  filter_upwards [r, loud, hz, t.tiny.ev (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ)<1/2))]
    with _ r loud hz hd
  refine ⟨r.range, r.anchor, r.angle, r.good.of_le hk, r.fixed,
    fun _ _ => CdBall.lower (r.close (setting_mem ..)) hk,
    fun _ _ => (loud ..).1, fun _ => (loud ..).2.1,
    z, hz.1, by rw [r.period]; exact hz.2.1, d, hd, -Listen.height d, latitude hd, ?_⟩
  rw [r.period, hz.2.2]
  exact fun u => (loud 0 u).2.2 (w.peak u)

lemma refine_with [Damping.TransferAPI] [UpgradeAPI] [GasPaceAPI] [CurrentAPI]
    (k J : ℕ) : ∃ m ≥ max k (J+5), Refinement m k J := by
  let n := max coreLevel (max k (J+5))
  let l := n + loss 1 + 100
  let m := gasBudget l + 1
  have h : max k (J+5) ≤ n := le_max_right ..
  have hm : n ≤ m := calc
    n ≤ l := (Nat.le_add_right ..).trans (Nat.le_add_right ..)
    _ ≤ gasBudget l := le_gasBudget _
    _ ≤ m := Nat.le_succ _
  refine ⟨m, h.trans hm, ?_⟩
  intro p Q F c w B δ hd
  obtain ⟨q, d, z, hq, hz, t⟩ := tempo p B
  obtain ⟨C, a, r⟩ := rend w (show coreLevel ≤ n from le_max_left ..) le_rfl le_rfl hd hq t
  obtain ⟨_, ha⟩ := (accent w ((le_max_right ..).trans h) hm
    ((le_max_left ..).trans h) hz t r).exists
  exact ⟨_, ha⟩

end Pacing

/-!
## Scheduling the steady loops

Analogous to the scheduling section in `Sphere.Cycles`. We use
the same tempo schedule for I angular rates. There's no pinning
schedule needed, just an elementary fade-in along the access path.
The steady model amplitude schedule again accommodates arbitrary
point-dependent smallness requirements, including here to
make the background E field negligible on the implantation disk.

Order is important: choose the polynomial program, then high
regularity and the family, then the primary tempo loop and amplitudes,
and only then apply the periodic implant result.
-/

open SmoothBranching.Sphere.Tempo (Schedule)

variable {k m j J a S : ℕ}

lemma lower {g : Met} (h : StrictEdge g rim stop J) (hj : j ≤ J) :
    StrictEdge g rim stop j :=
  ⟨⟨h.toEdge, h.high.of_le (Nat.cast_le.mpr hj)⟩, h.strict.of_le (Nat.add_le_add_right hj 5)⟩

lemma anchor {y : Seed} (h : AnchorModel m J y) (hk : k ≤ m) (hj : j ≤ J) :
    AnchorModel k j y :=
  ⟨lower h.strict hj, h.band, h.clearance, fun zone hz =>
    (h.caps zone hz).mono fun _ hp =>
      let ⟨P, pr, pb⟩ := hp; ⟨P, pr.of_le hk, pb⟩⟩

lemma soften {Q : Stat.Target} {B : Challenge} {c : Cycles} {δ a}
    (h : Accent Q B c k J δ a) (hj : j ≤ J) :
    Accent Q B c k j δ a :=
  { h with strict := fun _ _ => lower (h.strict _ _) hj }

def fade (x : ℝ × ℝ) : ℝ × ℝ := (min 1 (max 0 (x.2 + 2)), 0)

lemma continuous_fade : Continuous fade := by unfold fade; fun_prop

lemma fade_mem (x) : (fade x).1 ∈ Icc (0 : ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left ..), min_le_left ..⟩

lemma start (t : Schedule) (u) : t.input fade (-4) u = t.anchor :=
  t.input_anchor _ (by norm_num [fade]) u

lemma peak (t : Schedule) (u) : t.input fade 0 u = t.setting (t.loop u) (1, 0) := by
  rw [t.input_cross _ (by constructor <;> norm_num)]
  norm_num [fade]

def paths {i : ℕ} (F : Reed.Song i) (t : Schedule) : Cycles where
  hall := F.hall
  seed := F.base.seed
  setting := t.input fade
  K := range (Function.uncurry (t.input fade))
  band := t.band F.base.κ0 F.base.cost
  sheet r u := F.base.sheet (t.input fade r u)

variable {p : Script} {F : Reed.Song p.depth} {t : Schedule} {A : ℝ → ℝ}

lemma select {Q : Stat.Target} (hp : ∀ᶠ μ in 𝓝[>] 0, p.Good Q μ)
    (hl : 24 ≤ J) (hb : p.depth ≤ J) (hf : F.Valid m J p.n) :
    ∀ᶠ a in atTop, ∀ᶠ S in atTop, ∃ t A,
      t.Meets F.base.κ0 F.base.cost A a S ∧ Loaded p Q m J F (paths F t) := by
  have small : ∀ᶠ y in 𝓝[>] 0, p.Good Q (y^2) := by
    have ht : Tendsto (fun y : ℝ => y^2) (𝓝[>] 0) (𝓝 0) := by
      have h : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_id.mono_right nhdsWithin_le_nhds
      simpa using h.pow 2
    exact (tendsto_nhdsWithin_iff.mpr ⟨ht,
      (eventually_mem_nhdsWithin).mono fun _ h => pow_pos (mem_Ioi.mp h) _⟩).eventually hp
  obtain ⟨A, cA, pA, hA⟩ := small_width
    (P := fun x y => F.Available m J p.n x y ∧ p.Good Q (y^2))
    (fun x => (hf.ample x).and (tendsto_snd.eventually small))
  refine (Sphere.Tempo.schedule hf.rate hf.pos hf.tiny hf.cost cA pA).mono fun a ha =>
    ha.mono fun S hs => ?_
  obtain ⟨t, meet⟩ := hs
  have avail (x) := hA x _ (Ioo_subset_Ioc_self (meet.l_mem x))
  have plays (r u) : F.Plays m J p.n (t.input fade r u) :=
    (avail _).1 _ _ meet.d_small meet.e_small _ (fade_mem _)
  refine ⟨t, A, meet, hl, hb, meet.input_compact continuous_fade, hf,
    ?_, rfl, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨⟨r, u⟩, rfl⟩; exact plays r u
  · rintro _ ⟨_, rfl⟩; rfl
  · rintro _ ⟨⟨r, u⟩, rfl⟩
    exact (avail (t.primary (Schedule.cap r) u)).2
  · show volume (t.input fade (-4) 0) = _
    rw [start]
    rfl
  · intro u
    show volume (t.input fade 0 u) = _
    rw [peak]
    rfl

lemma assemble [Sheet.PoleAPI] {B : Challenge} {Q : Stat.Target}
    (hl : 24 ≤ j) (hb : j + 5 ≤ k) (hk : k ≤ m) (hj : j ≤ J)
    (href : Refinement m k J) (h : Loaded p Q m J F (paths F t))
    (meet : t.Meets F.base.κ0 F.base.cost A a S)
    (hy : 100 ≤ S) (hs : Frame.common a ≤ 0.0001)
    (ha : ((j + 3 : ℕ) : ℝ) * Frame.common a ≤ 0.01) :
    Performs Q B (paths F t) k j a S := by
  have play (r u) : F.Plays m J p.n (t.input fade r u) :=
    h.member _ (setting_mem ..)
  have eq (u) := Equipped.of_cd (by omega : 3 ≤ m) (play 0 u).base.tuned.gentle.base
    (play 0 u).base.smooth.fst.isCd
  have mark (u) := (play 0 u).base.marked (h.peak u)
    (by change |(0 : ℝ)| ≤ _; norm_num)
  have cont := meet.input_continuous continuous_fade
  have cont0 : Continuous (t.input fade 0) := cont.comp (continuous_const.prodMk continuous_id)
  have stave : Cadence.Stave j a S (fun u => F.g (t.input fade 0 u))
      (fun u => F.base.sheet (t.input fade 0 u)) (t.band F.base.κ0 F.base.cost) :=
    { order := by omega
      years := hy
      small := hs
      age := ha
      cycle := meet.cycle
      base := fun u => (eq u).base
      cd := fun u => (eq u).cd
      held := fun u => (mark u).held
      star := fun u => by
        have m := (mark u).star
        rw [peak] at m ⊢
        exact m
      cont := fun u z hz => ((mark u).cont z hz).reindex (cont0.tendsto u)
      per := fun u => congrArg F.base.sheet (meet.input_periodic fade 0 u) }
  exact {
    large := hl
    budget := hb
    hall := h.valid.hall
    continuous := cont
    compact := h.compact
    even := meet.input_even fade
    periodic := meet.input_periodic fade
    const := fun u => (start t u).trans (start t 0).symm
    smooth := fun r u => (play r u).base.smooth.of_le hk
    sound := fun r u => ⟨_, (play r u).base.tuned.lower hk⟩
    flash := fun r u => (play r u).base.flash
    room := fun r u => (play r u).base.room
    anchor := anchor ((play (-4) 0).base.anchor h.start rfl) hk hj
    stave := stave
    openings := fun u => (mark u).openings _ (stave.arena u).gentle
    rates := fun u => by
      change Tuneful _ _ (F.base.seed (t.input fade 0 u))
      have m := (play 0 u).base.tuned.lower hk
      rw [peak] at m ⊢
      exact m
    accent := fun δ hd => (href h B δ hd).imp fun _ hu => soften hu hj
  }

public theorem cyclesAPI [Sheet.PoleAPI] [Reed.API] [ScriptAPI]
    [Damping.TransferAPI] [UpgradeAPI] [GasPaceAPI] [CurrentAPI] :
    Symphony.CyclesAPI where
  exists_cycles Q B k j hl hb := by
    obtain ⟨p, hp⟩ := ScriptAPI.write Q
    -- High geometry and higher station budgets.
    let J := max (max j 10000) (p.depth + 10)
    have hj : j ≤ J := by unfold J; omega
    obtain ⟨m, hm, href⟩ := Pacing.refine_with k J
    obtain ⟨F, hf⟩ := Reed.API.prepare m J p.n p.depth (by unfold J; omega)
      (by omega) p.large le_rfl (le_max_right ..)
    -- Common-rate smallness as in `Melody`.
    have lim : Tendsto Frame.common atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    have age := lim.const_mul ((j + 3 : ℕ) : ℝ)
    rw [mul_zero] at age
    filter_upwards [select hp (hl.trans hj) (by unfold J; omega) hf,
      lim.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 0.0001)),
      age.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 0.01))] with a h hs ha
    filter_upwards [h, eventually_ge_atTop 100] with S h hy
    obtain ⟨_, _, meet, hw⟩ := h
    exact ⟨_, assemble hl hb (le_trans (le_max_left ..) hm) hj href hw meet hy hs ha⟩

end

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Assembly.Core] attribute [instance] BlackHoleFormation.Core.Insert.cyclesAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Insert
