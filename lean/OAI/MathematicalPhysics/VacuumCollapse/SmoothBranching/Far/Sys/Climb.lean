module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.Sys.Maxwell
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.Conormal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.Est
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# The far upgrade: estimates on a compact interval of cuts

We give a calculus of weighted bounds and a criterion for establishing
them by incoming or outgoing transport. We also organize the initial geometric bounds in this calculus. This is used to propagate strong
regularity as in CLK W5e.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.Sys.Climb

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

sb_fix_matrix
open Set Filter Topology
open scoped Matrix Matrix.Norms.Elementwise ContDiff

open scoped FastInstances FastInstances.Elementwise
set_option genSizeOf false
set_option genInjectivity false

open SmoothBranching.Extensions
open scoped RealArith

/-- A region on which Y is positive up to 1. -/
structure Zone where
  has : V 4 → Prop
  bounds {z} : has z → z 0 ∈ Ioc 0 1

variable {Ω : Zone} {z : V 4} {k : ℕ} {q r : ℤ}

lemma Zone.pos (Ω : Zone) {z} (hz : Ω.has z) : 0 < z 0 := (Ω.bounds hz).1

/-- A point-dependent multiplier, useful for bootstrapping a system
that is at most linear in quantities not yet estimated. -/
structure Amp where
  fn : V 4 → ℝ
  ge z : 1 ≤ fn z

instance : CoeFun Amp fun _ => V 4 → ℝ := ⟨Amp.fn⟩
instance : One Amp := ⟨⟨1, fun _ => le_rfl⟩⟩

/-- Cost q permits growth η⁻ᵠ. -/
def cost (q : ℤ) (z : V 4) := η (z 0) ^ (-q)
lemma cost_pos (q : ℤ) (z : V 4) : 0 < cost q z := zpow_pos (η_pos _) _
lemma cost_zero (z : V 4) : cost 0 z = 1 := by simp [cost]
lemma cost_add (q r : ℤ) (z : V 4) : cost (q+r) z = cost q z * cost r z := by
  simp only [cost, neg_add, zpow_add₀ (η_pos _).ne']

lemma cost_mono (hy : z 0 ∈ Ioc 0 1) (h : q ≤ r) : cost q z ≤ cost r z :=
  zpow_le_zpow_right_of_le_one₀ (η_pos _)
    (by simpa [η, Y2s] using η_mono hy.1 hy.2) (neg_le_neg h)

variable {R S' : Type} [NormedAddCommGroup R] [NormedSpace ℝ R]
  [NormedAddCommGroup S'] [NormedSpace ℝ S']
  {u v : V 4 → R} {a : Amp}

lemma Amp.pos (a : Amp) (z) : 0 < a z := zero_lt_one.trans_le (a.ge z)

structure Band (Ω : Zone) (k : ℕ) (q : ℤ) (a : Amp) (u : V 4 → R) : Prop where
  cd {z : V 4} : Ω.has z → ContDiffAt ℝ k u z
  est : ∃ C : ℝ, 0 < C ∧ ∀ ⦃z⦄, Ω.has z → cnorm k u z ≤ C * (cost q z * a z)

namespace Band

lemma basic (cd : ∀ {z}, Ω.has z → ContDiffAt ℝ k u z) (C : ℝ)
    (h : ∀ ⦃z⦄, Ω.has z → cnorm k u z ≤ C * (cost q z * a z)) :
    Band Ω k q a u :=
  ⟨cd, _, zero_lt_one.trans_le (le_max_left 1 C), fun {_} hz =>
    (h hz).trans (mul_le_mul_of_nonneg_right (le_max_right ..)
      (mul_pos (cost_pos ..) (a.pos _)).le)⟩

lemma simple (cd : ∀ {z}, Ω.has z → ContDiffAt ℝ k u z) (C : ℝ)
    (h : ∀ ⦃z⦄, Ω.has z → cnorm k u z ≤ C * cost q z) :
    Band Ω k q 1 u :=
  basic cd C fun {z} hz => by rw [show (1 : Amp) z = 1 from rfl, mul_one]; exact h hz

lemma bounded (cd : ∀ {z}, Ω.has z → ContDiffAt ℝ k u z) (C : ℝ)
    (h : ∀ ⦃z⦄, Ω.has z → cnorm k u z ≤ C) : Band Ω k 0 1 u :=
  simple cd C fun {_} hz => by rw [cost_zero, mul_one]; exact h hz

lemma get (h : Band Ω k q 1 u) :
    ∃ C : ℝ, 0 < C ∧ ∀ ⦃z⦄, Ω.has z → cnorm k u z ≤ C * cost q z := by
  simpa only [show (1 : Amp).fn = fun _ => 1 from rfl, mul_one] using h.est

lemma plain (h : Band Ω k 0 1 u) :
    ∃ C : ℝ, 0 < C ∧ ∀ ⦃z⦄, Ω.has z → cnorm k u z ≤ C := by
  simpa only [cost_zero, mul_one] using h.get

lemma cut {Ω' : Zone} (h : Band Ω k q a u) (sub : ∀ {z}, Ω'.has z → Ω.has z) :
    Band Ω' k q a u := by
  obtain ⟨C, hC, hb⟩ := h.est
  exact ⟨fun {_} hz => h.cd (sub hz), C, hC, fun {_} hz => hb (sub hz)⟩

lemma low {j : ℕ} (h : Band Ω k q a u) (hj : j ≤ k) : Band Ω j q a u := by
  obtain ⟨_, hC, hb⟩ := h.est
  exact ⟨fun {_} hz => (h.cd hz).of_le (by exact_mod_cast hj), _, hC, fun {_} hz =>
    (cnorm_mono hj).trans (hb hz)⟩

lemma up (h : Band Ω k q a u) (he : q ≤ r) : Band Ω k r a u := by
  obtain ⟨_, hC, hb⟩ := h.est
  exact ⟨h.cd, _, hC, fun {_} hz => (hb hz).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (cost_mono (Ω.bounds hz) he) (a.pos _).le) hC.le)⟩

lemma amp (h : Band Ω k q 1 u) : Band Ω k q a u := by
  obtain ⟨_, hC, hb⟩ := h.est
  exact ⟨h.cd, _, hC, fun {_} hz => (hb hz).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (a.ge _) (cost_pos ..).le) hC.le)⟩

lemma via {m : ℕ} (h : Band Ω m q a u) {v : V 4 → S'}
    (cd : ∀ {z}, Ω.has z → ContDiffAt ℝ k v z)
    (he : ∀ {z}, Ω.has z → cnorm k v z ≤ cnorm m u z) : Band Ω k q a v := by
  obtain ⟨_, hc, hb⟩ := h.est
  exact ⟨cd, _, hc, fun {_} hz => (he hz).trans (hb hz)⟩

lemma congr (h : Band Ω k q a u) (he : ∀ ⦃z⦄, Ω.has z → v =ᶠ[𝓝 z] u) :
    Band Ω k q a v :=
  h.via (fun hz => (h.cd hz).congr_of_eventuallyEq (he hz)) fun hz =>
    (cnorm_congr (Ω.pos hz) (he hz)).le

lemma neg (h : Band Ω k q a u) : Band Ω k q a (fun z => -u z) :=
  h.via (fun hz => (h.cd hz).neg) fun _ => cnorm_neg.le

lemma add (h : Band Ω k q a u) (g : Band Ω k q a v) :
    Band Ω k q a (fun z => u z + v z) := by
  obtain ⟨B, -, hb⟩ := h.est
  obtain ⟨C, -, hc⟩ := g.est
  refine basic (fun hz => (h.cd hz).add (g.cd hz)) (B+C) fun {_} hz => ?_
  rw [add_mul]
  exact (cnorm_add (Ω.pos hz) (h.cd hz) (g.cd hz)).trans (add_le_add (hb hz) (hc hz))

lemma sub (h : Band Ω k q a u) (g : Band Ω k q a v) :
    Band Ω k q a (fun z => u z - v z) := by
  simp only [sub_eq_add_neg]
  exact h.add g.neg

lemma const (c : R) : Band Ω k 0 1 (fun _ => c) :=
  bounded (fun _ => contDiffAt_const) ‖c‖ fun {_} _ => (cnorm_const ..).le

lemma zero : Band Ω k q a (fun _ => (0:R)) :=
  basic (fun _ => contDiffAt_const) 0 fun {_} _ => by rw [cnorm_const, norm_zero, zero_mul]

lemma sum {ι : Type} [Fintype ι] {v : ι → V 4 → R}
    (h : ∀ i, Band Ω k q a (v i)) :
    Band Ω k q a (fun z => ∑ i, v i z) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

variable {x y : V 4 → ℝ}

lemma smul (h : Band Ω k q 1 x) (g : Band Ω k r a u) :
    Band Ω k (q+r) a (fun z => x z • u z) := by
  obtain ⟨B, -, hb⟩ := h.get
  obtain ⟨C, hC, hc⟩ := g.est
  refine basic (fun hz => (h.cd hz).smul (g.cd hz)) (2^k * B * C) fun {_} hz => ?_
  rw [cost_add]
  refine (cnorm_smul (Ω.pos hz) (h.cd hz) (g.cd hz)).trans ?_
  apply le_trans (mul_le_mul_of_nonneg_left (hc hz)
    (mul_nonneg (by positivity) (cnorm_nonneg ..)))
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hb hz) (pow_nonneg (by norm_num) k))
    (mul_pos hC (mul_pos (cost_pos ..) (a.pos _))).le)
  exact le_of_eq (by ring)

lemma mul (h : Band Ω k q 1 x) (g : Band Ω k r a y) :
    Band Ω k (q+r) a (fun z => x z * y z) := h.smul g

lemma coeff (h : Band Ω k 0 1 x) (g : Band Ω k q a y) :
    Band Ω k q a (fun z => x z * y z) := (h.mul g).up (zero_add q).le

lemma times (g : Band Ω k q a y) (c : ℝ) : Band Ω k q a (fun z => c * y z) :=
  (const _).coeff g

lemma zpow (r : ℤ) : Band Ω k (-r) 1 (fun z => η (z 0)^r) := by
  refine simple (fun hz => cd_eta_zpow (Ω.pos hz) _) (etaFee k r) fun {_} _ => ?_
  rw [cnorm_eta_zpow, cost, neg_neg]

lemma Y : Band Ω k (-16) 1 (fun z => z 0) :=
  (zpow 16).congr fun {_} hz =>
    (eventually_pos (Ω.pos hz)).mono fun _ he => by exact_mod_cast (η_pow he).symm

lemma pair (h : Band Ω k 0 1 u) {w : V 4 → S'} (g : Band Ω k 0 1 w) :
    Band Ω k 0 1 (fun z => (u z, w z)) := by
  obtain ⟨B, -, hb⟩ := h.plain
  obtain ⟨C, -, hc⟩ := g.plain
  refine bounded (fun hz => (h.cd hz).prodMk (g.cd hz)) (max B C) fun {_} hz => ?_
  rw [cnorm_prodMk (Ω.pos hz) (h.cd hz) (g.cd hz)]
  exact max_le_max (hb hz) (hc hz)

lemma comp_compact (h : Band Ω k 0 1 u) {t : Set R} (ht : IsCompact t)
    (hu : ∀ {z}, Ω.has z → u z ∈ t) {w : R → S'} (hw : ∀ x ∈ t, ContDiffAt ℝ k w x) :
    Band Ω k 0 1 (fun z => w (u z)) := by
  obtain ⟨B, -, hb⟩ := h.plain
  obtain ⟨C, -, hc⟩ := cnorm_comp_compact ht hw B
  exact bounded (fun hz => (hw _ (hu hz)).comp _ (h.cd hz)) C fun {_} hz =>
    hc (Ω.pos hz) (h.cd hz) (hu hz) (hb hz)

lemma comp_closed [FiniteDimensional ℝ R] (h : Band Ω k 0 1 u)
    {t : Set R} (ht : IsClosed t) (hu : ∀ {z}, Ω.has z → u z ∈ t)
    {w : R → S'} (hw : ∀ x ∈ t, ContDiffAt ℝ k w x) :
    Band Ω k 0 1 (fun z => w (u z)) := by
  obtain ⟨B, -, hb⟩ := h.plain
  refine h.comp_compact ((isCompact_closedBall (0:R) B).inter_right ht)
    (fun hz => ⟨?_, hu hz⟩) fun x hx => hw x hx.2
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (norm_le_cnorm k _ (Ω.pos hz)).trans (hb hz)

lemma comp [FiniteDimensional ℝ R] (h : Band Ω k 0 1 u)
    (w : R → S') (hw : ∀ x, ContDiffAt ℝ k w x) :
    Band Ω k 0 1 (fun z => w (u z)) :=
  h.comp_closed isClosed_univ (fun _ => mem_univ _) fun x _ => hw x

variable {ι : Type} [Fintype ι]

lemma uniform {u : ι → V 4 → R} (h : ∀ i, Band Ω k q a (u i)) :
    ∃ C : ℝ, 0 < C ∧ ∀ i ⦃z⦄, Ω.has z → cnorm k (u i) z ≤ C * (cost q z * a z) := by
  choose C hC hb using fun i => (h i).est
  obtain ⟨B, hb'⟩ := (finite_range C).bddAbove
  exact ⟨_, zero_lt_one.trans_le (le_max_left 1 B), fun i {_} hz =>
    (hb i hz).trans (mul_le_mul_of_nonneg_right
      (le_max_of_le_right (hb' (mem_range_self i))) (mul_pos (cost_pos ..) (a.pos _)).le)⟩

lemma pi {u : V 4 → ι → R} (h : ∀ i, Band Ω k q a (fun z => u z i)) :
    Band Ω k q a u := by
  obtain ⟨C, hC, hb⟩ := uniform h
  have cd {z} (hz : Ω.has z) : ContDiffAt ℝ k u z := contDiffAt_pi.mpr fun i => (h i).cd hz
  exact ⟨cd, C, hC, fun {_} hz => (cnorm_pi_le_iff (Ω.pos hz) (cd hz)
    (mul_pos hC (mul_pos (cost_pos ..) (a.pos _))).le).mpr fun i => hb i hz⟩

lemma app {u : V 4 → ι → R} (h : Band Ω k q a u) (i : ι) :
    Band Ω k q a (fun z => u z i) :=
  h.via (fun hz => contDiffAt_pi.mp (h.cd hz) i) fun hz => cnorm_apply (Ω.pos hz) (h.cd hz) _

lemma entry {n : ℕ} {u : V 4 → Mat n n} (h : Band Ω k q a u) (i j : Fin n) :
    Band Ω k q a (fun z => u z i j) :=
  (app (R := V n) h i).app j

lemma tangent (h : Band Ω (k+1) q a u) (i : Fin 3) :
    Band Ω k q a (pd i.succ u) :=
  h.via (fun hz => (h.cd hz).pd _ (by simp)) fun hz =>
    cnorm_pd_succ (Ω.pos hz) (by simpa using h.cd hz) i

lemma euler (h : Band Ω (k+1) q a u) :
    Band Ω k q a (fun z => z 0 • pd 0 u z) :=
  h.via (fun hz => (cd_proj _).smul ((h.cd hz).pd _ (by simp))) fun hz =>
    cnorm_euler (Ω.pos hz) (by simpa using h.cd hz)

end Band

/-- Angular loss in the patch, using the same t-rate as in the Wide estimate. -/
def drift (T t : ℝ) := Real.exp ((t-T)/2) / 2
lemma drift_pos (T t) : 0 < drift T t := half_pos (Real.exp_pos _)

private lemma retreat {s : ℝ} (T t : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
    drift T (t-s) ≤ drift T t - s * (drift T t / 4) := by
  have he : Real.exp (-(s/2)) ≤ 1 - s/4 := by
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    rarith [hs.1, hs.2, mul_nonneg hs.1 (sub_nonneg.mpr hs.2),
      mul_le_mul_of_nonneg_right (Real.add_one_le_exp (s/2)) (show 0 ≤ 1 - s/4 by rarith [hs.2])]
  rw [drift, show (t-s-T)/2=(t-T)/2+ -(s/2) by ring, Real.exp_add, drift]
  rarith [mul_le_mul_of_nonneg_left he (Real.exp_pos ((t-T)/2)).le]

def cap (T : ℝ) (z : V 4) := ‖sp (sp z)‖ + drift T (z 1)
lemma continuous_cap (T : ℝ) : Continuous (cap T) :=
  (continuous_sp.comp continuous_sp).norm.add
    ((((continuous_apply _).sub continuous_const).div_const _).rexp.div_const _)

lemma angle_lt {T} (h : cap T z ≤ 2) : ‖sp (sp z)‖ < 2 :=
  lt_of_lt_of_le (lt_add_of_pos_right _ (drift_pos ..)) h

def box (T lo hi A B : ℝ) : Set (V 4) :=
  {z | z 0 ∈ Icc A B ∧ z 1 ∈ Icc lo hi ∧ cap T z ≤ 2}

lemma compact_box (T lo hi A B) : IsCompact (box T lo hi A B) := by
  refine ((isCompact_Icc (a := A) (b := B) |>.prod
    (isCompact_Icc (a := lo) (b := hi) |>.prod (isCompact_closedBall (0:V 2) 2))).image
    (continuous_fst.tx (continuous_snd.fst.tx continuous_snd.snd))).of_isClosed_subset ?_ ?_
  · exact (isClosed_Icc.preimage (continuous_apply _)).inter
      ((isClosed_Icc.preimage (continuous_apply _)).inter
        (isClosed_le (continuous_cap _) continuous_const))
  · rintro z ⟨hz, ht, hc⟩
    refine ⟨(z 0, (sp z) 0, sp (sp z)), ⟨hz, ht, ?_⟩, by simp only [tx_sp]⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (angle_lt hc).le

structure Patch where
  endT : ℝ
  lo : ℝ
  hi : ℝ
  top : ℝ
  range : top ∈ Ioc (0:ℝ) 1

namespace Patch

variable (P : Patch)

/-- We work over a closed interval of cuts, in a slightly shrinking angular region. -/
def area : Zone where
  has z := z 0 ∈ Ioc 0 P.top ∧ z 1 ∈ Icc P.lo P.hi ∧ cap P.endT z ≤ 2
  bounds h := ⟨h.1.1, h.1.2.trans P.range.2⟩

def start : Zone where
  has z := P.area.has z ∧ z 1 = P.lo
  bounds h := P.area.bounds h.1

def logBox (s : ℝ) : Set (V 4) := box P.endT P.lo P.hi (Y2s P.top) s

variable {P} {s : ℝ} {p : V 4}

lemma from_box (hp : p ∈ P.logBox s) : P.area.has (fromLog p) := by
  refine ⟨⟨fromLog_pos p, ?_⟩, hp.2.1, ?_⟩
  · rw [fromLog_zero]
    refine le_trans ?_ (s2Y_Y2s P.range.1).le
    exact Real.exp_le_exp.mpr (by rarith [hp.1.1])
  · simpa only [cap, sp_fromLog, fromLog_one] using hp.2.2

lemma to_box (hz : P.area.has z) : toLog z ∈ P.logBox (toLog z 0) := by
  refine ⟨⟨?_, le_rfl⟩, hz.2.1, ?_⟩
  · rw [toLog_zero, Y2s, Y2s]
    rarith [Real.log_le_log hz.1.1 hz.1.2]
  · simpa only [cap, sp_toLog, toLog_one] using hz.2.2

variable (P) (inc : Bool)

def boundary : Zone where
  has z := P.area.has z ∧ (z 0 = P.top ∨ inc = true ∧ z 1 = P.lo)
  bounds h := P.area.bounds h.1

def velocity (b : V 2) : V 4 := tx (1/2) (if inc then tx 1 b else 0)

variable {P inc}

lemma enters (hp : p ∈ P.logBox s) (hn : ¬ (P.boundary inc).has (fromLog p))
    {b : V 2} (hb : inc = true → ‖b‖ ≤ drift P.endT (p 1) / 4) :
    ∃ᶠ t : ℝ in 𝓝[>] 0, p - t • velocity inc b ∈ P.logBox s := by
  have hs : Y2s P.top < p 0 := hp.1.1.lt_of_ne fun h =>
    hn ⟨from_box hp, .inl (by rw [fromLog_zero, ← h, s2Y_Y2s P.range.1])⟩
  have late : ∀ᶠ t : ℝ in 𝓝[>] 0, inc = true → P.lo ≤ p 1 - t := by
    by_cases hi : inc = true
    · have : P.lo < p 1 := hp.2.1.1.lt_of_ne fun h =>
        hn ⟨from_box hp, .inr ⟨hi, h.symm⟩⟩
      filter_upwards [Ioc_mem_nhdsGT (sub_pos.mpr this)] with t ht using fun _ => by rarith [ht.2]
    · exact Eventually.of_forall fun _ h => (hi h).elim
  apply Eventually.frequently
  filter_upwards [late, Ioc_mem_nhdsGT zero_lt_one, Ioc_mem_nhdsGT (sub_pos.mpr hs)]
    with t hl ht hy
  refine ⟨?_, ?_⟩
  · change p 0 - t * (1/2) ∈ _
    exact ⟨by rarith [hy.2, ht.1], by rarith [ht.1, hp.1.2]⟩
  · simp only [cap, sp_sub, sp_smul, velocity, sp_tx, Pi.sub_apply, Pi.smul_apply, tx_one, smul_eq_mul]
    split
    · next hi =>
        simp only [tx_zero, mul_one, sp_tx]
        refine ⟨⟨hl hi, (sub_le_self _ ht.1.le).trans hp.2.1.2⟩, ?_⟩
        have h1 := norm_sub_le (sp (sp p)) (t • b)
        rw [norm_smul, Real.norm_of_nonneg ht.1.le] at h1
        apply le_trans _ hp.2.2
        rw [cap]
        rarith [h1, retreat P.endT (p 1) (s:=t) ⟨ht.1.le, ht.2⟩,
          mul_le_mul_of_nonneg_left (hb hi) ht.1.le]
    · simpa [cap] using hp.2

/-- Price of boundary data; only need input costs at the initial cut
for incoming transport. -/
lemma starter (hq : 0 ≤ q) (cd : ∀ {z}, P.area.has z → ContDiffAt ℝ k u z)
    (hi : inc = true → Band P.start k q 1 u) :
    Band (P.boundary inc) k q 1 u := by
  obtain ⟨D, hd⟩ : ∃ D : ℝ, inc = true → ∀ ⦃z⦄, P.start.has z → cnorm k u z ≤ D * cost q z := by
    by_cases h : inc = true
    · obtain ⟨D, -, hd⟩ := (hi h).get
      exact ⟨D, fun _ => hd⟩
    · exact ⟨0, fun hi => (h hi).elim⟩
  obtain ⟨C, hc⟩ := (compact_box P.endT P.lo P.hi P.top P.top).bddAbove_image
    (f := cnorm k u) (fun z hz => by
      have hz' : P.area.has z := ⟨⟨P.range.1.trans_le hz.1.1, hz.1.2⟩, hz.2⟩
      exact (continuousAt_cnorm hz'.1.1 (cd hz')).continuousWithinAt)
  refine Band.simple (fun hz => cd hz.1) (max D (max 0 C)) ?_
  rintro z ⟨hz, h|⟨hu, h⟩⟩
  · apply le_trans (hc ⟨z, ⟨⟨h.ge, h.le⟩, hz.2⟩, rfl⟩)
    exact (le_max_of_le_right (le_max_right ..)).trans
      (le_mul_of_one_le_right (le_max_of_le_right (le_max_left ..))
        ((cost_zero z).ge.trans (cost_mono (P.area.bounds hz) hq)))
  · exact (hd hu ⟨hz, h⟩).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) (cost_pos ..).le)

def bias (inc : Bool) : ℤ := if inc then 0 else -8

lemma cost_eq (q : ℤ) (p) : cost q (fromLog p) = Real.exp ((q:ℝ)/8 * p 0) := by
  rw [← Real.exp_log (cost_pos q _), cost, Real.log_zpow, fromLog_zero, η_s2Y, Real.log_exp]
  push_cast
  congr 1
  ring

private lemma barrier (P : Patch) (inc : Bool) (hq : 0 ≤ q) {B M : ℝ}
    (hb : 0 < B) (hm : 0 < M) :
    ∃ (ρ : V 4 → ℝ) (C : ℝ), ∀ p, P.area.has (fromLog p) →
      ρ p ∈ Icc (B * cost q (fromLog p)) (C * cost q (fromLog p)) ∧
      DifferentiableAt ℝ ρ p ∧ ∀ b : V 2,
        M * cost (bias inc) (fromLog p) * ρ p ≤ fderiv ℝ ρ p (velocity inc b) := by
  let t (p : V 4) := p 1 - (P.lo-2) - 2 * Real.exp (-p 0)
  let ρ (p : V 4) := B * Real.exp (M * t p + q/8 * p 0)
  refine ⟨ρ, B * Real.exp (M * (P.hi - (P.lo-2))), ?_⟩
  intro p hp
  have he : Real.exp (-p 0) ≤ 1 := by
    have hz := (P.area.bounds hp).2
    rw [fromLog_zero, s2Y, Real.exp_le_one_iff] at hz
    exact Real.exp_le_one_iff.mpr (by rarith [hz])
  have ht : p 1 ∈ Icc P.lo P.hi := hp.2.1
  have d (i : I) := hasFDerivAt_apply (𝕜 := ℝ) i p
  have dt := ((d 1).sub_const (P.lo-2)).sub ((d 0).neg.exp.const_mul 2)
  have dρ := ((dt.const_mul M).add ((d 0).const_mul ((q:ℝ)/8))).exp.const_mul B
  refine ⟨⟨?_, ?_⟩, dρ.differentiableAt, ?_⟩
  · rw [cost_eq]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (le_add_of_nonneg_left
      (mul_nonneg hm.le (by unfold t; rarith [he, ht.1])))) hb.le
  · rw [cost_eq, mul_assoc, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (add_le_add_left
      (mul_le_mul_of_nonneg_left (by unfold t; rarith [ht.2, Real.exp_pos (-p 0)]) hm.le) _)) hb.le
  intro b
  let n : ℝ := if inc then 1 else 0
  have ce : cost (bias inc) (fromLog p) ≤ n + Real.exp (-p 0) := by
    cases inc
    · rw [cost_eq]
      norm_num [bias, n]
    · rw [bias, ite_eq_left rfl, cost_zero]
      exact le_add_of_nonneg_right (Real.exp_pos _).le
  apply le_trans (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left ce hm.le).trans
      (le_add_of_nonneg_right (show 0 ≤ (q:ℝ) / 16 by positivity)))
    (mul_pos hb (Real.exp_pos _)).le)
  change HasFDerivAt ρ _ p at dρ
  rw [dρ.fderiv]
  simp only [smul_apply, add_apply,
    sub_apply, neg_apply, Pi.neg_apply,
    Pi.add_apply, Pi.sub_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  rw [show velocity inc b 1 = n by cases inc <;> rfl, show velocity inc b 0 = 1/2 from rfl]
  unfold t
  rarith

def flow (inc : Bool) (b : V 4 → V 2) (x : V 4 → ℝ) (z : V 4) :=
  if inc then D x z (nvec (z 0) (b z))
  else z 0 * D x z L

private lemma translate (b : V 4 → V 2) {x : V 4 → ℝ}
    (hx : ContDiffAt ℝ (↑(k+1 : ℕ)) x (fromLog p)) :
    jnorm k (fun r => D (x ∘ fromLog) r (velocity inc (b (fromLog r)))) p =
    cnorm k (flow inc b x) (fromLog p) := by
  rw [cnorm_fromLog]
  apply jnorm_congr
  have c := (contDiff_fromLog (k:=1)).continuous.continuousAt (x:=p)
  filter_upwards [c.eventually (hx.eventually (by simp))] with r hr
  have hd := hr.differentiableAt (by simp)
  rw [D_sum, Fin.sum_univ_succ, pd_zero_comp_fromLog hd, Function.comp_apply, flow]
  simp only [pd_succ_comp_fromLog hd, velocity, tx_zero, tx_succ, smul_eq_mul]
  split
  · conv_rhs => rw [D_sum, Fin.sum_univ_succ, nvec, fromLog_zero]
    simp only [tx_zero, tx_succ, smul_eq_mul]
    rarith
  · rw [D_L, fromLog_zero]
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero]
    rarith

variable {J : Type} [Fintype J] {w : J → V 4 → ℝ}

private lemma amplify (cd : ∀ j {z}, Ω.has z → ContDiffAt ℝ k (w j) z) (q : ℤ) :
    ∃ a : Amp, (∀ j, Band Ω k q a (w j)) ∧ ∀ z M, cost q z ≤ M →
      (∀ j, cnorm k (w j) z ≤ M) → cost q z * a z ≤ M := by
  let S (z : V 4) := insert (cost q z) (Set.range fun j => cnorm k (w j) z)
  have bd z : BddAbove (S z) := (finite_insert.mpr (finite_range _)).bddAbove
  have mem z : cost q z ∈ S z := .inl rfl
  let a : Amp := ⟨fun z => sSup (S z) / cost q z, fun z =>
    (one_le_div (cost_pos ..)).mpr (le_csSup (bd z) (mem z))⟩
  have eq z : cost q z * a z = sSup (S z) := mul_div_cancel₀ _ (cost_pos ..).ne'
  refine ⟨a, fun j => Band.basic (cd j) 1 (fun {z} _ => ?_), ?_⟩
  · rw [one_mul, eq]
    exact le_csSup (bd z) (.inr ⟨j, rfl⟩)
  · intro z M hm hi
    rw [eq]
    apply csSup_le ⟨_, mem z⟩
    rintro _ (rfl|⟨i, rfl⟩)
    · exact hm
    · exact hi i

variable {b : V 4 → V 2}

def Speed (P : Patch) (b : V 4 → V 2) : Prop :=
  ∀ ⦃z⦄, P.area.has z → ‖b z‖ ≤ drift P.endT (z 1) / 4

private lemma velocity_est (hb : Band Ω k 0 1 b) (inc : Bool) :
    Band Ω k 0 1 (fun z => velocity inc (b z)) ∧
    ∃ v, Band Ω k (bias inc) 1 (fun z => velocity inc (b z) - v) := by
  cases inc
  · exact ⟨Band.const (tx (1/2) 0), tx (1/2) 0, Band.zero.congr fun {_} _ =>
      Eventually.of_forall fun _ => sub_self _⟩
  · have h := hb.comp (velocity true)
      (fun _ => contDiffAt_const.tx (contDiffAt_const.tx contDiffAt_id))
    exact ⟨h, 0, h.sub (Band.const _)⟩

private theorem boot (inc : Bool) (hq : 0 ≤ q)
    (speed : inc = true → P.Speed b) (hb : Band P.area k 0 1 b)
    (cd : ∀ j {z}, P.area.has z → ContDiffAt ℝ (↑(k+1 : ℕ)) (w j) z)
    (data : inc = true → ∀ j, Band P.start k q 1 (w j))
    (src : ∀ a : Amp, (∀ j, Band P.area k q a (w j)) →
      ∀ j, Band P.area k (bias inc + q) a (flow inc b (w j))) :
    ∀ j, Band P.area k q 1 (w j) := by
  obtain ⟨c, hc, mp⟩ := Est.Transport.max_principle (Fin 4) k
  have cd' j {z} (hz : P.area.has z) := (cd j hz).of_le
    (show (k : ℕ∞ω) ≤ _ by exact_mod_cast Nat.le_succ k)
  obtain ⟨B, hB, bd⟩ := Band.uniform fun j =>
    starter hq (cd' j) (fun hi => data hi j)
  obtain ⟨hv, v, hv'⟩ := velocity_est hb inc
  obtain ⟨D₀, hD₀, hV⟩ := hv'.get
  obtain ⟨a, ha, maximal⟩ := amplify cd' q
  obtain ⟨D₁, -, hW⟩ := Band.uniform (src a ha)
  let D := max D₀ D₁
  have hD : 0 < D := hD₀.trans_le (le_max_left ..)
  have cpos := zero_lt_one.trans_le hc
  obtain ⟨ρ, C, bar⟩ := barrier P inc hq (hB.trans_le (le_max_left B 1)) (mul_pos cpos hD)
  have low p (hp : P.area.has (fromLog p)) : cost q (fromLog p) ≤ ρ p :=
    (le_mul_of_one_le_left (cost_pos ..).le (le_max_right ..)).trans (bar p hp).1.1
  intro j
  refine Band.simple (cd' j) (c*C) fun {z} hz => ?_
  let p₀ := toLog z
  have hp₀ := to_box hz
  rw [← fromLog_toLog hz.1.1, cnorm_fromLog, mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (bar p₀ (from_box hp₀)).1.2 cpos.le)
  refine mp (K := P.logBox (p₀ 0)) (u:=fun i => w i ∘ fromLog)
    (compact_box ..) (fun p hp => (cost_pos ..).trans_le (low p (from_box hp)))
    (fun p hp => (bar p (from_box hp)).2.1)
    (fun i p hp => (cd i (from_box hp)).comp p contDiff_fromLog.contDiffAt) ?_ j p₀ hp₀
  intro i p hp
  have hp' := from_box hp
  by_cases h : (P.boundary inc).has (fromLog p)
  · left
    rw [← cnorm_fromLog]
    refine (bd i h).trans (le_trans ?_ (bar p hp').1.1)
    rw [show (1:Amp) (fromLog p) = 1 from rfl, mul_one]
    exact mul_le_mul_of_nonneg_right (le_max_left ..) (cost_pos ..).le
  right
  refine ⟨fun x => velocity inc (b (fromLog x)), v, 0, _,
    (hv.cd hp').comp _ contDiff_fromLog.contDiffAt, mul_pos hD (cost_pos (bias inc) (fromLog p)),
    enters hp h (fun hi => speed hi hp'), ?_, ?_, ?_⟩
  · rw [zero_mul, add_zero, ← mul_assoc]
    exact (bar p hp').2.2 _
  · have h₁ := hV hp'
    rw [cnorm_fromLog] at h₁
    exact h₁.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (cost_pos ..).le)
  intro M hM hw
  simp only [zero_mul, add_zero]
  apply le_trans (translate (inc:=inc) b (cd i hp')).le
  apply le_trans (hW i hp')
  apply le_trans (mul_le_mul_of_nonneg_right (show D₁ ≤ D from le_max_right ..)
    (mul_pos (cost_pos ..) (a.pos _)).le)
  rw [cost_add, mul_assoc, ← mul_assoc D]
  exact mul_le_mul_of_nonneg_left (maximal _ _ ((low _ hp').trans hM) (fun j => by
    rw [cnorm_fromLog]; exact hw j)) (mul_pos hD (cost_pos ..)).le

/-- Incoming transport bound. Velocity can vary; also the angular patch
shrinks, fast enough that we can trace backwards. -/
theorem incoming (hq : 0 ≤ q) (speed : P.Speed b) (hb : Band P.area k 0 1 b)
    (cd : ∀ j {z}, P.area.has z → ContDiffAt ℝ (↑(k+1 : ℕ)) (w j) z)
    (data : ∀ j, Band P.start k q 1 (w j))
    (src : ∀ a : Amp, (∀ j, Band P.area k q a (w j)) →
      ∀ j, Band P.area k q a (fun z => D (w j) z (nvec (z 0) (b z)))) :
    ∀ j, Band P.area k q 1 (w j) :=
  boot true hq (fun _ => speed) hb cd (fun _ => data)
    fun a ha j => (src a ha j).up (zero_add _).ge

/-- Outgoing transport bound. Source hypothesis allowing linear
dependence with coefficients O(1/√Y). -/
theorem outgoing (cd : ∀ j {z}, P.area.has z → ContDiffAt ℝ (↑(k+1 : ℕ)) (w j) z)
    (src : ∀ a : Amp, (∀ j, Band P.area k 0 a (w j)) →
      ∀ j, Band P.area k 8 a (fun z => D (w j) z L)) :
    ∀ j, Band P.area k 0 1 (w j) :=
  boot false le_rfl (by simp) (Band.const (0 : V 2)) cd (by simp)
    fun a ha j => Band.Y.mul (src a ha j)

end Patch

namespace Band

open _root_.Matrix

lemma mul_right {x y : V 4 → ℝ} (h : Band Ω k q a x) (g : Band Ω k r 1 y) :
    Band Ω k (q+r) a (fun z => x z * y z) :=
  ((g.mul h).up (add_comm ..).le).congr fun {_} _ => Eventually.of_forall fun _ => mul_comm ..

lemma bil {n : ℕ} {m : V 4 → Mat n n} (hm : Band Ω k q 1 m)
    {v w : V 4 → V n} (hv : Band Ω k r 1 v) (hw : Band Ω k 0 1 w) :
    Band Ω k (r+q) 1 (fun z => SmoothBranching.bil (m z) (v z) (w z)) :=
  sum fun i => (hv.app i).mul (sum fun j => ((hm.entry i j).mul (hw.app j)).up (add_zero _).le)

lemma matrix {n : ℕ} {m : V 4 → Mat n n}
    (h : ∀ i j, Band Ω k q a (fun z => m z i j)) : Band Ω k q a m :=
  pi fun i => pi (h i)

end Band

/-- Input bounds on a patch. -/
structure Wide (P : Patch) (X : Data) : Prop where
  framed {z : V 4} : P.area.has z → Framed 60 X.K X.E z
  speed : P.Speed (bsh ∘ X.K)
  lower : ∃ c : ℝ, 0 < c ∧ ∀ ⦃z⦄, P.area.has z → c ≤ f (X.K z) ∧ c ≤ (σ (X.K z)).det
  met : Band P.area 40 0 1 X.K
  Ymet : Band P.area 40 8 1 (pd 0 X.K)
  YY : Band P.area 40 24 1 (Syy X.K)
  YA : Band P.area 40 9 1 (Sya X.K)
  AA : Band P.area 40 0 1 (Saa X.K)

def boost3 (i j k : Idx) := i.boost + j.boost + k.boost

/-- Costs for Γ and Schouten in Wide estimates. A negative padding value
is used on one side where components vanish. -/
def gCost (gain : Bool) (b : ℤ) : ℤ := if 0 < b ∧ gain = false then 8 else 0
def sWide (b : ℤ) : ℤ :=
  if 2 ≤ b then 24 else if b = 1 then 9 else if b = 0 then 0 else -16

namespace Wide

variable {P : Patch} {X : Data} (h : Wide P X)
include h

lemma phys (hz : P.area.has z) : Physical X z :=
  Physical.mk' (P.area.pos hz) ((h.framed hz).of_le (by decide))

lemma via (hu : Band P.area k q a u) (he : ∀ z, Physical X z → v z = u z) :
    Band P.area k q a v :=
  hu.congr fun {_} hz => (h.phys hz).near.mono he

private lemma comp (w : M → R) (hw : ∀ m, f m ≠ 0 → (σ m).det ≠ 0 →
    ContDiffAt ℝ (↑(40:ℕ)) w m) : Band P.area 40 0 1 (w ∘ X.K) := by
  obtain ⟨c, hc, lower⟩ := h.lower
  have hf : Continuous f := continuous_id.matrix_elem _ _
  have hs : Continuous σ :=
    continuous_iff_continuousAt.mpr fun _ => (cd_σ (contDiffAt_id (n:=1))).continuousAt
  exact h.met.comp_closed ((isClosed_le continuous_const hf).inter
    (isClosed_le continuous_const hs.matrix_det)) (fun hz => lower hz)
    fun m hm => hw m (hc.trans_le hm.1).ne' (hc.trans_le hm.2).ne'

lemma lapse : Band P.area 40 0 1 (f ∘ X.K) := h.met.entry _ _
lemma ilapse : Band P.area 40 0 1 (fun z => (f (X.K z))⁻¹) :=
  h.comp (fun m => (f m)⁻¹) fun _ hp _ => (cd_f contDiffAt_id).inv hp
lemma log : Band P.area 40 0 1 (F X) :=
  h.comp (fun m => Real.log (f m)) fun _ hp _ => (cd_f contDiffAt_id).log hp
lemma shift : Band P.area 40 0 1 (bsh ∘ X.K) :=
  h.comp _ fun _ _ hs => cd_b contDiffAt_id hs

open _root_.Matrix

lemma frame (i j) : Band P.area 40 0 1 (E i j X) := by
  refine Patch.outgoing (w := fun p : A × A => E p.1 p.2 X)
    (fun p _ hz => ((h.framed hz).cd_frame.matrix_elem p.1 p.2).of_le (by decide)) ?_ (i, j)
  intro m he p
  have s := h.comp (fun g => (σ g)⁻¹) fun _ _ hs => (cd_σ contDiffAt_id).matrix_inv hs
  have sig : Band P.area 40 8 1 (pd 0 (σ ∘ X.K)) :=
    h.via (u:=fun z => σ (pd 0 X.K z)) (Band.matrix fun _ _ => h.Ymet.entry _ _)
      fun _ hz => D_σ hz.m1.contDiffAt _
  have b : Band P.area 40 8 m (fun z =>
      (X.E z * pd 0 (σ ∘ X.K) z * (σ (X.K z))⁻¹) p.1 p.2) := by
    simp only [Matrix.mul_apply]
    exact Band.sum fun d => (Band.sum fun e =>
      (he (p.1, e)).mul_right (sig.entry e d)).mul_right (s.entry d p.2)
  apply h.via (b.times (-1/2)).neg
  intro z hz
  unfold E
  rw [D_entry hz.dE, D_L, hz.parallel_nb.self_of_nhds]
  rfl

lemma frames : Band P.area 40 0 1 X.E := Band.matrix h.frame

lemma cof (i j) : Band P.area 40 0 1 (H i j X) :=
  ((h.met.pair h.frames).comp (Function.uncurry coframe) fun _ =>
    cd_H contDiffAt_id.fst contDiffAt_id.snd).entry i j

lemma vec (i) : Band P.area 40 0 1 (e i X) := by
  cases i with
  | L => exact Band.const L
  | S a =>
    exact h.frames.comp (fun m => up (m a)) fun _ =>
      contDiffAt_const.tx (contDiffAt_const.tx (contDiffAt_pi.mp contDiffAt_id _))
  | N =>
    have byy : Band P.area 40 0 1 (fun z => z 0) := Band.Y.up (by decide)
    exact h.ilapse.smul ((byy.pair h.shift).comp (Function.uncurry nvec) fun _ =>
      contDiffAt_id.fst.neg.tx (contDiffAt_const.tx contDiffAt_id.snd))

lemma tang (hk : k ≤ 40) (hu : Band P.area (k+1) q a u) {i : Idx} (hi : i ≠ .L) :
    Band P.area k q a (fun z => D u z (e i X z)) := by
  simp only [D_sum]
  conv => rhs; ext z; rw [Fin.sum_univ_succ]
  refine Band.add ?_ (Band.sum fun p =>
    ((((h.vec i).app p.succ).low hk).smul (hu.tangent p)).up (zero_add _).le)
  cases i with
  | L => contradiction
  | S _ => simp only [e_S, up0, zero_smul]; exact Band.zero
  | N =>
    refine (((h.ilapse.low hk).neg.smul hu.euler).up (zero_add _).le).congr fun {_} _ =>
      Eventually.of_forall fun _ => ?_
    dsimp only
    rw [e_N, N0, mul_neg, neg_smul, neg_smul, mul_smul]

private lemma schLS (b) : Band P.area 40 9 1 (S .L (.S b) X) := by
  refine h.via (Band.sum fun c => ((h.YA.app c).mul (h.frame b c))).neg ?_
  intro z _
  simp [S, e_L, e_S, L, bil, mulVec, dotProduct, Fin.sum_univ_succ, Sya, E, sp, up]

variable [CurvatureAPI] [BianchiAPI]

lemma sch (i j) : Band P.area 40 (sWide (i.boost + j.boost)) 1 (S i j X) := by
  match i, j with
  | i, .N => exact h.via Band.zero fun _ p => p.S_N _
  | .N, j => exact h.via Band.zero fun _ p => (p.S_sym ..).trans (p.S_N _)
  | .L, .L => exact h.via h.YY fun _ _ => by simp [S, e_L, L, bil_neg_neg, bil_single, Syy]
  | .L, .S _ => exact h.schLS _
  | .S _, .L => exact h.via (h.schLS _) fun _ p => p.S_sym ..
  | .S b, .S c =>
    have row d : Band P.area 40 0 1 (fun z => X.E z d) := Band.pi (h.frame d)
    exact h.via (h.AA.bil (row b) (row c)) fun _ _ => bil_up ..

omit [BianchiAPI] in
private lemma screen (i b c) : Band P.area 39 0 1 (Γ i (.S b) (.S c) X) := by
  by_cases hi : i = .L
  · subst i
    exact h.via Band.zero fun _ p => p.Γ_LSS ..
  have v j := (h.vec j).low (show 39 ≤ 40 by decide)
  have dk (j : Idx) (hj : j ≠ .L) k l :=
    (h.tang (k:=39) (by decide) h.met hj).bil (v k) (v l)
  let j := Idx.S b
  let l := Idx.S c
  have direct := (h.met.low (show 39 ≤ 40 by decide)).bil
    (h.tang (by decide) (h.vec j) hi) (v l)
  refine h.via (direct.add ((((dk i hi j l).add
    (dk j (by simp [j]) i l)).sub (dk l (by simp [l]) i j)).times (1/2))) ?_
  intro z p
  rw [Γ, conn, cov, bil_add_left, lower_christ p.sym p.m1.det_ne]
  unfold j l
  ring

omit [CurvatureAPI] [BianchiAPI] in
private lemma chi (b c) : Band P.area 40 8 1 (Γ (.S b) .L (.S c) X) := by
  apply h.via ((h.Ymet.neg.bil (h.vec (.S b)) (h.vec (.S c))).times (1/2))
  intro z p
  rw [Γ, conn, e_L, p.cov_L, D_L]
  simp only [e_S, up1]
  ring

lemma recover (gain : Bool) (hk : k ≤ 39)
    (ll : Band P.area k (gCost gain 1) a (fun z => z 0 * S .L .L X z))
    (ch : ∀ b c, Band P.area k (gCost gain 1) a (Γ (.S b) .L (.S c) X)) :
    ∀ i j l, Band P.area k (gCost gain (boost3 i j l)) a (Γ i j l X) := by
  have nn b : 0 ≤ gCost gain b := by unfold gCost; split <;> decide
  have zs (i j) (hv : ¬ (i = Idx.L ∧ j = Idx.L)) :
      Band P.area k 0 a (fun z => z 0 * S i j X z) :=
    ((Band.Y.mul ((h.sch i j).low (by omega))).up (by revert i j; decide)).amp
  let B i j l := Band P.area k (gCost gain (boost3 i j l)) a (Γ i j l X)
  have nl i : B i .N .L := by
    refine h.via (((((h.vec i).app 1).low (by omega)).up (nn _)).amp.sub
      (v:=fun z => z 0 * S i .L X z) ?_) fun _ p => p.Γ_NL _
    by_cases hi : i = .L
    · subst i; exact ll
    · exact (zs i .L (fun e => hi e.1)).up (nn _)
  have ns i b : B i .N (.S b) := h.via ((zs i (.S b) (by simp)).neg.up (nn _))
    fun _ p => p.Γ_NS ..
  have ls i b : B i .L (.S b) := by
    cases i with
    | L => exact h.via Band.zero fun _ p => p.Γ_LLS _
    | S c => exact ch ..
    | N =>
      have t : Band P.area k 0 a (diff (.S b) F X) :=
        (h.tang (by omega) (h.log.low (by omega)) (by simp)).amp
      refine h.via ((t.up (nn _)).sub (nl (.S b))) fun _ p => ?_
      rw [p.diff_F (.S b) (by simp), add_sub_cancel_right]
  have swap {i j l} (h' : B i l j) : B i j l := by
    unfold B boost3
    rw [add_right_comm]
    exact h.via (Band.neg h') fun _ p => p.skew ..
  rintro i (_|_|b) (_|_|c)
  · exact h.via Band.zero fun _ p => p.diag ..
  · exact swap (nl _)
  · exact ls ..
  · exact nl _
  · exact h.via Band.zero fun _ p => p.diag ..
  · exact ns ..
  · exact swap (ls ..)
  · exact swap (ns ..)
  · exact (((h.screen ..).low hk).up (nn _)).amp

lemma gamma : ∀ i j l, Band P.area 39 (gCost false (boost3 i j l)) 1 (Γ i j l X) :=
  h.recover false le_rfl
    ((Band.Y.mul (h.sch .L .L)).low (by decide)) fun _ _ => (h.chi ..).low (by decide)

end Wide

def Conn (P : Patch) (X : Data) (k : ℕ) (gain : Bool) : Prop :=
  ∀ i j l, Band P.area k (gCost gain (boost3 i j l)) 1 (Γ i j l X)

namespace Wide

variable [CurvatureAPI] [BianchiAPI] {P : Patch} {X : Data}

private lemma low_vanish {m i j : Idx} (p : Physical X z) (hb : boost3 m i j < -1) :
    connHat m i j X z = 0 := by
  have hn (b) : Γ .N .N (.S b) X z = 0 := by
    rw [p.Γ_NS, p.S_sym, p.S_N, mul_zero, neg_zero]
  have hn' b : Γ .N (.S b) .N X z = 0 := by rw [p.skew, hn, neg_zero]
  have cases' : (i = .N ∧ j = .N) ∨
      m = .N ∧ ∃ b, (i = .N ∧ j = .S b) ∨ (i = .S b ∧ j = .N) := by
    revert m i j; decide
  rcases cases' with ⟨rfl, rfl⟩|⟨rfl, _, ⟨rfl, rfl⟩|⟨rfl, rfl⟩⟩ <;>
    simp [connHat, gram, Idx.dual, p.diag, hn, hn']

variable (h : Wide P X)
include h

lemma correct {m i : Idx} {v : Idx → Field} {gain : Bool}
    {Q : ℤ → ℤ} {b : ℤ} (hk : k ≤ 40) (hg : Conn P X k gain)
    (table : ∀ r s, -1 ≤ r → r+s = b-1 → gCost gain r + Q s ≤ Q b)
    (hv : ∀ p s, s ≤ b → s = b - 1 - boost3 m i p →
      Band P.area k (Q s) a (v p.dual X)) :
    Band P.area k (Q b) a (corr m i v X) := by
  apply Band.sum
  intro p
  rcases lt_or_ge (boost3 m i p) (-1) with hp | hp
  · exact h.via Band.zero fun _ ph => by rw [low_vanish ph hp, mul_zero, zero_mul]
  · have hat : Band P.area k (gCost gain (boost3 m i p)) 1 (connHat m i p X) :=
      (hg m i p).sub (((((h.vec m).app 1).low hk).times _).up (by
        unfold gCost; split <;> decide))
    exact ((hat.times _).mul (hv p _ (by omega) rfl)).up (table _ _ hp (by omega))

end Wide

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.Sys.Climb
