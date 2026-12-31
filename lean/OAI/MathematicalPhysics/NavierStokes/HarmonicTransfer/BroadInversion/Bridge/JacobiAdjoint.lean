module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BroadInversion.Bridge.Definition
import Mathlib.Algebra.Order.Group.Pointwise.Interval
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast

/-! # Jacobi adjoint -/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.BroadInversion.Bridge
open Analysis.AsymptoticField Set Filter Ray
open scoped FastPack

variable [Scale]

/-! ## Integration in axial delay

Cap cost pays only the local lag length even on retarded paths. -/

section Delay

variable {c : Chart} {p : Pt} {d s : 𝓡}

theorem ray_cap_sub (hp : p ∈ domain) : Ray.cap p.d ⊆ cap p := by
  obtain ⟨-, -, -, hz, hz', hd⟩ := hp
  have h : width p.d / slack ≤ zWidth p.z / slack :=
    div_le_div_of_nonneg_right (le_min (width_le_z hz hz' hd) (width_le hd)) (by tfast)
  rintro v ⟨a, b, c⟩
  exact ⟨a.trans h, b.trans h, c⟩

theorem rotate_mem (hp : p ∈ domain) : rotate p ∈ domain := hp

private theorem ord_fiber (q : Base) : OrdConnected {d | (q, d) ∈ domain} := by
  constructor
  rintro a ha b ⟨t, y, s, z, z', hb⟩ d hd
  exact ⟨t, y, s, z, z'.trans_le (sub_le_sub_left hd.2 _),
    ordConnected_Ioo.out ha.2.2.2.2.2 hb hd⟩

theorem fiber (hp : p ∈ domain) (hd : d ∈ uIcc 0 p.d) : (p.1, d) ∈ domain := by
  refine (ord_fiber p.1).uIcc_subset ?_ hp hd
  obtain ⟨ht, hy, hq, hz, -⟩ := hp
  exact ⟨ht, hy, hq, hz, hz.trans_le (sub_zero _).symm.le, zero_lag⟩

def shorten (s : 𝓡) (p : Pt) : Pt := (p.1, s * p.d)

theorem shorten_mem (hs : s ∈ uIcc 0 1) (hp : p ∈ domain) : shorten s p ∈ domain := by
  apply fiber hp
  simpa only [image_mul_const_uIcc, zero_mul, one_mul] using
    (mem_image_of_mem (· * p.d) hs)

theorem shorten_active (hs : s ∈ uIcc 0 1) (hp : p ∈ c.active) : shorten s p ∈ c.active :=
  ⟨shorten_mem hs hp.1, hp.2⟩

theorem shorten_width (hs : s ∈ uIcc 0 1) : width (shorten s p).d ≤ width p.d := by
  change max ‖B‖ ‖s * p.d‖ ≤ _
  rw [norm_mul]
  exact max_le_max le_rfl (mul_le_of_le_one_left (norm_nonneg _) (col_unit_le' hs))

theorem zWidth_large (hp : p ∈ domain) : ‖Bs‖ ≤ zWidth p.z :=
  le_min (Bs_le hp.2.2.2.1) (by tfast)

def narrowCap : Set Pt := Metric.closedBall 0 ‖B‖⁻¹

theorem narrow_mem : narrowCap ∈ nhds 0 :=
  Metric.closedBall_mem_nhds _ (by tfast)

theorem narrow_le (hp : p ∈ domain) : narrowCap ⊆ cap p := by
  intro v hv
  have h : ‖v‖ ≤ ‖B‖⁻¹ := mem_closedBall_zero_iff.mp hv
  simp only [Prod.norm_def, max_le_iff] at h
  obtain ⟨⟨⟨⟨⟨ht, hz⟩, hy⟩, hq⟩, hf⟩, hd⟩ := h
  have hi : ‖B‖⁻¹ ≤ slack⁻¹ := by tfast
  apply ray_cap_sub hp
  have hd' : slack⁻¹ ≤ width p.d / slack := by
    rw [← one_div]
    exact div_le_div_of_nonneg_right (le_trans (by tfast) (B_le_width _)) (by tfast)
  exact ⟨ht.trans (hi.trans hd'), hz.trans (hi.trans hd'), hy.trans hi,
    hq, hf.trans hi, hd.trans (hi.trans hd')⟩

theorem zero_cap (hp : p ∈ domain) : 0 ∈ cap p :=
  narrow_le hp (mem_of_mem_nhds narrow_mem)

theorem jet_d (hp : p ∈ domain) : JetBound (cap p) Pt.d p (width p.d) := by
  apply PositiveOrderJetBound.cjet _ (norm_le_width _)
  refine (PositiveOrderJetBound.id (zero_cap hp) Subset.rfl).clm (.snd ..) ?_
  intro v hv
  exact hv.2.2.2.2.2.trans (div_le_self (width_pos _).le (by tfast))

theorem shorten_map (hs : s ∈ uIcc 0 1) (hp : p ∈ domain) :
    PositiveOrderJetBound (cap p) (shorten s) p (cap (shorten s p)) := by
  refine (PositiveOrderJetBound.id (zero_cap hp) Subset.rfl).clm
    ((ContinuousLinearMap.fst ..).prod (s • .snd ..)) ?_
  rintro v ⟨t, z, y, q, f, d⟩
  refine ⟨t, z, y, q, f, ?_⟩
  change ‖s * v.d‖ ≤ width (s * p.d) / slack
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_left d (norm_nonneg s)).trans ?_
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by tfast)
  rw [width, width, norm_mul, mul_max_of_nonneg _ _ (norm_nonneg _)]
  exact max_le_max (mul_le_of_le_one_left (norm_nonneg _) (col_unit_le' hs)) le_rfl

theorem regular_shorten : Regular (fun z : Pt × 𝓡 => shorten z.2 z.1) :=
  RegularOn.id.fst.fst.prod (RegularOn.id.snd.mul RegularOn.id.fst.snd)

/-! ### The integral -/

abbrev Lift := Pt → 𝓒
def past (f : Lift) : Lift := fun p => intervalIntegral 0 p.d (fun d => f (p.1, d))
variable {f g : Lift} {R S : Pt → ℝ}

theorem tendsto_fiber (p : Pt) :
    Tendsto (Prod.mk p.1) (nhds p.d) (nhds p) :=
  tendsto_const_nhds.prodMk_nhds tendsto_id

theorem fiber_ni (hf : RegularOn f domain) (hp : p ∈ domain) :
    NearlyInternalOn (fun d => f (p.1, d)) (uIcc 0 p.d) :=
  (hf.comp (.prod (.const _) .id) (fun _ hd => fiber hp hd)).ni

theorem past_unit (hf : RegularOn f domain) (hp : p ∈ domain) :
    past f p = p.d • intervalIntegral 0 1 (fun s => f (shorten s p)) := by
  simpa only [sub_zero, zero_add, past, shorten] using intervalIntegral_unit (fiber_ni hf hp)

theorem past_sub (hf : RegularOn f domain) (hg : RegularOn g domain) (hp : p ∈ domain) :
    past (f - g) p = past f p - past g p :=
  intervalIntegral_sub (fiber_ni hf hp) (fiber_ni hg hp)

/-- Lag derivative predicate. -/
def LagDeriv (f : Lift) (p : Pt) (z : 𝓒) : Prop :=
  HasDerivAt (fun d => f (p.1, d)) z p.d

theorem past_deriv (hf : RegularOn f domain) (hp : p ∈ domain) :
    LagDeriv (past f) p (f p) := by
  let I := {d | (p.1, d) ∈ domain}
  have ho : IsOpen I := isOpen_domain.preimage (continuous_const.prodMk continuous_id')
  have h0 : 0 ∈ I := fiber hp left_mem_uIcc
  have hI : I.OrdConnected := ord_fiber _
  have ni : NearlyInternalOn (fun d => f (p.1, d)) I :=
    (hf.comp (.prod (.const _) .id) (fun _ hd => hd)).ni
  exact (hasDerivWithinAt_intervalIntegral hI ni h0
    (show p.d ∈ I from hp)).hasDerivAt (ho.mem_nhds hp)

private theorem past_short (hf : RegularOn f domain) :
    RegularOn (fun z : Pt × 𝓡 => f (shorten z.2 z.1)) (domain ×ˢ uIcc 0 1) :=
  hf.comp (regular_shorten.mono (subset_univ _)) (fun _ hz => shorten_mem hz.2 hz.1)

theorem reg_past (hf : RegularOn f domain) : RegularOn (past f) domain := by
  have hi : RegularOn (fun p => intervalIntegral 0 1 (fun s => f (shorten s p))) domain :=
    RegularOn.intervalIntegral_const_open (past_short hf) isOpen_domain
  exact (RegularOn.id.snd.smul hi).congr (fun _ hp => past_unit hf hp)

theorem jet_past (hf : RegularOn f domain) (hp : p ∈ domain) {A : ℝ}
    (hj : ∀ s ∈ uIcc 0 1, JetBound (cap (shorten s p)) f (shorten s p) A) :
    JetBound (cap p) (past f) p (width p.d * A) := by
  have hi := JetBound.ci (f := fun p s => f (shorten s p)) (past_short hf)
    isOpen_domain hp (fun s hs => (hj s hs).comp (shorten_map hs hp))
  rw [sub_zero, norm_one, one_mul] at hi
  exact ((jet_d hp).smul hi).congr
    (eventually_of_mem (isOpen_domain.mem_nhds hp) (fun _ h => past_unit hf h))

/-! ### Supported lifts -/

namespace Chart

structure Cost (c : Chart) (f : Lift) (R : Pt → ℝ) : Prop where
  reg : RegularOn f domain
  per : Periodic f
  jet : ∀ p ∈ c.active, JetBound (cap p) f p (R p)
  off : ∀ p ∈ domain, c.m p.1 = 0 → f p = 0

def Growing (c : Chart) (R : Pt → ℝ) : Prop :=
  ∀ p ∈ c.active, ∀ s ∈ uIcc 0 1, R (shorten s p) ≤ R p

namespace Cost

theorem mono (hf : c.Cost f R) (h : ∀ p ∈ c.active, R p ≤ S p) : c.Cost f S :=
  { hf with jet := fun p hp => (hf.jet _ hp).mono (h p hp) }

theorem congr (hf : c.Cost f R) (he : EqOn g f domain) : c.Cost g R where
  reg := hf.reg.congr he
  per p hp := by rw [he hp, he (rotate_mem hp), hf.per p hp]
  jet p hp := (hf.jet p hp).congr (he.eventuallyEq_of_mem (isOpen_domain.mem_nhds hp.1))
  off p hp := by rw [he hp]; exact hf.off p hp

theorem add (hf : c.Cost f R) (hg : c.Cost g R) : c.Cost (f + g) R where
  reg := hf.reg.add hg.reg
  per p hp := congrArg₂ (· + ·) (hf.per p hp) (hg.per p hp)
  jet _ hp := (hf.jet _ hp).add_same (hg.jet _ hp)
  off p hp hm := by rw [Pi.add_apply, hf.off p hp hm, hg.off p hp hm, add_zero]

theorem zero (h : ∀ p ∈ c.active, 0 ≤ R p) : c.Cost 0 R where
  reg := .const 0
  per _ _ := rfl
  jet _ hp := (JetBound.const 0).mono (norm_zero.trans_le (h _ hp))
  off _ _ _ := rfl

theorem cmul (ha : c.Cost f R) (z : 𝓒) :
    c.Cost (fun p => z * f p) (fun p => ‖z‖ * R p) where
  reg := (RegularOn.const _).mul ha.reg
  per p hp := congrArg (z * ·) (ha.per p hp)
  jet _ hp := (JetBound.const z).mul (ha.jet _ hp)
  off p hp hm := by rw [ha.off p hp hm,mul_zero]

theorem mul_rep {k} (hf : c.Cost f R) (hg : c.RepCost k g S) :
    c.Cost (f * g) (fun p => R p * S p) where
  reg := hf.reg.mul hg.reg
  per p hp := congrArg₂ (· * ·) (hf.per p hp) (hg.per p hp)
  jet _ hp := (hf.jet _ hp).mul (hg.jet _ hp)
  off p hp hm := by rw [Pi.mul_apply, hf.off p hp hm, zero_mul]

theorem delay (hf : c.Cost f R) (hr : c.Growing R) :
    c.Cost (past f) (fun p => width p.d * R p) where
  reg := reg_past hf.reg
  per _ hp := intervalIntegral_congr (fun _ hd => hf.per _ (fiber hp hd))
  jet p hp := jet_past hf.reg hp.1 (fun _ hs =>
    (hf.jet _ (shorten_active hs hp)).mono (hr p hp _ hs))
  off _ hp hm := intervalIntegral_eq_zero_of_uIcc (fun _ hd => hf.off _ (fiber hp hd) hm)

end Cost

/-- Multiply by reciprocal axial velocity. -/
def weight (c : Chart) (f : Lift) : Lift := fun p => c.w p • f p

theorem Cost.weight (hc : c.Good) (hf : c.Cost f R) : c.Cost (c.weight f) R where
  reg := hc.regW.smul hf.reg
  per p hp := congrArg₂ (· • ·) (hc.perW p hp) (hf.per p hp)
  jet _ hp := (hc.jetW _ hp).smul_one_left (hf.jet _ hp)
  off p hp hm := by unfold Chart.weight; rw [hf.off p hp hm, smul_zero]

abbrev mass := ‖hM‖ * ‖B‖ * slack

theorem Good.cost (hc : c.Good) : c.Cost (fun p => c.m p.1) (fun _ => mass) where
  reg := hc.regMass
  per := hc.perMass
  jet := hc.jetMass
  off _ _ := id

end Chart

/-- Reset lag to zero. -/
abbrev clear (p : Pt) : Pt := (p.1, 0)

theorem clear_mem (hp : p ∈ domain) : clear p ∈ domain :=
  fiber hp left_mem_uIcc

theorem clear_active (hp : p ∈ c.active) : clear p ∈ c.active :=
  ⟨clear_mem hp.1, hp.2⟩

theorem clear_map (hp : p ∈ domain) : PositiveOrderJetBound (cap p) clear p (cap (clear p)) := by
  have he : clear = shorten 0 := by funext; unfold clear shorten; rw [zero_mul]
  rw [he]
  exact shorten_map left_mem_uIcc hp

theorem Chart.Cost.start (hf : c.Cost f R) : c.Cost (fun p => f (clear p)) (R ∘ clear) where
  reg := hf.reg.comp (RegularOn.id.fst.prod (.const 0)) (fun _ hp => clear_mem hp)
  per _ hp := hf.per _ (clear_mem hp)
  jet _ hp := (hf.jet _ (clear_active hp)).comp (clear_map hp.1)
  off _ hp := hf.off _ (clear_mem hp)

end Delay

/-! ## Contraction for supported Volterra kernels -/

section Convergence

open scoped Topology

namespace Chart

variable {c : Chart} {f g : Lift} {R : Pt → ℝ} {r K : ℝ}

theorem Cost.narrow (hf : c.Cost f R) (h : ∀ p ∈ c.active, R p ≤ K) (hk : 0 ≤ K)
    (p : Pt) (hp : p ∈ domain) : JetBound narrowCap f p K := by
  have hn := isOpen_domain.mem_nhds hp
  refine (hf.reg.regAt hn).cjet_of_nonzero hk (eventually_of_mem hn fun q hq hne => ?_)
  have ha : q ∈ c.active := ⟨hq, fun hm => hne (hf.off q hq hm)⟩
  exact ((hf.jet q ha).mono_set (narrow_le hq)).mono (h q ha)

/-- Pointwise convergence of all derivatives, not necessarily at a
single rate in unscaled directions. -/
structure Converges (F : ℕ → Lift) (f : Lift) : Prop where
  reg : RegularOn f domain
  tendsto : ∀ vs p, p ∈ domain →
    Tendsto (fun n => cds univ vs (F n) p) atTop (𝓝 (cds univ vs f p))

variable {F : ℕ → Lift}

theorem Converges.value (h : Converges F f) (p : Pt) (hp : p ∈ domain) :
    Tendsto (fun n => F n p) atTop (𝓝 (f p)) := h.tendsto [] p hp

theorem Converges.cost (h : Converges F f) (hc : ∀ᶠ n in atTop, c.Cost (F n) R) :
    c.Cost f R where
  reg := h.reg
  per p hp := tendsto_nhds_unique_of_eventuallyEq (h.value _ (rotate_mem hp))
    (h.value p hp) (hc.mono fun _ hn => hn.per p hp)
  jet p hp := ⟨h.reg.regAt (isOpen_domain.mem_nhds hp.1), fun vs hv =>
    le_of_tendsto (h.tendsto vs p hp.1).norm (hc.mono fun _ hn => (hn.jet p hp).bound vs hv)⟩
  off p hp hm := tendsto_nhds_unique_of_eventuallyEq (h.value p hp)
    tendsto_const_nhds (hc.mono fun _ hn => hn.off p hp hm)

private theorem sub_deriv (hf : RegularOn f domain) (hg : RegularOn g domain)
    {p : Pt} (hp : p ∈ domain) (vs : List Pt) :
    cds univ vs (f - g) p = cds univ vs f p - cds univ vs g p :=
  let hn := isOpen_domain.mem_nhds hp
  (hf.regAt hn).cdr.cds_sub (hg.regAt hn).cdr vs

theorem Converges.sub_const (h : Converges F f) (hr : ∀ n, RegularOn (F n) domain)
    (hg : RegularOn g domain) : Converges (fun n => F n - g) (f - g) where
  reg := h.reg.sub hg
  tendsto vs p hp := by
    rw [sub_deriv h.reg hg hp]
    exact ((h.tendsto vs p hp).sub_const _).congr
      (fun n => (sub_deriv (hr n) hg hp vs).symm)

/-- Cauchy in supported cost implies convergence of all derivatives. -/
theorem limit (h : ∀ n, RegularOn (F n) domain)
    (hc : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ m ≥ N, c.Cost (F n - F m) (fun _ => ε)) :
    ∃ f, Converges F f := by
  have hC (vs : List Pt) :
      UniformCauchySeqOn (fun n => cds univ vs (F n)) atTop domain := by
    refine uniformCauchy_cds narrow_mem (fun n _ hp =>
      ((h n).regAt (isOpen_domain.mem_nhds hp)).cdr) ?_ vs
    intro ε he
    obtain ⟨N, hN⟩ := hc ε he
    refine ⟨N, fun n hn m hm p hp us hu => ?_⟩
    rw [← sub_deriv (h n) (h m) hp]
    exact ((hN n hn m hm).narrow (fun _ _ => le_rfl) he.le p hp).bound us hu
  let f p := atTop.limUnder (fun n => F n p)
  have ht p (hp : p ∈ domain) : Tendsto (fun n => F n p) atTop (𝓝 (f p)) :=
    ((hC []).cauchySeq hp).tendsto_limUnder
  obtain ⟨hr, hd⟩ := regularOn_of_uniformCauchy_open isOpen_domain h hC ht
  exact ⟨f, hr, fun vs _ hp => (hd vs).tendsto_at hp⟩

/-! ### Fixed point on pairs -/

abbrev Row := Bool → Lift

def Box (c : Chart) (R : Pt → ℝ) (f : Row) (r : ℝ) : Prop :=
  ∀ i, c.Cost (f i) (fun p => r * R p)

def Bounded (c : Chart) (R : Pt → ℝ) : Prop :=
  ∃ K ≥ 0, ∀ p ∈ c.active, R p ∈ Icc 0 K

theorem Bounded.nonneg (hr : c.Bounded R) {p : Pt} (hp : p ∈ c.active) : 0 ≤ R p :=
  (hr.choose_spec.2 _ hp).1

variable {x y : Row}

namespace Box

theorem zero (hr : c.Bounded R) (h : 0 ≤ r) : c.Box R 0 r :=
  fun _ => Cost.zero (fun _ hp => mul_nonneg h (hr.nonneg hp))

theorem mono (hx : c.Box R x r) (hr : c.Bounded R) (h : r ≤ K) : c.Box R x K :=
  fun i => (hx i).mono (fun _ hp => mul_le_mul_of_nonneg_right h (hr.nonneg hp))

theorem add (hx : c.Box R x r) (hy : c.Box R y r) : c.Box R (x + y) r :=
  fun i => (hx i).add (hy i)

theorem sub (hx : c.Box R x r) (hy : c.Box R y r) : c.Box R (x - y) r := by
  rw [sub_eq_add_neg]
  exact hx.add fun i => by simpa using! (hy i).cmul (-1)

theorem eq (h : ∀ n : ℕ, c.Box R (x - y) (K ^ n)) (hk : K ∈ Ico 0 1) (i : Bool) :
    EqOn (x i) (y i) domain := by
  intro p hp
  apply sub_eq_zero.mp
  by_cases hm : c.m p.1 = 0
  · exact (h 0 i).off p hp hm
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hk.1 hk.2).mul_const (R p)
  rw [zero_mul] at ht
  exact norm_le_zero_iff.mp (ge_of_tendsto ht
    (Eventually.of_forall fun n => ((h n i).jet p ⟨hp, hm⟩).norm))

end Box

theorem fixed (hr : c.Bounded R) (hk : K ∈ Ico 0 1)
    (G : Row → Row) (h0 : c.Box R (G 0) 1)
    (hG : ∀ x y, c.Box R x 1 → c.Box R y 1 →
      ∀ r ≥ 0, c.Box R (x - y) r → c.Box R (G x - G y) (r * K)) :
    ∃ x, c.Box R x 1 ∧ ∀ i, EqOn (x i) (G x i) domain := by
  let X (n : ℕ) := G^[n] 0
  have step n : X (n + 1) = G (X n) := Function.iterate_succ_apply' ..
  have hz := Box.zero hr zero_le_one
  have hX (n) : c.Box R (X n) 1 := by
    induction n with
    | zero => exact hz
    | succ n ih =>
      rw [step, ← sub_add_cancel (G (X n)) (G 0)]
      exact ((hG _ _ ih hz _ zero_le_one (ih.sub hz)).mono hr
        ((one_mul K).le.trans hk.2.le)).add h0
  have hC (n) : ∀ m ≥ n, ∀ l ≥ n, c.Box R (X m - X l) (K ^ n) := by
    induction n with
    | zero => rw [pow_zero]; exact fun m _ l _ => (hX m).sub (hX l)
    | succ n ih =>
      rintro (_|m) hm (_|l) hl
      all_goals try omega
      rw [step, step l, pow_succ]
      exact hG _ _ (hX m) (hX l) _ (pow_nonneg hk.1 _)
        (ih m (by omega) l (by omega))
  have hex (i : Bool) : ∃ f, Converges (fun n => X n i) f := by
    refine limit (c := c) (fun n => (hX n i).reg) (fun ε he => ?_)
    obtain ⟨C, -, hC'⟩ := hr
    have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hk.1 hk.2).mul_const C
    rw [zero_mul] at ht
    obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds he)).exists
    exact ⟨n, fun m hm l hl => (hC n m hm l hl i).mono (fun _ hp =>
      (mul_le_mul_of_nonneg_left (hC' _ hp).2 (pow_nonneg hk.1 _)).trans hn.le)⟩
  choose x hx using hex
  have hb : c.Box R x 1 := fun i => (hx i).cost (Eventually.of_forall fun n => hX n i)
  have hd (n m) (hm : n ≤ m) : c.Box R (x - X m) (K ^ n) :=
    fun i => ((hx i).sub_const (fun l => (hX l i).reg) (hX m i).reg).cost
      ((eventually_ge_atTop n).mono fun l hl => hC n l hl m hm i)
  refine ⟨x, hb, Box.eq (R := R) (c := c) (fun n => ?_) hk⟩
  have h1 := hd n (n + 1) (Nat.le_succ _)
  rw [step] at h1
  have h2 := (hG _ _ hb (hX n) _ (pow_nonneg hk.1 _) (hd n n le_rfl)).mono hr
    (mul_le_of_le_one_right (pow_nonneg hk.1 _) hk.2.le)
  simpa only [sub_sub_sub_cancel_right] using h1.sub h2

end Chart

end Convergence

/-! ## Jacobi adjoint along lifted paths

For moments of the two-vector W and V = DW.  We seek adjoint
row kernels X,Y satisfying
  ∂ X = w YM,    ∂ Y = w (X + YN)
where M,N lift the Jacobi coefficients on position and
velocity. Solve for Y alone, as a Volterra equation:
  Y = Y₀ + H X₀ + H (H (YM) + YN)
where Hf is the integral of w f. The source has the
desired lag-sensitive weight. This weight is nondecreasing
along each lag fiber (outward), so H still costs at most T
in weighted boxes. Then smallness of T²M and TN gives
a strict contraction on Y. -/

section Adjoint

namespace Chart

/-- Right action by coefficient matrix. -/
def act (m : Bool → Row) (y : Row) : Row :=
  fun i => y false * m false i + y true * m true i

/-- Volterra integral H. -/
def carry (c : Chart) (y : Row) : Row :=
  fun i => past (c.weight (y i))

def RegRow (y : Row) : Prop := ∀ i, RegularOn (y i) domain

variable {c : Chart} {x y : Row} {m n : Bool → Row} {R : Pt → ℝ} {r K : ℝ}

theorem act_sub (m) (x y) : act m (x - y) = act m x - act m y := by
  funext i
  simp only [act, Pi.sub_apply, sub_mul]
  exact sub_add_sub_comm ..

theorem Box.reg (hy : c.Box R y r) : RegRow y := fun i => (hy i).reg

theorem Box.act {l : Bool → Bool → Raw} (hy : c.Box R y r)
    (hm : ∀ i j, c.RepCost (l i j) (m i j) (fun _ => K)) :
    c.Box R (act m y) (r * K) :=
  fun i => (((hy false).mul_rep (hm false i)).add
    ((hy true).mul_rep (hm true i))).mono (fun _ _ => (mul_right_comm ..).le)

theorem reg_weight (hc : c.Good) (hy : RegRow y) (i) :
    RegularOn (c.weight (y i)) domain := hc.regW.smul (hy i)

theorem Box.carry (hc : c.Good) (hr : c.Growing R) (h : 0 ≤ r) (hy : c.Box R y r) :
    c.Box R (c.carry y) (r*‖emissionTimescale‖) := by
  intro i
  refine (((hy i).weight hc).delay (fun p hp s hs =>
    mul_le_mul_of_nonneg_left (hr p hp s hs) h)).mono (fun p hp => ?_)
  rw [mul_comm r ‖emissionTimescale‖, mul_assoc]
  exact mul_le_mul_of_nonneg_right (width_le hp.1.2.2.2.2.2) ((hy i).jet p hp).nonneg

theorem Box.carry_sub (hc : c.Good) (hr : c.Growing R) (h : 0 ≤ r)
    (hx : RegRow x) (hy : RegRow y) (hd : c.Box R (x - y) r) :
    c.Box R (c.carry x - c.carry y) (r*‖emissionTimescale‖) := by
  intro i
  refine (hd.carry hc hr h i).congr (fun p hp => ?_)
  have he : c.weight ((x - y) i) = c.weight (x i) - c.weight (y i) :=
    funext (fun _ => smul_sub ..)
  change _ = past (c.weight ((x - y) i)) p
  rw [he]
  exact (past_sub (reg_weight hc hx i) (reg_weight hc hy i) hp).symm

def lagTerm (c : Chart) (m n : Bool → Row) (y : Row) :=
  c.carry (c.carry (act m y)) + c.carry (act n y)

theorem carry_zero (c : Chart) : c.carry 0 = 0 := by
  funext i p
  simp [carry, weight, past]

theorem act_zero (m) : act m 0 = 0 := by
  funext i; simp [act]

variable {l : System}

theorem solve (hc : c.Good)
    (hm : ∀ i j, c.RepCost (l.m i j) (m i j) (fun _ => mRate))
    (hn : ∀ i j, c.RepCost (l.n i j) (n i j) (fun _ => nRate))
    (hb : c.Bounded R) (hr : c.Growing R)
    {v : Row} (hv : c.Box R v 1) :
    ∃ y, c.Box R y 1 ∧ ∀ i, EqOn (y i) ((v + c.lagTerm m n y) i) domain := by
  have hk : Real.exp (-0.05) ∈ Ico 0 1 := ⟨by tfast, by tfast⟩
  refine fixed hb hk (fun y => v + c.lagTerm m n y) ?_ ?_
  · simpa only [lagTerm, act_zero, carry_zero, add_zero]
  intro x y hx hy r h hd
  rw [add_sub_add_left_eq_sub, lagTerm, lagTerm, add_sub_add_comm]
  have hmp : 0 ≤ mRate := by unfold mRate; tfast
  have hnp : 0 ≤ nRate := by unfold nRate; tfast
  apply Box.add
  · have h1 := hd.act hm
    rw [act_sub] at h1
    have h2 := h1.carry_sub hc hr (mul_nonneg h hmp) (hx.act hm).reg (hy.act hm).reg
    have h3 := h2.carry_sub hc hr (mul_nonneg (mul_nonneg h hmp) (norm_nonneg _))
      ((hx.act hm).carry hc hr (mul_nonneg zero_le_one hmp)).reg
      ((hy.act hm).carry hc hr (mul_nonneg zero_le_one hmp)).reg
    apply h3.mono hb
    rw [mul_assoc r, mul_assoc r]
    exact mul_le_mul_of_nonneg_left (by unfold mRate; tfast) h
  · have h1 := hd.act hn
    rw [act_sub] at h1
    have h2 := h1.carry_sub hc hr (mul_nonneg h hnp) (hx.act hn).reg (hy.act hn).reg
    apply h2.mono hb
    rw [mul_assoc r]
    exact mul_le_mul_of_nonneg_left (by unfold nRate; tfast) h

/-! ### Lag-sensitive kernel weight -/

variable {a : ℤ} {j : ℕ} {M : ℝ} {p : Pt}

def bill (c : Chart) (a : ℤ) (j : ℕ) (M : ℝ) (p : Pt) :=
  M * mass * max (width p.d * c.rRate a j p) (c.sRate a j p)

theorem mass_nn : 0 ≤ mass := by unfold mass; tfast

theorem base_ok (hc : c.Good) (hp : p ∈ c.active) : ‖B‖ * c.eff a p ∈ Icc 0 1 :=
  let h := hc.eff_bounds a hp
  ⟨mul_nonneg (norm_nonneg _) ((norm_nonneg _).trans h.1),
    (mul_le_mul_of_nonneg_left h.2 (norm_nonneg _)).trans (by tfast)⟩

theorem bill_bounded (hc : c.Good) (hM : 0 ≤ M) : c.Bounded (c.bill a j M) := by
  have h := mul_nonneg hM mass_nn
  refine ⟨_, mul_nonneg h (norm_nonneg emissionTimescale), fun p hp => ?_⟩
  have he := base_ok (a := a) hc hp
  have sr : c.sRate a j p ≤ 1 := pow_le_one₀ he.1 he.2
  have rr : c.rRate a j p ≤ 1 := pow_le_one₀ he.1 he.2
  refine ⟨mul_nonneg h (le_max_of_le_right (pow_nonneg he.1 _)),
    mul_le_mul_of_nonneg_left (max_le ?_ (sr.trans (by tfast))) h⟩
  exact (mul_le_of_le_one_right (width_pos _).le rr).trans (width_le hp.1.2.2.2.2.2)

theorem bill_grow (hc : c.Good) (hM : 0 ≤ M) : c.Growing (c.bill a j M) :=
  fun _ hp _ hs => mul_le_mul_of_nonneg_left (max_le_max
    (mul_le_mul_of_nonneg_right (shorten_width hs) (pow_nonneg (base_ok hc hp).1 _)) le_rfl)
      (mul_nonneg hM mass_nn)

omit [Scale] in
private theorem epoch {w b u : ℝ} (hw : 0 < w) (hw' : 1 ≤ w) (hb : 1 ≤ b) (hu : 0 ≤ u) (j : ℕ) :
    max (w * (b * u) ^ (2 - j)) ((b * u) ^ (1 - j)) ≤ w * (b * max u w⁻¹) ^ (2 - j) := by
  let r := b * max u w⁻¹
  have hb' := zero_le_one.trans hb
  have he : b * u ≤ r := mul_le_mul_of_nonneg_left (le_max_left ..) hb'
  have he' := mul_nonneg hb' hu
  refine max_le (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he' he _) hw.le)
    ((pow_le_pow_left₀ he' he _).trans ?_)
  have hm : 1 ≤ w * r := by
    have hv : w⁻¹ ≤ r := (le_max_right u _).trans
      (le_mul_of_one_le_left (le_max_of_le_left hu) hb)
    exact (mul_inv_cancel₀ hw.ne').symm.trans_le (mul_le_mul_of_nonneg_left hv hw.le)
  by_cases hj : j < 2
  · rw [show 2 - j = (1 - j) + 1 from by omega, pow_succ', ← mul_assoc]
    exact le_mul_of_one_le_left (pow_nonneg (he'.trans he) _) hm
  rw [show 1 - j = 2 - j from by omega]
  exact le_mul_of_one_le_left (pow_nonneg (he'.trans he) _) hw'

theorem bill_size (hc : c.Good) (hM : 0 ≤ M) (hp : p ∈ c.active) :
    c.bill a j M p ≤ M * size j p.d (c.eff a p) := by
  have hb : 1 ≤ ‖B‖ := by tfast
  have he := epoch (width_pos p.d) (hb.trans (B_le_width p.d)) hb
    ((norm_nonneg _).trans (hc.eff_bounds a hp).1) j
  refine (mul_le_mul_of_nonneg_left he (mul_nonneg hM mass_nn)).trans ?_
  apply le_of_eq
  unfold size rate mass
  ac_rfl

/-! ### Source and adjoint system -/

/-- Lag-independent initial kernel. -/
def launch (c : Chart) (r : Row) : Row :=
  fun i p => c.m p.1 * r i (clear p)

theorem Cost.launch {r : Bool → Raw} (hc : c.Good)
    (hx : ∀ i, c.RepCost (r i) (x i) R) (i) :
    c.Cost (c.launch x i) (fun p => mass * R (clear p)) :=
  (hc.cost.mul_rep (hx i)).start

variable {r₀ s₀ : Bool → Raw} {r' s' : Row}

theorem source (hc : c.Good) (hM : 0 ≤ M)
    (hx : ∀ i, c.RepCost (r₀ i) (r' i) (fun p => M * c.rRate a j p))
    (hy : ∀ i, c.RepCost (s₀ i) (s' i) (fun p => M * c.sRate a j p)) :
    c.Box (c.bill a j M) (c.launch s' + c.carry (c.launch r')) 1 := by
  intro i
  apply Cost.add
  · refine (Cost.launch hc hy i).mono (fun p _ => ?_)
    rw [one_mul, bill, ← mul_assoc, mul_comm mass]
    exact mul_le_mul_of_nonneg_left (le_max_right ..) (mul_nonneg hM mass_nn)
  · refine (((Cost.launch hc hx i).weight hc).delay (fun _ _ _ _ => le_rfl)).mono
      (fun p _ => ?_)
    rw [one_mul, bill, ← mul_assoc mass, mul_comm mass, mul_left_comm (width _)]
    exact mul_le_mul_of_nonneg_left (le_max_left ..) (mul_nonneg hM mass_nn)

structure Adjoint (c : Chart) (a : ℤ) (j : ℕ) (M : ℝ)
    (m n : Bool → Row) (r s x y : Row) : Prop where
  reg : RegRow x
  cost : ∀ i, c.Cost (y i) (c.bill a j M)
  x0 : ∀ i, ∀ p ∈ domain, p.d = 0 → x i p = c.launch r i p
  y0 : ∀ i, ∀ p ∈ domain, p.d = 0 → y i p = c.launch s i p
  dx : ∀ i, ∀ p ∈ domain, LagDeriv (x i) p (c.w p • act m y i p)
  dy : ∀ i, ∀ p ∈ domain, LagDeriv (y i) p (c.w p • (x i p + act n y i p))

private theorem carry_deriv (hc : c.Good) (hy : RegRow y) (hp : p ∈ domain) (i) :
    LagDeriv (c.carry y i) p (c.w p • y i p) :=
  past_deriv (reg_weight hc hy i) hp

private theorem launch_deriv (c : Chart) (x : Row) (i) (p : Pt) :
    LagDeriv (c.launch x i) p 0 :=
  hasDerivAt_const _ (c.launch x i p)

theorem adjoint (hc : c.Good) (hM : 0 ≤ M)
    (hm : ∀ i j, c.RepCost (l.m i j) (m i j) (fun _ => mRate))
    (hn : ∀ i j, c.RepCost (l.n i j) (n i j) (fun _ => nRate))
    (hr : ∀ i, c.RepCost (r₀ i) (r' i) (fun p => M * c.rRate a j p))
    (hs : ∀ i, c.RepCost (s₀ i) (s' i) (fun p => M * c.sRate a j p)) :
    ∃ x y, c.Adjoint a j M m n r' s' x y := by
  obtain ⟨y, hy, he⟩ := solve hc hm hn (bill_bounded hc hM) (bill_grow hc hM)
    (source hc hM hr hs)
  let x := c.launch r' + c.carry (act m y)
  have hr' : RegRow (c.launch r') := fun i => (Cost.launch hc hr i).reg
  have hm' := (hy.act hm).reg
  have hn' := (hy.act hn).reg
  have hu : RegRow (c.carry (act m y)) := fun i => reg_past (reg_weight hc hm' i)
  refine ⟨x, y, (fun i => (hr' i).add (hu i)), (fun i => (hy i).mono fun _ _ => (one_mul _).le),
    ?_, ?_, ?_, ?_⟩
  · intro i p _ hd
    simp only [x, Pi.add_apply, carry, past, hd, intervalIntegral_same, add_zero]
  · intro i p hp hd
    rw [he i hp]
    simp only [lagTerm, Pi.add_apply, carry, past, hd, intervalIntegral_same, add_zero]
  · intro i p hp
    rw [← zero_add (c.w p • _)]
    exact (launch_deriv c r' i p).add (carry_deriv hc hm' hp i)
  · intro i p hp
    simp only [x, Pi.add_apply, smul_add, add_assoc]
    rw [← zero_add (c.w p • c.launch r' i p)]
    refine (((launch_deriv c s' i p).add (carry_deriv hc hr' hp i)).add
      ((carry_deriv hc hu hp i).add (carry_deriv hc hn' hp i))).congr_of_eventuallyEq ?_
    filter_upwards [tendsto_fiber p (isOpen_domain.mem_nhds hp)] with d hd
    exact he i hd

end Chart

end Adjoint

end HarmonicTransfer.BroadInversion.Bridge

end

end OAI.MathematicalPhysics.NavierStokes
