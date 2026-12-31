module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.ChirpPair.KCloud
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.KHullTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory

/-!
# Waveform helpers

Additional tools for `K.Cloud`. In particular, `Cloud.Setup.arc`
transfers regularity when restricted to an arc.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.ChirpPair

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc Hull

variable [Zoom] {σ β X R : Type}

/-! ## Reading slope coordinates -/

theorem floor_eq {t n : K} (h : IntK n) (h' : t - n ∈ Set.Ico 0 1) : t.floor = n := by
  refine le_antisymm (le_of_not_gt fun e => ?_)
    (h.le_floor_iff.mpr (sub_nonneg.mp h'.1))
  have := (h.add_one_le (.floor _) e).trans t.floor_le
  linarith only [this, h'.2]

theorem floor_mem (t : K) : t - t.floor ∈ Set.Ico 0 1 :=
  ⟨sub_nonneg.mpr t.floor_le, by linarith only [t.lt_floor_add_one]⟩

theorem price_frac (t : K) : Price 0 (t - t.floor) :=
  Price.one.of_le (floor_mem t).1 (floor_mem t).2.le

namespace Interval

variable {I : Interval}

theorem Valid.time_read (h : I.Valid) (t) : I.time (I.read t) = t - t.floor := by
  rw [time, read, mul_div_cancel₀ _ h.step.ne_zero, add_sub_cancel]

theorem Valid.price_center (h : I.Valid) : Price 0 I.center := by
  obtain ⟨a,b⟩ := h.inner (show I.center ∈ I.region from ⟨0,
    show |(0:K)| < 8 by norm_num, by simp only [time, mul_zero, add_zero]⟩)
  exact Price.one.of_le a.le b.le

theorem Valid.price_read (h : I.Valid) (t) : Price 0 (I.read t) := by
  simpa only [read, sub_zero] using ((price_frac t).sub h.price_center).div h.step.low

theorem Valid.div (h : I.Valid) {w : ℝ} {t : K} (ht : High w t) : High w (t / I.step) := by
  simpa only [sub_zero] using ht.div h.step.low

theorem periodic_read (I : Interval) : PeriodicZ I.read := by
  intro t n hn
  rw [read, read, floor_eq ((IntK.floor t).add (cartInt_k.mp hn))
    (by simpa only [add_sub_add_right_eq_sub] using floor_mem t),
    add_sub_add_right_eq_sub]

end Interval

namespace Cloud

variable {Y : Profile β X}

theorem near_margin (h : Inside Y) : ∃ n : ℕ, ∀ i p, Y i p ≠ 0 → ∀ v : K,
    High 0 (v - p.2) → |v| ≤ 8 - 1 / ((n : K)+1) := by
  obtain ⟨n,hm⟩ := h.margin
  refine ⟨2*n+1, fun i p hn v hv => ?_⟩
  have hd := (hv.abs.mul_price ((Price.ofNat (A:=K) 2).mul
    ((Price.natCast n).add .one)))
  rw [add_zero, add_zero] at hd
  have ha := hd.abs_lt ExactPrice.one.low
  rw [abs_one] at ha
  have e := (lt_div_iff₀ (by positivity)).mpr (lt_of_abs_lt ha)
  push_cast
  rw [show (2:K)*n+1+1 = 2*(n+1) by ring]
  have he : 2 * (1 / ((2:K)*(n+1))) = 1 / (n+1) := by
    rw [mul_comm 2 ((n:K)+1), ← div_div, mul_div_cancel₀ _ (by norm_num)]
  linarith only [he, e, hm i p hn, abs_sub_abs_le_abs_sub v p.2]

/-- Nonzero output witnesses input support nearby (only in the
slope coordinates). -/
theorem Inside.of_near (h : Inside Y) {Z : Profile β X}
    (hp : ∀ i p, Z i p ≠ 0 → ∃ p', Y i p' ≠ 0 ∧
      High 0 (p.1.2 - p'.1.2) ∧ High 0 (p.2 - p'.2)) :
    Inside Z where
  w i p hn := by
    obtain ⟨p',h',hs,-⟩ := hp _ _ hn
    simpa only [sub_add_cancel] using hs.price.add (h.w _ _ h')
  margin := by
    obtain ⟨n,hm⟩ := near_margin h
    refine ⟨n, fun i p hn => ?_⟩
    obtain ⟨p',h',-,hv⟩ := hp _ _ hn
    exact hm _ _ h' _ hv

theorem Inside.lt_near (h : Inside Y) {i p} (hn : Y i p ≠ 0) {v} (hv : High 0 (v - p.2)) :
    |v| < 8 :=
  let ⟨_,hm⟩ := near_margin h
  (hm _ _ hn _ hv).trans_lt (sub_lt_self _ (by positivity))

theorem Inside.lt (h : Inside Y) {i p} (hn : Y i p ≠ 0) : |p.2| < 8 :=
  h.lt_near hn (by rw [sub_self]; exact .zero)

theorem Inside.v (h : Inside Y) {i p} (hn : Y i p ≠ 0) : Price 0 p.2 :=
  (Price.ofNat 8).of_abs_le ((h.lt hn).le.trans (le_abs_self _))

theorem Inside.mul (h : Inside Y) (f) : Inside (f * Y) :=
  h.of_near fun _ p hn => ⟨p, right_ne_zero_of_mul hn,
    by rw [sub_self]; exact .zero, by rw [sub_self]; exact .zero⟩

variable {I : Interval} {k : Key β X}

/-- Slot before periodization, in mask time. -/
def raw (I : Interval) (k : Key β X) (Y : Profile β X) : Profile β X :=
  fun i p =>
    let v := (p.2 - I.center) / I.step
    k.wave i (p.1.1, v) * Y i (p.1,v)

theorem raw_region (hI : I.Valid) (h : Inside Y) {i z r t}
    (hn : raw I k Y i (z,r) ≠ 0) (ht : High 0 (t - r)) : t ∈ I.region := by
  have hy : Y i (z, (r - I.center)/I.step) ≠ 0 := right_ne_zero_of_mul hn
  refine ⟨(t - I.center)/I.step, h.lt_near hy ?_, ?_⟩
  · dsimp only
    rw [← sub_div, sub_sub_sub_cancel_right]
    exact hI.div ht
  · rw [Interval.time, mul_div_cancel₀ _ hI.step.ne_zero, add_sub_cancel]

theorem raw_inner (hI : I.Valid) (h : Inside Y) {i z t}
    (hn : raw I k Y i (z,t) ≠ 0) : t ∈ Set.Ioo 0 1 :=
  hI.inner (raw_region hI h hn (by rw [sub_self]; exact .zero))

theorem raw_unique (hI : I.Valid) (h : Inside Y) {i z t n} (hnt : IntK n)
    (hn : raw I k Y i (z,t-n) ≠ 0) : t.floor = n :=
  floor_eq hnt (Set.Ioo_subset_Ico_self (raw_inner hI h hn))

/-- On each small disk we can treat `read` as affine. -/
theorem slot_local (hI : I.Valid) (h : Inside Y) (i z) {r t} (ht : High 0 (t - r)) :
    slot I k Y i (z,t) =
      let v := I.read r + (t - r)/I.step
      k.wave i (z.1,v) * Y i (z,v) := by
  rw [Interval.read, ← add_div,
    show r - r.floor - I.center + (t-r) = t - r.floor - I.center by abel]
  change raw I k Y i (z,t-t.floor) = raw I k Y i (z,t-r.floor)
  by_cases e : t.floor = r.floor
  · rw [e]
  refine (not_ne_iff.mp (fun hn => ?_)).trans
    (not_ne_iff.mp (fun hn => e (raw_unique hI h (.floor _) hn))).symm
  exact e (floor_eq (.floor _) (Set.Ioo_subset_Ico_self (hI.inner
    (raw_region hI h hn (by rw [sub_sub_sub_cancel_right]; exact ht.sub_symm))))).symm

theorem slot_region (hI : I.Valid) (h : Inside Y) {i p}
    (hn : slot I k Y i p ≠ 0) : p.2 - p.2.floor ∈ I.region :=
  ⟨_, h.lt (right_ne_zero_of_mul hn), hI.time_read _⟩

namespace Setup

theorem carrier_shift (k : Key β X) (i x v d) :
    k.wave i (x,v+d) = k.wave i (x,v) * KC.wave (k.freq * d) := by
  dsimp only [Key.wave]
  rw [mul_add, ← add_assoc, KC.wave_add]

variable [HullTheory]
variable [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]
  [Reps X R] [AddCommGroup R] [Module ℝ R] [RepsCart X R]
  {c : Cloud σ β X} {W : ℝ}
  {a : MI σ} {j : ℤ} {f : Profile β X}

theorem arc' (s : c.Setup W) (i : β) {x : K → OnePt X} {p}
    (ha : a ∈ c.q.D) (hf : c.Wave a j f) (hu : c.q.U ≤ p) (hx : Arc x)
    (hp : ∀ μ g, c.q.Paired a μ g → ∀ v : K → K, Arc v → Price 0 (v 0) →
      (∀ t ∈ delta, v t ∈ disc p (v 0)) → Arc (fun t => g i (x t, v t)))
    (hk : ∀ I ∈ c.lanes, ∀ k ∈ c.keys I, ∀ v : K → K, Arc v →
      (∀ t ∈ delta, High p (v t)) → Arc (fun t => k.wave i ((x t).1,v t)))
    {z : K → K} (hz : Arc z) (hs : ∀ t ∈ delta, z t ∈ disc p (z 0)) :
    Arc (fun t => f i (x t, z t)) := by
  refine (Hull.elim hf (stable_arc i (hx.pair hz)) (fun g hg lg => ⟨lg, ?_⟩)).2
  cases hg with
  | low hh _ hr =>
    have e := hp _ _ (s.pair.closed.atW ha hr) _ (.const 0) .zero
      (fun _ _ => mem_disc_self)
    exact ((hh.hol (z 0)).arc hz fun t ht => disc_anti hu (hs t ht)).mul e
  | @slot I k μ G hi he hy h =>
    let v (t) := (z t - z 0)/I.step
    have hv : Arc v := by
      simp only [v, div_eq_mul_inv]
      exact .mul (.sub hz (.const _)) (.const _)
    have dv t ht : High p (v t) := (s.valid hi).div (mem_disc.mp (hs t ht))
    let u := I.read (z 0)
    have vu : u + v 0 = u := by simp only [v, sub_self, zero_div, add_zero]
    have e := hp _ _ hy _ ((Arc.const u).add hv)
      (by rw [vu]; exact (s.valid hi).price_read _)
      (fun t ht => by rw [vu]; exact add_mem_disc (dv t ht))
    have g := hk _ hi _ he _ hv dv
    refine ((g.mul (.const (KC.wave (k.freq * u)))).mul e).congr fun t ht => ?_
    refine Eq.trans ?_ (slot_local (s.valid hi) h _ _
      ((mem_disc.mp (hs t ht)).mono (s.u_nonneg.trans hu))).symm
    dsimp only
    rw [← carrier_shift, add_comm (v t)]

variable [ElemTheory]

/-- Test at an arc from tame mask variation and paired regularity. -/
theorem arc (s : c.Setup W) (i : β) {x : K → OnePt X} {p}
    (ha : a ∈ c.q.D) (hf : c.Wave a j f) (hu : c.q.U ≤ p) (hx : Arc x)
    (hp : ∀ μ g, c.q.Paired a μ g → ∀ v : K → K, Arc v → Price 0 (v 0) →
      (∀ t ∈ delta, v t ∈ disc p (v 0)) → Arc (fun t => g i (x t, v t)))
    (hk : ∀ I ∈ c.lanes, ∀ k ∈ c.keys I,
      Arc (fun t => k.wave i ((x t).1,0)) ∧ Price (-p) k.freq)
    {z : K → K} (hz : Arc z) (hs : ∀ t ∈ delta, z t ∈ disc p (z 0)) :
    Arc (fun t => f i (x t, z t)) := by
  apply s.arc' i ha hf hu hx hp _ hz hs
  intro I hi k he v hv dv
  obtain ⟨b,d⟩ := hk _ hi _ he
  have g := (hol_wave 0).arc ((Arc.const k.freq).mul hv) fun t ht => by
    apply mem_disc.mpr
    simpa only [neg_add_cancel, sub_zero] using d.mul_high (dv t ht)
  exact (b.mul g).congr fun _ _ => by dsimp only; rw [← carrier_shift, zero_add]

end Setup

end Cloud

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.ChirpPair
