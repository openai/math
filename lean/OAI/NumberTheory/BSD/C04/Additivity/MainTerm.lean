module
public import OAI.NumberTheory.BSD.C04.Additivity.Capacity
import OAI.NumberTheory.BSD.C04.Down.Measure
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The additive coordinate term

Suppose a jet cost differs by a bounded increasing function from a coordinate
cost that is approximable pointwise by Lipschitz valuations. The capacity
estimate then bounds the integrated additivity defect in terms of modularity
defects against finitely many coordinate prefixes.
-/

noncomputable section
open MeasureTheory Filter Topology

namespace OAI.NumberTheory.BSD.C04.Additivity.Capacity

open Age
variable {ι : Type} [Fintype ι] {h : ℝ} {a : ι → ℝ}

@[expose] public def vol (h : ℝ) (a : ι → ℝ) (x : LowerSet (Age ι)) : ℝ :=
  (ageMeasure h a).real x

@[expose] public def OnBox (c : LowerSet (Age ι) → ℝ) (S : Set (Age ι)) :=
  ∀ x y : LowerSet (Age ι), (∀ z ∈ S, z ∈ x ↔ z ∈ y) → c x = c y

/-- Sufficient for the coordinate term; obtained with the Lipschitz minorants. -/
public structure Recovery (c : LowerSet (Age ι) → ℝ) (h : ℝ) (a : ι → ℝ)
    (p : ℕ → LowerSet (Age ι) → ℝ) : Prop where
  bot (n) : p n ⊥ = 0
  bound : ∃ M, ∀ n x, p n x ∈ Set.Icc 0 M
  tendsto (x) : Tendsto (fun n => p n x) atTop (𝓝 (c x))
  valuation (n) (x y) : p n (x ⊔ y) + p n (x ⊓ y) = p n x + p n y
  lip (n) : ∃ L, ∀ x y, x ≤ y →
    |p n y - p n x| ≤ L * (vol h a y - vol h a x)

variable {c d : LowerSet (Age ι) → ℝ} {p : ℕ → LowerSet (Age ι) → ℝ}
variable {f g : Age ι → ℝ}

private theorem vol_bot : vol h a ⊥ = 0 := by simp [vol]

private theorem vol_val (x y : LowerSet (Age ι)) :
    vol h a (x ⊔ y) + vol h a (x ⊓ y) = vol h a x + vol h a y :=
  measureReal_union_add_inter₀ (age_lower_nullMeasurableSet y)

private theorem vol_mono : Monotone (vol h a) :=
  fun _ _ he => measureReal_mono he

private theorem vol_on : OnBox (vol h a) (ageBox h a) := by
  intro x y he
  apply measureReal_congr
  filter_upwards [ageMeasure_ae h a] with z hz
  exact propext (he z hz)

omit [Fintype ι] in
private theorem supported_of_on {S} (hd : OnBox d S) (md : Monotone d) :
    Supported d S := by
  intro x y he
  exact (hd x (x ⊓ y) (fun z hz =>
    ⟨fun hx => ⟨hx, he z hz hx⟩, fun h => h.1⟩)).le.trans (md inf_le_right)

omit [Fintype ι] in
private theorem meas_mono (md : Monotone d) (hf : Antitone f) :
    Measurable (fun t => d (above f t)) := by
  apply Antitone.measurable
  intro s t hst
  exact md (fun _ hz => (mem_above hf).mpr (hst.trans_lt ((mem_above hf).mp hz)))

omit [Fintype ι] in
private theorem dom (so : OnBox d (ageBox h a)) (hb : d ⊥ = 0)
    {M : ℝ} (hm : ∀ x, |d x| ≤ M) (hf : Antitone f) (t : ℝ) (ht : 0 < t) :
    ‖d (above f t)‖ ≤ (Set.Ioc 0 (f 0)).indicator (fun _ => M) t := by
  by_cases hit : t ∈ Set.Ioc 0 (f 0)
  · rw [Set.indicator_of_mem hit, Real.norm_eq_abs]
    apply hm
  have hgt : f 0 < t := lt_of_not_ge fun le => hit ⟨ht,le⟩
  rw [Set.indicator_of_notMem hit, so _ ⊥, hb, norm_zero]
  intro z hz
  rcases mem_ageBox.mp hz with ⟨hz1, hz2⟩
  have : 0 ≤ z := ⟨hz1.1.le, fun i => (hz2 i).1.le⟩
  rw [mem_above hf]
  exact iff_of_false ((hf this).trans hgt.le).not_gt (by simp)

omit [Fintype ι] in
private theorem int_dom (t M : ℝ) :
    IntegrableOn ((Set.Ioc 0 t).indicator (fun _ => M)) (Set.Ioi 0) :=
  ((integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const measure_Ioc_lt_top.ne)).integrableOn

omit [Fintype ι] in
private theorem int_of_mono (so : OnBox d (ageBox h a)) (hb : d ⊥ = 0)
    (md : Monotone d) (hf : Antitone f) :
    IntegrableOn (fun t => d (above f t)) (Set.Ioi 0) := by
  have hm x : |d x| ≤ d ⊤ :=
    (abs_of_nonneg (hb.ge.trans (md bot_le))).le.trans (md le_top)
  exact (int_dom ..).mono' (meas_mono md hf).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioi (dom so hb hm hf))

private theorem int_vol (hf : Antitone f) :
    IntegrableOn (fun t => vol h a (above f t)) (Set.Ioi 0) :=
  int_of_mono vol_on vol_bot vol_mono hf

private theorem integrated_vol (hf : Antitone f) (nf : 0 ≤ f) :
    integrated (vol h a) f = ∫ x, f x ∂ageMeasure h a := by
  rw [(age_integrable_of_antitone hf).integral_eq_integral_meas_lt (.of_forall nf)]
  unfold integrated
  congr 1
  ext t
  exact congrArg _ (Set.ext fun _ => mem_above hf)

namespace Recovery

variable (r : Recovery c h a p)
include r

private theorem p_on (n : ℕ) : OnBox (p n) (ageBox h a) := by
  obtain ⟨L,hl⟩ := r.lip n
  have aux x y (he : ∀ z ∈ ageBox h a, z ∈ x ↔ z ∈ y) (hxy : x ≤ y) :
      p n x = p n y := by
    have h := hl x y hxy
    rw [vol_on x y he, sub_self, mul_zero, abs_nonpos_iff, sub_eq_zero] at h
    exact h.symm
  intro x y he
  rw [← aux (x ⊓ y) x _ inf_le_left, ← aux (x ⊓ y) y _ inf_le_right] <;>
    (intro z hz; simp [he z hz])

private theorem build (n : ℕ) :
    ∃ L : ℝ, let d := fun x => L * vol h a x - p n x
      Monotone d ∧ OnBox d (ageBox h a) ∧ d ⊥ = 0 ∧ (∀ x y, defect d x y = 0) := by
  obtain ⟨L,hl⟩ := r.lip n
  refine ⟨L, ?_⟩; dsimp only
  refine ⟨?_, ?_, by rw [vol_bot, mul_zero, r.bot, sub_self], ?_⟩
  · intro x y h
    dsimp only
    have := (abs_le.mp (hl x y h)).2
    linarith only [this]
  · intro x y he
    dsimp only
    rw [vol_on x y he, r.p_on n x y he]
  · intro x y
    dsimp [defect]
    rw [sub_add_sub_comm, ← mul_add, vol_val, r.valuation]
    ring

private theorem p_int (n : ℕ) (hf : Antitone f) :
    IntegrableOn (fun t => p n (above f t)) (Set.Ioi 0) := by
  obtain ⟨L, md, so, db, -⟩ := r.build n
  have h := ((int_vol (h := h) (a := a) hf).const_mul L).sub' (int_of_mono so db md hf)
  simpa [IntegrableOn] using h

private theorem int_limit (hf : Antitone f) :
    IntegrableOn (fun t => c (above f t)) (Set.Ioi 0) ∧
    Tendsto (fun n => integrated (p n) f) atTop (𝓝 (integrated c f)) := by
  obtain ⟨M,b⟩ := r.bound
  have b' n x : |p n x| ≤ M :=
    le_trans (abs_of_nonneg (b n x).1).le (b n x).2
  have H := int_dom (f 0) M
  have dom' n := ae_restrict_of_forall_mem (μ := volume) measurableSet_Ioi
    (dom (r.p_on n) (r.bot n) (b' n) hf)
  have tend := Eventually.of_forall (f := ae (volume.restrict (Set.Ioi 0)))
    (fun t => r.tendsto (above f t))
  have meas n := (r.p_int n hf).aestronglyMeasurable
  refine ⟨H.mono' (aestronglyMeasurable_of_tendsto_ae _ meas tend) ?_,
    tendsto_integral_of_dominated_convergence _ meas H dom' tend⟩
  filter_upwards [tend, ae_all_iff.mpr dom'] with t ht hd
  exact le_of_tendsto' ht.norm hd

private theorem add_le (ha : ∀ i, 0 < a i)
    (cf : Continuous f) (hf : Antitone f) (nf : 0 ≤ f)
    (cg : Continuous g) (hg : Antitone g) (ng : 0 ≤ g) :
    integrated c f + integrated c g ≤ integrated c (f+g) := by
  have hs : Antitone (f+g) := hf.add hg
  refine le_of_tendsto_of_tendsto'
    ((r.int_limit hf).2.add (r.int_limit hg).2) (r.int_limit hs).2 fun n => ?_
  obtain ⟨L, md, so, db, dv⟩ := r.build n
  let d x := L * vol h a x - p n x
  have add : integrated d (f+g) ≤ integrated d f + integrated d g := by
    have e : Tendsto (fun ε => integrated d f + integrated d g + d ⊤ * ε)
        (𝓝[>] (0 : ℝ)) (𝓝 (integrated d f + integrated d g)) := by
      simpa using ((tendsto_const_nhds (x := integrated d f + integrated d g)).add
        ((tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0)
          (tendsto_id (α := ℝ) (x := 𝓝 0))).const_mul (d ⊤)))
    refine ge_of_tendsto e ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    obtain ⟨ps, C, -, H⟩ := finite_test (h := h) hf hg cf cg ha hε
    simpa only [mul_zero, add_zero] using H d (supported_of_on so md)
      db (fun _ _ => (dv ..).ge) 0 (fun _ _ _ => (dv ..).le)

  have eq (z) (hz : Antitone z) (nz : 0 ≤ z) :
      integrated d z = L * (∫ x, z x ∂ageMeasure h a) - integrated (p n) z := by
    rw [← integrated_vol hz nz]
    unfold integrated d
    rw [integral_sub ((int_vol hz).const_mul L) (r.p_int n hz), integral_const_mul]
  rw [eq _ hs (add_nonneg nf ng), eq _ hf nf, eq _ hg ng, integral_add'
    (age_integrable_of_antitone hf) (age_integrable_of_antitone hg)] at add
  linarith only [add]

private theorem c_on : OnBox c (ageBox h a) := by
  intro x y he
  exact tendsto_nhds_unique ((r.tendsto x).congr (fun n => r.p_on n x y he)) (r.tendsto y)

private theorem c_bot : c ⊥ = 0 :=
  tendsto_nhds_unique (r.tendsto ⊥) (tendsto_const_nhds.congr fun n => (r.bot n).symm)

private theorem c_val (x y) :
    c (x ⊔ y) + c (x ⊓ y) = c x + c y :=
  tendsto_nhds_unique (((r.tendsto _).add (r.tendsto _)).congr
    (fun n => r.valuation n x y)) ((r.tendsto x).add (r.tendsto y))

end Recovery

@[expose] public def loss (j : LowerSet (Age ι) → ℝ) (x y : LowerSet (Age ι)) :=
  j x + j y - j (x ⊔ y) - j (x ⊓ y)

private theorem squeeze_score (ha : ∀ i, 0 < a i)
    (cf : Continuous f) (hf : Antitone f) (nf : 0 ≤ f)
    (cg : Continuous g) (hg : Antitone g) (ng : 0 ≤ g)
    {δ C : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C) :
    ∃ (ps : List (Probe ι)) (η : ℝ), 0 < η ∧
      ∀ M : ℝ, 0 ≤ M → ∀ j c p,
        Recovery c h a p →
        OnBox j (ageBox h a) →
        j ⊥ = 0 →
        Monotone (fun x => c x - j x) →
        c ⊤ - j ⊤ ≤ C * M →
        (∀ x y, 0 ≤ loss j x y) →
        (∀ z ∈ ps, ∀ x, loss j (splitSet a z) x ≤ η * M) →
        integrated j f + integrated j g ≤ integrated j (f+g) + δ * M := by
  let ε := (δ/2)/(C+1)
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨ps, T, hT, test⟩ := finite_test (h := h) hf hg cf cg ha hε
  let η := (δ/2)/(T+1)
  have hη : 0 < η := by unfold η; positivity
  refine ⟨ps, η, hη, ?_⟩
  intro M hM j c p r so jb mono bound hl hs

  let d x := c x - j x
  have don : OnBox d (ageBox h a) := fun x y he =>
    congrArg₂ (· - ·) (r.c_on x y he) (so x y he)
  have db : d ⊥ = 0 := by simp [d, r.c_bot, jb]
  have defeq (x y) : defect d x y = loss j x y := by
    unfold defect loss d
    linarith only [r.c_val x y]
  specialize test d (supported_of_on don mono) db
    (fun x y => (hl x y).trans_eq (defeq x y).symm) (η * M)
    (fun z hz x => (defeq _ _).le.trans (hs z hz x))
  have bridge (z) (hz : Antitone z) : integrated j z = integrated c z - integrated d z := by
    unfold integrated
    rw [← integral_sub (r.int_limit hz).1 (int_of_mono don db mono hz)]
    simp [d]
  have small : d ⊤ * ε + T * (η * M) ≤ δ * M := by
    have aux (x : ℝ) (hx : 0 ≤ x) : x * ((δ/2)/(x+1)) ≤ δ/2 := by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      linarith only [hδ]
    have e₁ : d ⊤ * ε ≤ C * ε * M := by
      rw [mul_right_comm C]
      exact mul_le_mul_of_nonneg_right bound hε.le
    rw [← mul_assoc T]
    exact (add_le_add (e₁.trans (mul_le_mul_of_nonneg_right (aux C hC) hM))
      (mul_le_mul_of_nonneg_right (aux T hT) hM)).trans_eq (by ring)
  rw [bridge _ hf, bridge _ hg, bridge (f+g) (hf.add hg)]
  linarith only [test, small, r.add_le ha cf hf nf cg hg ng]

/- The second difference estimate. -/

private theorem step_estimate (r : ℝ → ℝ) {s lo : ℝ} (hs : 0 ≤ s)
    (hc : ∀ x, lo ≤ x → r x + r (x+s+s) ≤ 2 * r (x+s)) (n : ℕ) :
    (∀ x, lo ≤ x → r (x+n*s) - r x ≤ n * (r (x+s) - r x)) ∧
    (∀ x, lo ≤ x - n*s → n * (r (x+s) - r x) ≤ r x - r (x-n*s)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    constructor
    · intro x hx
      rw [show x + (n + 1 : ℝ) * s = x+s+n*s by ring]
      have h : r (x+s+s) - r (x+s) ≤ r (x+s) - r x := by linarith only [hc x hx]
      linarith only [(ih.1 (x+s) (hx.trans (le_add_of_nonneg_right hs))).trans
        (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n))]
    · intro x hx
      rw [show x - (n + 1 : ℝ) * s = x-s-n*s by ring] at hx ⊢
      have hc' := hc (x-s) (hx.trans (sub_le_self _ (by positivity)))
      have h := ih.2 (x-s) hx
      rw [sub_add_cancel] at hc' h
      have hh : r (x+s) - r x ≤ r x - r (x-s) := by linarith only [hc']
      apply le_trans (mul_le_mul_of_nonneg_left hh (by positivity))
      linarith only [h]

private theorem curvature (f : ℝ → ℝ) {s lo : ℝ} (hs : 0 ≤ s)
    (hc : ∀ x, lo ≤ x → f x + f (x+s+s) ≤ 2 * f (x+s))
    {B slope : ℝ} (hb : ∀ x, lo ≤ x → |f x - slope*x| ≤ B)
    (n : ℕ) {w : ℝ} (hw : lo + n*s ≤ w) :
    n * (2 * f (w+s) - f w - f (w+s+s)) ≤ 4*B := by
  let r x := f x - slope*x
  have h₁ : lo ≤ w - n*s := le_sub_iff_add_le.mpr hw
  have h₂ : lo ≤ w := h₁.trans (sub_le_self _ (by positivity))
  have h₃ : lo ≤ w+s := h₂.trans (le_add_of_nonneg_right hs)
  have h₄ : lo ≤ w+s+n*s := h₃.trans (le_add_of_nonneg_right (by positivity))
  obtain ⟨fwd,bwd⟩ := step_estimate (lo:=lo) r hs (fun x hx => by
    dsimp [r]
    linarith only [hc x hx]) n
  specialize fwd _ h₃
  specialize bwd _ h₁
  dsimp [r] at fwd bwd
  linarith only [fwd,bwd,(abs_le.mp (hb _ h₁)).1,(abs_le.mp (hb _ h₂)).2,
    (abs_le.mp (hb _ h₃)).2,(abs_le.mp (hb _ h₄)).1]

/-- Real-cost inputs at one width. `c` is already taken at width plus
a fixed shift for all the jet matrices. `K` is the uniform constant in
the affine error bounds (in units of mass `M`). -/
public structure Window (h : ℝ) (a : ι → ℝ) (step : Probe ι → ℝ) (K M : ℝ)
    (slope : LowerSet (Age ι) → ℝ) (j : ℝ → LowerSet (Age ι) → ℝ)
    (w : ℝ) (c : LowerSet (Age ι) → ℝ) : Prop where
  box : OnBox (j w) (ageBox h a)
  bot : j w ⊥ = 0
  submod (x y) : j w (x ⊓ y) + j w (x ⊔ y) ≤ j w x + j w y
  koszul (z : Probe ι) (x) :
    let y := splitSet a z
    let s := step z
    j w y + j w x + j (w+s+s) (y ⊔ x) ≤ 2 * j (w+s) (y ⊔ x) + j w (y ⊓ x)
  recovery : ∃ p, Recovery c h a p
  mono : Monotone (fun x => c x - j w x)
  lower (x) : slope x * w - K * M ≤ j w x
  upper (x) : c x ≤ slope x * w + K * M

/-- Uniform additivity criterion. The width threshold is independent
of the mass, slopes and costs. -/
public theorem criterion (ha : ∀ i, 0 < a i)
    {step : Probe ι → ℝ} (hs : ∀ z, 0 ≤ step z) {K : ℝ} (hK : 0 ≤ K) (lo : ℝ)
    (cf : Continuous f) (hf : Antitone f) (nf : 0 ≤ f)
    (cg : Continuous g) (hg : Antitone g) (ng : 0 ≤ g)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ w in atTop, ∀ M : ℝ, 0 ≤ M → ∀ slope j,
      (∀ v ≥ lo, ∃ c, Window h a step K M slope j v c) →
      integrated (j w) f + integrated (j w) g ≤ integrated (j w) (f+g) + δ * M := by
  classical
  obtain ⟨ps, η, hη, test⟩ := squeeze_score (h := h) ha cf hf nf cg hg ng hδ
    (show 0 ≤ 2*K by positivity)
  obtain ⟨n, hn⟩ := exists_nat_gt (4*K/η)
  have np : (0 : ℝ) < n := (show 0 ≤ 4*K/η by positivity).trans_lt hn
  have ts : ∀ᶠ w in atTop, ∀ z ∈ ps.toFinset, lo + n * step z ≤ w :=
    (eventually_all_finset ..).mpr fun _ _ => eventually_ge_atTop _
  filter_upwards [ts, eventually_ge_atTop lo] with w hws hw
  intro M hM slope j good
  obtain ⟨c,W⟩ := good w hw
  obtain ⟨p,r⟩ := W.recovery
  refine test M hM _ _ _ r W.box W.bot W.mono ?_ ?_ ?_
  · linarith only [W.lower ⊤, W.upper ⊤]
  · intro x y; unfold loss
    linarith only [W.submod x y]

  · intro z hz x
    let U := splitSet a z ⊔ x
    have hc v (hv : lo ≤ v) :
        j v U + j (v+step z+step z) U ≤ 2 * j (v+step z) U := by
      obtain ⟨_,W⟩ := good v hv
      have hk := W.koszul z x
      dsimp only at hk
      unfold U
      linarith only [hk, W.submod (splitSet a z) x]
    have hb v (hv : lo ≤ v) : |j v U - slope U * v| ≤ K * M := by
      obtain ⟨c,W⟩ := good v hv
      obtain ⟨_,r⟩ := W.recovery
      have e : j v U ≤ c U := by
        simpa only [r.c_bot, W.bot, sub_self, sub_nonneg] using W.mono (bot_le (a := U))
      rw [abs_le]
      constructor
      · linarith only [W.lower U]
      · linarith only [e, W.upper U]
    have h := curvature (j · U) (hs z) hc hb n (hws z (List.mem_toFinset.mpr hz))
    have h' : 4*(K*M) ≤ n*(η*M) := by
      rw [← mul_assoc, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right ((div_lt_iff₀ hη).mp hn).le hM
    have h'' := le_of_mul_le_mul_left (h.trans h') np
    dsimp only [U] at h''
    have hk := W.koszul z x
    dsimp only at hk
    unfold loss
    linarith only [h'',hk]

end OAI.NumberTheory.BSD.C04.Additivity.Capacity
