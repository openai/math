module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Adj.Roll
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierTorus
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig

open scoped Names

open_stabilization_methods

/-!
# Finite bands for quantization

Interfacing exact synthesis on Euclidean plane waves with toral Littlewood–Paley.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace Adj
open scoped Extensions.Matrix SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Rig SmoothBranching.Rig.Adj

open SmoothBranching.Ultra Filter Set
open Complex (I)
open scoped Topology ContDiff RealInnerProductSpace
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances.Elementwise SmoothBranching.Rig.Adj.Speed

sb_fix_matrix

open MeasureTheory SmoothBranching.Rig.Spaces SmoothBranching.Micro
open scoped ComplexConjugate

section

variable {u v : Vec} {m n : X4 → ℝ}

lemma oscm (p : Λ 4) (x : X4) : plane (freq p) x = osc p x := rfl

lemma mode_ok (p : Λ 4) (v : CV) : FieldOK (Adj.mode (freq p) v) :=
  ⟨(tper_osc p).map (· • v), (continuous_osc p).smul continuous_const⟩

def harmonic (p : Λ 4) : Vec →ₗ[ℝ] CV where
  toFun u := mint tvol (fun x => osc (-p) x • u x)
  map_add' u v := by simp only [Pi.add_apply, smul_add]; exact map_add (mint _) _ _
  map_smul' a u := by
    simp only [Pi.smul_apply, smul_comm (osc _ _) a]
    exact mint_smul ..

lemma tp_mode (p : Λ 4) (v : CV) (u : Vec) :
    tp (Adj.mode (freq p) v) u = ⟪v, harmonic p u⟫ := by
  refine Eq.trans ?_ (mint_clm _ (innerSL ℝ v) _)
  rw [tp_def]
  congr 1
  funext x
  change ⟪Adj.mode _ _ _, _⟫ = ⟪_, osc (-p) x • u x⟫
  simp only [real_inner_eq_re_inner ℂ, Adj.mode, inner_smul_left, oscm, conj_osc, inner_smul_right]

lemma Nice.harmonic (hm : Nice m) (hu : FieldOK u) (p : Λ 4) :
    harmonic p (filterOp m u) = m (freq p) • harmonic p u :=
  ext_inner_left ℝ fun v => by
    rw [← tp_mode, hm.adj (mode_ok p v) hu, hm.mode, map_smul, LinearMap.smul_apply, tp_mode,
      real_inner_smul_right]; rfl

lemma analyze_cv (hu : FieldOK u) (L : CV →L[ℂ] ℂ) (p : Λ 4) :
    analyze (L ∘ u) p = L (harmonic p u) := by
  refine Eq.trans ?_ (mint_clm _ (L.restrictScalars ℝ) _)
  simp only [ContinuousLinearMap.coe_restrictScalars', map_smul, smul_eq_mul]
  have hc := L.continuous.comp hu.cont
  rw [analyze_eq (integrable_tvol hc)]
  exact (mint_eq (integrable_tvol ((continuous_osc (-p)).mul hc))).symm

lemma harmonic_ext (hu : FieldOK u) (hv : FieldOK v)
    (h : ∀ p, harmonic p u = harmonic p v) : u = v := by
  have H (L : CV →L[ℂ] ℂ) : L ∘ u = L ∘ v :=
    eq_of_analyze (hu.per.map L) (L.continuous.comp hu.cont)
      (hv.per.map L) (L.continuous.comp hv.cont)
      (funext fun p => by rw [analyze_cv hu, analyze_cv hv, h])
  exact funext fun x => ext_inner_left ℂ fun z => congrFun (H (innerSL ℂ z)) x

lemma harmonic_mode (p q : Λ 4) (v : CV) :
    harmonic p (Adj.mode (freq q) v) = if p = q then v else 0 := by
  apply ext_inner_left ℂ
  intro z
  let L := innerSL ℂ z
  have : L ∘ Adj.mode (freq q) v = L v • osc q := by
    funext x
    simp [Adj.mode, oscm, mul_comm]
  change L _ = L _
  rw [← analyze_cv (mode_ok q v), this, map_smul, analyze_osc]
  by_cases h : p = q <;> simp [Micro.unit, h]

variable {C k : ℝ}

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Spaces.Band.ok (hu : Band C k u) : FieldOK u := ⟨hu.per, hu.continuous⟩

lemma band_harmonic (hu : Band C k u) {p} (hp : freq p ∉ shelf C k) :
    harmonic p u = 0 := by
  apply ext_inner_left ℂ
  intro z
  let L := innerSL ℂ z
  let R := Complex.reCLM.comp (L.restrictScalars ℝ)
  let M := Complex.imCLM.comp (L.restrictScalars ℝ)
  have : L ∘ u = (fun x => (R (u x) : ℂ)) + I • (fun x => (M (u x) : ℂ)) := by
    funext x
    simp [R, M, mul_comm I]
  change L _ = L 0
  rw [← analyze_cv hu.ok, this, map_add, map_smul]
  change rayAnalyze R u p + I • rayAnalyze M u p = L 0
  have H (ℓ) : rayAnalyze ℓ u p = 0 := not_not.mp fun h => hp (hu.band ℓ h)
  rw [H, H, map_zero, smul_zero, add_zero]

lemma shelf_finite (C k : ℝ) : {p | freq p ∈ shelf C k}.Finite :=
  (freqBall 4 (C*k)).finite_toSet.subset fun _ h =>
    mem_freqBall.mpr ((norm_le_brk _).trans h.2)

lemma harmonic_synth {Ω : Set X4} (hu : FieldOK u)
    (fin : {p | freq p ∈ Ω}.Finite) (h : ∀ p, freq p ∉ Ω → harmonic p u = 0) :
    u = ∑ p ∈ fin.toFinset, Adj.mode (freq p) (harmonic p u) := by
  refine harmonic_ext hu (.sum fun _ _ => mode_ok _ _) fun p => ?_
  rw [map_sum]
  simp only [harmonic_mode, Finset.sum_ite_eq]
  split
  · rfl
  · exact h p (mt fin.mem_toFinset.mpr ‹_›)

lemma band_synth (hu : Band C k u) :
    u = ∑ p ∈ (shelf_finite C k).toFinset, Adj.mode (freq p) (harmonic p u) :=
  harmonic_synth hu.ok _ fun _ => band_harmonic hu

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Spaces.Band.built (hu : Band C k u) : Built (shelf C k) u := by
  rw [band_synth hu]
  exact .sum fun _ hp => .mode ((shelf_finite C k).mem_toFinset.mp hp) _

lemma mode_band {p : Λ 4} (hp : freq p ∈ shelf C k) (v : CV) : Band C k (Adj.mode (freq p) v) := by
  refine ⟨(mode_ok p v).per, (cd_plane _).smul contDiff_const, ?_⟩
  intro ℓ q hq
  let a := ((ℓ v : ℂ) - I * ℓ (I • v))/2
  let b := ((ℓ v : ℂ) + I * ℓ (I • v))/2
  have H (z : ℂ) : (ℓ (z • v) : ℂ) = a*z + b*conj z := by
    conv_lhs => rw [← Complex.re_add_im z, add_smul, mul_smul]
    apply Complex.ext <;> simp [a, b] <;> ring
  have : (fun x => (ℓ (Adj.mode (freq p) v x) : ℂ)) = a • osc p + b • osc (-p) :=
    funext fun x => (H (osc p x)).trans (by rw [conj_osc]; rfl)
  change analyze (fun x => (ℓ (Adj.mode (freq p) v x) : ℂ)) q ≠ 0 at hq
  rw [this, map_add, map_smul, map_smul, analyze_osc, analyze_osc] at hq
  by_cases h : q = p
  · subst q; exact hp
  by_cases e : q = -p
  · subst q
    change brk (freq (-p)) ∈ Icc _ _
    rw [freq_neg, brk_neg]
    exact hp
  simp [Micro.unit, h, e] at hq

lemma harmonic_band (hu : FieldOK u) (h : ∀ p, freq p ∉ shelf C k → harmonic p u = 0) :
    Band C k u := by
  rw [harmonic_synth hu (shelf_finite C k) h]
  exact .sum fun _ hp => mode_band ((shelf_finite C k).mem_toFinset.mp hp) _

lemma Nice.band (hm : Nice m) (hu : FieldOK u)
    (h : ∀ ξ, m ξ ≠ 0 → ξ ∈ shelf C k) : Band C k (filterOp m u) :=
  harmonic_band (hm.ok hu) fun p hp => by
    rw [hm.harmonic hu, not_not.mp (mt (h _) hp), zero_smul]

lemma Nice.absorb (hm : Nice m) (hn : Nice n) (hu : FieldOK u)
    (h : ∀ ξ, n ξ ≠ 0 → m ξ = 1) :
    filterOp n (filterOp m u) = filterOp n u :=
  harmonic_ext (hn.ok (hm.ok hu)) (hn.ok hu) fun p => by
    rw [hn.harmonic (hm.ok hu), hm.harmonic hu, hn.harmonic hu]
    by_cases e : n (freq p) = 0
    · simp [e]
    · rw [h _ e, one_smul]

lemma Covering.one_le {t} (ht : Covering t) : 1 ≤ t := by
  rcases ht with ⟨h, n, rfl⟩
  norm_cast at *

lemma pull_mode (t : ℝ) (s ξ : X4) (v : CV) :
    Adj.pull t s (Adj.mode ξ v) = Adj.mode (t • ξ) (plane ξ s • v) := by
  funext x
  change plane _ (_ + s) • v = plane _ x • _
  rw [plane_add, mul_smul]
  simp [plane_eq, smul_dotProduct, dotProduct_smul]

lemma shelf_expand {t : ℝ} (ht : 1 ≤ t) {ξ} (h : ξ ∈ shelf C k) :
    t • ξ ∈ shelf (t*C) k := by
  have hp : 0 < t := one_pos.trans_le ht
  have lo : brk ξ ≤ brk (t • ξ) := by
    apply le_of_sq_le_sq _ (brk_pos _).le
    rw [brk_sq_eucl, brk_sq_eucl, eucl_smul, abs_of_pos hp, mul_pow]
    gcongr
    exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ ht)
  have hi : brk (t • ξ) ≤ t * brk ξ := by
    apply le_of_sq_le_sq _ (mul_nonneg hp.le (brk_pos _).le)
    rw [mul_pow, brk_sq_eucl, brk_sq_eucl, eucl_smul, abs_of_pos hp, mul_pow, mul_add, mul_one]
    gcongr
    exact one_le_pow₀ ht
  constructor
  · rw [mul_comm, ← div_div]
    exact ((div_le_div_of_nonneg_right h.1 hp.le).trans
      (div_le_self (brk_pos _).le ht)).trans lo
  · rw [mul_assoc]
    exact hi.trans (mul_le_mul_of_nonneg_left h.2 hp.le)

lemma freq_nsmul (p : Λ 4) (n : ℕ) : freq (n • p) = (n : ℝ) • freq p := by
  induction n with
  | zero => simp
  | succ n h => rw [succ_nsmul, freq_add, h, Nat.cast_succ, add_smul, one_smul]

def pullLin (t : ℝ) (s : X4) : Vec →ₗ[ℝ] Vec where
  toFun := Adj.pull t s
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma band_pull {t} (ht : Covering t) (hu : Band C k u) (s : X4) :
    Band (t*C) k (Adj.pull t s u) := by
  change Band _ _ (pullLin t s u)
  rw [band_synth hu, map_sum]
  refine .sum fun p hp => ?_
  change Band _ _ (Adj.pull t s (Adj.mode _ _))
  rw [pull_mode]
  have hi := shelf_expand ht.one_le ((shelf_finite C k).mem_toFinset.mp hp)
  rcases ht.2 with ⟨n, rfl⟩
  rw [← freq_nsmul] at hi ⊢
  exact mode_band hi _

lemma lift_eq (hm : Nice m) (he : ∀ ξ, m (-ξ) = m ξ) (hu : FieldOK u) :
    Physical.lift (diagOp (fun p => ↑(m (freq p)))) u = filterOp m u := by
  let s : Arr (Λ 4) := fun p => ↑(m (freq p))
  let T := synth ∘ₗ diagOp s ∘ₗ analyze
  have hs : flipConj s = s := funext fun p => by simp [flipConj_apply, s, freq_neg, he]
  have ht (g) : star (T g) = T (star g) := by
    simp only [T, LinearMap.comp_apply, ← synth_flipConj, flipConj_diagOp, hs, flipConj_analyze]
  have H (L : CV →L[ℂ] ℂ) : L ∘ Physical.act T u = L ∘ filterOp m u := by
    refine (Physical.act_project ht (L.restrictScalars ℝ).toLinearMap u).trans ?_
    have h : analyze (L ∘ filterOp m u) = diagOp s (analyze (L ∘ u)) := funext fun p => by
      rw [analyze_cv (hm.ok hu), hm.harmonic hu, L.map_smul_of_tower, diagOp_apply, analyze_cv hu]
      rfl
    change synth (diagOp s (analyze (L ∘ u))) = _
    rw [← h]
    refine synth_analyze ((hm.ok hu).per.map L) (L.continuous.comp (hm.ok hu).cont) ?_
    rw [h]
    obtain ⟨C, hC⟩ := hm.compact.isCompact.isBounded.exists_norm_le
    refine summable_of_hasFiniteSupport ((freqBall 4 C).finite_toSet.subset fun p hp =>
      mem_freqBall.mpr (hC _ (subset_tsupport m ?_)))
    intro he
    exact hp (by simp [diagOp_apply, s, he])
  rw [Physical.lift_eq]
  exact funext fun x => ext_inner_left ℂ fun z => congrFun (H (innerSL ℂ z)) x

/-! ## LP identification -/

lemma psi_nice (hk : 1 ≤ k) : Nice (lpBandRoot k) := by
  refine ⟨contDiff_lpBandRoot _, ?_⟩
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (3*k))
  intro ξ he
  have h : lpBandSym k ξ ≠ 0 := by rw [lpBandSym]; exact pow_ne_zero _ he
  simpa using (norm_le_brk ξ).trans (lpBandSym_brk hk h).2

lemma dyad_nice (hk : 1 ≤ k) : Nice (lpBandSym k) := by
  unfold lpBandSym; exact (psi_nice hk).square

lemma psi_filter (hu : FieldOK u) (hk : 1 ≤ k) :
    psi k u = filterOp (lpBandRoot k) u :=
  lift_eq (psi_nice hk) (lpBandRoot_neg _) hu

lemma dyad_filter (hu : FieldOK u) (hk : 1 ≤ k) :
    dyad k u = filterOp (lpBandSym k) u :=
  lift_eq (dyad_nice hk) (lpBandSym_neg _) hu

lemma root_eq (hk : 1 < k) : shape root k = lpBandRoot k :=
  funext fun ξ => by simp [shape, lpBandRoot, hk.ne', root]

lemma bell_eq (hk : 1 < k) : shape bell k = lpBandSym k :=
  funext fun ξ => by rw [lpBandSym, ← root_eq hk]; rfl

lemma psi_root (hu : FieldOK u) (hk : 1 < k) :
    psi k u = filterOp (shape root k) u := by rw [root_eq hk, psi_filter hu hk.le]

lemma dyad_bell (hu : FieldOK u) (hk : 1 < k) :
    dyad k u = filterOp (shape bell k) u := by rw [bell_eq hk, dyad_filter hu hk.le]

/-! ## Wide projector and exact adjacent sums -/

abbrev Qc : ℝ := 2^63

def crest : Weight := collar Qc

def Q (k : ℝ) := filterOp (shape crest k)

def orbit (k : ℝ) (i : ℤ) := 2 ^ i * k

def halo : Finset ℤ := Finset.Icc (-64) 64

lemma crest_good : Collar crest := collar_good (by norm_num [Qc])

lemma crest_nice (hk : 0 < k) : Nice (shape crest k) := crest_good.shape_ok hk

lemma orbit_add (k : ℝ) (i j : ℤ) : orbit k (i+j) = orbit (orbit k i) j := by
  rw [add_comm]
  simp [orbit, zpow_add₀, mul_assoc]

lemma orbit_zero (k : ℝ) : orbit k 0 = k := by simp [orbit]

lemma halo_neg {i} (h : i ∈ halo) : -i ∈ halo := by
  simp [halo] at *
  omega

lemma halo_bound {i} (h : i ∈ halo) : (2:ℝ)^i ∈ Icc (1/2^64) (2^64) := by
  obtain ⟨lo, hi⟩ := Finset.mem_Icc.mp h
  constructor
  · rw [one_div, ← zpow_natCast, ← zpow_neg]
    exact zpow_right_mono₀ (by norm_num) lo
  · rw [← zpow_natCast]
    exact zpow_right_mono₀ (by norm_num) hi

lemma halo_one (hk : 2^64 < k) {i} (h : i ∈ halo) : 1 < orbit k i := by
  unfold orbit
  nlinarith [(halo_bound h).1]

lemma halo_tel_aux {a b : ℤ} (h : a ≤ b) (f : ℤ → ℝ) :
    ∑ i ∈ Finset.Icc a b, (f i - f (i-1)) = f b - f (a-1) := by
  induction b, h using Int.leInduction with
  | base => simp
  | succ b h ih =>
    have : Finset.Icc a (b+1) = insert (b+1) (Finset.Icc a b) := by ext; simp; omega
    rw [this, Finset.sum_insert (by simp), ih, add_sub_cancel_right]
    ring

lemma crest_sum (hk : 2^64 < k) (ξ : X4) :
    shape crest k ξ = ∑ i ∈ halo, lpBandSym (orbit k i) ξ := by
  have H (i) (hi : i ∈ halo) :
      lpBandSym (orbit k i) ξ = lpLowSym (orbit k i) ξ - lpLowSym (orbit k (i-1)) ξ := by
    have : orbit k i / 2 = orbit k (i-1) := by
      rw [sub_eq_add_neg, orbit_add]
      simp [orbit]
      ring
    rw [lpBandSym_sub ξ (halo_one hk hi).ne', this]
  rw [Finset.sum_congr rfl H, halo,
    halo_tel_aux (by decide) (fun i => lpLowSym (orbit k i) ξ),
    shape, crest, collar, Pi.sub_apply, low_mul, low_mul]
  norm_num [orbit, Qc]

lemma Qsum (hu : FieldOK u) (hk : 2^64 < k) :
    Q k u = ∑ i ∈ halo, dyad (orbit k i) u := by
  have nice := crest_nice (show 0 < k by linarith)
  refine harmonic_ext (nice.ok hu) (.sum ?_) ?_
  · intro i hi
    have h := (halo_one hk hi).le
    rw [dyad_filter hu h]
    exact (dyad_nice h).ok hu
  intro p
  rw [Q, nice.harmonic hu, crest_sum hk, Finset.sum_smul, map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have h := (halo_one hk hi).le
  rw [dyad_filter hu h, (dyad_nice h).harmonic hu]

lemma Q_band (hu : FieldOK u) (hk : 1 ≤ k) :
    Band (8*Qc) k (Q k u) :=
  (crest_nice (one_pos.trans_le hk)).band hu (fun _ => collar_supp (by norm_num [Qc]) hk)

lemma Q_ok (hu : FieldOK u) (hk : 1 ≤ k) : FieldOK (Q k u) := (Q_band hu hk).ok

lemma shelf_mono {C D} (hk : 0 ≤ k) (hc : 0 < C) (h : C ≤ D) :
    shelf C k ⊆ shelf D k := fun _ hx =>
  ⟨(div_le_div_of_nonneg_left hk hc h).trans hx.1, hx.2.trans (mul_le_mul_of_nonneg_right h hk)⟩

lemma psi_supp (hk : 1 ≤ k) {ξ : X4} (h : lpBandRoot k ξ ≠ 0) : ξ ∈ shelf 3 k := by
  have g := lpBandSym_brk hk (show lpBandSym k ξ ≠ 0 by rw [lpBandSym]; exact pow_ne_zero _ h)
  exact ⟨by linarith [g.1], g.2⟩

lemma dyad_supp (hk : 1 ≤ k) {ξ : X4} (h : lpBandSym k ξ ≠ 0) : ξ ∈ shelf 3 k :=
  psi_supp hk fun e => h (by rw [lpBandSym, e];norm_num)

lemma Q_absorb (hu : FieldOK u) (hk : 4*Qc ≤ k)
    (hm : Nice m) (h : ∀ ξ, m ξ ≠ 0 → ξ ∈ shelf 3 k) :
    filterOp m (Q k u) = filterOp m u := by
  have p : 0 < k := lt_of_lt_of_le (by norm_num [Qc]) hk
  exact (crest_nice p).absorb hm hu fun ξ hξ => (collar_on (by norm_num [Qc]) hk
    (shelf_mono p.le (by norm_num) (by norm_num [Qc]) (h ξ hξ))).eq_of_nhds

lemma Q_root (hu : FieldOK u) (hk : 4*Qc ≤ k) :
    filterOp (shape root k) (Q k u) = psi k u := by
  have g : 1 < k := lt_of_lt_of_le (by norm_num [Qc]) hk
  rw [root_eq g, psi_filter hu g.le]
  exact Q_absorb hu hk (psi_nice g.le) (fun _ => psi_supp g.le)

lemma Q_bell (hu : FieldOK u) (hk : 4*Qc ≤ k) :
    filterOp (shape bell k) (Q k u) = dyad k u := by
  have g : 1 < k := lt_of_lt_of_le (by norm_num [Qc]) hk
  rw [bell_eq g, dyad_filter hu g.le]
  exact Q_absorb hu hk (dyad_nice g.le) (fun _ => dyad_supp g.le)

/-- Frequency cutoffs for neighboring composition. -/
lemma halo_wide {i} (hi : i ∈ halo) (hk : 4 * wideC ≤ orbit k i)
    (p : 0 ≤ k) {ξ} (hξ : ξ ∈ shelf 3 k) :
    shape wide (orbit k i) =ᶠ[𝓝 ξ] fun _ => 1 := by
  apply collar_on (by norm_num [wideC]) hk
  obtain ⟨l, r⟩ := halo_bound hi
  constructor
  · refine le_trans ?_ hξ.1
    unfold orbit wideC
    nlinarith
  · refine hξ.2.trans ?_
    unfold orbit wideC
    nlinarith

lemma wide_on (hk : 4 * wideC ≤ k) {ξ} (hξ : ξ ∈ shelf 3 k) :
    shape wide k =ᶠ[𝓝 ξ] fun _ => 1 :=
  collar_on (by norm_num [wideC]) hk (shelf_mono
    (le_trans (by norm_num [wideC]) hk) (by norm_num) (by norm_num [wideC]) hξ)

end

/-! ## Off-diagonal estimates -/

open SmoothBranching.Gauge SmoothBranching.Rig.Zoom

variable {b : Budget} {u v : Hy Vec} {W : Hy Weight} {M : Hy MatFn} {j k : Hy ℝ}

lemma cs1 (b : Budget) (hu : Ev (FieldOK u)) (hv : Ev (FieldOK v)) :
    tp u v ≲[b] mass 1 u * mass 1 v := by
  simpa using PositiveWeight.one.cs b hu hv

lemma down1 {a : Hy ℝ} (hu : Ev (FieldOK u))
    (h : ∀ v : Hy Vec, Ev (FieldOK v) → tp v u ≲[b] mass 1 v * a) :
    mass 1 u ≲[b] a :=
  PositiveWeight.one.dual hu (by simpa)

lemma pull_mass {t : Hy ℝ} (ht : Ev (Covering t)) (hu : Ev (FieldOK u)) (s : Hy X4) :
    Ev (mass 1 (Adj.pull t s u) = mass 1 u) :=
  (ht.and hu).mono fun h => mass_pull (.const _) h.2 h.1 _

lemma shifted_ball (b : Budget) (hu : Ev (FieldOK u)) (s : Hy X4) :
    (fun x => u (x+s)) ≲g[b, L2 tvol] mass 1 u := by
  simp_rw [← sub_neg_eq_add]
  apply (Mass.plain (hu.mono (·.slide _))).mpr
  have : Ev (mass 1 (slide (-s) u) = mass 1 u) := hu.mono fun h => mass_slide (.const _) h _
  ugrow [this]

lemma post_ok (hm : Ev (FieldOK M)) (hu : Ev (FieldOK u)) : Ev (FieldOK (post M u)) :=
  (hm.and hu).mono fun h => h.1.post h.2

variable [Zoom]

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {m : Hy (X4 → E)}

lemma mac_ok (h : MacField m) : Ev (FieldOK m) :=
  (h.per.and (h.cd 0)).mono fun h => ⟨h.1, h.2.continuous⟩

lemma mac_map (h : MacField m) (L : E →L[ℝ] F) : MacField (fun x => L (m x)) :=
  ⟨h.per.mono fun g => g.map L, fun x => (h.jet x).map L⟩

lemma mac_gentle (h : MacField m) : Gentle subp 1 1 m where
  per := h.per
  diff := (h.cd 1).mono (·.differentiable (by decide))
  bound i x := by simpa using ((h.jet x).pd i).val
end

variable {C : ℝ}

abbrev CoPair := CV →L[ℝ] CV →L[ℝ] ℝ

lemma offdiag1 [TorAPI] (hj : Ev (1 ≤ j)) (gap : Ev ((8*C)^2*j ≤ k)) (hc : 1 ≤ C)
    (hu : Ev (Band C k u)) (hv : Ev (Band C j v))
    {L : Hy (X4 → CoPair)} (h : MacField L) (n : ℕ) :
    k^n * ‖∫ x, L x (u x) (v x) ∂tvol‖ ≲[subp] mass 1 u * mass 1 v := by
  refine tor.offdiag n 0 hj gap hc hu hv h.per (h.cd _) ?_
  intro l _ y
  simp only [pow_zero, one_mul]
  refine ((shifted_ball subp (hu.mono Spaces.Band.ok) y).lprod (shifted_ball subp (hv.mono Spaces.Band.ok) y)).ldom ?_ |>.lintegral
  intro x
  vgrow [((h.jet x).pds l).val]

def Split (C : ℝ) (k j : Hy ℝ) : Prop :=
  Ev ((8*C)^2*j ≤ k) ∨ Ev ((8*C)^2*k ≤ j)

open ContinuousLinearMap

def revPair : CoPair →L[ℝ] CoPair := (flipₗᵢ ℝ CV CV ℝ).toContinuousLinearEquiv

omit [Zoom] in
lemma revPair_apply (L : CoPair) (y x) : revPair L y x = L x y := rfl

lemma offdiag2 [TorAPI] (hk : Ev (1 ≤ k)) (hj : Ev (1 ≤ j)) (gap : Split C k j) (hc : 1 ≤ C)
    (hu : Ev (Band C k u)) (hv : Ev (Band C j v))
    {L : Hy (X4 → CoPair)} (h : MacField L) (n : ℕ) :
    (k+j)^n * ‖∫ x, L x (u x) (v x) ∂tvol‖ ≲[subp] mass 1 u * mass 1 v := by
  rcases gap with g | g
  · have t : k+j ≲[subp] k := by ugrow [g, hk, hj, hc]
    exact ((t.pow n).mul (.refl _)).trans (offdiag1 hj g hc hu hv h n)
  · have s := offdiag1 hk g hc hv hu (mac_map h revPair) n
    simp only [revPair_apply] at s
    have t : k+j ≲[subp] j := by ugrow [g, hk, hj, hc]
    ugrow [s, t.pow n]

def testPost : CM →L[ℝ] CoPair :=
  revPair ∘L (compL ℝ CV _ _ (revPair (innerSL ℝ))) ∘L act

omit [Zoom] in
lemma testPost_apply (L : CM) (x y) : testPost L x y = ⟪x, L y⟫ := rfl

lemma offdiag_post [TorAPI] (hk : Ev (1 ≤ k)) (hj : Ev (1 ≤ j)) (gap : Split C k j) (hc : 1 ≤ C)
    (hu : Ev (Band C k u)) (hv : Ev (Band C j v)) (h : MacField M) (n : ℕ) :
    (k+j)^n * tp u (post M v) ≲[subp] mass 1 u * mass 1 v := by
  have s := offdiag2 hk hj gap hc hu hv (mac_map h testPost) n
  simp only [testPost_apply, Real.norm_eq_abs] at s
  have e : Ev (tp u (post M v) = ∫ x, ⟪u x, M x (v x)⟫ ∂tvol) :=
    (hu.and (post_ok (mac_ok h) (hv.mono Spaces.Band.ok))).mono fun g => tp_eq g.1.continuous g.2.cont
  ugrow [e, s]

section
omit [Zoom]

lemma Split.of_far (hk : Ev (1 ≤ k)) (hj : Ev (1 ≤ j)) (hne : ¬ k ≐ j) : Split C k j := by
  by_contra! h
  have g : Ev (k < (8*C)^2*j) := (ev_not.mpr (mt Or.inl h)).mono fun h => lt_of_not_ge h
  have f : Ev (j < (8*C)^2*k) := (ev_not.mpr (mt Or.inr h)).mono fun h => lt_of_not_ge h
  exact hne (by ugrow [g, f, hk, hj])

lemma shelf_split' {j k : ℝ} (hj : 1 ≤ j) (g : (8*C)^2*j ≤ k) (hc : 1 ≤ C) :
    Disjoint (shelf C k) (shelf C j) := by
  refine disjoint_left.mpr fun _ hx hy => ?_
  have t := (div_le_iff₀ (one_pos.trans_le hc)).mp (hx.1.trans hy.2)
  have : 0 < C*j*C := by
    have : 0 < C := one_pos.trans_le hc
    have : 0 < j := one_pos.trans_le hj
    positivity
  linarith

lemma Split.disjoint (h : Split C k j) (hk : Ev (1 ≤ k)) (hj : Ev (1 ≤ j)) (hc : 1 ≤ C) :
    Ev (Disjoint (shelf C k) (shelf C j)) := by
  rcases h with h|h
  · exact (hj.and h).mono fun g => shelf_split' g.1 g.2 hc
  · exact (hk.and h).mono fun g => (shelf_split' g.1 g.2 hc).symm

end

def maskError (m : Weight) (M : MatFn) (v : Vec) :=
  filterOp m (post M v) - post M (filterOp m v)

structure Belt (C : ℝ) (k : Hy ℝ) (m : Hy Weight) : Prop extends Tune subp k m where
  k1 : Ev (1 ≤ k)
  c1 : 1 ≤ C
  support : Ev (∀ ξ, m ξ ≠ 0 → ξ ∈ shelf C k)

namespace Belt

variable {m : Hy Weight} (h : Belt C k m)
include h

lemma widen {D} (le : C ≤ D) : Belt D k m :=
  ⟨h.toTune, h.k1, h.c1.trans le, (h.support.and h.kp).mono fun g ξ he =>
    shelf_mono g.2.le (one_pos.trans_le h.c1) le (g.1 ξ he)⟩

lemma band (hu : Ev (FieldOK u)) : Ev (Band C k (filterOp m u)) := by
  filter_upwards [h.nice, hu, h.support] with i a b c using a.band b c

lemma okErr (g : MacField M) (hv : Ev (FieldOK v)) : Ev (FieldOK (maskError m M v)) :=
  ((h.ok (post_ok (mac_ok g) hv)).and (post_ok (mac_ok g) (h.ok hv))).mono fun g => g.1.sub g.2

lemma cheap (g : MacField M) (hv : Ev (FieldOK v)) :
    mass 1 (maskError m M v) ≲[subp] 1/k * mass 1 v := by
  simpa [maskError] using h.comm (Temper.one _ h.kp) (mac_gentle g) hv

lemma zero (hj : Ev (1 ≤ j)) (s : Split C k j) (hv : Ev (Band C j v)) :
    Ev (filterOp m v = 0) := by
  filter_upwards [h.nice, h.support, s.disjoint h.k1 hj h.c1, hv] with i a b c d
  refine harmonic_ext (a.ok d.ok) .zero fun p => ?_
  rw [map_zero, a.harmonic d.ok]
  by_cases e : m (freq p) = 0
  · rw [e, zero_smul]
  · rw [band_harmonic d (disjoint_left.mp c (b _ e)), smul_zero]

lemma far [TorAPI] (g : MacField M) (hj : Ev (1 ≤ j)) (s : Split C k j)
    (hv : Ev (Band C j v)) (n : ℕ) :
    mass 1 (maskError m M v) ≲[subp] mass 1 v / (k+j)^n := by
  apply down1 (h.okErr g (hv.mono Spaces.Band.ok))
  intro u hu
  have z := h.zero hj s hv
  have e : Ev (tp u (maskError m M v) = tp (filterOp m u) (post M v)) := by
    filter_upwards [h.nice, z, hu, post_ok (mac_ok g) (hv.mono Spaces.Band.ok)] with i a b c d
    have hz : post M 0 = 0 := by funext x; simp [post]
    rw [maskError, b, hz, sub_zero, a.adj c d]
  have p : Ev (0 < (k+j)^n) := (h.k1.and hj).mono fun ⟨a, b⟩ => pow_pos (by linarith) _
  ugrow [e, offdiag_post h.k1 hj s h.c1 (h.band hu) hv g n, h.plain hu, p]

end Belt

section
omit [Zoom]
variable {A : Hy ℝ}

lemma mass_le {u : Vec} (hu : FieldOK u) {r : ℝ} (h : ∀ x, ‖u x‖ ≤ r) : mass 1 u ≤ r := by
  have p := (norm_nonneg _).trans (h 0)
  apply le_of_sq_le_sq _ p
  rw [mass_sq (W:=1) (.const _) (fun _ => zero_le_one) hu]
  simp only [Pi.one_apply, one_mul]
  have hi := integrable_tvol (hu.cont.norm.pow 2)
  simpa using integral_mono hi (integrable_const (r^2)) fun x =>
    pow_le_pow_left₀ (norm_nonneg _) (h x) _

lemma admits_bound {N : Hy (Vec → ℝ)} (hp : Ev (ProbeOn FieldOK N))
    (h : ∀ v : Hy Vec, Ev (FieldOK v) → N v ≲[b] A * mass 1 v) : Ev (Admits N) := by
  obtain ⟨C, _, hc, g⟩ := GRel.uniform FieldOK N (fun v => A * mass 1 v) h
  filter_upwards [hp, hc, g] with i hp hc g
  refine ⟨hp.mono (fun _ e => ⟨e.1, e.2⟩), C*|A|, by positivity, ?_⟩
  intro u pu cu r hr
  have hu : FieldOK u := ⟨pu, cu⟩
  apply (le_abs_self _).trans ((g u hu).trans _)
  rw [abs_mul, abs_of_nonneg (mass_nonneg ..), ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (mass_le hu hr) (by positivity)

lemma admits_mass {T : Hy (Vec →ₗ[ℝ] Vec)}
    (ho : ∀ v : Hy Vec, Ev (FieldOK v) → Ev (FieldOK (T v)))
    (h : ∀ v : Hy Vec, Ev (FieldOK v) → mass 1 (T v) ≲[b] A * mass 1 v) :
    Ev (Admits (fun v => mass 1 (T v))) := by
  refine admits_bound ?_ h
  have g : Ev (∀ v, FieldOK v → FieldOK (T v)) := ev_forall.mpr fun v => ev_imp.mpr (ho v)
  filter_upwards [g] with i g
  exact ⟨fun _ => mass_nonneg ..,
    fun hu hv => by rw [map_add]; exact mass_add (.const _) (g _ hu) (g _ hv),
    fun c hu => by rw [map_smul]; exact mass_smul (.const _) (g _ hu) _⟩

def postLin (M : MatFn) : Vec →ₗ[ℝ] Vec where
  toFun := post M
  map_add' u v := by funext x; simp [post]
  map_smul' c v := by funext x; simp [post]

def errLin (m : Weight) (M : MatFn) :=
  let S := (filterOp m).restrictScalars ℝ
  S ∘ₗ postLin M - postLin M ∘ₗ S

end

lemma Belt.admits {m : Hy Weight} (h : Belt C k m) (g : MacField M) {t : ℝ}
    (ht : Covering t) (s : Hy X4) :
    Ev (Admits (fun v => mass 1 (maskError m M (Adj.pull t s v)))) := by
  let T : Hy (Vec →ₗ[ℝ] Vec) := errLin m M ∘ₗ pullLin t s
  have ok (v : Hy Vec) (hv : Ev (FieldOK v)) : Ev (FieldOK (Adj.pull t s v)) :=
    hv.mono (·.pull ht s)
  refine admits_mass (T:=T) (b:=subp) (A:=1/k) (fun v hv => h.okErr g (ok v hv)) ?_
  intro v hv
  exact (h.cheap g (ok v hv)).trans (by ugrow [pull_mass (.of_forall ht) hv s])

variable {w : Hy (ℝ → ℝ)}

lemma moderate_sum_power (hw : Moderate w) : ∃ n : ℕ,
    ∀ k j : Hy ℝ, Ev (1 ≤ k) → Ev (1 ≤ j) → w j ≲[subp] (k+j)^n * w k := by
  obtain ⟨s, hs, g⟩ := hw.order
  obtain ⟨n, hn⟩ := exists_nat_gt s
  refine ⟨n, fun k j hk hj => (g hj hk).trans (.mul (.of_abs_le ?_) (.refl _))⟩
  filter_upwards [hk, hj] with i hk hj
  have := one_pos.trans_le hk
  have := one_pos.trans_le hj
  rw [abs_of_pos (by positivity), abs_of_pos (by positivity), ← Real.rpow_natCast]
  apply le_trans _ (Real.rpow_le_rpow_of_exponent_le (by linarith) hn.le)
  apply Real.rpow_le_rpow (by positivity) _ hs
  rw [add_comm k]
  exact add_le_add (div_le_self (by positivity) hk) (div_le_self (by positivity) hj)

lemma Belt.localize [TorAPI] {m : Hy Weight} (h : Belt C k m) (g : MacField M)
    {t : ℝ} (ht : Covering t) (s : Hy X4) (hu : Ev (FieldOK u)) (hw : Moderate w)
    (hdyad : ∀ j : Hy ℝ, Ev (1 ≤ j) → mass 1 (dyad j u) ≲[subp] w j) :
    mass 1 (maskError m M (Adj.pull t s u)) ≲[subp] w k / k := by
  obtain ⟨j, dj, _, z⟩ := tor.select_near (hu.mono FieldOK.per) (hu.mono FieldOK.cont)
    (h.admits g ht s) h.k1 one_pos
  have hj := dj.mono Dyadic.one_le
  have band := hj.mono fun p => bands.dyad_band p u
  let D := max C (t*3)
  have band' : Ev (Band D j (Adj.pull t s (dyad j u))) := by
    filter_upwards [hj, band] with i hj b
    exact (band_pull ht b s).mono (by linarith) (by linarith [ht.1]) (le_max_right ..)
  have y : mass 1 (Adj.pull t s (dyad j u)) ≲[subp] w j := by
    ugrow [pull_mass (.of_forall ht) (band.mono Spaces.Band.ok) s, hdyad j hj]
  simp only [Real.rpow_one] at z
  apply z.trans
  by_cases e : k ≐ j
  · ugrow [h.cheap g (band'.mono Spaces.Band.ok), y, hw.same h.k1 hj (by ugrow [e]), h.k1, hj, e]
  · obtain ⟨n, gn⟩ := moderate_sum_power hw
    have f := (h.widen (le_max_left ..)).far g hj (.of_far h.k1 hj e) band' (n+2)
    simp only [pow_add] at f
    have p : Ev (0 < (k+j)^n) := (h.k1.and hj).mono fun ⟨a, b⟩ => pow_pos (by linarith) _
    ugrow [f, p, y, gn k j h.k1 hj, h.k1, hj]

structure Cuff (m : Weight) : Prop extends Nice m where
  supp : ∃ C : ℝ, 1 ≤ C ∧ ∀ k, 1 < k → ∀ ξ, shape m k ξ ≠ 0 → ξ ∈ shelf C k

section
omit [Zoom]

lemma root_cuff : Cuff root := by
  refine ⟨root_good.toNice, 3, by norm_num, ?_⟩
  intro k hk
  rw [root_eq hk]
  exact fun _ => psi_supp hk.le

lemma bell_cuff : Cuff bell := by
  refine ⟨bell_good.toNice, 3, by norm_num, ?_⟩
  intro k hk
  rw [bell_eq hk]
  exact fun _ => dyad_supp hk.le

lemma crest_cuff : Cuff crest :=
  ⟨crest_good.toNice, 8*Qc, by norm_num [Qc], fun _ hk _ => collar_supp (by norm_num [Qc]) hk.le⟩

lemma filter_pull {t k j : ℝ} {u : Vec} (hu : FieldOK u) {m} (hm : Nice m)
    (ht : Covering t) (hj : 0 < j) (e : k = t*j) (s : X4) :
    filterOp (shape m k) (Adj.pull t s u) = Adj.pull t s (filterOp (shape m j) u) := by
  subst k
  refine funext fun x => paint_pull hu ht (hm.shape_ok (mul_pos ht.1 hj)).ripe
    (hm.shape_ok hj).ripe fun ξ => ?_
  simp [flag, diag, shape, smul_smul, ht.1.ne']

end

/-! ## Energy propagation -/

structure Room (w : Hy (ℝ → ℝ)) (u : Hy Vec) : Prop where
  ok : Ev (FieldOK u)
  rate : Moderate w
  root (k : Hy ℝ) : Ev (1 ≤ k) → mass 1 (psi k u) ≲[subp] w k

variable [TorAPI]

omit [Zoom] [TorAPI] in
lemma psi_mass (hk : Ev (1 ≤ k)) (hw : Temper b k W) (hu : Ev (FieldOK u)) :
    mass W (psi k u) ≲[b] mass W u := by
  have : ∃ m : Weight, Nice m ∧ Ev (shape m k = lpBandRoot k) := by
    by_cases e : Ev (1 < k)
    · exact ⟨_, root_good.toNice, e.mono root_eq⟩
    refine ⟨_, psi_nice le_rfl, ?_⟩
    filter_upwards [hk, ev_not.mpr e] with i p q
    rw [le_antisymm (le_of_not_gt q) p]
    funext ξ
    simp [shape]
  obtain ⟨m, hm, e⟩ := this
  have z : Ev (mass W (psi k u) = mass W (filterOp (shape m k) u)) := by
    filter_upwards [hk, hu, e] with i p h e
    rw [e, psi_filter h p]
  ugrow [z, (hm.tune b hw.kp).keep hw hu]

omit [Zoom] in
lemma dya_mass (hk : Ev (1 ≤ k)) (hw : Temper b k W) (u : Hy Vec) :
    mass W (dyad k u) ≲[b] mass W (psi k u) := by
  have z : Ev (mass W (psi k (psi k u)) = mass W (dyad k u)) :=
    hk.mono fun p => by rw [bands.psi_sq p]
  ugrow [z, psi_mass hk hw (hk.mono fun p => (bands.psi_band p u).ok)]

lemma Room.dya (h : Room w u) (j : Hy ℝ) (hj : Ev (1 ≤ j)) :
    mass 1 (dyad j u) ≲[subp] w j :=
  (dya_mass hj (Temper.one subp (by ugrow [hj])) u).trans (h.root _ hj)

section
omit [Zoom]

omit [TorAPI] in
lemma mass_pick (b : Budget) (hw : Ev (FieldOK W))
    {ι : Type} {f : Hy (ι → Vec)} {s : Finset ι} (hs : s.Nonempty)
    (hf : Ev (∀ i ∈ s, FieldOK (f i))) :
    ∃ i ∈ s, mass W (∑ i ∈ s, f i) ≲[b] mass W (f i) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => exact ⟨i, by simp, by simp only [Finset.sum_singleton]; exact .refl _⟩
  | cons a s h hs ih =>
    have g : Ev (∀ i ∈ s, FieldOK (f i)) := hf.mono fun g i e => g i (by simp [e])
    obtain ⟨i, hi, z⟩ := ih g
    simp only [Finset.sum_cons]
    have x := hf.mono fun g => g a (by simp)
    have y := g.mono FieldOK.sum
    rcases b.total (mass W (f a)) (mass W (f i)) with l|l
    · exact ⟨i, by simp [hi], Mass.add hw x y l z⟩
    · exact ⟨a, by simp, Mass.add hw x y (.refl _) (z.trans l)⟩

omit [TorAPI] in
lemma orbit_same (k : Hy ℝ) (i : ℤ) : orbit k i ≐ k := by
  unfold orbit; ugrow [show (0:ℝ) < 2^i by positivity]

lemma Q_mass (hk : Ev (2^64 < k)) (hw : Temper b k W) (hu : Ev (FieldOK u)) :
    ∃ j : Hy ℝ, Ev (1 ≤ j) ∧ j ≐ k ∧ mass W (Q k u) ≲[b] mass W (psi j u) := by
  obtain ⟨i, hi, l⟩ := mass_pick b hw.ok (s:=halo) ⟨0, by simp [halo]⟩ (hk.mono fun g _ hi =>
    (bands.dyad_band (halo_one g hi).le u).ok)
  have same := orbit_same k i
  have hj := hk.mono fun g => (halo_one g hi).le
  refine ⟨orbit k i, hj, same, ?_⟩
  have h := l.trans (dya_mass hj (hw.mono (by ugrow [hj]) (by ugrow [same])) u)
  have e : Ev (mass W (Q k u) = mass W (∑ i ∈ halo, dyad (orbit k i) u)) :=
    (hu.and hk).mono fun g => by rw [Qsum g.1 g.2]
  ugrow [e, h]
end

lemma Room.project (h : Room w u) (hk : Ev (2^64 < k)) :
    mass 1 (Q k u) ≲[subp] w k := by
  obtain ⟨j, hj, s, l⟩ := Q_mass hk (Temper.one subp (by ugrow [hk])) h.ok
  exact l.trans ((h.root _ hj).trans (h.rate.same hj (by ugrow [hk]) (by ugrow [s])).1)

structure Exhibit (w : Hy (ℝ → ℝ)) (k j : Hy ℝ) (m : Hy Weight)
    (t : ℝ) (u : Hy Vec) : Prop where
  room : Room w u
  kp : Ev (1 < k)
  jp : Ev (0 < j)
  mac : MacField m
  cover : Covering t
  ratio : Ev (k = t*j)

namespace Exhibit

variable {t t' : ℝ} {m m' : Hy Weight} {j' : Hy ℝ}

omit [TorAPI] in
lemma ok (h : Exhibit w k j m t u) (s : Hy X4) : Ev (FieldOK (veil m (Adj.pull t s u))) :=
  ((mac_ok h.mac).and h.room.ok).mono fun g =>
    ⟨g.1.per.map₂ (g.2.pull h.cover s).per (· • ·), g.1.cont.smul (g.2.pull h.cover s).cont⟩

def delta (a : Weight) (k j : ℝ) (m : Weight) (t : ℝ) (s : X4) (u : Vec) :=
  filterOp (shape a k) (veil m (Adj.pull t s u)) - veil m (Adj.pull t s (filterOp (shape a j) u))

lemma err (h : Exhibit w k j m t u) {a} (ha : Cuff a) (s : Hy X4) :
    delta a k j m t s u ≲g[subp, L2 tvol] w k / k := by
  obtain ⟨C, hc, g⟩ := ha.supp
  have belt : Belt C k (shape a k) :=
    ⟨ha.tune _ (by ugrow [h.kp]), h.kp.mono le_of_lt, hc, h.kp.mono (g _)⟩
  have d : MacField (diag m) :=
    mac_map h.mac (toSpanSingleton ℝ (1:CM))
  have r := h.room
  have ok := belt.okErr d (r.ok.mono (·.pull h.cover s))
  refine ((Mass.plain ok).mpr (belt.localize d h.cover s r.ok r.rate r.dya)).congr ?_
  filter_upwards [r.ok, h.jp, h.ratio] with i x jp e
  rw [maskError, diag_post, diag_post, filter_pull x ha.toNice h.cover jp e]
  rfl

lemma compare (h : Exhibit w k j m t u) (g : Exhibit w k j' m' t' v)
    {s s' : Hy X4} (e : Ev (veil m (Adj.pull t s u) = veil m' (Adj.pull t' s' v)))
    {a} (ha : Cuff a) :
    veil m (Adj.pull t s (filterOp (shape a j) u)) - veil m' (Adj.pull t' s' (filterOp (shape a j') v))
      ≲g[subp, L2 tvol] w k / k := by
  refine ((g.err ha s').lsub (h.err ha s)).congr ?_
  filter_upwards [e] with i e
  rw [delta, delta, e]
  funext x
  simp

end Exhibit

/-! ## Weighted Bernstein -/

omit [Zoom]

section
omit [TorAPI]
def pusher (C : ℝ) (i : Ix4) (ξ : X4) := lpLowSym C ξ * ξ i

lemma pusher_nice (hc : 1 ≤ C) (i) : Nice (pusher C i) :=
  ⟨(contDiff_lpLowSym C).mul (contDiff_apply _ _ _), (low_nice (one_pos.trans_le hc)).compact.mul_right⟩

lemma pusher_pd {k : ℝ} {u : Vec} (hk : 0 < k) (hc : 1 ≤ C)
    (h : Built (shelf C k) u) (i : Ix4) :
    pd i u = I • k • filterOp (shape (pusher C i) k) u := by
  induction h with
  | zero => funext; simp [pd]
  | @mode ξ g v =>
    rw [((pusher_nice hc i).shape_ok hk).mode]
    have x : k * shape (pusher C i) k ξ = ξ i := by
      have c := one_pos.trans_le hc
      rw [shape, pusher, low_mul, lpLowSym_eq_one (by positivity) ((eucl_le_brk _).trans g.2)]
      simp [hk.ne']
    rw [smul_smul k, x]
    funext y
    unfold Adj.mode
    rw [pd_plane_mul _ (differentiableAt_const _), pd_const]
    change _ = I • ξ i • plane ξ y • v
    rw [smul_comm (ξ i) (plane _ _), smul_comm I (plane _ _), ← Complex.coe_smul, smul_smul I]
    rw [add_zero]
    rfl
  | add a b ia ib =>
    rw [map_add, smul_add, smul_add, ← ia, ← ib]
    exact funext fun _ => pd_add (((a.cd 1).differentiable (by decide)) _) (((b.cd 1).differentiable (by decide)) _)

lemma pd_mass (hw : Temper b k W) (hc : 1 ≤ C) (hu : Ev (Band C k u)) (i : Ix4) :
    mass W (pd i u) ≲[b] k * mass W u := by
  have tune := (pusher_nice hc i).tune b hw.kp
  have ok := hu.mono Spaces.Band.ok
  refine (Mass.same hw.ok (tune.ok ok) ?_).trans (.mul (.refl _) (tune.keep hw ok))
  intro x
  refine .of_abs_le ?_
  filter_upwards [hw.kp, hu] with _ p h
  rw [pusher_pd p hc h.built]
  simp [norm_smul]

end

lemma pds_mass (hw : Temper b k W) (hc : 1 ≤ C) (hu : Ev (Band C k u)) (l : List Ix4) :
    mass W (pds l u) ≲[b] k^l.length * mass W u := by
  induction l with
  | nil => simp only [pds_nil, List.length_nil, pow_zero, one_mul]; exact .refl _
  | cons i l ih =>
    simp only [pds_cons, List.length_cons, pow_succ]
    ugrow [pd_mass hw hc (hu.mono fun g => bands.band_pds g l) i, ih]

end Adj

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig
