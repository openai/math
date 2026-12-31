module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Lift
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Flow -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PathEst -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Support -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts

-- internal

/-!
# Hamilton vector field and first variations

First differentiate the scalar mass-shell identity along a line of
symmetric metrics (`fderiv_ham`). This gives `speed` as the momentum
gradient of the Hamiltonian. For null rays its momentum derivative is
positive off the radial direction, which also gives the spanning property
of any open family of momenta.

Consequences include `rhs_eq` (write the Hamilton field via first metric
and mass jets) and regularity in the setting of `Good`. For `rhs_reg` we
do not assume nearby symmetry; this will be convenient for parameters.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray

set_option autoImplicit false
open scoped Accelerate FastAdditive

open scoped Est

open Function Set Filter Topology

variable {n : ℕ}

/-! ## First variation on the shell -/

/-- Base velocity in slice time. -/
def speed (g : Mat (n+1)) (μ : ℝ) (p : X n) : X n :=
  clock g μ p • X.tail (vel g μ p)

/-- First variation of the Hamiltonian at fixed momentum. -/
def delta (g : Mat (n+1)) (μ : ℝ) (p : X n) (dg : Mat (n+1)) (dμ : ℝ) : ℝ :=
  clock g μ p / 2 * (dμ - dg.bil (vel g μ p) (vel g μ p))

/-- First-jet formula for `rhs`. -/
def rhsJet (g : Mat (n+1)) (μ : ℝ) (p : X n)
    (dg : X (n+1) →L[ℝ] Mat (n+1)) (dμ : X (n+1) →L[ℝ] ℝ) : Phase n :=
  (speed g μ p, fun i => -delta g μ p (dg (Pi.single i.succ 1)) (dμ (Pi.single i.succ 1)))

lemma speed_dil_null (g : Mat (n+1)) {a : ℝ} (ha : 0 < a) (p : X n) :
    speed g 0 (a • p) = speed g 0 p := /-impl-/ by
  rw [speed, speed, clock_dil_null g ha.le, vel_dil_null g ha.le, X.tail_smul,
    smul_smul, mul_right_comm, inv_mul_cancel₀ ha.ne', one_mul]

section

variable {g : Mat (n+1)} {μ : ℝ} {p : X n}

-- begin internal

open Mat
open scoped PathEst

private lemma dInv_bil {m : ℕ} {A : Mat m} (h : A.Symm) (B : Mat m) (p : X m) :
    (A.dInv B).bil p p = - B.bil (A.inv.mv p) (A.inv.mv p) := by
  rw [dInv, neg_bil, bil_eq_dot, mm_mv, mm_mv, ← dot_tp_mv,
    h.inv.tp_eq, dotProduct_comm, ← bil_eq_dot]

private lemma shell_moves (hg : Temporal g) (hr : 0 < radicand g μ p)
    {dg : Mat (n+1)} (hs : dg.Symm) (dμ : ℝ) (dp : X n) (a : ℝ)
    (hh : Moves (fun q => ham q.1 q.2.1 q.2.2)
      (g, μ, p) (dg, dμ, dp) (ham g μ p) a) :
    g.inv.bil (cov g μ p) (X.cons (-a) dp) +
      (g.dInv dg).bil (cov g μ p) (cov g μ p) +
      g.inv.bil (X.cons (-a) dp) (cov g μ p) = -dμ := by
  -- Restrict to a line so the shell identity holds (metric stays symmetric).
  let l (t : ℝ) := (g, μ, p) + t • (dg, dμ, dp)
  have hl : Moves l 0 1 (g, μ, p) (dg, dμ, dp) := by
    unfold l; est <;> simp
  have hc : Moves (fun t => cov (l t).1 (l t).2.1 (l t).2.2) 0 1
      (cov g μ p) (X.cons (-a) dp) :=
    (hl.trans hh).neg.cons hl.snd.snd
  have hu := PathEst.moves_bil (PathEst.moves_inv hl.fst hg.lorentz.det) hc hc
  have ht : Tendsto l (𝓝 0) (𝓝 (g, μ, p)) :=
    hl.value ▸ hl.diff.continuousAt
  have he := (continuous_fst.continuousAt.tendsto.comp ht).eventually hg.eventually
  have hp := ht.eventually ((radicand_reg hg μ p).continuousAt.eventually
    (lt_mem_nhds hr))
  refine hu.eq hl.snd.fst.neg ?_
  filter_upwards [he, hp] with t hg' hp'
  exact inv_bil_cov (hg' (hg.lorentz.symm.add (hs.smul t))) hp'.le

-- end internal

lemma fderiv_ham (hg : Temporal g) (hr : 0 < radicand g μ p)
    {dg : Mat (n+1)} (hs : dg.Symm) (dμ : ℝ) (dp : X n) :
    fderiv ℝ (fun q => ham q.1 q.2.1 q.2.2) (g, μ, p) (dg, dμ, dp) =
      delta g μ p dg dμ + speed g μ p ⬝ᵥ dp := /-impl-/ by
  have e := shell_moves hg hr hs dμ dp _ (.of_diff ((ham_reg hg hr).diff le_top))
  rw [dInv_bil hg.lorentz.symm, hg.lorentz.symm.inv.bil,
    bil_eq_dot g.inv, X.dot_tail, X.cons_zero, X.tail_cons] at e
  rw [delta, speed, smul_dotProduct, smul_eq_mul,
    dotProduct_comm _ dp, clock_eq hg]
  conv_rhs => rw [← neg_eq_iff_eq_neg.mpr e, ← vel]
  field_simp [(vel_pos hg hr).ne']
  ring

-- begin internal

private lemma moves_ham (hg : Temporal g) (hr : 0 < radicand g μ p)
    {dg : Mat (n+1)} (hs : dg.Symm) (dμ : ℝ) (dp : X n) :
    Moves (fun q => ham q.1 q.2.1 q.2.2) (g, μ, p) (dg, dμ, dp) (ham g μ p)
      (delta g μ p dg dμ + speed g μ p ⬝ᵥ dp) :=
  ⟨(ham_reg hg hr).diff le_top, rfl, fderiv_ham hg hr hs dμ dp⟩

private lemma ham_fixed (hg : Temporal g) (hr : 0 < radicand g μ p) (dp : X n) :
    Moves (ham g μ) p dp (ham g μ p) (speed g μ p ⬝ᵥ dp) := by
  have h : Moves (fun q => (g, μ, q)) p dp (g, μ, p) (0, 0, dp) := by est
  simpa only [delta, zero_bil, sub_self, mul_zero, zero_add] using!
    h.trans (moves_ham hg hr (fun _ _ => rfl) 0 dp)

-- end internal

lemma speed_is_gradient (hg : Temporal g) (hr : 0 < radicand g μ p) (dp : X n) :
    fderiv ℝ (ham g μ) p dp = speed g μ p ⬝ᵥ dp := /-impl-/
  (ham_fixed hg hr dp).velocity

lemma speed_eq (hg : Temporal g) (hr : 0 < radicand g μ p) :
    speed g μ p = clock g μ p • g.slice.inv.mv p - g.shift := /-impl-/ by
  rw [speed, vel, hg.inv_mv_tail, smul_sub, smul_smul, ← vel,
    clock_mul hg hr, one_smul, cov, X.tail_cons]

lemma dot_speed (hg : Temporal g) (hr : 0 < radicand g μ p) :
    p ⬝ᵥ speed g μ p = ham g μ p - clock g μ p * μ := /-impl-/ by
  rw [speed, ← X.tail_smul]; exact tail_attain hg hr

lemma cons_speed (hg : Temporal g) (hr : 0 < radicand g μ p) :
    X.cons 1 (speed g μ p) = clock g μ p • vel g μ p := /-impl-/ by
  apply X.ext_tail
  · rw [X.cons_zero, Pi.smul_apply, smul_eq_mul, clock_mul hg hr]
  · rw [X.tail_cons, X.tail_smul, speed]

/-! ## Strict convexity transverse to rays -/

lemma fderiv_speed (hg : Temporal g) (hr : 0 < radicand g μ p) (w : X n) :
    fderiv ℝ (speed g μ) p w =
      clock g μ p • (g.slice.inv.mv w -
        (g.slice.inv.bil p w / radicand g μ p) • g.slice.inv.mv p) := /-impl-/ by
  have h : Moves (radicand g μ) p w (radicand g μ p)
      (2 * g.slice.inv.bil p w) := by
    unfold radicand; est
    · rfl
    · simp [hg.slice_posDef.inv.symm.bil w p, two_mul]
  have he : Moves (energy g μ) p w (energy g μ p)
      (g.slice.inv.bil p w / energy g μ p) :=
    (h.deriv (Real.hasDerivAt_sqrt hr.ne')).change rfl (by
      rw [smul_eq_mul, energy]; ring)
  have hc : Moves (clock g μ) p w (clock g μ p)
      (-(clock g μ p * (g.slice.inv.bil p w / radicand g μ p))) := by
    unfold clock; est
    · exact (energy_pos.mpr hr).ne'
    · rfl
    · rw [← energy_sq hr.le]; ring
  have heq : speed g μ =ᶠ[𝓝 p] fun q => clock g μ q • g.slice.inv.mv q - g.shift := by
    filter_upwards [he.diff.continuousAt.eventually (lt_mem_nhds (energy_pos.mpr hr))]
      with q hq
    exact speed_eq hg (energy_pos.mp hq)
  have hv := variation (fun q => clock g μ q • g.slice.inv.mv q - g.shift) p w
  rw [(hv.congr heq).velocity, zero_mv]
  module

lemma speed_pos (hg : Temporal g) (hp : p ≠ 0) {w : X n} (hw : ∀ a : ℝ, w ≠ a • p) :
    0 < w ⬝ᵥ fderiv ℝ (speed g 0) p w := /-impl-/ by
  have hr := (radicand_zero_pos hg).mpr hp
  have hs := hg.slice_posDef.inv
  rw [fderiv_speed hg hr, dotProduct_smul, smul_eq_mul]
  apply mul_pos (clock_pos hg hr)
  let c := g.slice.inv.bil p w / radicand g 0 p
  rw [← mv_smul, ← mv_sub, ← bil_eq_dot]
  have he : g.slice.inv.bil p (w - c • p) = 0 := by
    rw [bil_sub_right, bil_smul_right, smul_eq_mul, sub_eq_zero]
    simp only [radicand, add_zero] at hr
    simp only [c, radicand, add_zero, div_mul_cancel₀ _ hr.ne']
  have h := hs.pos _ (sub_ne_zero.mpr (hw c))
  rw [bil_sub_left, bil_smul_left, he, smul_zero, sub_zero] at h
  exact h

/-! ## Every open patch of the null shell spans -/

-- begin internal

private lemma linear_speed (hg : Temporal g) (hp : p ≠ 0) {v : X (n+1)}
    (h : ∀ᶠ q in 𝓝 p, cov g 0 q ⬝ᵥ v = 0) :
    X.tail v = v 0 • speed g 0 p := by
  apply dotProduct_eq
  intro w
  have hc : Moves (cov g 0) p w (cov g 0 p) (X.cons (-(speed g 0 p ⬝ᵥ w)) w) :=
    (ham_fixed hg ((radicand_zero_pos hg).mpr hp) w).neg.cons (by est)
  have he := (hc.dot (Moves.const p w v)).eq (Moves.const p w 0) h
  rw [dotProduct_zero, zero_add, X.dot_tail, X.cons_zero, X.tail_cons] at he
  rw [dotProduct_comm, smul_dotProduct]
  linear_combination he

-- end internal

lemma dot_momenta (hn : 2 ≤ n) (hg : Temporal g) (hp : p ≠ 0) {v : X (n+1)}
    (h : ∀ᶠ q in 𝓝 p, cov g 0 q ⬝ᵥ v = 0) : v = 0 := /-impl-/ by
  have hv := linear_speed hg hp h
  have h0 : v 0 = 0 := by
    by_contra hne
    have he : speed g 0 =ᶠ[𝓝 p] fun _ => speed g 0 p := by
      filter_upwards [eventually_eventually_nhds.mpr h, eventually_ne_nhds hp] with q h hq
      exact smul_right_injective _ hne ((linear_speed hg hq h).symm.trans hv)
    have dim : 1 < Module.finrank ℝ (X n) := by simpa [X] using (show 1 < n from hn)
    obtain ⟨w, hw⟩ := exists_linearIndependent_pair_of_one_lt_finrank dim hp
    have hpos := speed_pos hg hp (fun a => ((LinearIndependent.pair_iff' hp).mp hw a).symm)
    simp [he.fderiv_eq] at hpos
  exact X.ext_tail h0 (by rw [hv, h0, zero_smul, X.tail_zero])

-- begin internal

private lemma basis_dot {m : ℕ} (S : Set (X m))
    (h : ∀ v, (∀ u ∈ S, u ⬝ᵥ v = 0) → v = 0) :
    ∃ b : Mat m, (∀ i, b i ∈ S) ∧ b.det ≠ 0 := by
  have hs : Submodule.span ℝ S = ⊤ := by
    rw [← Submodule.dualAnnihilator_eq_bot_iff]
    refine bot_unique (fun f hf => show f = 0 from ?_)
    obtain ⟨v, rfl⟩ := (dotProductEquiv ℝ (Fin m)).surjective f
    have hv : v = 0 := h v fun u hu => (dotProduct_comm u v).trans
      ((Submodule.mem_dualAnnihilator _).mp hf u (Submodule.subset_span hu))
    rw [hv, map_zero]
  let b := Module.Basis.ofSpan hs.ge
  let e := b.indexEquiv (Pi.basisFun ℝ (Fin m))
  refine ⟨b.reindex e, ?_, ?_⟩
  · intro i
    rw [Module.Basis.reindex_apply]
    exact Module.Basis.ofSpan_subset hs.ge ⟨_, rfl⟩
  · rw [det, ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
      ← Matrix.linearIndependent_rows_iff_isUnit]
    exact (b.reindex e).linearIndependent

-- end internal

lemma span_momenta (hn : 2 ≤ n) (hg : Temporal g) {D : Set (X n)} (hD : D ∈ 𝓝 p) (hp : p ≠ 0) :
    ∃ q : Fin (n+1) → X n, (∀ i, q i ∈ D ∧ q i ≠ 0) ∧
      Mat.det (fun i => cov g 0 (q i)) ≠ 0 := /-impl-/ by
  let S := cov g 0 '' {q | q ∈ D ∧ q ≠ 0}
  have he : ∀ v, (∀ u ∈ S, u ⬝ᵥ v = 0) → v = 0 := by
    intro v hv
    apply dot_momenta hn hg hp
    filter_upwards [hD, eventually_ne_nhds hp] with q hq hne
    exact hv _ ⟨q, ⟨hq, hne⟩, rfl⟩
  obtain ⟨b, hb, hd⟩ := basis_dot S he
  choose q hq hcov using hb
  rw [← funext hcov] at hd
  exact ⟨q, hq, hd⟩

/-! ## Field formula and regularity -/

lemma speed_reg (hg : Temporal g) (hr : 0 < radicand g μ p) :
    CAt ⊤ (fun q => speed q.1 q.2.1 q.2.2) (g, μ, p) := /-impl-/ by
  unfold speed
  est [clock_reg hg hr, vel_reg hg hr]

-- begin internal

@[elab_without_expected_type]
private lemma reg_comp {E F R : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup R] [NormedSpace ℝ R] {k : ℕ∞} {x : E}
    {f : E → F} {g : F → R} (h : CAt k f x) (hh : CAt ⊤ g (f x)) :
    CAt k (fun y => g (f y)) x :=
  (hh.of_le (by simp)).comp _ h

attribute [local est] CAt.bil

-- end internal

lemma rhsJet_reg (hg : Temporal g) (hr : 0 < radicand g μ p)
    (dg : X (n+1) →L[ℝ] Mat (n+1)) (dμ : X (n+1) →L[ℝ] ℝ) :
    CAt ⊤ (fun q => rhsJet q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) (g, μ, p, dg, dμ) := /-impl-/ by
  have hs : CAt ⊤ (fun q => (q.1, q.2.1, q.2.2.1)) (g, μ, p, dg, dμ) := by est
  have hv := reg_comp hs (vel_reg hg hr)
  have hc := reg_comp hs (clock_reg hg hr)
  have hd := reg_comp hs (speed_reg hg hr)
  dsimp only at hv hc hd
  unfold rhsJet delta
  est

end

variable {G : X (n+1) → Mat (n+1)} {μ : X (n+1) → ℝ}
variable {t : ℝ} {z : Phase n} {k : ℕ∞}

lemma good_null : Good G 0 t z ↔ TemporalAt 2 G (event t z) ∧ z.2 ≠ 0 := /-impl-/ by
  exact ⟨fun h => ⟨h.metric, (radicand_zero_pos h.metric.temporal).mp h.rad⟩,
    fun ⟨h, hz⟩ => ⟨h, contDiffAt_const, (radicand_zero_pos h.temporal).mpr hz⟩⟩

lemma Good.snd_ne (h : Good G 0 t z) : z.2 ≠ 0 := /-impl-/
  (good_null.mp h).2

-- begin internal

private lemma reg_data
    (hg : CAt k G (event t z)) (hm : CAt k μ (event t z)) :
    CAt k (fun q => (G (event q.1 q.2), μ (event q.1 q.2), q.2.2)) (t, z) := by
  unfold event at *
  est

-- end internal

lemma H_reg (ht : Temporal (G (event t z)))
    (hr : 0 < radicand (G (event t z)) (μ (event t z)) z.2)
    (hg : CAt k G (event t z)) (hm : CAt k μ (event t z)) :
    CAt k (uncurry (H G μ)) (t, z) := /-impl-/
  reg_comp (reg_data hg hm) (ham_reg ht hr)

lemma rhs_reg (ht : Temporal (G (event t z)))
    (hr : 0 < radicand (G (event t z)) (μ (event t z)) z.2)
    (hg : CAt (k+1) G (event t z)) (hm : CAt (k+1) μ (event t z)) :
    CAt k (uncurry (rhs G μ)) (t, z) := /-impl-/ by
  have hf := H_reg ht hr hg hm
  have hp (i : Fin n ⊕ Fin n) : CAt k (fun q => pd i (H G μ q.1) q.2) (t, z) :=
    hf.pd_snd i le_rfl
  unfold uncurry rhs hamil
  est

lemma fderiv_H (hg : TemporalAt 1 G (event t z)) (hm : CAt 1 μ (event t z))
    (hr : 0 < radicand (G (event t z)) (μ (event t z)) z.2) (s : ℝ) (w : Phase n) :
    fderiv ℝ (uncurry (H G μ)) (t, z) (s, w) =
      delta (G (event t z)) (μ (event t z)) z.2
        (fderiv ℝ G (event t z) (event s w)) (fderiv ℝ μ (event t z) (event s w)) +
      speed (G (event t z)) (μ (event t z)) z.2 ⬝ᵥ w.2 := /-impl-/ by
  have he : Moves (uncurry event) (t, z) (s, w) (event t z) (event s w) := by
    unfold uncurry event; est
  have dg := he.trans (Moves.of_diff hg.smooth.diff1)
  have dm := he.trans (Moves.of_diff hm.diff1)
  have dp := variation (fun q => q.2.2) (t, z) (s, w)
  have hs : (fderiv ℝ G (event t z) (event s w)).Symm := by
    have df := Moves.of_diff (v := event s w) hg.smooth.diff1
    intro i j
    refine ((df.apply i).apply j).eq ((df.apply j).apply i) ?_
    filter_upwards [hg.metricAt.symm] with x h
    exact h i j
  have hh := (dg.pair (dm.pair dp)).trans (moves_ham hg.temporal hr hs _ _)
  exact hh.velocity

lemma rhs_eq (hg : TemporalAt 1 G (event t z)) (hm : CAt 1 μ (event t z))
    (hr : 0 < radicand (G (event t z)) (μ (event t z)) z.2) :
    rhs G μ t z = rhsJet (G (event t z)) (μ (event t z)) z.2
      (fderiv ℝ G (event t z)) (fderiv ℝ μ (event t z)) := /-impl-/ by
  have hd := (H_reg hg.temporal hr hg.smooth hm).diff1
  have hh (i : Fin n ⊕ Fin n) : pd i (H G μ t) z =
      fderiv ℝ (uncurry (H G μ)) (t, z) (0, axis _ i) :=
    (pd_inr i hd).symm
  have ax (i : Fin n) : axis (X n) i = Pi.single i 1 := rfl
  have cons (i : Fin n) : X.cons 0 (Pi.single i 1) = (Pi.single i.succ 1 : X (n+1)) := by
    funext j
    cases j using Fin.cases <;> simp [Pi.single_apply]
  apply Prod.ext <;> funext i <;>
    simp [rhs, hamil, rhsJet, hh, fderiv_H hg hm hr, event, delta, ax, cons]

/-! ## Toolkit in the setting Good -/

namespace Good

variable (h : Good G μ t z)
include h

lemma eventually : ∀ᶠ q : ℝ × Phase n in 𝓝 (t, z), Good G μ q.1 q.2 := /-impl-/ by
  have hd := reg_comp (reg_data h.metric.smooth h.mass)
    (radicand_reg h.metric.temporal _ _)
  have he := (event_reg t z).continuousAt
  filter_upwards [he.eventually (h.metric.eventually (by decide)),
      he.eventually (h.mass.ev (by decide)), hd.continuousAt.eventually (lt_mem_nhds h.rad)]
    with q hg hm hr
  exact ⟨hg, hm, hr⟩

lemma metricAt_one : MetricAt 1 G (event t z) := /-impl-/
  (h.metric.of_le (by decide)).metricAt

lemma reg_H : CAt 2 (uncurry (H G μ)) (t, z) := /-impl-/
  H_reg h.metric.temporal h.rad h.metric.smooth h.mass

lemma reg_rhs : CAt 1 (uncurry (rhs G μ)) (t, z) := /-impl-/
  rhs_reg h.metric.temporal h.rad h.metric.smooth h.mass

lemma reg_momentum : CAt 2 (uncurry (momentum G μ)) (t, z) := /-impl-/
  reg_comp (reg_data h.metric.smooth h.mass) (cov_reg h.metric.temporal h.rad)

lemma reg_velocity : CAt 2 (uncurry (velocity G μ)) (t, z) := /-impl-/
  reg_comp (reg_data h.metric.smooth h.mass) (vel_reg h.metric.temporal h.rad)

lemma reg_tick : CAt 2 (uncurry (tick G μ)) (t, z) := /-impl-/
  reg_comp (reg_data h.metric.smooth h.mass) (clock_reg h.metric.temporal h.rad)

lemma regular : Ode.Regular (rhs G μ) t z := /-impl-/
  Ode.regular_of_contDiffAt h.reg_rhs (by simp)

lemma tick_pos : 0 < tick G μ t z := /-impl-/
  clock_pos h.metric.temporal h.rad

lemma velocity_pos : 0 < velocity G μ t z 0 := /-impl-/
  vel_pos h.metric.temporal h.rad

lemma tick_eq : tick G μ t z = (velocity G μ t z 0)⁻¹ := /-impl-/
  clock_eq h.metric.temporal _ _

lemma mv_velocity : (G (event t z)).mv (velocity G μ t z) = momentum G μ t z := /-impl-/
  mv_vel h.metric.temporal _ _

lemma bil_velocity :
    (G (event t z)).bil (velocity G μ t z) (velocity G μ t z) = -μ (event t z) := /-impl-/
  bil_vel h.metric.temporal h.rad.le

lemma rhs_eq : rhs G μ t z = rhsJet (G (event t z)) (μ (event t z)) z.2
    (fderiv ℝ G (event t z)) (fderiv ℝ μ (event t z)) := /-impl-/ by
  exact Ray.rhs_eq (h.metric.of_le (by decide)) (h.mass.lower (by decide)) h.rad

lemma rhs_fst : (rhs G μ t z).1 = speed (G (event t z)) (μ (event t z)) z.2 := /-impl-/ by
  rw [h.rhs_eq]; rfl

lemma base : event 1 (rhs G μ t z) = tick G μ t z • velocity G μ t z := /-impl-/ by
  rw [event, h.rhs_fst]; exact cons_speed h.metric.temporal h.rad

lemma future_base (hm : 0 ≤ μ (event t z)) :
    Future (G (event t z)) dtCov (event 1 (rhs G μ t z)) := /-impl-/ by
  rw [h.base]
  exact (future_vel h.metric.temporal hm _).smul h.tick_pos.le

end Good

lemma Good.taut_rhs (h : Good G 0 t z) :
    taut z (rhs G 0 t z) = H G 0 t z := /-impl-/ by
  rw [taut, h.rhs_fst, dot_speed h.metric.temporal h.rad, Pi.zero_apply, mul_zero,
    sub_zero, H, Pi.zero_apply]

lemma Good.lightlike (h : Good G 0 t z) :
    Lightlike (G (event t z)) dtCov (event 1 (rhs G 0 t z)) := /-impl-/ by
  rw [h.base]
  exact (lightlike_vel h.metric.temporal h.snd_ne).smul h.tick_pos

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray
