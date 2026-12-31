module

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HighData.CauchyHighData -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierCoeff -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyLinearDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EvolutionDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Classical linear Cauchy problem

Consequences of the closed-space evolution at high regularity and
the bridges to classical pairs. Arbitrary finite-dimensional target,
e.g. real or complex component fields.

## Guide to the high-regularity corollaries

Beyond `Linear` see `Regularity`. Common implementation:
`HighData` (basic tools), `HighJet` (jet estimates).

* Cauchy problem here: `Bridge` identifies pair solutions over ℂ at
  high regularity with Fourier evolution. `HighData` pulls the latter
  back to pairs and then (for velocity-row forcing) to classical
  solutions. Here we also convert estimates on Fourier states to slice
  Sobolev estimates. In both directions, we handle general value spaces
  by probing the system with linear maps on the value slot (it commutes). This preserves
  tameness: one only needs to spend numerical factors on norms for the
  coordinate conversion.
* Fully classical case here: solve on arbitrary slabs, use spacetime
  upgrades in `HighData`, exhaust and glue by uniqueness from the
  energy estimate at level 1.
* `Regularity`: Sobolev upgrades and also pointwise jets, including
  jet bounds uniform even on very short slabs (using `HighJet`:
  qualitative upgrade, then quantitative control from slices plus
  the equation). Some of these results also treat quasilinear systems.
* also smooth dependence on parameters for linear
  equations, using the preceding estimates to control differences.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave

set_option autoImplicit false
open Filter Set
open scoped Topology

public section
noncomputable section

open scoped ContDiff
open scoped Accelerate FastAdditive
open MeasureTheory -- internal

open HighData -- internal

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype ι]
variable {A : LinearEq ι} {a b t₀ : ℝ} {n : ℕ}

/-! ## Cauchy problem -/

-- begin internal

/-- To prove an additive predicate of the identity on E, test maps
factoring through a single complex component. -/
private theorem onId {P : (E →L[ℝ] E) → Prop}
    (comp : ∀ (L : E →L[ℝ] ℂ) (R : ℂ →L[ℝ] E), P (R.comp L))
    (add : ∀ L L', P L → P L' → P (L + L')) :
    P (.id ℝ E) := by
  let B := Module.finBasis ℝ E
  let L i := Complex.ofRealCLM.comp (B.coord i).toContinuousLinearMap
  let R i := Complex.reCLM.smulRight (B i)
  have e : ContinuousLinearMap.id ℝ E = ∑ i, (R i).comp (L i) := by
    ext x
    rw [sum_apply]
    exact (B.sum_repr x).symm
  rw [e]
  exact Finset.sum_induction _ _ add (comp 0 0) (fun _ _ => comp ..)

-- end internal

/-- Inhomogeneous Cauchy problem, sources on both rows. -/
theorem LinearEq.Valid.pair (hab : a < b) (ht : t₀ ∈ Icc a b) (hn : 4 ≤ n)
    (h : A.Valid .raw (Icc a b) n)
    {d : YData (ι → E)} (hd : YHas n d)
    {f : ℝ → YData (ι → E)} (hf : YPath n (Icc a b) f) :
    ∃ y, YPath n (Icc a b) y ∧ A.pairEq f y (Icc a b) ∧ y t₀ = d := /-impl-/ by
  obtain ⟨_, hl⟩ := h.low
  apply onId (P := fun L => ∃ y, YPath n (Icc a b) y ∧
    A.pairEq (fun t => (f t).mapVal L) y (Icc a b) ∧ y t₀ = d.mapVal L)
  · intro L R
    have h₁ : 1 ≤ n := by omega
    have hx := (hd.mapVal L).state h₁
    have hg := ((hf.mapVal L).state h₁).intble (μ := volume) isCompact_Icc
    obtain ⟨hy, he⟩ := synth_pair hab hn hl.cont (fun t ht => (hl.bd t ht).has.per) (hf.mapVal L)
      (h.cont_run ht hx hg) (h.solves_run ht hx hg)
    refine ⟨_, hy.mapVal R, he.mapVal (hy.lower hn) R, ?_⟩
    rw [h.run_initial ht hx, (hd.mapVal L).fields_state (by omega)]
    rfl
  · rintro _ _ ⟨y, hy, he, hd⟩ ⟨y', hy', he', hd'⟩
    have h := he.add he' (hy.lower hn) (hy'.lower hn)
    exact ⟨y+y', hy.add hy', h, congrArg₂ (· + ·) hd hd'⟩

/-- High-regularity classical Cauchy problem. -/
theorem LinearEq.Valid.cauchy (hab : a < b) (ht : t₀ ∈ Icc a b) (hn : 4 ≤ n)
    (h : A.Valid .raw (Icc a b) n)
    {d : YData (ι → E)} (hd : YHas n d)
    {f : X 4 → ι → E} (hf : HPath (n-1) (Icc a b) (slice f)) :
    ∃ u, LSol n (Icc a b) A f u ∧ ydata u t₀ = d := /-impl-/ by
  obtain ⟨_, hl⟩ := h.low
  obtain ⟨y, hy, he, hyd⟩ := h.pair hab ht hn hd (kick_path hf)
  obtain ⟨u, hu, huy⟩ := lift_pair hab hn hl.cont hf hy he
  exact ⟨u, hu, (huy ht).trans hyd⟩

omit [Fintype ι] in
theorem YData.state_zero : YData.state (ι := ι) 0 = 0 := /-impl-/
  Prod.ext (funext fun _ => Torus.fc_zero) (funext fun _ => Torus.fc_zero)

/-- A classical solution realizing the Fourier propagator. -/
theorem LinearEq.Valid.homogeneous_complex (hab : a < b) (ht : t₀ ∈ Icc a b) (hn : 4 ≤ n)
    (h : A.Valid .raw (Icc a b) n)
    {x : State ι} (hx : (Y ι).Has n x) :
    ∃ u : X 4 → ι → ℂ, LSol n (Icc a b) A 0 u ∧
      ∀ t ∈ Icc a b, (ydata u t).state = A.U .raw t t₀ x := /-impl-/ by
  obtain ⟨_, hl⟩ := h.low
  exact synth_complex hab hn hl.cont (fun t ht => (hl.bd t ht).has.per) HPath.zero
    (h.cont_U ht hx) ((h.solves_U ht hx).congr_eqOn ordConnected_Icc
      (fun _ _ => rfl) (fun _ _ => YData.state_zero))

/-- Real version for real data. -/
theorem LinearEq.Valid.homogeneous_real (hab : a < b) (ht : t₀ ∈ Icc a b) (hn : 4 ≤ n)
    (h : A.Valid .raw (Icc a b) n)
    {x : State ι} (hx : (Y ι).Has n x) (hr : (Y ι).bar x = x) :
    ∃ u : X 4 → ι → ℝ, LSol n (Icc a b) A 0 u ∧
      ∀ t ∈ Icc a b, (ydata u t).realState = A.U .raw t t₀ x := /-impl-/ by
  obtain ⟨_, hl⟩ := h.low
  refine synth_real hab hn hl.cont (fun t ht => (hl.bd t ht).has.per) HPath.zero
    (h.cont_U ht hx) ?_ (fun t ht' => ?_)
  · exact (h.solves_U ht hx).congr_eqOn ordConnected_Icc
      (fun _ _ => rfl) (fun _ _ => YData.state_zero)
  · rw [h.bar_U ht' ht hx, hr]

/-! ## Energy estimate -/

-- Here gcongr on products is mostly for reals; avoid trying MulLeftMono ℝ etc.

attribute [local gcongr high + 1] mul_le_mul mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right

-- begin internal

omit [FiniteDimensional ℝ E] in
private theorem solves_component (hab : a < b) {M} (hl : A.Low (Icc a b) M)
    {u f : X 4 → ι → E} (hu : LSol n (Icc a b) A f u) (L : E →L[ℝ] ℂ) :
    A.Solves .raw (Icc a b) (fun t => ((ydata u t).mapVal L).state)
      (fun t => ((kick f t).mapVal L).state) := by
  let T := valMap ι L
  have hs := LinearEq.solves_of_classical hab hl.cont (fun t ht => (hl.bd t ht).has.per)
    (f := fun z => T (f z)) (fun z hz => (hu.smooth z hz).clm T)
    (fun t ht x k => congrArg T ((hu.path.has t ht).1.per x k))
    (fun z hz => by
      have he : (A z).acc (fun x => T (u x)) z = T ((A z).acc u z) :=
        Coeff.acc_clm _ L (hu.smooth _ hz)
      rw [pds_clm T [0, 0] (hu.smooth z hz), hu.eqn z hz, map_add, he])
  refine hs.congr_eqOn ordConnected_Icc (fun t ht => ?_) (fun t _ => ?_)
  · dsimp only
    rw [ydata_map T (fun x => (hu.smooth (X.cons t x) ht).diff (by decide))]
    rfl
  · have e : (kick f t).mapVal L = (0, slice (fun z => T (f z)) t) :=
      Prod.ext (funext fun _ => map_zero T) rfl
    rw [e]
    rfl

variable (ι E) in
private theorem recover (n : ℕ) :
    ∃ C, ∀ {d : YData (ι → E)}, YHas n d → ∀ Z,
      (∀ L : E →L[ℝ] ℂ, ynorm n (d.mapVal L) ≤ ‖L‖ * Z) →
      ynorm n d ≤ C * Z := by
  apply onId (P := fun T => ∃ C, ∀ {d : YData (ι → E)}, YHas n d → ∀ Z,
    (∀ L : E →L[ℝ] ℂ, ynorm n (d.mapVal L) ≤ ‖L‖ * Z) → ynorm n (d.mapVal T) ≤ C * Z)
  · intro L R
    refine ⟨‖R‖ * ‖L‖, fun hd Z h => ?_⟩
    rw [mul_assoc]
    exact ((hd.mapVal L).ynorm_mapVal R).trans (by gcongr; exact h L)
  · rintro T T' ⟨C, hC⟩ ⟨C', hC'⟩
    refine ⟨C+C', fun hd Z h => ?_⟩
    rw [add_mul]
    exact ((hd.mapVal T).ynorm_add_le (hd.mapVal T')).trans
      (add_le_add (hC hd Z h) (hC' hd Z h))

/-- Absorb conversion factors into the low constant; from distance to slab width.
Here H, L are total high and low inputs (data plus source). -/
private theorem inflate {R K C m w D H L N : ℝ}
    (hc : 0 ≤ C) (hm : 0 ≤ m) (hw : 0 ≤ w) (hd : w ≤ D)
    (hH : 0 ≤ H) (hL : 0 ≤ L) (hn : 0 ≤ N) :
    let C' := max C (R*K*K*C)
    R * (K*K * (C*m) * Real.exp (C*m*w) * (H + w*N*L)) ≤
      C'*m * Real.exp (C'*m*D) * (H + D*N*L) := by
  intro C'
  have hc' : C ≤ C' := le_max_left ..
  calc
    _ = (R*K*K*C)*m * Real.exp (C*m*w) * (H + w*N*L) := by ac_rfl
    _ ≤ _ := by gcongr; exact le_max_right ..

-- end internal

variable (E ι) in
/-- Tame linear energy estimate in physical variables. A single exponent
on the low coefficient bound works for a hierarchy of levels. -/
theorem linear_energy :
    ∀ n : ℕ, 1 ≤ n →
    ∃ C > 0,
    ∀ {a b M N t₀ : ℝ} (_ : a < b) (_ : t₀ ∈ Icc a b)
      {A : LinearEq ι} (_ : A.Bounds .raw (Icc a b) n M N)
      {u f : X 4 → ι → E}
      (_ : LSol n (Icc a b) A f u) (_ : HPath (n-1) (Icc a b) (slice f))
      {F G : ℝ}
      (_ : ∀ t ∈ Icc a b, Torus.hnorm ↑(n-1 : ℕ) (slice f t) ≤ F)
      (_ : ∀ t ∈ Icc a b, Torus.hnorm ↑(min 5 n - 1 : ℕ) (slice f t) ≤ G),
    ∀ t ∈ Icc a b,
      ynorm n (ydata u t) ≤
        C * M^100 * Real.exp (C * M^100 * (b-a)) *
          (ynorm n (ydata u t₀) + (b-a)*F +
            (b-a)*N*(ynorm (min 5 n) (ydata u t₀) + (b-a)*G)) := /-impl-/ by
  intro n hn
  obtain ⟨C, hC, hrun⟩ := LinearEq.bd_run_raw ι n
  obtain ⟨K, hk, hK⟩ := ynorm_comparison ι
  obtain ⟨R, hR⟩ := recover E ι n
  have hc := zero_lt_one.trans_le hC
  refine ⟨max C (R*K*K*C), lt_max_of_lt_left hc, ?_⟩
  intro a b M N s hab hs A ha u f hu hf F G hF hG t ht
  let D := b-a
  let X := ynorm n (ydata u s)
  let V := ynorm (min 5 n) (ydata u s)
  have hd : 0 < D := sub_pos.mpr hab
  have hF0 := (Torus.hnorm_nonneg ..).trans (hF s hs)
  have hG0 := (Torus.hnorm_nonneg ..).trans (hG s hs)
  have dist : |t-s| ≤ D :=
    abs_sub_le_iff.mpr ⟨sub_le_sub ht.2 hs.1, sub_le_sub hs.2 ht.1⟩
  -- Reduce to component estimates with the constants and duration of the
  -- Fourier estimate. K for state comparison at input and output; R to
  -- recover the vector from its projections.
  refine (hR (hu.path.has t ht) _ ?_).trans (inflate (D := D)
    (H := X + D*F) (L := V + D*G) (K := K) hc.le (by positivity)
    (abs_nonneg _) dist
    (add_nonneg (ynorm_nonneg ..) (mul_nonneg hd.le hF0))
    (add_nonneg (ynorm_nonneg ..) (mul_nonneg hd.le hG0))
    ha.nonneg)
  intro L
  let B := K * ‖L‖
  have hB : 0 ≤ B := by unfold B; positivity
  -- Data costs B via the state comparison; source costs the same
  -- times slab duration in mass. We need both at levels n and min 5 n.
  have proj {m : ℕ} (hm : 1 ≤ m) {y : YData (ι → E)} (hy : YHas m y) :
      (Y ι).Bd m (y.mapVal L).state (B * ynorm m y) := by
    unfold B; rw [mul_assoc]
    exact ((hy.mapVal L).state hm).bd.mono (((hK m hm (hy.mapVal L)).1).trans
      (mul_le_mul_of_nonneg_left (hy.ynorm_mapVal _) hk.le))
  let g := fun r => ((kick f r).mapVal L).state
  have mass {m : ℕ} (hm : 1 ≤ m) (hm' : m ≤ n) {F}
      (h : ∀ r ∈ Icc a b, Torus.hnorm ↑(m-1 : ℕ) (slice f r) ≤ F) :
      (Y ι).Mass m g (volume.restrict (uIcc s t)) (D * (B * F)) := by
    have hp := (kick_path hf).lower hm'
    apply HScale.Mass.subset (d := uIcc a b) _ (by
      rw [uIcc_of_le hab.le]; exact uIcc_subset_Icc hs ht)
    rw [show D = |b-a| from (abs_of_pos hd).symm]
    apply HScale.Mble.mass_const
    · rw [uIcc_of_le hab.le]
      exact ((hp.mapVal L).state hm).mble measurableSet_Icc
    rw [uIcc_of_le hab.le]
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    refine (proj hm (hp.has r hr)).norm_le.trans (mul_le_mul_of_nonneg_left ?_ hB)
    simpa only [ynorm, kick, Torus.hnorm_zero, max_eq_right (Torus.hnorm_nonneg _ _)] using h r hr
  -- Apply evolution and its estimate.
  have hdum := ha.valid.duhamel ((hu.path.mapVal L).state hn)
    (solves_component hab ha.low hu L)
    (((kick_path hf).mapVal L).state hn |>.intble isCompact_Icc) hs ht
  have hn' : 1 ≤ min 5 n := by omega
  have low : min 5 (n : ℝ) = ↑(min 5 n) := by norm_cast
  have hs' := hu.path.has s hs
  have hi := proj hn' (hs'.lower (min_le_right ..))
  have hm' := mass hn' (min_le_right ..) hG
  rw [← low] at hi hm'
  have est := (hrun ha ht hs (proj hn hs') hi (mass hn le_rfl hF) hm').norm_le
  rw [← hdum] at est
  refine (hK n hn ((hu.path.has t ht).mapVal L)).2.trans
    ((mul_le_mul_of_nonneg_left est hk.le).trans ?_)
  exact le_of_eq (by unfold B X V; ring)

-- begin internal

private theorem flatten {J N D x y F : ℝ} (hj : 0 ≤ J) (hN : 0 ≤ N) (hd : 0 ≤ D)
    (hx : 0 ≤ x) (hy : y ≤ x) (hF : 0 ≤ F) :
    J * Real.exp (J*D) * (x + D*F + D*N*(y+D*F)) ≤
      (J+N+1) * Real.exp ((J+N+1)*D) * (x+F) := by
  have h₁ : x + D*F ≤ Real.exp D * (x+F) := by
    rw [mul_add]
    exact add_le_add (le_mul_of_one_le_left hx (Real.one_le_exp hd))
      (by gcongr; linarith only [Real.add_one_le_exp D])
  have h₂ : x + D*F + D*N*(y+D*F) ≤ Real.exp (N*D) * Real.exp D * (x+F) := by
    calc
      _ ≤ x + D*F + D*N*(x+D*F) := by gcongr
      _ = (N*D+1) * (x+D*F) := by ring
      _ ≤ _ := by rw [mul_assoc]; gcongr; exact Real.add_one_le_exp _
  calc
    _ ≤ J * Real.exp (J*D) * (Real.exp (N*D) * Real.exp D * (x+F)) := by gcongr
    _ = J * Real.exp ((J+N+1) * D) * (x+F) := by
      rw [add_mul, add_mul, one_mul, Real.exp_add, Real.exp_add]; ac_rfl
    _ ≤ _ := by gcongr; linarith only [hN]

-- end internal

variable (E ι) in
/-- Less explicit estimate, still uniform in slab width given coefficient bounds. -/
theorem linear_energy_coarse (n : ℕ) (hn : 1 ≤ n) (M N : ℝ) :
    ∃ C > 0,
    ∀ {a b t₀ : ℝ} (_ : a < b) (_ : t₀ ∈ Icc a b)
      {A : LinearEq ι} (_ : A.Bounds .raw (Icc a b) n M N)
      {u f : X 4 → ι → E}
      (_ : LSol n (Icc a b) A f u) (_ : HPath (n-1) (Icc a b) (slice f))
      {F : ℝ}
      (_ : ∀ t ∈ Icc a b, Torus.hnorm ↑(n-1 : ℕ) (slice f t) ≤ F),
    ∀ t ∈ Icc a b, ynorm n (ydata u t) ≤
      C * Real.exp (C * (b-a)) * (ynorm n (ydata u t₀) + F) := /-impl-/ by
  obtain ⟨C, hc, hC⟩ := linear_energy E ι n hn
  let J := C * M^100
  have hj : 0 ≤ J := by unfold J; positivity
  refine ⟨J + max N 0 + 1, by positivity, ?_⟩
  intro a b s hab hs A ha u f hu hf F hF t ht
  have hN := ha.nonneg
  rw [max_eq_left hN]
  have hG t ht : Torus.hnorm ↑(min 5 n - 1 : ℕ) (slice f t) ≤ F :=
    ((hf.has t ht).bd.lower (Nat.cast_le.mpr
      (Nat.sub_le_sub_right (min_le_right 5 n) 1))).le.trans (hF t ht)
  exact (hC hab hs ha hu hf hF hG t ht).trans (flatten hj hN (sub_nonneg.mpr hab.le)
    (ynorm_nonneg ..)
    ((hu.path.has s hs).ynorm_lower (min_le_right ..))
    ((Torus.hnorm_nonneg ..).trans (hF s hs)))

theorem LinearEq.valid_nat (hab : a < b) (n : ℕ)
    (ha : COn ↑(max 5 n) A (slab (Icc a b)))
    (hp : ∀ t ∈ Icc a b, Torus.Per (slice A t))
    (hg : ∀ x ∈ slab (Icc a b), (A x).p.Good) :
    A.Valid .raw (Icc a b) n := /-impl-/
  LinearEq.valid_of_COn ordConnected_Icc isCompact_Icc
    ⟨a, ⟨le_rfl, hab.le⟩, b, ⟨hab.le, le_rfl⟩, hab.ne⟩
    (le_max_left ..) ha hp hg (by linarith only)
    ((sub_le_self _ zero_le_one).trans (Nat.cast_le.mpr (le_max_right ..)))

variable (E) in
/-- Two solutions with the same source: bound the difference from data. -/
theorem LinearEq.Valid.difference (hab : a < b) (hn : 1 ≤ n)
    (ha : A.Valid .raw (Icc a b) n) :
    ∃ C > 0, ∀ {f u v : X 4 → ι → E},
      LSol n (Icc a b) A f u → LSol n (Icc a b) A f v →
      ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
        ynorm n (ydata u t - ydata v t) ≤ C * ynorm n (ydata u s - ydata v s) := /-impl-/ by
  obtain ⟨M, N, h⟩ := ha
  obtain ⟨C, hc, hC⟩ := linear_energy_coarse E ι n hn M N
  refine ⟨_, mul_pos hc (Real.exp_pos (C * (b-a))), ?_⟩
  intro f u v hu hv s hs t ht
  have e t (h : t ∈ Icc a b) : ydata (u-v) t = ydata u t - ydata v t :=
    Prod.ext rfl (funext fun x => pd_sub 0
      ((hu.smooth (X.cons t x) h).diff (by decide)) ((hv.smooth (X.cons t x) h).diff (by decide)))
  have hd : LSol n (Icc a b) A 0 (u-v) := by
    refine ⟨fun z hz => (hu.smooth z hz).sub (hv.smooth z hz), ?_,
      (hu.path.sub hv.path).congr (fun _ h => e _ h)⟩
    intro z hz
    rw [Coeff.acc_sub _ (hu.smooth z hz) (hv.smooth z hz)]
    exact (pds_sub [0, 0] (hu.smooth z hz) (hv.smooth z hz)).trans (by
      rw [hu.eqn z hz, hv.eqn z hz, add_sub_add_right_eq_sub, Pi.zero_apply, add_zero])
  have hb := hC hab hs h hd HPath.zero (fun _ _ => (Torus.hnorm_zero _).le) t ht
  simpa only [add_zero, e _ ht, e _ hs] using hb

/-! ## Smooth coefficients -/

-- begin internal

private theorem uniqueness (hab : a < b) (ht : t₀ ∈ Icc a b)
    (ha : A.Valid .raw (Icc a b) ↑(1 : ℕ))
    {f u v : X 4 → ι → E} (hu : LSol 1 (Icc a b) A f u) (hv : LSol 1 (Icc a b) A f v)
    (he : ydata u t₀ = ydata v t₀) :
    EqOn (ydata u) (ydata v) (Icc a b) := by
  obtain ⟨_, _, h⟩ := ha.difference E hab le_rfl
  intro t ht'
  have hb := h hu hv _ ht _ ht'
  rw [he, sub_self, ynorm_zero, mul_zero] at hb
  apply sub_eq_zero.mp
  exact ((hu.path.has t ht').sub (hv.path.has t ht')).ynorm_eq_zero.mp
    (hb.antisymm (ynorm_nonneg ..))

omit [FiniteDimensional ℝ E] in
private theorem restrict {I J : Set ℝ} (hs : I ⊆ J)
    {u f : X 4 → ι → E} (hu : LSol n J A f u) (hn : 1 ≤ n) : LSol 1 I A f u :=
  ⟨fun z hz => hu.smooth z (hs hz), fun z hz => hu.eqn z (hs hz), (hu.path.mono hs).lower hn⟩

-- end internal

/-- Global existence; also works for infinite smoothness. -/
theorem LinearEq.exists_classical_global {k : ℕ∞} (hk : 3 ≤ k)
    (ha : COn (k+3) A univ) (hp : ∀ t, Torus.Per (slice A t))
    (hg : ∀ x, (A x).p.Good)
    {f : X 4 → ι → E} (hf : COn (k+3) f univ) (hfp : ∀ t, Torus.Per (slice f t))
    {d v : X 3 → ι → E} (hd : COn (k+3) d univ) (hv : COn (k+3) v univ)
    (hdp : Torus.Per d) (hvp : Torus.Per v)
    (s : ℝ) :
    ∃ u : X 4 → ι → E, COn k u univ ∧ (∀ t, Torus.Per (slice u t)) ∧
      (∀ x, pds [0, 0] u x = (A x).acc u x + f x) ∧
      slice u s = d ∧ slice (pd 0 u) s = v := /-impl-/ by
  -- Exhaust spacetime with slabs; uniqueness at the first energy level
  -- makes all solutions (on any of these slabs, at any higher regularity)
  -- compatible.
  let R (t : ℝ) := |t-s|+1
  let I t := Icc (s - R t) (s + R t)
  have rp t : 0 < R t := by unfold R; positivity
  have lr t : s - R t < s + R t := by linarith only [rp t]
  have hs t : s ∈ I t := ⟨sub_le_self _ (rp t).le, le_add_of_nonneg_right (rp t).le⟩
  have cover t : I t ∈ 𝓝 t :=
    Icc_mem_nhds (by unfold R; linarith only [neg_abs_le (t-s)])
      (by unfold R; linarith only [le_abs_self (t-s)])
  have ht t : t ∈ I t := mem_of_mem_nhds (cover t)
  have mono : Monotone ((↑) : ℕ → ℕ∞) := fun _ _ => Nat.cast_le.mpr
  have hk' : 6 ≤ k+3 := show (3 : ℕ∞)+3 ≤ _ from add_le_add_left hk _
  have ac t {m} (i : m ≤ k+3) : COn m A (slab (I t)) :=
    fun _ _ => ha.lower i _ trivial
  have val t (m : ℕ) (i : m ≤ k+3) : A.Valid .raw (I t) m :=
    LinearEq.valid_nat (lr t) m (ac t (by
      rw [mono.map_sup]; exact max_le ((by decide : ((5 : ℕ) : ℕ∞) ≤ 6).trans hk') i))
      (fun t _ => hp t) (fun x _ => hg x)
  have step t (n : {n : ℕ // n ≤ k}) :
      ∃ u, LSol 1 (I t) A f u ∧ ydata u s = (d, v) ∧ COn ↑n.val u (slab (I t)) := by
    let m := max n.val 3 + 3
    have i : m ≤ k+3 := by
      simp only [m, Nat.cast_add, mono.map_sup, Nat.cast_ofNat]
      exact add_le_add_left (max_le n.prop hk) _
    have j : ↑(m-1 : ℕ) ≤ k+3 := (Nat.cast_le.mpr (Nat.sub_le m 1)).trans i
    have fc : COn ↑(m-1 : ℕ) f (slab (I t)) := fun _ _ => hf.lower j _ trivial
    have init : YHas m (d, v) :=
      ⟨Torus.has_nat_iff_hAt.mpr ⟨hdp, fun x => (hd.lower i x trivial).hAt⟩,
       Torus.has_nat_iff_hAt.mpr ⟨hvp, fun x => (hv.lower j x trivial).hAt⟩⟩
    obtain ⟨w, hw, he⟩ := (val t m i).cauchy (lr t) (hs t) (by omega) init
      (hPath_slice fc (fun t _ => hfp t))
    obtain ⟨u, hu, he', hc⟩ := upgradeL (lr t) (by omega) hw (ac t j) fc
    refine ⟨u, restrict Subset.rfl hu (by omega), (he' (hs t)).trans he, hc.lower ?_⟩
    exact_mod_cast show n.val ≤ m-3 by omega
  choose u h d₀ c using step
  have compat (t r) m n (hl : R t ≤ R r) : EqOn (ydata (u t m)) (ydata (u r n)) (I t) :=
    uniqueness (lr t) (hs t) (val t 1 (le_trans (by decide) hk'))
      (h t m) (restrict (Icc_subset_Icc (by gcongr) (by gcongr)) (h r n) le_rfl)
      ((d₀ t m).trans (d₀ r n).symm)
  let n₀ : {n : ℕ // n ≤ k} := ⟨3, hk⟩
  let w := fun z : X 4 => u (z 0) n₀ z
  have germ z n : w =ᶠ[𝓝 z] u (z 0) n := by
    have eq : EqOn w (u (z 0) n) (slab (I (z 0))) := by
      apply slab_cons
      intro t htz x
      have e : ydata (u t n₀) t = ydata (u (z 0) n) t := by
        rcases le_total (R t) (R (z 0)) with l | l
        · exact compat _ _ _ _ l (ht t)
        · exact (compat _ _ _ _ l htz).symm
      exact congrFun (congrArg Prod.fst e) x
    exact eq.eventuallyEq_of_mem ((continuous_apply _).continuousAt.preimage_mem_nhds (cover _))
  refine ⟨w, ?_, fun t => ((h t n₀).path.has t (ht t)).1.per,
    fun z => ?_, congrArg Prod.fst (d₀ s n₀), ?_⟩
  · intro z _
    have al (n : ℕ) (hn : n ≤ k) : CAt n w z :=
      (c _ ⟨n, hn⟩ z (ht _)).congr (germ z ⟨n, hn⟩)
    -- Reduce to finite orders
    revert al; generalize k = j; cases j
    · exact fun a => contDiffAt_infty.mpr fun n => a n le_top
    · exact fun a => a _ le_rfl
  · rw [pds_congr _ (germ z n₀), Coeff.acc_congr _ (germ z n₀), (h _ _).eqn z (ht _)]
  · exact funext fun x => (pd_congr _ (germ (X.cons s x) n₀)).trans
      (congrFun (congrArg Prod.snd (d₀ s n₀)) x)

/-- Global smooth existence. -/
theorem LinearEq.exists_smooth_global (ha : ContDiff ℝ ∞ A) (hp : ∀ t, Torus.Per (slice A t))
    (hg : ∀ x, (A x).p.Good)
    {f : X 4 → ι → E} (hf : ContDiff ℝ ∞ f) (hfp : ∀ t, Torus.Per (slice f t))
    {d v : X 3 → ι → E} (hd : ContDiff ℝ ∞ d) (hv : ContDiff ℝ ∞ v)
    (hdp : Torus.Per d) (hvp : Torus.Per v)
    (s : ℝ) :
    ∃ u : X 4 → ι → E, ContDiff ℝ ∞ u ∧ (∀ t, Torus.Per (slice u t)) ∧
      (∀ x, pds [0, 0] u x = (A x).acc u x + f x) ∧
      slice u s = d ∧ slice (pd 0 u) s = v := /-impl-/ by
  obtain ⟨u, h, h'⟩ := LinearEq.exists_classical_global le_top (fun _ _ => ha.contDiffAt)
    hp hg (fun _ _ => hf.contDiffAt) hfp (fun _ _ => hd.contDiffAt)
    (fun _ _ => hv.contDiffAt) hdp hvp s
  exact ⟨u, contDiff_iff_contDiffAt.mpr fun x => h x trivial, h'⟩

variable (E)

/-- Estimate on already-classical solutions for sufficiently smooth
coefficients. No explicit costs. -/
theorem LinearEq.classical_energy (A : LinearEq ι)
    (hab : a < b) (hn : 1 ≤ n)
    (ha : COn ↑(max 5 n) A (slab (Icc a b)))
    (hp : ∀ t ∈ Icc a b, Torus.Per (slice A t))
    (hg : ∀ x ∈ slab (Icc a b), (A x).p.Good) :
    ∃ C > 0, ∀ {u f : X 4 → ι → E}
      (_ : COn (n+1) u (slab (Icc a b)))
      (_ : ∀ t ∈ Icc a b, Torus.Per (slice u t))
      (_ : ∀ x ∈ slab (Icc a b), pds [0, 0] u x = (A x).acc u x + f x)
      {F : ℝ} (_ : ∀ t ∈ Icc a b, Torus.hnorm ↑(n-1 : ℕ) (slice f t) ≤ F),
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      ynorm n (ydata u t) ≤ C * (ynorm n (ydata u s) + F) := /-impl-/ by
  obtain ⟨M, N, h⟩ := LinearEq.valid_nat hab n ha hp hg
  obtain ⟨C, hc, hC⟩ := linear_energy_coarse E ι n hn M N
  refine ⟨_, mul_pos hc (Real.exp_pos (C * (b-a))), ?_⟩
  intro u f hu up he F hF s hs
  have two := hu.lower (show 2 ≤ (n : ℕ∞)+1 by exact_mod_cast show 2 ≤ n+1 by omega)
  refine hC hab hs h ⟨two, he, yPath_ydata hab hn (hu.lower le_self_add) up⟩ ?_ hF
  -- No regularity assumptions on f outside the slab:
  -- get its HPath by using the equation on the slab.
  let g z := pds [0, 0] u z - (A z).acc u z
  have gc : COn ↑(n-1 : ℕ) g (slab (Icc a b)) := by
    have hi : (↑(n-1 : ℕ) : ℕ∞) + 2 ≤ n+1 := by exact_mod_cast show n-1+2 ≤ n+1 by omega
    intro z hz
    exact ((hu z hz).pds _ hi).sub
      (((ha z hz).lower (by exact_mod_cast show n-1 ≤ max 5 n by omega)).acc ((hu z hz).lower hi))
  refine (hPath_slice gc (fun t ht => ?_)).congr (fun t ht => funext fun x =>
    (eq_sub_of_add_eq' (he (X.cons t x) ht).symm))
  have per w hw := FIR.SPer.pds up hab two w hw t ht
  exact fun x k => congrArg₂ (· - ·) (per _ le_rfl x k)
    (per_acc (hp t ht) (fun w hw => per w (by exact_mod_cast hw)) x k)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave
