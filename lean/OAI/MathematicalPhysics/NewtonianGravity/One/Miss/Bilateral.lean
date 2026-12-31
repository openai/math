module

public import OAI.MathematicalPhysics.NewtonianGravity.One.Miss.Both
public import OAI.MathematicalPhysics.NewtonianGravity.One.Volume.Defs
import OAI.MathematicalPhysics.NewtonianGravity.One.Volume.Quota
import OAI.MathematicalPhysics.NewtonianGravity.One.Miss.Readout
import OAI.MathematicalPhysics.NewtonianGravity.Orthogonal
import OAI.MathematicalPhysics.NewtonianGravity.NC.CommonCore
import OAI.MathematicalPhysics.NewtonianGravity.Mass.Symmetry
import OAI.MathematicalPhysics.NewtonianGravity.FlowBasic
import OAI.MathematicalPhysics.NewtonianGravity.Transfer
import OAI.MathematicalPhysics.NewtonianGravity.Mass.Dynamics
import OAI.MathematicalPhysics.NewtonianGravity.LevelInvariance

/-!
# Programming bilateral signals (Papers I §ZD, IV §§3–5)

We use the positive-volume construction at a geometric schedule with
reciprocal exponent 8/23, so that total time to any miss is short. Thus
a signal at a step gives the needed tail estimates from just after launch.
Sweeping by a small fraction of a central flight, we get all readings
on half of that sweep. First we read only two directions (for positions,
displacement suffices; for velocities we use the analytic sublevel argument).
Then we charge volume using the quota theorem, and transfer by symmetries.
-/

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Miss
open Set Filter MeasureTheory
open scoped RealInnerProductSpace ENNReal Topology

variable {d : ℕ}

/-!
## Launch regions and symmetries

The bounds defining the compact launch region give joint regularity. The
region is invariant under rotations and time reversal. These symmetries
also transport signals to the coordinates and times requested (Paper IV,
§§3–5 application of Paper I §ZD). To do this at prescribed angular
momentum, we first choose the seed angular momentum along a fixed test
axis (in space), leaving an azimuthal rotation free. We perform this
rotation on the whole solution after getting a pair of good test directions;
a finite menu suffices and will cost only a fixed volume factor.
-/

section Launch
variable {ι : Type} [Fintype ι] {m : Mass ι}

variable {n : ℕ}

omit [Fintype ι] in
lemma separated {x : Phase ι d}
    (h : ∀ i j, i ≠ j → (budget n)⁻¹ ≤ ‖x.1 i - x.1 j‖) :
    x ∈ ordinary :=
  fun i j eq => by
    by_contra ne
    exact (sub_ne_zero.mp (norm_pos_iff.mp
      ((inv_pos.mpr (budget_pos n)).trans_le (h i j ne)))) eq

theorem isCompact_launch (m : Mass ι) (d n : ℕ) : IsCompact (launch m d n) := by
  refine (isCompact_closedBall (0 : Phase ι d) (budget n)).of_isClosed_subset
    (isClosed_of_closure_subset ?_) (fun x hx => ?_)
  · intro x hx
    have use_closed (p : Phase ι d → Prop) (hc : IsClosed {y | p y})
        (h : ∀ y ∈ launch m d n, p y) : p x :=
      closure_minimal (fun {y} => h y) hc hx
    have delta (i j : ι) : Continuous (fun q : Config ι d => q i - q j) :=
      (continuous_apply i).sub (continuous_apply j)
    have sep (i j) (hne : i ≠ j) : (budget n)⁻¹ ≤ ‖x.1 i - x.1 j‖ :=
      use_closed _ (isClosed_le continuous_const ((delta i j).comp continuous_fst).norm)
        (fun _ hy => hy.2.2.1 i j hne)
    refine ⟨use_closed _ (isClosed_eq m.com.continuous continuous_const) (fun _ hy => hy.1),
      use_closed _ (isClosed_le continuous_norm continuous_const) (fun _ hy => hy.2.1),
      sep, ?_, ?_⟩
    · have hx' := separated sep
      have := mem_closure_iff_nhdsWithin_neBot.mp hx
      have cont := ((m.contDiffAt_U (n := 0) hx').continuousAt.comp continuousAt_fst).add
        (continuousAt_const (y := (2 : ℝ)) |>.mul (m.contDiffAt_H (n := 0) hx').continuousAt)
      exact ge_of_tendsto (cont.continuousWithinAt (s := launch m d n))
        (mem_of_superset self_mem_nhdsWithin (fun y hy => hy.2.2.2.1))
    · refine use_closed _ ?_ (fun _ hy => hy.2.2.2.2)
      simp only [ofPred_exists]
      exact isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun j =>
        isClosed_le continuous_const
          ((wedge.continuous.comp ((delta i j).comp continuous_fst)).clm_apply
            ((delta i j).comp continuous_snd)).norm
  · rw [Metric.mem_closedBall, dist_zero_right]
    exact hx.2.1

theorem launch_subset [Nontrivial ι] (hm : m.Pos) (hd : d = 2 ∨ d = 3) (n : ℕ) :
    launch m d n ⊆ m.goodCenter d := by
  rintro x ⟨hcom, _, sep, virial, i, j, wedge⟩
  have pos := inv_pos.mpr (budget_pos n)
  exact hm.goodCenter_of_pair hd (separated sep) hcom
    ((add_comm ..).trans_ne (pos.trans_le virial).ne')
    (norm_pos_iff.mp (pos.trans_le wedge))

lemma norm_reverse (x : Phase ι d) : ‖reversePhase x‖ = ‖x‖ := by
  rw [Prod.norm_def, reversePhase_fst, reversePhase_snd, norm_neg]
  rfl

lemma launch_reverse : MapsTo reversePhase (launch m d n) (launch m d n) := by
  rintro x ⟨hcom, hn, hs, hv, a, b, hw⟩
  refine ⟨?_, (norm_reverse x).trans_le hn, hs, ?_, a, b, ?_⟩
  · rw [m.com_reversePhase, hcom, Prod.snd_zero, neg_zero]
    rfl
  · rw [m.H_reversePhase]
    exact hv
  · rw [reversePhase_snd, Pi.neg_apply, Pi.neg_apply,
      neg_sub_neg, ← neg_sub (x.2 a), map_neg, norm_neg]
    exact hw

lemma launch_rotate {R : V d →L[ℝ] V d} (h : IsOrth R) :
    MapsTo (rotatePhase R) (launch m d n) (launch m d n) := by
  rintro x ⟨hcom, hn, hs, hv, a, b, hw⟩
  have gap (q : Config ι d) (i j) :
      rotateConfig R q i - rotateConfig R q j = R (q i - q j) := (R.map_sub ..).symm
  refine ⟨?_, (norm_rotatePhase h x).trans_le hn, ?_, ?_, a, b, ?_⟩
  · rw [m.com_rotatePhase, hcom, Prod.fst_zero, Prod.snd_zero, map_zero]
    rfl
  · intro i j ne
    rw [rotatePhase_fst, gap, h]
    exact hs i j ne
  · rw [m.H_rotatePhase h, rotatePhase_fst, m.U_rotateConfig h]
    exact hv
  · rw [rotatePhase_fst, rotatePhase_snd, gap, gap, ← wedgeMap_wedge, h.norm_wedgeMap]
    exact hw

end Launch
open Volume

variable {ι : Type} [Fintype ι] {m : Mass ι} {r : ℕ}

def scales (b : ℚ) (s : Side) (n k l : ℕ) (a : Side) :=
  speed b n (if a = s then k else l)

def burst (m : Mass ι) (b : ℚ) (s : Side) (δ : ℝ)
    (T : ℕ → Fin r → ℝ) (U : ℕ → Fin r → V d)
    (C : ℝ) (n l : ℕ) (S : Finset ℕ) : Set (Phase ι d) :=
  launch m d n ∩ ⋃ k ∈ S, quick m δ (T k) (U k) C (scales b s n k l)

/-- To generate the desired event we can assume the quota side is future: if
it is past, run a solution backwards with negated angular momentum. -/
lemma orient (m : Mass ι) (b : ℚ) (s : Side) (δ : ℝ)
    (T : ℕ → Fin r → ℝ) (U : ℕ → Fin r → V d)
    (C : ℝ) (n l : ℕ) (S : Finset ℕ) (E : ℝ) (J : Biv d) :
    ∃ J₁, ‖J₁‖ = ‖J‖ ∧
      m.vol (.joint E J₁) (burst m b .future δ T U C n l S) ≤
      m.vol (.joint E J) (burst m b s δ T U C n l S) := by
  cases s
  case future => exact ⟨J, rfl, le_rfl⟩
  refine ⟨-J, norm_neg _, ?_⟩
  have rev := m.transform_reverse (.joint E (-J))
  change LevelTransform _ _ _ (.joint E (- -J)) _ _ at rev
  rw [neg_neg] at rev
  rw [← rev.vol_image_one]
  apply measure_mono
  rintro _ ⟨x, ⟨hx, h⟩, rfl⟩
  obtain ⟨k, hk, hx', hn, vel, q⟩ := mem_iUnion₂.mp h
  have eq (a : Side) : scales b .future n k l a.flip = scales b .past n k l a := by
    cases a <;> rfl
  refine ⟨launch_reverse hx, mem_iUnion₂.mpr ⟨k, hk, ?_, ?_, ?_, ?_⟩⟩
  · exact eq_univ_of_forall fun _ => m.times_reversePhase.mpr (hx'.symm ▸ mem_univ _)
  · exact fun a => (m.normal_reversePhase ..).mpr (hn _)
  · intro a t ht
    rw [m.flow_reversePhase, reversePhase_snd, norm_neg, ←eq a, ← a.time_flip]
    exact vel _ _ ht
  intro a j
  specialize q a.flip j
  rw [eq, a.time_flip] at q
  simpa only [m.flow_reversePhase, norm_reverse, reversePhase_fst, reversePhase_snd,
    Pi.neg_apply, inner_neg_right, abs_neg] using q

/-- Return from a delayed signal to one at launch. -/
lemma earlier {x : Phase ι d} (hx : (m.vf d).times x = univ)
    {s : Side} {v T W τ C : ℝ} (hv : 0 < v) (hτ : 0 ≤ τ) (hW : C * T + τ ≤ C * W)
    (sig : Signal m s C T v ((m.vf d).flow (s.time τ) x)) :
    Signal m s C W v x := by
  have mem (t) : t ∈ (m.vf d).times x := hx.symm ▸ mem_univ _
  obtain ⟨a, ha, pa, tail⟩ := sig.tail
  refine ⟨(Mass.normal_flow (mem _)).mp sig.normal, a + τ,
    ⟨add_nonneg ha.1 hτ, (add_le_add ha.2 le_rfl).trans hW⟩, ?_, ?_⟩
  · rw [← (m.vf d).flow_add (mem _) (mem _), ← mul_assoc] at pa
    rw [s.time_add, ← mul_assoc]
    exact pa.trans (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right hτ).trans hW) hv.le)
  · intro b hb
    have H := tail (b - τ) (le_sub_iff_add_le.mpr hb)
    rw [← (m.vf d).flow_add (mem _) (mem _), ← s.time_add, sub_add_cancel] at H
    refine ⟨H.1, fun c hc => ?_⟩
    have gap := H.2 (c - τ) (sub_le_sub_right hc τ)
    rw [← (m.vf d).flow_add (mem _) (mem _), ← s.time_add, sub_add_cancel,
      sub_sub_sub_cancel_right] at gap
    exact gap

/-! ## Geometric schedule

The flight times are geometric, hence summable on each side from the
central index. Also the sweep length (comparable to the first flight
time) is much longer than any of the binary times.
-/

/-- Tempo data. -/
structure Duo where
  l : ℕ
  pos : 0 < l
  P : ℕ

namespace Duo

def palette : Palette 0 where
  θ _ := 8 / 23
  start _ := 0
  central := 0

def tape : Tape 0 := fun s _ => palette.start s

theorem good {N : ℕ} (hN : 6 ≤ N) (hd : d = 2 ∨ d = 3) : palette.Good N d := by
  have pos : 0 < surplus N d (8 / 23) := by
    have sub₁ : 1 ≤ N := by omega
    have sub₂ : 1 ≤ d * (N - 1) := by rcases hd with rfl | rfl <;> omega
    have sub₃ : bivDim d ≤ d * (N - 1) - 1 := by
      rcases hd with rfl | rfl <;> norm_num [bivDim] <;> omega
    simp only [surplus, fluxPower, Nat.cast_sub sub₁, Nat.cast_sub sub₂, Nat.cast_sub sub₃,
      Nat.cast_mul, Nat.cast_one]
    have n : (6 : ℝ) ≤ N := by exact_mod_cast hN
    rcases hd with rfl | rfl <;> norm_num [bivDim] <;> linarith only [n]
  intro i
  norm_num [palette]
  exact pos

variable (d₀ : Duo)

def theme : Theme 0 := ⟨palette, d₀.l, d₀.P⟩

def song (c : ℕ) : Song 0 := ⟨d₀.theme, c, tape, fun _ => []⟩

/-- The exponent for the speed bands. -/
def b : ℚ := d₀.l * (8 / 23)

theorem b_pos : 0 < d₀.b :=
  mul_pos (by exact_mod_cast d₀.pos) (by norm_num)

def ratio := d₀.theme.R / d₀.theme.g 0 ^ 3

theorem R_gt : 1 < d₀.theme.R :=
  one_lt_pow₀ (by norm_num) d₀.pos.ne'

theorem R_pos : 0 < d₀.theme.R :=
  zero_lt_one.trans d₀.R_gt

theorem g_eq : d₀.theme.g 0 = d₀.theme.R ^ (8 / 23 : ℝ) := by
  change _ ^ ((8 / 23 : ℚ) : ℝ) = _
  norm_num

theorem g_gt : 1 < d₀.theme.g 0 := by
  rw [d₀.g_eq]
  exact Real.one_lt_rpow d₀.R_gt (by norm_num)

theorem g_pos : 0 < d₀.theme.g 0 :=
  zero_lt_one.trans d₀.g_gt

theorem ratio_pos : 0 < d₀.ratio :=
  div_pos d₀.R_pos (pow_pos d₀.g_pos 3)

theorem ratio_lt : d₀.ratio < 1 := by
  apply (div_lt_one (pow_pos d₀.g_pos 3)).mpr
  rw [d₀.g_eq, ← Real.rpow_mul_natCast d₀.R_pos.le]
  exact (Real.rpow_one _).symm.trans_lt
    (Real.rpow_lt_rpow_of_exponent_lt d₀.R_gt (by norm_num))

variable (c : ℕ)

theorem length (k : ℤ) :
    (d₀.song c).L k = d₀.theme.R ^ (c + k.natAbs) :=
  pow_mul ..

theorem velocity (k : ℤ) : (d₀.song c).V k = d₀.theme.g 0 ^ (c + k.natAbs) := by
  rw [pow_add, ← Finset.card_range k.natAbs, ← Finset.prod_const]
  rfl

theorem band (s : Side) (k : ℕ) : speed d₀.b c k = (d₀.song c).V (s.enc k) := by
  rw [speed, ← Nat.cast_add, Real.rpow_mul_natCast (by norm_num), d₀.velocity,
    s.natAbs_enc, d₀.g_eq]
  simp only [b, Rat.cast_mul, Rat.cast_natCast, Rat.cast_div, Rat.cast_ofNat,
    Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2)]
  rfl

theorem T (k : ℤ) : (d₀.song c).T k = d₀.ratio ^ (c + k.natAbs) := by
  rw [Song.T, d₀.length, d₀.velocity, pow_right_comm, ratio, div_pow]

theorem central : (d₀.song c).T 0 = d₀.ratio ^ c :=
  d₀.T c 0

theorem central_pos : 0 < (d₀.song c).T 0 := by
  rw [d₀.central]
  exact pow_pos d₀.ratio_pos _

theorem sweep_budget :
    Tendsto (fun n => budget n * (d₀.song n).T 0) atTop atTop := by
  have tends := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
  refine tendsto_atTop_mono' _ ?_ tends
  filter_upwards [((tends.atTop_mul_const d₀.ratio_pos).eventually (eventually_ge_atTop 2))]
    with n hn
  simp only [budget, pow_two n, pow_mul, d₀.central, ← mul_pow]
  exact pow_le_pow_left₀ (by norm_num) hn n

def total := d₀.ratio ^ c * (1 - d₀.ratio)⁻¹

lemma duration (s : Side) (k : ℕ) :
    (d₀.song c).T (s.enc k) +
      ∑ i ∈ Finset.range k, (d₀.song c).T (Edge.src ⟨s, i⟩) ≤ d₀.total c := by
  simp only [d₀.T, Side.natAbs_enc, pow_add, ← Finset.mul_sum, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg d₀.ratio_pos.le _)
  apply le_trans _ (sum_le_hasSum (Finset.range (k + 1))
    (fun _ _ => pow_nonneg d₀.ratio_pos.le _)
    (hasSum_geometric_of_lt_one d₀.ratio_pos.le d₀.ratio_lt))
  rw [add_comm, Finset.sum_range_succ]
  refine add_le_add (Finset.sum_le_sum fun i _ =>
    pow_le_pow_of_le_one d₀.ratio_pos.le d₀.ratio_lt.le ?_) le_rfl
  cases s <;> simp
  omega

lemma binary (tab : Table 0) (hc : tab.C ≤ d₀.theme.R ^ c) (k : ℤ) :
    ((d₀.song c).V k ^ 3)⁻¹ ≤ (d₀.song c).T 0 / tab.C := by
  apply le_trans _ (div_le_div_of_nonneg_left (d₀.central_pos c).le tab.pos hc)
  rw [Song.T, d₀.length, Int.natAbs_zero, Nat.add_zero, div_right_comm,
    div_self (pow_ne_zero _ d₀.R_pos.ne'), one_div, d₀.velocity, d₀.velocity]
  exact inv_anti₀ (pow_pos (pow_pos d₀.g_pos _) _)
    (pow_le_pow_left₀ (pow_nonneg d₀.g_pos.le _)
      (pow_le_pow_right₀ d₀.g_gt.le (Nat.le_add_right ..)) _)

lemma signal (tab : Table 0) (hc : tab.C ≤ d₀.theme.R ^ c)
    {x : Phase ι d} (hx : (m.vf d).times x = univ)
    {s : Side} {k : ℕ} (h : Gives m tab (d₀.song c) x s k) :
    0 < speed d₀.b c k ∧ (speed d₀.b c k ^ 3)⁻¹ ≤ (d₀.song c).T 0 / tab.C ∧
      Signal m s tab.C (d₀.total c) (speed d₀.b c k) x := by
  obtain ⟨τ, hτ, sig⟩ := h
  rw [d₀.band c s]
  have pos : 0 < (d₀.song c).V (s.enc k) := by
    rw [d₀.velocity]; exact pow_pos d₀.g_pos _
  refine ⟨pos, d₀.binary c tab hc _, earlier hx pos hτ.1 ((add_le_add le_rfl hτ.2).trans ?_) sig⟩
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (d₀.duration ..) tab.pos.le

lemma loosen (tab : Table 0) {M : ℝ} (hM : 0 < M) :
    ∀ᶠ n in atTop, ∀ x : ℝ,
      ENNReal.ofReal (M * (x / budget n)) ≤
      ENNReal.ofReal ((d₀.song n).T 0 / tab.C / 2 / tab.C * (tab.flux * x)) := by
  have tends := d₀.sweep_budget.atTop_div_const tab.pos |>.atTop_div_const zero_lt_two
    |>.atTop_div_const tab.pos |>.atTop_mul_const tab.flux_pos
  filter_upwards [tends.eventually (eventually_ge_atTop M)] with n hn
  intro x
  rw [← mul_div_assoc]
  rcases le_total x 0 with hx | hx
  · exact (ENNReal.ofReal_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hM.le hx) (budget_pos n).le)).trans_le zero_le
  refine ENNReal.ofReal_le_ofReal ((div_le_iff₀' (budget_pos n)).mpr ?_)
  rw [← mul_assoc, ← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hn hx

end Duo

/-! ## Charge the volume and reduce by symmetry -/

/-- Bilateral signal conclusion from the system construction and quota estimate. -/
public theorem bilateral (build : Construction) : Bilateral := by
  intro N d m hN hd hm total
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.mpr (by omega)
  refine ⟨fun n => ⟨isCompact_launch .., launch_subset hm hd n⟩, ?_⟩
  obtain ⟨l, P, j, hl, _, h⟩ := build m (by omega) hd hm total _ (Duo.good hN hd)
    (1 / 2) ⟨by norm_num, by norm_num⟩
  let duo : Duo := ⟨l, hl, P⟩
  refine ⟨duo.b, duo.b_pos, ?_⟩
  intro G θ p robust robust' s r a A ha _ B
  obtain ⟨tab, _, systems⟩ := h ⟨G, fun _ _ _ => Duo.tape, θ, p⟩ (by
    refine ⟨?_, robust, robust'⟩
    intro s α C z c i τ _ _ _ _ _
    exact NC.Runs.const _) (Eventually.of_forall fun _ _ _ _ _ _ _ => rfl)
  obtain ⟨n₀, quota⟩ := Volume.quota (d := d) m tab
  have geom := tendsto_pow_atTop_nhds_zero_of_lt_one duo.ratio_pos.le duo.ratio_lt
  have short : Tendsto (fun n => (duo.song n).T 0 / tab.C) atTop (𝓝 0) := by
    simpa only [duo.central, zero_div] using geom.div_const tab.C
  have fast : Tendsto duo.total atTop (𝓝 0) := by
    unfold Duo.total
    simpa only [zero_mul] using geom.mul_const ((1 - duo.ratio)⁻¹)

  -- Fix the menu cost before choosing the central scale.
  obtain ⟨K, hK, sweep⟩ := readout hd hm (Side × Fin r) tab.pos ha A
  have kp := tab.pos.trans_le hK
  obtain ⟨D, hD, M, hM, gate⟩ := azimuth m hd (Side × Fin r) (Fin r) kp ha A
  obtain ⟨C, dc⟩ := exists_nat_gt D
  have hC := dc.le
  refine ⟨C, (kp.trans_le hD).trans dc, ?_⟩
  have room := short.add (fast.const_mul tab.C)
  rw [mul_zero, add_zero] at room
  filter_upwards [systems B, eventually_ge_atTop n₀, duo.loosen tab hM,
    room.eventually_le_const ha, room.eventually_le_const (one_div_pos.mpr kp),
    (tendsto_pow_atTop_atTop_of_one_lt duo.R_gt).eventually (eventually_ge_atTop tab.C)]
    with n sys nn cheap near len' big
  intro E J bound good asks l stop first S T U tests

  -- Reduce to a volume bound costing M, at J₀.
  obtain ⟨J₁, h₁, reverse⟩ := orient m duo.b s a T U C n l S E J
  apply le_trans _ reverse
  obtain ⟨J₀,h₀,target,charge,enter⟩ := gate E J₁ (burst m duo.b .future a T U C n l S)
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hM).ne' ENNReal.ofReal_ne_top).mp
  rw [← ENNReal.ofReal_mul hM.le]
  apply le_trans (cheap _) (le_trans _ charge)
  specialize sys E J₀ (by rwa [Prod.norm_def, h₀, h₁])
  rw [show centeredInput E J₀ = centeredInput E J by simp only [centeredInput, h₀, h₁]] at sys

  -- Volume by quota, at half sweep length. It suffices to give
  -- the readings in the special directions for each pair of signals.
  have len := div_pos (duo.central_pos n) tab.pos
  apply quota (duo.song n) nn _ asks _ _ stop first _ (sys good asks) S _ _
    (half_pos len).le (half_le_self len.le)
  intro x hx tube past k hk future
  let v := scales duo.b .future n k l
  have sig (s : Side) : 0 < v s ∧ (v s ^ 3)⁻¹ ≤ (duo.song n).T 0 / tab.C ∧
      Signal m s tab.C (duo.total n) (v s) x := by
    cases s
    · exact duo.signal n tab big hx future
    · exact duo.signal n tab big hx past
  have tf : 0 ≤ duo.total n := mul_nonneg (pow_pos duo.ratio_pos _).le
    (inv_nonneg.mpr (sub_nonneg.mpr duo.ratio_lt.le))
  refine (sweep 1 _ _ zero_lt_one len.le tf len' x Prod.fst
    (fun j => v j.1) (fun j => T k j.2)
    (fun j => by simpa only [mul_one] using (tests k j.2).1)
    (fun j => sig j.1)).trans (measure_mono ?_)
  rintro u ⟨hu, eyes⟩
  refine ⟨hu, enter _ _ _ _ zero_lt_one (fun j => (sig j.1).1) eyes (U k)
    (fun j => (tests k j).2) ?_⟩

  -- After rotation we have readings in the requested directions,
  -- on the swept launch, so the target obtains.
  intro R hR lit
  have mem t : t ∈ (m.vf d).times x := hx.symm ▸ mem_univ _
  refine ⟨launch_rotate hR.isOrth (tube u hu), mem_iUnion₂.mpr ⟨k, hk, ?_, ?_, ?_, ?_⟩⟩
  · rw [m.times_rotatePhase hR.norm_map]
    exact eq_univ_of_forall fun _ => ((m.vf d).mem_times_flow (mem u)).mpr (mem _)
  · exact fun e => (Mass.normal_rotatePhase hR).mpr
      ((Mass.normal_flow (mem u)).mpr (sig e).2.2.normal)
  · intro e t ht
    rw [m.flow_rotatePhase hR.norm_map, rotatePhase_snd, norm_rotateConfig hR.norm_map,
      ← (m.vf d).flow_add (mem _) (mem _)]
    exact ((sig e).2.2.velocity (le_sub_iff_add_le'.mpr (near.trans ht.le)) hu).trans
      (mul_le_mul_of_nonneg_right (hK.trans (hD.trans hC)) (sig e).1.le)
  intro e j
  rw [m.flow_rotatePhase hR.norm_map, ← (m.vf d).flow_add (mem _) (mem _)]
  have pos := (sig e).1.le
  obtain ⟨q,w,low⟩ := lit (e,j)
  simp only [one_mul] at q low
  have le := div_le_div_of_nonneg_left pos (kp.trans_le hD) hC
  exact ⟨(max_le q w).trans (mul_le_mul_of_nonneg_right hC pos), fun i =>
    ⟨le.trans (low i _ (mem_range_self _)).1, le.trans (low i _ (mem_range_self _)).2⟩⟩

end OAI.MathematicalPhysics.NewtonianGravity.One.Miss
