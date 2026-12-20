module

public import OAI.NumberTheory.BSD.C07.Collision.Cross
public import OAI.NumberTheory.BSD.C04.Box
public import OAI.NumberTheory.BSD.LogPrime
import OAI.NumberTheory.BSD.C07.Collision.Area
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Three shifts in one row of a collision

We construct auxiliary profiles for the filtered-lattice estimate. A `Row`
aligns old profile P (at low and mid) and new profile Q (at high), for
a sufficiently long duration. `U`, `V`, `W` give profiles at each time as
needed for the pair estimate; `gain_le` is the numerical bound.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.Collision

variable {G : PhaseGroup}

@[expose] public section

/-- Located on a single short band; thickness bounded. -/
def Short (T : ℝ) (P : Profile G) : Prop :=
  P.height ≤ T ∧ ∃ I : Band, ∀ z, P z ≠ 0 → z.t ∈ I.Ioo

def cap (P Q : Profile G) : ℝ := 2 * P.height + Q.height + 1

def threshold (p : Nat.Primes) (P Q : Profile G) (I : Band) : ℝ :=
  primeMass p * I.upper * cap P Q

def gain (p : Nat.Primes) (α : Z G) (P Q : Profile G) : ℝ :=
  logp p * (P.corr Q α + P.corr Q (α^2)) -
    (primeMass p / p.val / 2) * (Q * Q).comass

structure Row (p : Nat.Primes) (α : Z G) (D : ℝ) where
  P : Profile G
  Q : Profile G
  I : Band
  freq : α.freq = p.val
  located : ∀ z, Q z ≠ 0 → z.t ∈ I.Ioo
  long : threshold p P Q I ≤ D

end

public theorem cap_pos (P Q : Profile G) : 0 < cap P Q := by
  cash [P.height_nonneg, Q.height_nonneg] unfold [cap]

public theorem threshold_pos (p : Nat.Primes) (P Q : Profile G) (I : Band) :
    0 < threshold p P Q I :=
  mul_pos (mul_pos (primeMass_pos p) I.upper_pos) (cap_pos ..)

private theorem Short.mono {T : ℝ} {P Q : Profile G} (h : Short T P) (le : Q ≤ P) :
    Short T Q := by
  obtain ⟨ht, I, hi⟩ := h
  refine ⟨Q.height_le.mpr fun z => (le z).trans ((P.le_height z).trans ht), I, ?_⟩
  intro z hz
  exact hi z (((Q.nonneg z).lt_of_ne' hz).trans_le (le z)).ne'

private theorem Short.tr {T : ℝ} {P : Profile G} (h : Short T P) (α : Z G) :
    Short T (P.tr α) := by
  obtain ⟨ht, I, hi⟩ := h
  refine ⟨by simpa using ht, I.shift α.t, ?_⟩
  intro z hz
  have h := hi (z * α⁻¹) hz
  change I.lo + α.t < z.t ∧ z.t < I.hi + α.t
  change I.lo < z.t + -α.t ∧ z.t + -α.t < I.hi at h
  rw [← sub_eq_add_neg] at h
  exact ⟨lt_sub_iff_add_lt.mp h.1, sub_lt_iff_lt_add.mp h.2⟩

variable {p : Nat.Primes} {α : Z G} {D : ℝ}

private theorem one_lt_p : (1 : ℝ) < p.val := by exact_mod_cast p.property.one_lt

private theorem p_pos : (0 : ℝ) < p.val := zero_lt_one.trans one_lt_p

namespace Row

private def g (p : Nat.Primes) (z : Z G) := primeMass p * z.freq

private theorem g_pos (p : Nat.Primes) (z : Z G) : 0 < g p z :=
  mul_pos (primeMass_pos _) z.freq_pos

private theorem g_measurable (p : Nat.Primes) : Measurable (g p (G := G)) :=
  measurable_const.mul Z.continuous_freq.measurable

variable (r : Row p α D)

include r in
public theorem duration_pos : 0 < D :=
  (threshold_pos ..).trans_le r.long

public theorem short_Q : Short (cap r.P r.Q) r.Q :=
  ⟨by cash only [r.P.height_nonneg] unfold [cap], r.I, r.located⟩

private def a := r.P.tr (α^2)
private def b := r.P.tr α
private def t : Profile G :=
  r.b + (1 / (p.val : ℝ)) • r.a + (1 - 1 / (p.val : ℝ)) • r.Q

private theorem t_apply (z) :
    r.t z = r.b z + r.a z / p.val + (1 - 1 / (p.val : ℝ)) * r.Q z := by
  simp only [t, Profile.add_apply, Profile.smul_apply]
  cash only [one_lt_p (p := p)]

private theorem t_le (z) : r.t z ≤ cap r.P r.Q := by
  have ha : r.a z ≤ r.P.height := r.P.le_height _
  have hb : r.b z ≤ r.P.height := r.P.le_height _
  rw [t_apply]
  cash only [ha, hb, r.Q.le_height z, r.Q.nonneg z, r.a.nonneg z, one_lt_p (p := p)] unfold [cap]

private theorem bound {z} (hz : r.Q z ≠ 0) : g p z * cap r.P r.Q ≤ D := by
  refine le_trans ?_ r.long
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (r.located z hz).2.le) (primeMass_pos _).le) (cap_pos ..).le

private def erode (P : Profile G) (f : Z G → ℝ) (hf : Measurable f)
    (hf0 : ∀ z, 0 < f z) (d : ℝ) : Profile G :=
  P.ofLE (fun z => max (P z - max d 0 / f z) 0)
    ((P.measurable.sub (measurable_const.div hf)).max measurable_const)
    (fun _ => le_max_right ..)
    (fun z => max_le (sub_le_self _ (div_nonneg (le_max_right ..) (hf0 z).le)) (P.nonneg z))

private theorem erode_apply (P : Profile G) (f hf hf0 z) {d : ℝ} (hd : 0 ≤ d) :
    erode P f hf hf0 d z = max (P z - d / f z) 0 := by
  change max (P z - max d 0 / f z) 0 = _
  rw [max_eq_left hd]

private def s (d : ℝ) :=
  (erode r.t (g p) (g_measurable _) (g_pos _) d).cut (Function.support r.Q)

private theorem s_apply {d} (hd : 0 ≤ d) {z} (hz : r.Q z ≠ 0) :
    r.s d z = max (r.t z - d / g p z) 0 := by
  have hm : MeasurableSet (Function.support r.Q) := measurableSet_support r.Q.measurable
  rw [s, Profile.cut_apply _ _ hm, Set.indicator_of_mem (show z ∈ Function.support r.Q from hz)]
  exact erode_apply _ _ _ _ _ hd

private theorem active {d z} (hz : r.s d z ≠ 0) : r.Q z ≠ 0 :=
  Profile.cut_on _ _ hz

private theorem s_zero {z} (hz : r.Q z = 0) (d) : r.s d z = 0 :=
  not_ne_iff.mp fun h => r.active h hz

private theorem short_s {d} (hd : 0 ≤ d) : Short (cap r.P r.Q) (r.s d) := by
  refine ⟨(r.s d).height_le.mpr ?_, r.I, fun z h => r.located z (r.active h)⟩
  intro z
  by_cases hz : r.Q z = 0
  · rw [r.s_zero hz]
    exact (cap_pos ..).le
  rw [r.s_apply hd hz]
  exact max_le ((sub_le_self _ (div_nonneg hd (g_pos p z).le)).trans (r.t_le z)) (cap_pos ..).le

private def erosion (d : ℝ) :=
  erode (r.b + r.a) (fun z => g p z / p.val)
    ((g_measurable _).div_const _) (fun z => div_pos (g_pos p z) p_pos) d

private def thickness (d : ℝ) := r.b ⊔ r.erosion d

private theorem erosion_apply {d} (hd : 0 ≤ d) (z) :
    r.erosion d z = max (r.b z + r.a z - d / (g p z/p.val)) 0 :=
  erode_apply (r.b + r.a) _ _ _ z hd

private theorem thickness_apply {d} (hd : 0 ≤ d) (z) :
    r.thickness d z = r.b z + max (r.a z - d / (g p z/p.val)) 0 := by
  rw [thickness, Profile.sup_apply, erosion_apply _ hd]
  cash only [r.b.nonneg z]

/-- High packet. -/
public def U (d : ℝ) := r.Q ⊓ r.s d

/-- Mid packet, translated back out of aligned coordinates. -/
public def V (d : ℝ) := (r.thickness d ⊓ r.s d).tr α⁻¹

/-- Mid envelope. -/
public def W (d : ℝ) := (r.s d).tr α⁻¹

public theorem U_le (d) : r.U d ≤ r.Q := inf_le_left

private theorem V_le_W (d) : r.V d ≤ r.W d :=
  Profile.tr_mono α⁻¹ inf_le_right

public theorem short_U (d) : Short (cap r.P r.Q) (r.U d) :=
  r.short_Q.mono (r.U_le d)

public theorem short_W {d} (hd : 0 ≤ d) : Short (cap r.P r.Q) (r.W d) :=
  (r.short_s hd).tr _

public theorem short_V {d} (hd : 0 ≤ d) : Short (cap r.P r.Q) (r.V d) :=
  (r.short_W hd).mono (r.V_le_W d)

public theorem V_le {d e} (hd : 0 ≤ d) (he : d ≤ e) : r.V e ≤ r.W d := by
  refine (r.V_le_W e).trans (Profile.tr_mono _ ?_)
  intro z
  by_cases hz : r.Q z = 0
  · rw [r.s_zero hz, r.s_zero hz]
  rw [r.s_apply hd hz, r.s_apply (hd.trans he) hz]
  exact max_le_max (sub_le_sub_left (div_le_div_of_nonneg_right he (g_pos p z).le) _) le_rfl

/-- Thickness comparison for passing from W to U on subintervals. -/
public theorem cross_U {d e} (hd : 0 ≤ d) (he : d ≤ e)
    (z) (hz : 0 < r.U e z) :
    primeMass p * z.freq * ((r.W d).tr α z) ≤ D - d ∧
    e - d ≤ primeMass p * z.freq * ((r.W d).tr α z - r.U e z) := by
  have hz' := (hz.trans_le (r.U_le e z)).ne'
  have hu : r.U e z ≤ r.s e z := min_le_right ..
  have ht : g p z * r.t z ≤ D :=
    (mul_le_mul_of_nonneg_left (r.t_le z) (g_pos p z).le).trans (r.bound hz')
  rw [W, Profile.tr_tr, inv_mul_cancel, Profile.tr_one]
  change g p z * (r.s d z) ≤ D - d ∧ e - d ≤ g p z * _
  constructor <;>
    cash only [hz, hu, ht, he, g_pos p z, r.s_apply hd hz', r.s_apply (hd.trans he) hz']

private theorem hermite_aligned {d} (hd : 0 ≤ d) (z)
    (hz : 0 < (r.erosion d ⊓ r.s d) z) :
    (g p z / p.val) * (r.b z + r.a z) ≤ D ∧
    d ≤ (g p z / p.val) * (r.b z + r.a z - (r.erosion d ⊓ r.s d) z) := by
  have hz' : r.Q z ≠ 0 := r.active ((hz.trans_le (min_le_right ..)).ne')
  have hf : 0 < g p z / p.val := div_pos (g_pos ..) p_pos
  constructor
  · have ha : r.a z ≤ r.P.height := r.P.le_height _
    have hb : r.b z ≤ r.P.height := r.P.le_height _
    calc
      _ ≤ (g p z / p.val) * cap r.P r.Q :=
        mul_le_mul_of_nonneg_left (by cash only [ha, hb, r.Q.height_nonneg] unfold [cap]) hf.le
      _ ≤ g p z * cap r.P r.Q :=
        mul_le_mul_of_nonneg_right (div_le_self (g_pos ..).le one_lt_p.le) (cap_pos ..).le
      _ ≤ _ := r.bound hz'
  · have hm : (r.erosion d ⊓ r.s d) z ≤ r.erosion d z := min_le_left ..
    have he := r.erosion_apply hd z
    generalize g p z / (p.val : ℝ) = f at hf he ⊢
    cash only [hz, hm, he, hf]

/-- Thickness comparison for passing from the old profile to V by
Hermite interpolation, using old profile as both inputs. -/
public theorem hermite {d} (hd : 0 ≤ d) :
    ∃ S : Profile G, r.V d ≤ r.P ⊔ S ∧ ∀ z, 0 < S z →
      primeMass p * z.freq * (r.P z + r.P.tr α z) ≤ D ∧
      d ≤ primeMass p * z.freq * (r.P z + r.P.tr α z - S z) := by
  refine ⟨(r.erosion d ⊓ r.s d).tr α⁻¹, ?_, ?_⟩
  · rw [V, thickness, inf_sup_right, Profile.tr_sup]
    apply sup_le_sup_right
    refine (Profile.tr_mono _ inf_le_left).trans ?_
    simp [b]
  · intro z hz
    rw [Profile.tr_apply _ α⁻¹, inv_inv] at hz ⊢
    have h := r.hermite_aligned hd _ hz
    have hg : g p (z * α) / p.val = primeMass p * z.freq := by
      rw [g, Z.freq_mul, r.freq, ← mul_assoc, mul_div_cancel_right₀ _ p_pos.ne']
    have hb : r.b (z * α) = r.P z := by simp [b]
    have ha : r.a (z * α) = r.P.tr α z := by
      rw [a, sq, ← Profile.tr_tr]
      simp
    rwa [hg, hb, ha] at h

open MeasureTheory Finset

private structure Total (f : Z G → ℝ) (x : ℝ) : Prop where
  ok : Integrable f (κ G)
  eq : (∫ z, f z ∂κ G) = x

namespace Total

variable {f k : Z G → ℝ} {x y : ℝ}

private theorem mono (h : Total f x) (h' : Total k y) (le : ∀ z, f z ≤ k z) : x ≤ y := by
  rw [← h.eq, ← h'.eq]
  exact integral_mono h.ok h'.ok le

private theorem add (h : Total f x) (h' : Total k y) : Total (fun z => f z + k z) (x+y) :=
  ⟨h.ok.add h'.ok, by rw [integral_add h.ok h'.ok, h.eq, h'.eq]⟩

private theorem sub (h : Total f x) (h' : Total k y) : Total (fun z => f z - k z) (x-y) :=
  ⟨h.ok.sub h'.ok, by rw [integral_sub h.ok h'.ok, h.eq, h'.eq]⟩

private theorem mul (h : Total f x) (c : ℝ) : Total (fun z => c * f z) (c*x) :=
  ⟨h.ok.const_mul _, by rw [integral_const_mul, h.eq]⟩

private theorem sum {f : ℕ → Z G → ℝ} {x : ℕ → ℝ}
    (n : ℕ) (h : ∀ i, Total (f i) (x i)) :
    Total (fun z => ∑ i ∈ range n, f i z) (∑ i ∈ range n, x i) := by
  induction n with
  | zero => simpa using (⟨integrable_zero .., integral_zero ..⟩ : Total (fun _ : Z G => 0) 0)
  | succ n ih =>
    simp only [sum_range_succ]
    exact ih.add (h n)

private theorem congr (h : Total f x) (hf : ∀ z, f z = k z) (hx : x = y) : Total k y := by
  rwa [← funext hf, ← hx]

end Total

private theorem mass (P : Profile G) : Total P P.mass := ⟨P.integrable, rfl⟩

private theorem comass (P Q : Profile G) :
    Total (fun z => z.freq * (P z * Q z)) (P * Q).comass :=
  ⟨(P * Q).integrable_freq, rfl⟩

private def score (z : Z G) :=
  g p z * r.b z * r.Q z + (g p z / p.val) * r.a z * r.Q z -
    (g p z / p.val) * (r.Q z)^2 / 2

private theorem total_score : Total r.score (gain p α r.P r.Q) := by
  have h₁ := (comass r.b r.Q).mul (primeMass p)
  have h₂ := (comass r.a r.Q).mul (primeMass p / p.val)
  have h₃ := (comass r.Q r.Q).mul (primeMass p / p.val / 2)
  refine ((h₁.add h₂).sub h₃).congr ?_ ?_
  · intro z
    dsimp [score, g]
    ring
  · rw [gain, b, a, ← Profile.freq_mul_corr, ← Profile.freq_mul_corr,
      show (α^2).freq = α.freq * α.freq from by rw [sq, Z.freq_mul], r.freq]
    unfold primeMass
    have hp : (p.val : ℝ) ≠ 0 := p_pos.ne'
    field_simp

private theorem mesh (n : ℕ) (d : ℕ → ℝ) (h : ℝ)
    (h0 : d 0 = 0) (hD : d n = D) (m : Monotone d) (step : ∀ i, d (i+1) - d i = h) :
    gain p α r.P r.Q ≤
      ∑ i ∈ range n, h * ((r.U (d (i+1))).mass + (r.V (d (i+1))).mass - (r.W (d i)).mass)
      + h * (2 * r.t.mass + r.a.mass) := by
  have hd (i) : 0 ≤ d i := h0 ▸ m (Nat.zero_le i)
  have hh : 0 ≤ h := step 0 ▸ sub_nonneg.mpr (m (Nat.zero_le 1))
  simp only [U, V, W, Profile.mass_tr]
  refine r.total_score.mono ((Total.sum n fun i =>
    (((mass _).add (mass _)).sub (mass _)).mul h).add
    ((((mass _).mul 2).add (mass _)).mul h)) ?_
  intro z
  simp only [Profile.inf_apply]
  by_cases hz : r.Q z = 0
  · simp [score, hz, r.s_zero hz]
    exact mul_nonneg hh (add_nonneg (mul_nonneg zero_le_two (r.t.nonneg _)) (r.a.nonneg _))
  have hbound : g p z * r.t z ≤ d n :=
    hD.symm ▸ (mul_le_mul_of_nonneg_left (r.t_le z) (g_pos p z).le).trans (r.bound hz)
  exact area_le one_lt_p.le (g_pos p z) (r.a.nonneg _) (r.b.nonneg _) (r.Q.nonneg _)
    (r.t_apply _) n d (fun i => r.s (d i) z) (fun i => r.thickness (d i) z)
    h0 step hbound (fun i => r.s_apply (hd i) hz) (fun i => r.thickness_apply (hd i) _)

/-- It suffices to prove a bound on each mesh. -/
public theorem gain_le (C : ℝ)
    (bound : ∀ (n : ℕ) (d : ℕ → ℝ), d 0 = 0 → d n = D → Monotone d →
      ∑ i ∈ Finset.range n, (d (i+1) - d i) *
        ((r.U (d (i+1))).mass + (r.V (d (i+1))).mass - (r.W (d i)).mass) ≤ C) :
    gain p α r.P r.Q ≤ C := by
  by_contra! hc
  obtain ⟨n, hn⟩ := exists_nat_gt (max
    (D * (2 * r.t.mass + r.a.mass) / (gain p α r.P r.Q - C)) 0)
  have hn0 := (max_lt_iff.mp hn).2
  let h := D / n
  let d (i : ℕ) := i * h
  have h0 : d 0 = 0 := by simp [d]
  have hD : d n = D := mul_div_cancel₀ _ hn0.ne'
  have m : Monotone d := fun i j hij =>
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) (div_nonneg r.duration_pos.le hn0.le)
  have step (i) : d (i+1) - d i = h := by simp [d, add_mul]
  have herr : h * (2 * r.t.mass + r.a.mass) < gain p α r.P r.Q - C := by
    unfold h
    rw [div_mul_eq_mul_div, div_lt_iff₀ hn0, mul_comm _ (n : ℝ)]
    exact (div_lt_iff₀ (sub_pos.mpr hc)).mp (max_lt_iff.mp hn).1
  have hbound := bound n d h0 hD m
  simp only [step] at hbound
  cash -zeta only [herr, hbound, r.mesh n d h h0 hD m step] over ℝ

end Row
end OAI.NumberTheory.BSD.Collision
