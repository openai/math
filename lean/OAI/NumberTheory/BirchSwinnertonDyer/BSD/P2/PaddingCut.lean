module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Mass
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PaddingBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Window

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

/-!
# Compact cutoff of smooth seams

`p.cut T` has support in |t| < T+1 and agrees with p on |t| ≤ T.
It preserves controlledness in families (and is short when T varies linearly).
The tails satisfy exponential decay estimates in any slightly smaller norm.
-/

open Real _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound _root_.Real.Bound Filter Topology

namespace Seam

/-- Smooth truncation with unit transition width. -/
def cut (p : Seam) (T : ℝ) : Seam :=
  p.win (P1.cutoff T) (P1.cutoff.decay T)

variable (p q : Seam) (T : ℝ)

@[simp] lemma cut_apply (z : TimeAxis) :
    p.cut T z = P1.cutoff T z.t * p z := rfl

lemma signal_cut : (p.cut T).signal = P1.cutSignal p.signal T :=
  signal_win p _ _

lemma cut_order (T : ℝ) : Monotone (fun p : Seam => p.cut T) :=
  fun _ _ h z => mul_le_mul_of_nonneg_left (h z) (P1.cutoff.nonneg ..)

def cutLinear (T : ℝ) : Seam →ₗ[ℝ] Seam where
  toFun p := p.cut T
  map_add' _ _ := ext (fun _ => mul_add ..)
  map_smul' _ _ := ext (fun _ => mul_left_comm ..)

@[simp] lemma cutLinear_apply : cutLinear T p = p.cut T := rfl

@[simp] lemma zero_cut : cut 0 T = 0 := map_zero (cutLinear T)

@[simp] lemma add_cut : (p+q).cut T = p.cut T + q.cut T := map_add (cutLinear T) p q

@[simp] lemma neg_cut : (-p).cut T = -(p.cut T) := map_neg (cutLinear T) p

@[simp] lemma sub_cut : (p-q).cut T = p.cut T - q.cut T := map_sub (cutLinear T) p q

@[simp] lemma smul_cut (c : ℝ) : (c • p).cut T = c • p.cut T :=
  map_smul (cutLinear T) c p

@[simp] lemma transpose_cut : p.transpose.cut T = (p.cut T).transpose := by
  ext z
  rw [cut_apply, toProfile_transpose, toProfile_transpose, Profile.transpose_apply,
    Profile.transpose_apply, cut_apply, TimeType.inv_t, P1.cutoff.neg, mul_left_comm]

@[simp] lemma rev_cut : (rev p).cut T = rev (p.cut T) := transpose_cut p T

variable {p q T}

lemma cut_atLevel {F : Level} (hp : p.AtLevel F) (T : ℝ) : (p.cut T).AtLevel F :=
  atLevel_win hp _ _

lemma cut_support {z} (h : p.cut T z ≠ 0) : |z.t| < T + 1 :=
  P1.cutoff.support (left_ne_zero_of_mul h)

lemma cut_compact (p : Seam) (T : ℝ) : (p.cut T).Compact :=
  ⟨T+1, fun _ h => (cut_support h).le⟩

lemma cut_eq (p : Seam) {z : TimeAxis} (h : |z.t| ≤ T) : p.cut T z = p z := by
  rw [cut_apply, P1.cutoff.one h, one_mul]

lemma eventually_cut_eq (p : Seam) (z : TimeAxis) :
    ∀ᶠ T in atTop, p.cut T z = p z :=
  (eventually_ge_atTop _).mono (fun _ h => p.cut_eq h)

lemma cut_nonneg (hp : 0 ≤ p) (T : ℝ) : 0 ≤ p.cut T :=
  fun z => mul_nonneg (P1.cutoff.nonneg ..) (hp z)

lemma cut_le (hp : 0 ≤ p) (T : ℝ) : p.cut T ≤ p :=
  fun z => mul_le_of_le_one_left (hp z) (P1.cutoff.le_one ..)

lemma cut_mono (hp : 0 ≤ p) : Monotone p.cut :=
  fun _ _ h z => mul_le_mul_of_nonneg_right (P1.cutoff.mono h _) (hp z)

lemma cut_abs_le (p : Seam) (T : ℝ) :
    |(p.cut T).toProfile| ≤ |p.toProfile| := by
  intro z
  rw [Profile.abs_apply, Profile.abs_apply, cut_apply, abs_mul,
    abs_of_nonneg (P1.cutoff.nonneg ..)]
  exact mul_le_of_le_one_left (abs_nonneg _) (P1.cutoff.le_one ..)

lemma apart_cut (h : apart p q) (T : ℝ) : apart (p.cut T) q := by
  intro z
  exact (h z).imp (fun hz => by rw [cut_apply, hz, mul_zero]) id

lemma cut_decay (p : Seam) (T a : ℝ) : (p.cut T).HasDecay a :=
  (p.cut T).smooth.hasDecay_of_compact (p.cut_compact T) _

variable {a b : ℝ}

lemma cut_norm (hp : p.HasDecay a) (T : ℝ) (k : ℕ) :
    (p.cut T).decayNorm a k ≤ P1.cutCost k * p.decayNorm a k := by
  rw [Profile.decayNorm, signal_cut]
  exact hp.decay.norm_cut T k

lemma cut_tail_norm (hp : p.HasDecay a) (h : b ≤ a) (T : ℝ) (k : ℕ) :
    (p - p.cut T).decayNorm b k ≤ exp ((b-a)*T) * (P1.cutCost k * p.decayNorm a k) := by
  rw [Profile.decayNorm, toProfile_sub, Profile.signal_sub, signal_cut]
  exact hp.decay.norm_tail h T k

lemma tendsto_cut_tail_norm_of_lt (hp : p.HasDecay a) (h : b < a) (k : ℕ) :
    Tendsto (fun T => (p - p.cut T).decayNorm b k) atTop (𝓝 0) := by
  simp only [Profile.decayNorm, toProfile_sub, Profile.signal_sub, signal_cut]
  exact hp.decay.tendsto_tail h k

lemma tendsto_cut_tail_norm (p : Seam) (hb : b ≤ 1/2) (k : ℕ) :
    Tendsto (fun T => (p - p.cut T).decayNorm b k) atTop (𝓝 0) := by
  obtain ⟨a, ha, hp⟩ := p.smooth
  exact tendsto_cut_tail_norm_of_lt hp (lt_of_le_of_lt hb ha) k

lemma tendsto_mu_cut (p : Seam) :
    Tendsto (fun T => (p.cut T).mu) atTop (𝓝 p.mu) := by
  obtain ⟨a, ha, hp⟩ := p.smooth
  obtain ⟨b, hb, h⟩ := exists_between ha
  apply tendsto_iff_dist_tendsto_zero.mpr
  have ht := (tendsto_cut_tail_norm_of_lt hp h 0).mul_const (2/(b-1/2))
  rw [zero_mul] at ht
  refine squeeze_zero (fun _ => dist_nonneg) (fun T => ?_) ht
  rw [dist_comm, Real.dist_eq, ← Profile.mu_sub]
  exact ((hp.mono h.le).sub (p.cut_decay T b)).abs_mu_le hb

lemma tendsto_nu_cut (p : Seam) :
    Tendsto (fun T => (p.cut T).nu) atTop (𝓝 p.nu) := by
  simpa using p.transpose.tendsto_mu_cut

end Seam

variable {I : Type} {u : I → ℝ} {p : I → Seam} {a b : ℝ}

lemma Seam.CtrlDecay.cut (hp : CtrlDecay u p a) (T : I → ℝ) :
    CtrlDecay u (fun i => (p i).cut (T i)) a where
  decay _ := cut_decay ..
  norm k := expLin_norm_of_le ((ExpLin.const u _).mul (hp.norm k))
    (fun i => cut_norm (hp.decay i) _ k)

lemma Controlled.cut (hp : Controlled u p) (T : I → ℝ) :
    Controlled u (fun i => (p i).cut (T i)) := by
  obtain ⟨⟨F,hF⟩,_,ha,h⟩ := hp
  exact ⟨⟨F, fun i => Seam.cut_atLevel (hF i) _⟩, _, ha, h.cut T⟩

lemma Seam.Short.cut (p : I → Seam) {T : I → ℝ} (hT : Lin u T) :
    Short u (fun i => (p i).cut (T i)) :=
  ⟨_, hT.add (Lin.const u 1), fun _ _ hz => (cut_support hz).le⟩

namespace Seam.CtrlDecay

lemma exists_small_tail (hp : CtrlDecay u p a) (h : b < a) (k : ℕ) {d : I → ℝ}
    (hd : ∀ i, 0 < d i) (hd' : ExpLin u (fun i => (d i)⁻¹)) :
    ∃ L, Lin u L ∧ ∀ i T, L i ≤ T → ((p i) - (p i).cut T).decayNorm b k ≤ d i := by
  let f i := P1.cutCost k * (p i).decayNorm a k
  have hlin : Lin u (fun i => ell (f i * (d i)⁻¹)) :=
    ((ExpLin.const u _).mul (hp.norm k)).mul hd'
  refine ⟨_, hlin.div_const (a-b), fun i T hT => (cut_tail_norm (hp.decay i) h.le T k).trans ?_⟩
  have ht := exp_le_exp.mpr ((div_le_iff₀' (sub_pos.mpr h)).mp hT)
  rw [exp_ell] at ht
  have h' : f i * (d i)⁻¹ ≤ exp ((a-b)*T) :=
    (le_abs_self _).trans ((le_add_of_nonneg_left zero_le_one).trans ht)
  rw [← div_eq_mul_inv, div_le_iff₀ (hd i)] at h'
  rw [show (b-a)*T = -((a-b)*T) by ring, exp_neg]
  exact (inv_mul_le_iff₀ (exp_pos _)).mpr h'

end Seam.CtrlDecay
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
