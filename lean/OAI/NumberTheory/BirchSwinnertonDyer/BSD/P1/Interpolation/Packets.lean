module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Interpolation.Match
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Interpolation.Cluster
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Interpolation.Majorant
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Interpolation.Inversion

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1

namespace Interpolation


open Filter Real

variable {a b D δ : ℝ} {m : ℝ → ℕ} {J : Type*} {M : ℕ}

lemma shift_cancel {E : Type*} (u : ℝ) (f : J → ℝ → E) :
    shift u (shift (-u) f) = f := by ext; simp [shift]

namespace Boxes

variable (c : Boxes a b m M)

def V (n : ℤ) (f : J → ℝ → ℂ) (j : J) :=
  c.cluster n (laplace (f j))

def lift (n : ℤ) (f : J → ℝ → ℂ) (j : J) :=
  inverse (c.V n f j)

def edgeCost (a : ℝ) (l : ℕ) :=
  2^l * (2/(a - a/2) * 3^l)

lemma edgeCost_pos (ha : 0 < a) (l : ℕ) : 0 < edgeCost a l := by
  have : 0 < a - a/2 := by linarith
  unfold edgeCost; positivity

def liftCost (b : ℝ) (k : ℕ) := StripGaussian.cost b k * clusterCost b

lemma liftCost_pos (b : ℝ) (k : ℕ) : 0 < liftCost b k :=
  mul_pos (StripGaussian.cost_pos ..) clusterCost_pos

variable {f : J → ℝ → ℂ} (n : ℤ)

lemma analytic_box (hf : HasDecay a f) (j : J) :
    AnalyticOnNhd ℂ (laplace (f j)) (c.box n) :=
  fun _ hz => (hf.laplaceAt ((c.re_box n hz).trans_lt (half_lt_self c.pos)) j).analyticAt

def values (f : J → ℝ → ℂ) :=
  {r | r = 0 ∨ ∃ j, ∃ z ∈ c.edge n, r = ‖laplace (f j) z‖}

def peak (f : J → ℝ → ℂ) := sSup (c.values n f)

lemma rapid (hf : HasDecay a f) (l : ℕ) {r : ℝ} (hr : r ∈ c.values n f) :
    r ≤ (edgeCost a l * decayNorm a l f) / W n ^ l := by
  rcases hr with rfl | ⟨j,z,hz,rfl⟩
  · have := decayNorm_nonneg a l f
    have := edgeCost_pos c.pos l
    positivity
  have hw : W n ≤ 2*(2+‖z‖) := calc
    _ ≤ 2 * W z.im := W_close (by rw [abs_sub_comm]; exact c.im_edge n hz)
    _ ≤ _ := by unfold W; gcongr; exact Complex.abs_im_le_norm z
  rw [le_div_iff₀' (by positivity)]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (W_pos _).le hw l) (norm_nonneg _)).trans ?_
  rw [mul_pow, mul_assoc, edgeCost, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (hf.laplace_rapid (half_lt_self c.pos) (c.re_edge n hz) l j) (by positivity)

lemma le_peak (hf : HasDecay a f) {r : ℝ} (hr : r ∈ c.values n f) : r ≤ c.peak n f :=
  le_csSup ⟨_,fun _ => c.rapid n hf 0⟩ hr

lemma peak_nonneg (hf : HasDecay a f) : 0 ≤ c.peak n f := c.le_peak n hf (.inl rfl)

lemma peak_le {r : ℝ} (h : ∀ s ∈ c.values n f, s ≤ r) : c.peak n f ≤ r :=
  csSup_le ⟨0,.inl rfl⟩ h

lemma peak_rapid (hf : HasDecay a f) (l : ℕ) :
    c.peak n f ≤ (edgeCost a l * decayNorm a l f) / W n ^ l :=
  c.peak_le n (fun _ => c.rapid n hf l)

lemma peak_shift (hf : HasDecay a f) (t : ℝ) :
    c.peak n (shift (-t) f) ≤ exp (a*|t|) * c.peak n f := by
  apply c.peak_le
  rintro r (rfl|⟨j,z,hz,rfl⟩)
  · exact mul_nonneg (exp_pos _).le (c.peak_nonneg n hf)
  unfold shift
  rw [laplace_shift, norm_mul, Complex.norm_exp]
  refine mul_le_mul (exp_le_exp.mpr ?_) (c.le_peak n hf (.inr ⟨j,z,hz,rfl⟩))
    (norm_nonneg _) (exp_pos _).le
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  refine (le_abs_self _).trans ?_
  rw [abs_mul, abs_neg]
  exact mul_le_mul_of_nonneg_right ((c.re_edge n hz).trans (half_lt_self c.pos).le) (abs_nonneg _)

def amplitude (f : J → ℝ → ℂ) := clusterCost b * W n ^ M * c.peak n f

lemma amplitude_nonneg (hf : HasDecay a f) : 0 ≤ c.amplitude n f :=
  mul_nonneg (mul_nonneg clusterCost_pos.le (by positivity)) (c.peak_nonneg n hf)

variable (hm : LogSparse m D)
include hm

lemma gaussian (hf : HasDecay a f) (j : J) :
    StripGaussian b n (c.amplitude n f) (c.V n f j) :=
  ⟨c.b_pos, c.amplitude_nonneg n hf, fun _ hz =>
    c.cluster_analytic n hm (c.analytic_box n hf j) (hz.trans_lt (lt_add_one b)),
    fun _ hz => c.norm_cluster n hm hz (fun z hz => c.le_peak n hf (.inr ⟨j,z,hz,rfl⟩))⟩

lemma lift_decay (hf : HasDecay a f) : HasDecay b (c.lift n f) :=
  (StripGaussian.decay_and_norm (c.amplitude_nonneg n hf) (c.gaussian n hm hf)).1

lemma lift_norm (hf : HasDecay a f) (k : ℕ) :
    decayNorm b k (c.lift n f) ≤ liftCost b k * W n ^ (M+k) * c.peak n f := by
  refine ((StripGaussian.decay_and_norm (c.amplitude_nonneg n hf)
    (c.gaussian n hm hf)).2 k).trans_eq ?_
  rw [pow_add]
  unfold liftCost amplitude
  ring

lemma lift_jet (hf : HasDecay a f) (y : ℝ) (k : ℕ) (hk : k < m y) :
    (iy y ∈ c.inside n → jetC (c.lift n f) y k = jetC f y k) ∧
    (iy y ∉ c.inside n → jetC (c.lift n f) y k = 0) := by
  have he (j : J) : jetC (c.lift n f) y k j =
      iteratedDeriv k (c.V n f j) (iy y) :=
    (c.gaussian n hm hf j).jet (iy_ok c.b_pos y) k
  have ha (j : J) := (c.gaussian n hm hf j).analytic _ (iy_ok c.b_pos y).le
  constructor
  · intro hy
    funext j
    rw [he]
    have hf' := (hf.laplaceAt (iy_ok c.pos y) j).analyticAt
    rw [jetC, ← sub_eq_zero, ← iteratedDeriv_sub (ha j).contDiffAt hf'.contDiffAt]
    exact (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero ((ha j).sub hf')).mp
      (c.cluster_inside n hm (c.analytic_box n hf j) hy) k hk
  · intro hy
    funext j
    rw [he]
    exact (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (ha j)).mp
      (c.cluster_outside n hm (c.analytic_box n hf j) hy) k hk

omit hm in
lemma shift_jetC (ha : 0 < a) (hf : HasDecay a f) (t y : ℝ) (k : ℕ) (j : J) :
    jetC (shift t f) y k j =
      ∑ i ∈ Finset.range (k+1), ↑(k.choose i) * jetC f y i j *
        ((t : ℂ) ^ (k-i) * Complex.exp (t * iy y)) :=
  (hf.laplaceAt (iy_ok ha y) j).iterated_shift t k

lemma lift_jet_shift (hf : HasDecay a f) (t y : ℝ) (k : ℕ) (hk : k < m y) :
    (iy y ∈ c.inside n → jetC (shift t (c.lift n f)) y k = jetC (shift t f) y k) ∧
    (iy y ∉ c.inside n → jetC (shift t (c.lift n f)) y k = 0) := by
  have h (i : ℕ) (hi : i ∈ Finset.range (k+1)) :=
    c.lift_jet n hm hf y i (by rw [Finset.mem_range] at hi; omega)
  constructor
  · intro hy
    funext j
    rw [shift_jetC c.b_pos (c.lift_decay n hm hf), shift_jetC c.pos hf]
    exact Finset.sum_congr rfl (fun i hi => by rw [(h i hi).1 hy])
  · intro hy
    funext j
    rw [shift_jetC c.b_pos (c.lift_decay n hm hf)]
    exact Finset.sum_eq_zero (fun i hi => by rw [(h i hi).2 hy]; simp)

end Boxes

/-- Centered packets. Each `p n` written in the coordinates centered at `u n`.
The matching condition is deferred to the sum, assuming convergence. -/
public structure GoodPackets
    (a b : ℝ) (M : ℕ) (K : ℕ → ℕ → ℝ) (h : ℝ)
    (m : ℝ → ℕ) (f : J → ℝ → ℝ) (u : ℤ → ℝ)
    (v : ℤ → J → ℝ → ℂ) (p : ℤ → J → ℝ → ℝ) : Prop where
  decayV (n) : HasDecay b (v n)
  decay (n) : HasDecay b (p n)
  nonneg (n) : 0 ≤ p n
  bound (n : ℤ) (k l : ℕ) :
    max (decayNorm b k (v n)) (decayNorm b k (p n)) ≤
      K k l * exp (h + a*|u n| + ((M:ℝ)+k-l)*log (W n)) * decayNorm a l f
  jets {B} : 0 < B → DecaySeries B (fun n => shift (u n) (v n)) →
    DecaySeries B (fun n => shift (u n) (p n)) →
    JetMatch m (∑' n, shift (u n) (p n)) f
  label {i j} : f i = f j → ∀ n, p n i = p n j

namespace Boxes

variable (c : Boxes a b m M) (n : ℤ) (t : ℝ)

def scale (f : J → ℝ → ℂ) (k : ℕ) := W n ^ (M+k) * (exp (a*|t|) * c.peak n f)

lemma lift_shift (hm : LogSparse m D) {f : J → ℝ → ℂ} (hf : HasDecay a f) (k : ℕ) :
    decayNorm b k (c.lift n (shift (-t) f)) ≤ liftCost b k * c.scale n t f k := by
  refine (c.lift_norm n hm (hf.shift _) k).trans ?_
  rw [scale, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (c.peak_shift n hf t) (mul_nonneg (liftCost_pos ..).le (by positivity))

lemma scale_nonneg {f : J → ℝ → ℂ} (hf : HasDecay a f) (k : ℕ) : 0 ≤ c.scale n t f k :=
  mul_nonneg (by positivity) (mul_nonneg (exp_pos _).le (c.peak_nonneg n hf))

lemma scale_zero {f : J → ℝ → ℂ} (hf : HasDecay a f) (k : ℕ) :
    c.scale n t f 0 ≤ c.scale n t f k :=
  mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (one_le_W _) (by omega))
    (mul_nonneg (exp_pos _).le (c.peak_nonneg n hf))

lemma scale_rapid {f : J → ℝ → ℝ} (hf : HasDecay a f) (k l : ℕ) :
    c.scale n t (complexify f) k ≤
      edgeCost a l * exp (a*|t| + ((M:ℝ)+k-l)*log (W n)) * decayNorm a l f := by
  have hp := (c.peak_rapid n hf.ofReal l).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hf.norm_ofReal l) (edgeCost_pos c.pos l).le) (by positivity))
  rw [scale, exp_add, sub_mul, exp_sub, exp_nat_mul, ← Nat.cast_add, exp_nat_mul, exp_log (W_pos _)]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp (exp_pos _).le)
    (by positivity)).trans_eq (by ring)

def packetCost (b : ℝ) (C : ℕ → ℝ) (k : ℕ) := liftCost b k + liftCost b 0 * C k

lemma packetCost_pos (b : ℝ) {C : ℕ → ℝ} (h : ∀ k, 0 < C k) (k : ℕ) :
    0 < packetCost b C k :=
  add_pos (liftCost_pos ..) (mul_pos (liftCost_pos ..) (h k))

include c in
lemma packets (hm : LogSparse m D) (hs : ∀ y, m (-y) = m y)
    {q : Unit → ℝ → ℝ} (hq : Majorant b m q)
    {C : ℕ → ℝ} (hC : ∀ k, 0 < C k) {h : ℝ} (hh : 0 ≤ h)
    (hqm : ∀ k, decayNorm b k q ≤ C k * exp h)
    (u : ℤ → ℝ) :
    ∃ (v : _ → _) (p : _ → _), ∀ (f : J → ℝ → ℝ), HasDecay a f →
      GoodPackets a b M (fun k l => packetCost b C k * edgeCost a l) h m f u (v f) (p f) := by
  let F (f : J → ℝ → ℝ) (n) := shift (-u n) (complexify f)
  let v f n := c.lift n (F f n)
  let p f n := majorize (liftCost b 0 * c.scale n (u n) (complexify f) 0) q (v f n)
  refine ⟨v,p,fun f hf => ?_⟩
  have hF n : HasDecay a (F f n) := hf.ofReal.shift _
  have hv n : HasDecay b (v f n) := c.lift_decay n hm (hF n)
  have hvb n k := c.lift_shift n (u n) hm hf.ofReal k
  have hp n := hq.majorize_spec c.b_pos (hv n) (hvb n 0)
  refine ⟨hv,fun n => (hp n).2.1,fun n => (hp n).1, ?_, ?_, ?_⟩
  · intro n k l
    have hpacket :
        max (decayNorm b k (v f n)) (decayNorm b k (p f n)) ≤
          packetCost b C k * exp h * c.scale n (u n) (complexify f) k := by
      have us := mul_le_mul_of_nonneg_left (c.scale_zero n (u n) hf.ofReal k) (liftCost_pos b 0).le
      have hn := c.scale_nonneg n (u n) hf.ofReal k
      have ht := (hvb n k).trans
        (le_mul_of_one_le_left (mul_nonneg (liftCost_pos ..).le hn) (one_le_exp hh))
      refine (max_le (le_add_of_nonneg_right (mul_nonneg
        (mul_nonneg (liftCost_pos b 0).le (c.scale_nonneg n (u n) hf.ofReal 0))
        (decayNorm_nonneg ..))) ((hp n).2.2.2 k)).trans ?_
      refine (add_le_add ht (mul_le_mul us (hqm k)
        (decayNorm_nonneg ..) (mul_nonneg (liftCost_pos ..).le hn))).trans_eq ?_
      unfold packetCost
      ring
    refine hpacket.trans ((mul_le_mul_of_nonneg_left (c.scale_rapid n (u n) hf k l)
      (mul_nonneg (packetCost_pos b hC _).le (exp_pos _).le)).trans_eq ?_)
    rw [add_assoc h, exp_add h]
    ring
  · intro B hB hsv hsp
    refine JetMatch.clusters c.pos hB hs hsp hsv
      (fun n => (hp n).2.2.1.shift c.b_pos (hp n).2.1 (hv n).re (u n)) hf ?_
    intro y k hk
    obtain ⟨n,hn,hu⟩ := c.unique_inside y (by omega)
    have hz (l : ℤ) := c.lift_jet_shift l hm (hF l) (u l) y k hk
    refine ⟨n, ((hz n).1 hn).trans ?_, fun l hl => (hz l).2 fun he => hl (hu l he)⟩
    rw [show shift (u n) (F f n) = complexify f by exact shift_cancel ..]
    rfl
  · intro i j hij n
    have vv : v f n i = v f n j := by
      have : F f n i = F f n j := by funext; simp [F,shift,complexify,hij]
      simp [v,lift,V,this]
    funext
    simp [p,majorize,realPart,vv]

end Boxes
open Boxes

public theorem exists_packets (ha : 0 < a) (hab : a ≤ b) (hD : 0 < D) :
    ∃ (M : ℕ) (K : ℕ → ℕ → ℝ) (H : ℝ), (∀ k l, 0 < K k l) ∧ 0 < H ∧
      ∀ {m : ℝ → ℕ} {δ : ℝ}, (∀ y, m (-y) = m y) → LogSparse m D → ZeroGap m δ →
      ∀ {J : Type*} (u : ℤ → ℝ),
      ∃ (v : _ → _) (p : _ → _), ∀ (f : J → ℝ → ℝ), HasDecay a f →
        GoodPackets a b M K (H/δ) m f u (v f) (p f) := by
  have hb := ha.trans_le hab
  obtain ⟨M,hM⟩ := choose_boxes ha hab hD
  obtain ⟨H,hH,C,hC,hq⟩ := exists_majorant hb hD
  refine ⟨M, fun k l => packetCost b C k * edgeCost a l,H,fun k l =>
    mul_pos (packetCost_pos b hC k) (edgeCost_pos ha l),hH,?_⟩
  intro m δ hs hm hg J u
  obtain ⟨q,hq₁,hq₂⟩ := hq hm hg hs
  obtain ⟨c⟩ := hM m hm
  exact c.packets hm hs hq₁ hC (div_nonneg hH.le hg.pos.le) hq₂ u

end Interpolation
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1
