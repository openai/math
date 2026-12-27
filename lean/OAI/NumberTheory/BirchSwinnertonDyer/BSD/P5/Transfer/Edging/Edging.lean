module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.WindowCtrl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Long.Core
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Price
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PaddingCut

/-!
# Analytic estimates for padding the endpoint window

The profile comes with fixed derivative-growth exponent through all orders.
Use exponential types; diagonal slowdown on constants.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer.Edging

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound P2 P4 P3.Stars Long Real Horizon

/-- One-sided exponential type. -/
def RateAt (a : ℝ) (f : Horizon → ℝ) : Prop :=
  ∃ c : ℝ, 0 ≤ c ∧ ∀ h, f h ≤ c * exp (a * h.T)

namespace RateAt
variable {f g : Horizon → ℝ} {a b : ℝ}

lemma le (q : RateAt a g) (w : ∀ h, f h ≤ g h) : RateAt a f :=
  let ⟨c,hc,t⟩ := q
  ⟨c,hc,fun h => (w h).trans (t h)⟩

lemma mono (q : RateAt a f) (ab : a ≤ b) : RateAt b f :=
  let ⟨c,hc,t⟩ := q
  ⟨c,hc,fun h => (t h).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ab h.pos.le)) hc)⟩

lemma scale (q : RateAt a f) {d : ℝ} (nd : 0 ≤ d) : RateAt a (fun h => d * f h) :=
  let ⟨c,hc,t⟩ := q
  ⟨d*c,mul_nonneg nd hc,fun h => by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (t h) nd⟩


lemma offset (q : RateAt a f) (b : ℝ) :
    RateAt (b+a) (fun h => exp (b * h.T) * f h) :=
  let ⟨c,hc,t⟩ := q
  ⟨c,hc,fun h => by
    rw [add_mul,exp_add,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (t h) (exp_pos _).le⟩

lemma expLin (q : RateAt a f) (nf : ∀ h, 0 ≤ f h) : ExpLin T f :=
  let ⟨c,_,t⟩ := q
  ((ExpLin.const T c).mul ((Lin.refl T).const_mul a).exp).of_le'
    (fun h => (abs_of_nonneg (nf h)).le.trans (t h))

lemma bounded (q : RateAt 0 f) : ∃ c, ∀ h, f h ≤ c := by
  obtain ⟨c,-,t⟩ := q
  exact ⟨c,by simpa using t⟩

end RateAt

def Climbs (e : Horizon → ℕ) : Prop :=
  ∀ k, ∃ r, ∀ h, r ≤ h.T → k ≤ e h

lemma climbs (C : ℕ → ℕ → ℝ) :
    ∃ e, Climbs e ∧ ∀ j, RateAt 0.2 (fun h => C (e h) j) := by
  classical
  let e h := Nat.findGreatest (fun k => ∀ j ≤ k, C k j ≤ exp (0.2*T h)) ⌊T h⌋₊
  refine ⟨e,fun k => ?_,fun j => ?_⟩
  · obtain ⟨d,hd⟩ := ((Set.finite_Iic k).image (C k)).bddAbove
    refine ⟨max k (5*d),fun h hh => Nat.le_findGreatest (Nat.le_floor ((max_le_iff.mp hh).1)) ?_⟩
    exact fun j hj => (hd (Set.mem_image_of_mem _ hj)).trans
      (le_trans (by linarith [(max_le_iff.mp hh).2]) (add_one_le_exp _))
  · obtain ⟨d,hd⟩ := ((Set.finite_Iic j).image (fun k => C k j)).bddAbove
    refine ⟨max 1 d,zero_le_one.trans (le_max_left ..),fun h => ?_⟩
    rcases le_or_gt (e h) j with w|w
    · exact (hd (Set.mem_image_of_mem _ w)).trans ((le_max_right ..).trans
        (le_mul_of_one_le_right (zero_le_one.trans (le_max_left ..)) (one_le_exp (by linarith [h.pos]))))
    · exact le_trans (Nat.findGreatest_of_ne_zero (show _ = e h from rfl) (by omega) j w.le)
        (le_mul_of_one_le_left (exp_pos _).le (le_max_left ..))

lemma Climbs.flat {e : Horizon → ℕ} (ce : Climbs e)
    {f : Horizon → ℝ} {c : ℝ} (nc : 0 ≤ c)
    (q : ∀ h, |f h| ≤ c * exp (-↑(e h) * h.T)) :
    Flat T f := by
  intro M
  obtain ⟨k,hk⟩ := exists_nat_gt M
  obtain ⟨r,hr⟩ := ce k
  refine ⟨c * exp (M + |M| * |r|),fun h => (q h).trans ?_⟩
  rw [mul_assoc,← exp_add,pace,abs_of_pos h.pos]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) nc
  rcases le_total r h.T with a|a
  · linarith [mul_le_mul_of_nonneg_right
      (hk.le.trans (Nat.cast_le.mpr (hr h a))) h.pos.le,
      mul_nonneg (abs_nonneg M) (abs_nonneg r)]
  · linarith [mul_le_mul (le_abs_self M) (a.trans (le_abs_self _)) h.pos.le (abs_nonneg M),
      mul_nonneg (show (0:ℝ) ≤ e h by positivity) h.pos.le]

lemma slow (f : ℕ → Horizon → ℝ) (m : ℕ → Horizon → ℝ) (r : ℕ → ℕ → Horizon → ℝ)
    (a : ℝ)
    (q : ∀ k, RateAt (-1-↑k) (fun h => |f k h|))
    (s : ∀ k, RateAt (-3.2) (m k))
    (t : ∀ k j, RateAt a (r k j)) :
    ∃ e : Horizon → ℕ,
      Flat T (fun h => f (e h) h) ∧
      RateAt (-3) (fun h => m (e h) h) ∧
      ∀ j, RateAt (1+a) (fun h => r (e h) j h) := by
  choose F nF hF using q
  choose M nM hM using s
  choose R nR hR using t
  obtain ⟨e,ce,v⟩ := climbs (fun k => fun
    | 0 => F k
    | 1 => M k
    | j+2 => R k j)
  refine ⟨e,?_,?_,fun j => ?_⟩
  · obtain ⟨c,nc,w⟩ := (v 0).mono (b:=1) (by norm_num)
    refine ce.flat nc (fun h => (hF _ _).trans ((mul_le_mul_of_nonneg_right
      (w h) (exp_pos _).le).trans ?_))
    rw [mul_assoc,← exp_add]
    exact le_of_eq (by ring_nf)
  · exact (((v 1).offset (-3.2)).mono (by norm_num)).le (fun h => (hM _ _).trans (mul_comm ..).le)
  · rw [add_comm]
    exact (((v (j+2)).mono (b:=1) (by norm_num)).offset a).le (fun h => (hR _ _ _).trans (mul_comm ..).le)


def endpoint (h : Horizon) : Window := h.P.window 0

def stripe (x : Window) : Seam := Spoke.seam (fun _ => x)

lemma stripe_apply (x : Window) (z) : stripe x z = x z.t :=
  (Spoke.Valid.const x).apply z

lemma stripe_level (x : Window) (F : Level) : (stripe x).AtLevel F :=
  (Spoke.AtLevel.const F x).profile

def debt (h : Horizon) : Seam := -stripe (endpoint h)

variable (h : Horizon)

private lemma endpoint_eq (x : ℝ) :
    endpoint h x =
      h.P.scale * (1 + Rope.width 0 * exp (-x)) *
      trPlateau (-0.1) (-0.05) (h.T + 0.05) (h.T + 0.1) x := by
  change _ * Window.plateau (-0.05) (h.T + 0.05) 0.05 x = _
  rw [Window.plateau_apply (by norm_num),trPlateau,trStep,trStep,_root_.ite_eq_left (by norm_num),_root_.ite_eq_left (by linarith)]
  ring_nf

lemma endpoint_support {x} (ne : endpoint h x ≠ 0) :
    x ∈ Set.Ioo (-0.1) (h.T + 0.1) := by
  rw [endpoint_eq] at ne
  exact trPlateau.support_subset (right_ne_zero_of_mul ne)

lemma debt_apply (z : TimeAxis) : debt h z = - endpoint h z.t :=
  congrArg Neg.neg (stripe_apply _ _)

open P1

private def skirt : GQ → ℝ → ℝ :=
  (fun _ t => exp (0.5*t)) + Rope.width 0 • (fun _ t => exp (-0.5*t))

private def patch : GQ → ℝ → ℝ :=
  fun _ => trPlateau (-0.1) (-0.05) (h.T + 0.05) (h.T + 0.1)

private lemma signal :
    (debt h).signal = (-h.P.scale) • (skirt * patch h) := by
  ext g t
  change exp (t / 2) * debt h ⟨t,g⟩ =
    (-h.P.scale) * ((exp (0.5*t) + Rope.width 0 * exp (-0.5*t)) * patch h g t)
  simp only [debt_apply,endpoint_eq,patch]
  rw [show -0.5*t = t/2 + (-t) by ring,show 0.5*t = t/2 by ring,exp_add]
  ring

private lemma skirt_decay : HasDecay (-0.5) skirt :=
  ((HasDecay.exp 0.5).mono (by norm_num)).add
    (((HasDecay.exp (-0.5)).mono (by norm_num)).const_smul _)

private lemma patch_decay : HasDecay 0 (patch h) := (decay_trPlateau ..).1

private lemma patch_norm (k : ℕ) : decayNorm 0 k (patch h) ≤ plateauCost k 20 20 :=
  ((decay_trPlateau ..).2 k).trans (by
    exact le_of_eq (congrArg₂ (plateauCost k) (by norm_num) (by
      rw [show h.T + 0.1 - (h.T + 0.05) = 0.05 by ring]; norm_num)))


lemma debt_rate (k : ℕ) :
    RateAt 0.8 (fun h => (debt h).decayNorm 0.1 k) := by
  let x := 2 ^ k * decayNorm (-0.5) k skirt
  have nx : 0 ≤ x := mul_nonneg (by positivity) (decayNorm_nonneg ..)
  refine ⟨b₀/100 * (x * plateauCost k 20 20),
    mul_nonneg (by have := b₀_pos; positivity) (mul_nonneg nx (plateauCost_nonneg ..)),?_⟩
  intro h
  have d := skirt_decay.mul (patch_decay h)
  have w : HasDecay (-0.5 + 0) (debt h).signal := by
    rw [signal]
    exact d.const_smul _
  rw [mul_comm]
  refine (w.norm_weight (exp_pos (0.8*h.T)).le (fun g t ne => ?_) k).trans
    (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le)
  · change _ * debt h ⟨t,g⟩ ≠ 0 at ne
    rw [debt_apply] at ne
    obtain ⟨l,r⟩ := endpoint_support h (x:=t)
      (neg_ne_zero.mp (right_ne_zero_of_mul ne))
    rw [exp_le_exp]
    cases abs_cases t <;> linarith [h.one_le]
  · rw [signal]
    refine (d.norm_const_smul _ k).trans (mul_le_mul ?_
      ((skirt_decay.norm_mul (patch_decay h) k).trans
        (mul_le_mul_of_nonneg_left (patch_norm h k) nx))
      (decayNorm_nonneg ..) (by linarith [b₀_pos]))
    simpa [abs_of_pos h.P.scale_pos] using h.scale_le

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer.Edging
