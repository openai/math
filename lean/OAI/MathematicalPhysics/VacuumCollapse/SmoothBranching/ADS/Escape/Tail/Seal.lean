module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Escape.Tail.Still
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastRootPrice

/-!
# Escape tail: the symbol test

After reduction to a halo and freezing, we check all positivity and
error requirements at the center using the hypotheses on the pen
and Hessian.

* `Center.wake_eq`: the term in the Poisson bracket from differentiating
  the mesh cutoff.
* `Center.push`: formula for the frozen symbol; this is where
  the global-symbol compensation and the actual patch calculation meet.
* `trade`: the inequality using the positivity margins.
* `Test.valid`: detailed checks for freezing on a halo.
* `vanish`: the final estimate.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Escape.Tail

set_option autoImplicit false

@[expose] public section

noncomputable section

section
open scoped Extensions.Matrix Ultra.Auction

open RM Micro Ultra
open Filter Topology
open scoped Matrix Matrix.Norms.Elementwise ComplexConjugate
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

variable {I J : Type}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Bracket rules -/

section

variable {z : PS 4} {q g r : PS 4 → ℝ} {a d : PS 4 → E}

lemma kick_right (q : PS 4 → ℝ) (e : a =ᶠ[𝓝 z] d) :
    kick q a z = kick q d z := by
  simp only [kick_eq, e.fderiv_eq]

lemma kick_product (hq : DifferentiableAt ℝ q z) (hg : DifferentiableAt ℝ g z)
    (e : r =ᶠ[𝓝 z] fun y => g y * q y) (a : PS 4 → E) :
    kick r a z = g z • kick q a z + q z • kick g a z := by
  simp only [kick_eq, ← map_smul, ← map_add]
  congr 1
  ext i <;>
    simp [stepX, stepP, px, pξ, e.fderiv_eq, fderiv_fun_mul hg hq] <;>
    ring

def base (f : V 4 → E) (z : PS 4) := f z.1

lemma base_diff {f : V 4 → E} (hf : DifferentiableAt ℝ f z.1) :
    DifferentiableAt ℝ (base f) z :=
  hf.comp z differentiableAt_fst

lemma base_apply {f : V 4 → E} (hf : DifferentiableAt ℝ f z.1) (v) :
    fderiv ℝ (base f) z v = fderiv ℝ f z.1 v.1 := by
  unfold base
  rw [fderiv_fun_comp z hf differentiableAt_fst, fderiv_fst]
  rfl

lemma coords (f : V 4 → E) (x v) : fderiv ℝ f x v = ∑ i, v i • pd i f x := by
  simp only [pd, ← map_smul, ← map_sum]
  congr 1
  ext; simp [Finset.sum_apply, Pi.single_apply]

variable {f : V 4 → ℝ}

lemma stepX_product (hf : DifferentiableAt ℝ f z.1) (hq : DifferentiableAt ℝ q z)
    (e : r =ᶠ[𝓝 z] fun y => base f y * q y) (i) :
    stepX r i z = f z.1 * stepX q i z := by
  simp [stepX, pξ, e.fderiv_eq, fderiv_fun_mul (base_diff hf) hq, base_apply hf]
  unfold base
  ring

lemma kick_base (hf : DifferentiableAt ℝ f z.1) (a : PS 4 → E) :
    kick (base f) a z = tick z.2 • fderiv ℝ a z (0, fun i => pd i f z.1) := by
  rw [kick_eq, ← map_smul]
  congr 1
  ext i <;> simp [stepX, stepP, px, pξ, base_apply hf, pd]

variable [Request] [Design]

lemma blow_add (ha : DifferentiableAt ℝ a z) (hd : DifferentiableAt ℝ d z) (q) :
    blow q (fun y => a y + d y) z = blow q a z + blow q d z := by
  simp [blow, fderiv_fun_add ha hd]

lemma blow_eq (q : PS 4 → ℝ) (a : PS 4 → E) (z) :
    blow q a z = kick q a z + (ratio * q z / 8) • px 0 a z := by
  rw [blow, kick_eq, px, ← map_smul, ← map_add]
  congr 1
  simp [Prod.smul_mk, wind, ratio, stepX, stepP]
  ext; simp [Pi.single_apply]

lemma blow_base {f : V 4 → E} (hf : DifferentiableAt ℝ f z.1) (q : PS 4 → ℝ) :
    blow q (base f) z =
      (∑ i, stepX q i z • pd i f z.1) + (ratio * q z / 8) • pd 0 f z.1 := by
  rw [blow_eq, kick_eq, base_apply hf, px, base_apply hf, coords]
  rfl

end

/-! ### Chart derivatives -/

lemma zero_dir (f : PS 4 → E) (z v : PS 4) (hd : DifferentiableAt ℝ f z)
    (h : ∀ t : ℝ, f (z + t • v) = f z) : fderiv ℝ f z v = 0 := by
  have g : HasDerivAt (fun t : ℝ => z + t • v) v 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add z)
  have r := hd.hasFDerivAt
  rw [show z = z + (0:ℝ) • v by simp] at r
  have a := r.comp_hasDerivAt _ g
  simp only [Function.comp_def, h, zero_smul, add_zero] at a
  exact a.unique (hasDerivAt_const _ _)

section
variable {s : Patch} {x p : V 4} {a : ESU → V 4 → E}

lemma time_chart (ha : DifferentiableAt ℝ (s.inChart a) (x, p))
    (h : ∀ t u y p, a (t, y) p = a (u, y) p) :
    px 0 (s.inChart a) (x, p) = 0 := by
  refine zero_dir _ _ _ ha fun t => ?_
  have e : space (x + t • Pi.single 0 1) = space x := by
    funext i
    simp [space]
  simp only [Patch.inChart, Patch.pt, Patch.freq, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_zero, add_zero, e]
  exact h _ _ _ _

variable [LocalGeoAPI]

lemma momentum_chart (ha : DifferentiableAt ℝ (s.inChart a) (x, p)) (v : V 4) :
    fderiv ℝ (s.inChart a) (x, p) (0, v) =
      fderiv ℝ (a (s.pt x)) (s.freq x *ᵥ p) (s.freq x *ᵥ v) := by
  let c := (s.cot x).mulVecLin.toContinuousLinearMap
  let w := s.freq x *ᵥ p
  have cf (p') : c (s.freq x *ᵥ p') = p' := by
    change s.cot x *ᵥ _ = _
    rw [Matrix.mulVec_mulVec, s.cot_freq, Matrix.one_mulVec]
  have hd : HasFDerivAt (fun r => (x, c r)) ((0 : V 4 →L[ℝ] V 4).prod c) w :=
    (hasFDerivAt_const x w).prodMk c.hasFDerivAt
  have hf : a (s.pt x) = s.inChart a ∘ (fun r => (x, c r)) := by
    funext r
    change _ = a _ (s.freq x *ᵥ s.cot x *ᵥ r)
    rw [Matrix.mulVec_mulVec, s.freq_cot, Matrix.one_mulVec]
  rw [show p = c w from (cf p).symm] at ha
  rw [hf, (ha.hasFDerivAt.comp w hd).fderiv]
  change _ = fderiv ℝ _ (x, c w) (0, c _)
  rw [cf, cf]

lemma site_time {f : ESU → E} {j : Site} (hf : CmAt ESU 1 f j.pt) :
    Ederiv 0 f j.pt = (8:ℝ)⁻¹ • j.partialAt f 0 := by
  rw [Site.pt, j.s.deriv_pt hf, Fin.sum_univ_succ]
  simp [Patch.freq, Patch.block, Site.partialAt, vecT_succ]

end

/-! ### Evaluation at a center -/

def Center (j : Site) := ‖j.x‖ ≤ rim 2

namespace Center
variable {j : Site} {p : V 4}

lemma sixth (h : Center j) : ‖j.x‖ < 1/6 := lt_of_le_of_lt h (rim_sixth 2)
lemma lip4 (h : Center j) : ‖j.x‖ < lip 4 := lt_of_le_of_lt h (rim_lip (by decide))
lemma quarter (h : Center j) : ‖j.x‖ ≤ 1/4 := h.sixth.le.trans (by norm_num)

variable [LocalGeoAPI]

lemma watch_side (h : Center j) : watch j.x = j.side := watch_eq h.sixth.le _

lemma cover_pd [Fintype I] (h : Center j) (M : Dye I I) (b i) :
    pd i (cover j.s M b) j.x = j.partialAt (M b) i := by
  have e : cover j.s M b =ᶠ[𝓝 j.x] (fun y => M b (j.s.pt y)) := by
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds h.lip4)]
      with y hy using cover_eq (le_of_lt hy) j.s M b
  rw [pd, e.fderiv_eq]
  rfl

variable [Request] [Design] [Moment]

lemma near (h : Center j) :
    (fun x => strip j.s (j.s.pt x)) =ᶠ[𝓝 j.x] petal := by
  filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds h.sixth)]
    with y hy using strip_pt j.s (le_of_lt hy)

lemma diff (h : Center j) : DifferentiableAt ℝ petal j.x :=
  ((j.s.cmAt_pt (by simp)).mp (strip_smooth j.s).cmAt).differentiableAt (by simp)
    |>.congr_of_eventuallyEq h.near.symm

lemma grad (h : Center j) :
    j.s.freq j.x *ᵥ (fun i => pd i petal j.x) =
      fun i => Ederiv i (strip j.s) j.pt := by
  funext i
  rw [Site.pt, j.s.deriv_pt (strip_smooth j.s).cmAt, h.near.fderiv_eq]
  rfl

lemma probe_product (h : Center j) (P : Pen) (hp : High p) :
    probe P j.s =ᶠ[𝓝 (j.x, p)] (fun z => base petal z * P.q j.s z) := by
  filter_upwards [continuous_fst.norm.continuousAt.eventually (gt_mem_nhds h.sixth),
    continuous_snd.continuousAt.eventually (high_open.mem_nhds hp)] with z hx hp
  have e : 1/4 ≤ |z.2 0| := by
    change High z.2 at hp
    unfold High tick at hp
    rw [abs_div, abs_neg, abs_of_pos (by norm_num : (0:ℝ)<8)] at hp
    linarith
  rw [probe, field_pt _ _ _ (le_of_lt hx), notch_one e, one_mul, base]

variable [Fintype I] [DecidableEq I] {B : Nib I J} {P : Pen}

lemma root (h : Center j) (B : Nib I J) (P : Pen) (hp : High p) :
    (load B P j.s).root j.x p = B.atSite j p := by
  simp only [Deck.root, load, blend, h.watch_side, cover_eq h.lip4.le,
    (bill_near j.s B.k (z := (j.x, p)) h hp).eq_of_nhds]
  rfl

lemma wing (h : Center j) (B : Nib I J) (P : Pen) (b i) :
    (load B P j.s).wing (some i) b j.x = j.partialAt (B.M b) i :=
  h.cover_pd _ _ _

lemma wing0 (h : Center j) (P : Pen) {b} (hb : CmAt ESU 1 (B.M b) j.pt) :
    (load B P j.s).wing none b j.x = (8:ℝ)⁻¹ • j.partialAt (B.M b) 0 := by
  change cover _ _ _ _ = _
  rw [cover_eq h.lip4.le]
  exact site_time hb

lemma gust (h : Center j) (B : Nib I J) (hp : High p)
    (hq : DifferentiableAt ℝ (P.q j.s) (j.x, p)) (i) :
    (load B P j.s).gust (some i) (j.x, p) =
      petal j.x * stepX (P.q j.s) i (j.x, p) :=
  stepX_product h.diff hq (h.probe_product _ hp) i

lemma gust0 (h : Center j) (B : Nib I J) (P : Pen) (hp : High p) :
    (load B P j.s).gust none (j.x, p) = petal j.x * (ratio * P.q j.s (j.x, p)) := by
  change _ * probe .. = _
  rw [(h.probe_product _ hp).eq_of_nhds, base]
  ring

end Center

/-! ### Computation of the frozen symbol -/

variable [Fintype I]

section
variable [Request] [Design] [Moment] [DecidableEq I]

def wake (B : Nib I J) (s : Patch) := kick (base petal) (bill s B.k)

def sideLoc (B : Nib I J) (j : Site) (y) := B.M j.side (j.s.pt y)

namespace Center

variable [LocalGeoAPI] {j : Site} {p : V 4} {B : Nib I J} {P : Pen}

lemma wake_eq (h : Center j) (hp : High p)
    (hk : DifferentiableAt ℝ (j.s.inChart B.k) (j.x, p)) :
    wake B j.s (j.x, p) = tick p • poisson B.k (band j.s) j.pt (j.freq p) := by
  have e := bill_near j.s B.k (z := (j.x, p)) h hp
  rw [wake, kick_right _ e, kick_base h.diff, momentum_chart hk,
    h.grad, coords, strip_poisson]
  rfl

lemma compensate (h : Center j) (hp : High p) (P : Pen)
    (hk : DifferentiableAt ℝ (j.s.inChart B.k) (j.x, p)) :
    bill j.s (owed B P j.s) (j.x, p) =
      P.mic j.pt (j.freq p) • wake B j.s (j.x, p) -
      ((debt - bonus * petal j.x) * P.cash j) • 1 := by
  have e := bill_near j.s (owed B P j.s) (z := (j.x, p)) h hp
  rw [e.eq_of_nhds, h.wake_eq hp hk]
  simp only [Patch.inChart, owed, paySymbol, award, tick_freq, neg_neg, coeffPay,
    strip_pt _ h.sixth.le, Pen.cash, cash, Site.pt, Site.freq]
  module

lemma essay (h : Center j) (hp : High p)
    (hk : DifferentiableAt ℝ (j.s.inChart B.k) (j.x, p))
    (hq : DifferentiableAt ℝ (P.q j.s) (j.x, p))
    (hs : ∀ t u y p, B.k (t, y) p = B.k (u, y) p) :
    (load B P j.s).essay (j.x, p) =
      petal j.x • blow (P.q j.s) (j.s.inChart B.k) (j.x, p) +
      P.diff j p • wake B j.s (j.x, p) +
      ((debt - bonus * petal j.x) * P.cash j) • 1 := by
  have e := bill_near j.s B.k (z := (j.x, p)) h hp
  simp only [load, Pi.sub_apply]
  rw [h.compensate hp _ hk,
    kick_product hq (base_diff h.diff) (h.probe_product P hp),
    kick_right (P.q _) e, blow_eq, time_chart hk hs, smul_zero, add_zero]
  simp only [Pen.diff, wake, base]
  rw [sub_smul]
  abel

lemma side_sum (h : Center j) (hp : High p)
    (hm : CmAt ESU 1 (B.M j.side) j.pt)
    (hd : DifferentiableAt ℝ (sideLoc B j) j.x)
    (hq : DifferentiableAt ℝ (P.q j.s) (j.x, p)) :
    (∑ i, (load B P j.s).gust i (j.x, p) • blend ((load B P j.s).wing i) j.x) =
      petal j.x • blow (P.q j.s) (base (sideLoc B j)) (j.x, p) := by
  simp only [Fintype.sum_option, blend, h.watch_side, h.gust0 _ _ hp, h.gust _ hp hq,
    h.wing, h.wing0 _ hm]
  rw [blow_base hd]
  simp only [mul_smul, ← Finset.smul_sum, Site.partialAt, pd]
  unfold sideLoc
  module

/-- At high temporal frequency, the deck's predicted symbol:
the wind derivative times the local mesh-square, plus the cutoff
derivative term (with a small-on-shell factor because of the
compensation), plus a scalar adjustment. -/
lemma push (h : Center j) (hp : High p)
    (hk : DifferentiableAt ℝ (bill j.s B.k) (j.x, p))
    (hq : DifferentiableAt ℝ (P.q j.s) (j.x, p))
    (hs : ∀ t u y p, B.k (t, y) p = B.k (u, y) p)
    (hm : CmAt ESU 1 (B.M j.side) j.pt) :
    (load B P j.s).push j.x p =
      petal j.x • blow (P.q j.s) (B.symb j) (j.x, p) +
      P.diff j p • wake B j.s (j.x, p) +
      ((debt - bonus * petal j.x) * P.cash j) • 1 := by
  have hk := hk.congr_of_eventuallyEq (bill_near j.s B.k (z := (j.x, p)) h hp).symm
  have hd : DifferentiableAt ℝ (sideLoc B j) j.x :=
    ((j.s.cmAt_pt (by simp)).mp hm).differentiableAt (by simp)
  rw [Deck.push, h.essay hp hk hq hs, h.side_sum hp hm hd hq,
    show B.symb j = (fun z => j.s.inChart B.k z + base (sideLoc B j) z) from rfl,
    blow_add hk (base_diff hd), smul_add]
  abel

end Center

end

/-! ### Trading a mode inequality on the symbol -/

lemma tone_add (v u w : I → ℂ) : tone v (u+w) = tone v u + tone v w := by
  simp [tone, dotProduct_add]

lemma tone_smul (v u : I → ℂ) (r : ℝ) : tone v (r • u) = r * tone v u := by
  simp [tone, dotProduct_smul]

lemma tone_self (v : I → ℂ) : tone v v = mag v := by
  simp [tone, dotProduct, mag, Complex.sq_norm, Complex.normSq_apply]

lemma tone_le (v u : I → ℂ) : |tone v u| ≤ Fintype.card I * (‖v‖ * ‖u‖) := by
  calc
    _ ≤ ‖star v ⬝ᵥ u‖ := Complex.abs_re_le_norm _
    _ ≤ ∑ i, ‖star v i * u i‖ := norm_sum_le ..
    _ ≤ ∑ _i : I, ‖v‖ * ‖u‖ := Finset.sum_le_sum fun i _ => by
      rw [norm_mul, Pi.star_apply, norm_star]
      gcongr
      · exact norm_le_pi_norm _ _
      · exact norm_le_pi_norm _ _
    _ = _ := by simp

lemma trade [DecidableEq I] {β η γ f c r d : ℝ} {A H W : Matrix I I ℂ}
    (hb : 0 ≤ β) (he : 0 ≤ η) (hf : 0 ≤ f) (hc : 0 ≤ c) (hr : c ≤ r)
    (hg : (β + η) * Fintype.card I ≤ γ)
    (e : A = f • H + d • W + ((β - η*f) * c) • 1) (v : I → ℂ) :
    max (β * (f*r+c) * mag v - tone v (A *ᵥ v)) 0 ≤
      f * max (r*γ * ‖v‖^2 - tone v (H *ᵥ v)) 0 +
        (Fintype.card I : ℝ)^2 * ‖W‖ * (|d| * ‖v‖) * ‖v‖ := by
  have hr' := hc.trans hr
  have hm := mag_nonneg v
  have h₁ : (β*r + η*c) * mag v ≤ r*γ * ‖v‖^2 := calc
    _ ≤ (β*r + η*r) * (Fintype.card I * ‖v‖^2) := by gcongr; exact mag_le v
    _ = r*((β + η) * Fintype.card I) * ‖v‖^2 := by ring
    _ ≤ _ := by gcongr
  have h₂ : -(d * tone v (W *ᵥ v)) ≤
      (Fintype.card I : ℝ)^2 * ‖W‖ * (|d| * ‖v‖) * ‖v‖ := calc
    _ ≤ |d * tone v (W *ᵥ v)| := neg_le_abs _
    _ ≤ |d| * (Fintype.card I * (‖v‖ * ‖W *ᵥ v‖)) := by
      rw [abs_mul]
      gcongr
      exact tone_le ..
    _ ≤ |d| * (Fintype.card I * (‖v‖ * (Fintype.card I * ‖W‖ * ‖v‖))) := by
      gcongr
      exact norm_vec ..
    _ = _ := by ring
  refine max_le ?_ (by positivity)
  simp only [e, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    tone_add, tone_smul, tone_self]
  linear_combination h₂ + f*h₁ + f * le_max_left (r*γ * ‖v‖^2 - tone v (H *ᵥ v)) 0

lemma step_deriv {q : PS 4 → ℝ} {x p : V 4}
    (hq : DifferentiableAt ℝ q (x, p)) (i : Fin 4) :
    stepX q i (x, p) = -fderiv ℝ (fun h => q (x, p + tick p • h)) 0 (Pi.single i 1) := by
  let f (h : V 4) := (x, p + tick p • h)
  have e : f 0 = (x, p) := by simp [f]
  have hf : HasFDerivAt f ((0 : V 4 →L[ℝ] V 4).prod (tick p • .id ℝ (V 4))) 0 :=
    (hasFDerivAt_const ..).prodMk (((hasFDerivAt_id ..).const_smul (tick p)).const_add p)
  rw [← e] at hq
  change _ = -fderiv ℝ (q ∘ f) 0 _
  rw [(hq.hasFDerivAt.comp _ hf).fderiv, e, stepX, pξ]
  change -tick p * _ = -fderiv ℝ q (x, p) (0, tick p • _)
  rw [neg_mul, ← smul_eq_mul, ← map_smul, Prod.smul_mk, smul_zero]
  rfl

/-! ### Validation -/

open Years

variable [Request] [Design]

def fund [Period] (P : Pen) (j : Site) :=
  petal j.x * P.margin j + P.cash j

def reserve [Period] (P : Pen) (j : Site) :=
  petal j.x * P.cash j

variable [Scene]

lemma toll_bounds (j : Hy Site) : faint ≤ toll j ∧ toll j ≤ coarse := by
  unfold toll; split
  · exact ⟨le_rfl, f2c⟩
  · exact ⟨f2c, le_rfl⟩

section
open scoped Years.TimePrice

lemma bonus_nn : Ev (0 ≤ bonus) := by unfold bonus; price []

lemma debt_lit : Lit debt := by
  unfold debt
  price [coarse_tag]

lemma fault : N ^ (-kap) ≺[faint] debt := by
  unfold debt
  price [faint_tag]

lemma enough (c : ℝ) : Ev ((debt + bonus) * c ≤ N ^ (-kap/500)) := by
  unfold debt bonus
  price []

end

variable [Span] [Fintype J]

-- Here we group exactly the main assumptions plus the location.

structure Test (B : Hy (Nib I J)) (P : Hy Pen) (j : Hy Site) : Prop where
  nib : Nib.OK B
  policy : Policy P
  polarity : Polarity B P
  center : Ev (Center j)
  active : Ev j.active

namespace Test

variable {B : Hy (Nib I J)} {P : Hy Pen} {j : Hy Site}
variable {p : Hy (V 4)}

lemma margin (h : Test B P j) : Margin P j := h.policy.margin j h.active

lemma signs (h : Test B P j) :
    Ev (0 ≤ petal j.x ∧ 0 ≤ P.cash j ∧ P.cash j ≤ P.margin j) := by
  filter_upwards [h.policy.rules, h.margin.rate_ge] with _ hn hr
  exact ⟨petal_nonneg _, hn.nonneg _, le_mul_of_one_le_right (hn.nonneg _) hr⟩

lemma scale (h : Test B P j) : P.rate j * reserve P j ≲[toll j] fund P j := by
  have e := h.signs
  unfold fund reserve
  unfold Pen.margin at *
  aprice [e, h.margin.rate_ge]

lemma qdiff (h : Test B P j) (hp : Ev (High p)) :
    Ev (DifferentiableAt ℝ (P.q j.s) (j.x, p)) := by
  filter_upwards [q_diff h.policy j.s, h.center, hp] with _ d c hp
  exact d _ c.quarter hp.ne

lemma regular (h : Test B P j) : Ev (∀ b, CmAt ESU 1 (B.M b) j.pt) := by
  filter_upwards [(h.nib.M true).smooth, (h.nib.M false).smooth] with _ ht hf
  rintro (_|_)
  · exact (hf.of_le (by simp)).cmAt
  · exact (ht.of_le (by simp)).cmAt

lemma step (h : Test B P j) (hp : Ev (High p)) (i) :
    stepX (P.q j.s) i (j.x, p) ≲[toll j] P.cash j := by
  have b := (h.margin.q p (hp.mono High.ne)).fderiv.clm_apply_const
    (.const ‖(Pi.single i 1 : V 4)‖) |>.val
  aprice [b, (h.qdiff hp).mono (fun hq => step_deriv hq i)]

variable [LocalGeoAPI] [DecidableEq I]

lemma gust (h : Test B P j) (hp : Ev (High p)) (i) :
    (load B P j.s).gust i (j.x, p) ≲[toll j] reserve P j := by
  unfold reserve
  cases i with
  | none =>
    have b := (h.margin.q p (hp.mono High.ne)).val
    simp only [smul_zero, add_zero] at b
    aprice [b, (h.center.and hp).mono (fun e => e.1.gust0 B P e.2)]
  | some i =>
    aprice [h.step hp i, (h.center.and (hp.and (h.qdiff hp))).mono
      (fun e => e.1.gust B e.2.1 e.2.2 i)]

lemma cross [LocalSobAPI] (h : Test B P j) (hw : Ev (j.x 3 = 0)) :
    OMB (toll j) 1 1 (bridge (inkstone j.x (scalar (I := I) (load B P j.s).cut))) (fund P j) := by
  have c := (nick_fine (I := I) h.policy h.active (h.center.mono Center.sixth) hw 0).mul
    (lead_drum.elev (0 - 1))
  rw [sub_add_cancel, temp_zero] at c
  exact c.trans (by unfold fund; aprice [h.signs])

end Test

omit [Request] [Design] [Scene] [Span] in
lemma wall_site [LocalGeoAPI] {j : Hy Site} (hw : Ev (j.x 3 = 0)) : Ev j.wall := by
  filter_upwards [hw] with _ e
  rw [Site.wall, Site.pt, j.s.z_pt, e, mul_zero, mul_zero]

namespace Test

variable [LocalGeoAPI] [DecidableEq I]
variable {B : Hy (Nib I J)} {P : Hy Pen} {j : Hy Site}

lemma jump (h : Test B P j) (hw : Ev (j.x 3 = 0)) :
    ‖diffSide (load B P j.s).sides j.x‖ ≺₀[toll j] debt := by
  rw [toll, ite_eq_left (wall_site hw)]
  have e : Ev (‖diffSide (load B P j.s).sides j.x‖ = ‖B.M false j.pt - B.M true j.pt‖) := by
    filter_upwards [h.center] with _ c
    simp only [diffSide, load, Pi.sub_apply, cover_eq c.lip4.le, Site.pt]
  aprice [e, (h.polarity.stitch _ h.active).jump (wall_site hw), fault]

lemma shift (h : Test B P j) (hw : Ev (j.x 3 = 0)) (i) :
    ‖diffSide ((load B P j.s).wing i) j.x‖ ≺₀[toll j] P.rate j * debt := by
  rw [toll, ite_eq_left (wall_site hw)]
  let l := i.getD 0
  have e : Ev (‖diffSide ((load B P j.s).wing i) j.x‖ ≤
      ‖j.partialAt (B.M false) l - j.partialAt (B.M true) l‖) := by
    filter_upwards [h.center, h.regular] with _ c r
    unfold l
    rw [diffSide, Pi.sub_apply]
    cases i with
    | some i => rw [c.wing, c.wing]; exact le_rfl
    | none =>
      rw [c.wing0 _ (r _), c.wing0 _ (r _), ← smul_sub, norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) (by norm_num)
  aprice [e, (h.polarity.stitch _ h.active).jump_deriv (wall_site hw) l, fault]

variable [LocalSobAPI] [BealsAPI] [SymbolAPI]
variable {p : Hy (V 4)}

omit [DecidableEq I] in
lemma wake_bound (h : Test B P j) (p : Hy (V 4)) :
    ‖wake B j.s (j.x, p)‖ ≲[toll j] 1 := by
  have k := (Silk.posOnly (coeff_petal faint)).kick (silk_bill j.s h.nib.vac)
  simpa only [Real.rpow_zero] using! (k.mono_budget (toll_bounds j).1).val (j.x, p)

lemma deficit (h : Test B P j) (hp : Ev (High p)) (v : Hy (I → ℂ)) :
    max (debt * fund P j * mag v - tone v ((load B P j.s).push j.x p *ᵥ v)) 0
      ≲[toll j] fund P j * (‖v‖ * ‖(load B P j.s).root j.x p *ᵥ v‖) := by
  have e : Ev (max (debt * fund P j * mag v - tone v ((load B P j.s).push j.x p *ᵥ v)) 0 ≤
      petal j.x * max (P.margin j * N ^ (-kap/500) * ‖v‖^2 -
        tone v (blow (P.q j.s) (B.symb j) (j.x, p) *ᵥ v)) 0 +
      (Fintype.card I : ℝ)^2 * ‖wake B j.s (j.x, p)‖ * (|P.diff j p| * ‖v‖) * ‖v‖) := by
    filter_upwards [h.center, hp, (silk_bill j.s h.nib.vac).cd 1, h.qdiff hp, h.nib.stationary,
      h.regular, debt_ok.1, bonus_nn, h.signs, enough (Fintype.card I)]
      with _ c hp k q s m hb he hn hg
    exact trade hb.le he hn.1 hn.2.1 hn.2.2 hg
      (c.push hp (k.differentiable (by simp) _) q s (m _)) v
  have e' : Ev (‖(load B P j.s).root j.x p *ᵥ v‖ = ‖B.atSite j p *ᵥ v‖) := by
    filter_upwards [h.center, hp] with _ c hp
    rw [c.root _ _ hp]
  have ht := hp.mono High.ne
  unfold tone fund at e ⊢
  aprice [e, e', h.signs, h.wake_bound p,
    h.polarity.deficit _ h.active p ht v, h.polarity.mismatch _ h.active p ht v]

lemma valid (h : Test B P j) :
    Deck.Valid (load B P j.s) j.x (toll j) debt (fund P j) (P.rate j) (reserve P j) :=
  ⟨(toll_bounds j).2, debt_lit, by unfold fund; aprice [h.signs], h.margin.rate_ge,
    h.scale, h.jump, h.shift, h.cross, fun i _ hp => h.gust hp i, fun _ => h.deficit⟩

end Test

/-- Vanishing of the temporal tail under the symbol positivity assumptions. -/
theorem vanish [LocalGeoAPI] [LocalSobAPI] [BaseAPI] [RoughAPI] [SymbolAPI]
    [SymbolAlg] [BealsAPI] [PaneAPI] [Sparse] [Pace] [GoodSpan] [Timing]
    {B : Hy (Nib I J)} {P : Hy Pen} {z : Hy (CField I)}
    (hb : Nib.OK B) (hp : Policy P) (ho : Polarity B P) (hz : Residual B z) :
    Moot (gate target z) := by
  classical
  by_contra h
  obtain ⟨s, hs, u, R, y, hu, hd, hl⟩ := to_deck hb hp hz h
  have hc : Ev (Center ⟨s, y⟩) := hu.center
  have t : Test B P ⟨s, y⟩ :=
    ⟨hb, hp, ho, hc, (hs.and hc).mono fun e => e.1.site e.2.quarter⟩
  exact t.valid.excludes (load_good s hb hp) hu hd hl

end

open Years RM

theorem provide [LocalGeoAPI] [LocalSobAPI] [BaseAPI] [RoughAPI] [SymbolAPI]
    [SymbolAlg] [BealsAPI] [PaneAPI]
    [Request] [Design] [Scene] [Sparse] [Pace] [Timing] :
    TailAPI := ⟨vanish⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Escape.Tail.provide

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Escape.Tail
