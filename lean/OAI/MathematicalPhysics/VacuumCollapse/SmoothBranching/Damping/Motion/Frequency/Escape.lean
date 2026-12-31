module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Damping.Motion.Frequency.Frequency

/-!
# Escape functions

We build escape functions from the chamber rates, and recover rates
from any certificate.

* Use the smooth frequency on the paced phase space from `Frequency`;
  here we supply the cavity prescription from a clock, and construct
  homogeneous even extensions off the cone.
* In the reverse direction, along any chamber segment we use a
  bounded correcting term obtained by transforming the macro
  variable. This gives the rate estimate directly (see `pay_path`).

-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Damping.Motion.Frequency

set_option autoImplicit false

section
open scoped VacuumCollapse.Extensions.Matrix
open Driver Cyl Real Set Function Filter
open Bichar hiding shift domain
open scoped Matrix.Norms.Elementwise Topology ContDiff Matrix
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

/-! ## Thickening the cone -/

variable {M : Model} {r s : ℝ} {y : Full} {z : Pt}

def proximity (M : Model) (y : Full) := quadratic M.g y / rad y.2 ^ 2

def bulk (y : Full) := rad y.1 * rad y.2

structure Scaffold (M : Model) (b : Full → ℝ) : Prop where
  pos : ∀ y, Future M.g y → 0 < b y
  cd : ∀ n ∈ M.orders, ∀ y ∈ whole 4, ContDiffAt ℝ n b y
  law : ∀ y ∈ whole 4, ∀ r s, Pair M.p r s → b (dilate r s y) = r * s * b y

theorem bulk_pos (hy : y ∈ whole 4) : 0 < bulk y :=
  mul_pos (rad_pos_iff.mpr hy.1) (rad_pos_iff.mpr hy.2)

theorem scaffold_bulk (M : Model) : Scaffold M bulk :=
  ⟨fun _ hy => bulk_pos hy.mem, fun _ _ _ hy =>
    ((contDiffAt_rad hy.1).comp _ contDiffAt_fst).mul
      ((contDiffAt_rad hy.2).comp _ contDiffAt_snd), fun _ _ _ _ p => by
        rw [bulk, bulk, dilate, rad_scale p.pos, rad_scale p.second]; ring⟩

variable {n : ℕ}

theorem Model.metric_cd (hn : n ∈ M.orders) {x} (hx : x ∈ X) :
    ContDiffAt ℝ n M.g x := (M.cd n hn _ hx).of_le le_self_add

theorem cd_proximity (hn : n ∈ M.orders) (hy : y ∈ whole 4) :
    ContDiffAt ℝ n (proximity M) y :=
  (M.ok.cd_quadratic hy.1 (Model.metric_cd hn hy.1)).div
    (((contDiffAt_rad hy.2).comp _ contDiffAt_snd).pow 2)
    (pow_ne_zero _ (rad_pos_iff.mpr hy.2).ne')

theorem cont_raising (M : Model) (hy : y ∈ whole 4) :
    ContinuousAt (raising M.g) y :=
  (M.ok.cd_raising hy.1 (M.ok.cd _ hy.1)).continuousAt

theorem cd_drop (n : ℕ) (y) : ContDiffAt ℝ n drop y :=
  contDiffAt_fst.prodMk (contDiff_sp.contDiffAt.comp y contDiffAt_snd.neg)

namespace Model

variable (M : Model)

theorem met_scale (p : Pair M.p r s) (x : V 4) : met M.g (r • x) = met M.g x := by
  rcases p.first with e|e
  · rw [e, one_smul]
  · rw [e]
    change met M.g (dy _ _) = _
    unfold met
    rw [M.echo]

theorem inject_dilate (p : Pair M.p r s) (z : Pt) :
    inject M.g (dilate r s z) = dilate r s (inject M.g z) := by
  rw [inject, dilate, M.met_scale p, wav_smul _ _ p.second.le, ← smul_neg]
  rfl

theorem raising_dilate (p : Pair M.p r s) (y : Full) :
    raising M.g (dilate r s y) = s * raising M.g y := by
  rw [raising, dilate, M.met_scale p, Matrix.mulVec_smul]
  rfl

theorem prox_dilate (p : Pair M.p r s) (y : Full) :
    proximity M (dilate r s y) = proximity M y := by
  rw [proximity, quadratic, dilate, M.met_scale p, bil_smul_smul, rad_scale p.second,
    mul_pow, mul_div_mul_left _ _ (pow_ne_zero _ p.second.ne')]
  rfl

end Model

theorem drop_dilate (r s : ℝ) (y : Full) :
    drop (dilate r s y) = dilate r s (drop y) := by simp [drop, dilate, ← smul_neg, sp_smul]

variable {b : Full → ℝ}

def Safe (M : Model) (b : Full → ℝ) (y : Full) :=
  raising M.g y < 0 ∨ 0 < raising M.g y ∧ Dom (drop y) ∧ 0 < b y

def Tube (M : Model) (b : Full → ℝ) (a : ℝ) :=
  ∀ y ∈ whole 4, |proximity M y| ≤ a → Safe M b y

theorem Scaffold.tube (h : Scaffold M b) : ∃ a > 0, Tube M b a := by
  have ev : ∀ᶠ a in 𝓝 0, Tube M b a := by
    apply uniform M.pos
    · intro a y hy r s p
      dsimp
      have d : Dom (dilate r s (drop y)) ↔ Dom (drop y) := by
        refine ⟨fun hz => ⟨?_, ?_⟩, p.dom⟩
        · exact fun e => hz.x (by simp [dilate, e])
        · exact fun e => hz.p (by simp [dilate, e])
      rw [M.prox_dilate p, Safe, M.raising_dilate p, drop_dilate, d, h.law y hy _ _ p]
      have e : s * raising M.g y < 0 ↔ raising M.g y < 0 := by
        simpa using mul_lt_mul_iff_right₀ (b := raising M.g y) (c := 0) p.second
      rw [e, mul_pos_iff_of_pos_left p.second, mul_pos_iff_of_pos_left (mul_pos p.pos p.second)]
      rfl
    · intro y hy
      by_cases q : quadratic M.g y = 0
      · suffices s : ∀ᶠ w in 𝓝 y, Safe M b w from
          (continuousAt_snd.eventually s).mono fun _ hz _ => hz
        rcases (M.ok.raising_ne hy q).lt_or_gt with e|e
        · exact ((cont_raising M hy).eventually (gt_mem_nhds e)).mono fun _ => Or.inl
        · have f : Future M.g y := ⟨hy.1, q, e⟩
          filter_upwards [(cont_raising M hy).eventually (lt_mem_nhds e),
            (cd_drop 1 y).continuousAt.eventually (M.ok.dom_drop f).eventually,
            (h.cd _ M.one _ hy).continuousAt.eventually (lt_mem_nhds (h.pos y f))]
            with w e d p using Or.inr ⟨e, d, p⟩
      · have e : 0 < |proximity M y| :=
          abs_pos.mpr (div_ne_zero q (pow_ne_zero _ (rad_pos_iff.mpr hy.2).ne'))
        have c : ContinuousAt (fun w : ℝ × Full => proximity M w.2) (0, y) :=
          ContinuousAt.comp (f := Prod.snd) (x := ((0 : ℝ), y))
            (cd_proximity (M := M) M.one hy).continuousAt continuousAt_snd
        exact (continuousAt_fst.eventually_lt c.abs e).mono fun _ h h' => (h.not_ge h').elim
  exact ((frequently_gt_nhds _).and_eventually ev).exists

/-! ## Extension -/

def reference (M : Model) (b : Full → ℝ) (z : Pt) := log (b (inject M.g z))

theorem Scaffold.log_dilate (h : Scaffold M b) (p : Pair M.p r s) (hy : y ∈ whole 4)
    (ne : b y ≠ 0) :
    log (b (dilate r s y)) = log (b y) + (log r + log s) := by
  rw [h.law y hy _ _ p, log_mul (mul_pos p.pos p.second).ne' ne,
    log_mul p.pos.ne' p.second.ne', add_comm]

theorem Scaffold.reg (h : Scaffold M b) : Reg M 1 (reference M b) :=
  ⟨fun n hn z hz =>
    ((h.cd n hn _ (M.ok.future hz).mem).comp z
      (M.ok.cd_inject hz (Model.metric_cd hn hz.x))).log (h.pos _ (M.ok.future hz)).ne',
   fun z hz _ _ p => by
    rw [one_mul, reference, M.inject_dilate p]
    exact h.log_dilate p (M.ok.future hz).mem (h.pos _ (M.ok.future hz)).ne'⟩

def flipK (y : Full) : Full := (y.1, -y.2)

def cutoff (M : Model) (a : ℝ) (y : Full) :=
  smoothTransition (2 - (2 * proximity M y / a) ^ 2)

def patch (M : Model) (b : Full → ℝ) (f : Scalar) (a : ℝ) (y : Full) :=
  if 0 < raising M.g y then
    cutoff M a y * ((log (b y) - log (bulk y)) + (f - reference M b) (drop y))
  else 0

def extend (M : Model) (b : Full → ℝ) (f : Scalar) (a : ℝ) (y : Full) :=
  log (bulk y) + (patch M b f a y + patch M b f a (flipK y))

variable {a ν : ℝ} {f : Scalar}

theorem flip_mem (hy : y ∈ whole 4) : flipK y ∈ whole 4 :=
  ⟨hy.1, neg_ne_zero.mpr hy.2⟩

theorem prox_flip (M : Model) (y) : proximity M (flipK y) = proximity M y := by
  simp [proximity, quadratic, flipK, bil_neg_left, bil_neg_right]

theorem raising_flip (M : Model) (y) : raising M.g (flipK y) = -raising M.g y := by
  simp [raising, flipK, Matrix.mulVec_neg]

theorem cutoff_zero (ha : 0 < a) (hp : a < |proximity M y|) : cutoff M a y = 0 := by
  have e : 2 ≤ |2 * proximity M y / a| := by
    rw [abs_div, abs_of_pos ha, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), le_div_iff₀ ha]
    gcongr
  apply smoothTransition.zero_of_nonpos
  nlinarith only [sq_abs (2 * proximity M y / a), e]

theorem cutoff_one (ha : 0 < a) (hp : |proximity M y| ≤ a / 2) : cutoff M a y = 1 := by
  have e : |2 * proximity M y / a| ≤ 1 := by
    rw [abs_div, abs_of_pos ha, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), div_le_iff₀ ha]
    linarith only [hp]
  apply smoothTransition.one_of_one_le
  nlinarith only [abs_le.mp e]

structure Build (M : Model) (b : Full → ℝ) (f : Scalar) (ν a : ℝ) : Prop where
  sc : Scaffold M b
  pos : 0 < a
  tube : Tube M b a
  tuned : Tuned M ν f

namespace Build
variable (h : Build M b f ν a)
include h

theorem patch_law (hy : y ∈ whole 4) (p : Pair M.p r s) :
    patch M b f a (dilate r s y) = patch M b f a y := by
  have eq : cutoff M a (dilate r s y) = cutoff M a y := by
    rw [cutoff, M.prox_dilate p]; rfl
  simp only [patch, M.raising_dilate p, mul_pos_iff_of_pos_left p.second, eq]
  split
  next hp =>
    by_cases pin : |proximity M y| ≤ a
    · obtain ⟨_, d, bp⟩ := (h.tube y hy pin).resolve_left hp.not_gt
      rw [h.sc.log_dilate p hy bp.ne', (scaffold_bulk M).log_dilate p hy (bulk_pos hy).ne',
        add_sub_add_right_eq_sub, drop_dilate, Pi.sub_apply, h.tuned.1.law _ d _ _ p,
        h.sc.reg.law _ d _ _ p, add_sub_add_right_eq_sub]
      rfl
    · rw [cutoff_zero h.pos (not_le.mp pin), zero_mul, zero_mul]
  · rfl

theorem patch_cd (hn : n ∈ M.orders) (hy : y ∈ whole 4) :
    ContDiffAt ℝ n (patch M b f a) y := by
  have c := cd_proximity hn hy
  by_cases pin : |proximity M y| ≤ a
  swap
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [c.continuousAt.abs.eventually (lt_mem_nhds (not_le.mp pin))]
      with y hp
    simp [patch, cutoff_zero h.pos hp]
  rcases h.tube y hy pin with e|⟨e, d, bp⟩
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(cont_raising M hy).eventually (gt_mem_nhds e)] with y he
    rw [patch, ite_eq_right he.not_gt]
  · have cc : ContDiffAt ℝ n (cutoff M a) y :=
      (smoothTransition.contDiffAt (n := n)).comp y (contDiffAt_const.sub
        (((contDiffAt_const.mul c).div_const _).pow _))
    refine (cc.mul ((((h.sc.cd n hn _ hy).log bp.ne').sub
      (((scaffold_bulk M).cd n hn _ hy).log (bulk_pos hy).ne')).add
        (((h.tuned.1.cd n hn _ d).sub (h.sc.reg.cd n hn _ d)).comp y
          (cd_drop n y)))).congr_of_eventuallyEq ?_
    filter_upwards [(cont_raising M hy).eventually (lt_mem_nhds e)] with y he
    rw [patch, ite_eq_left he]; rfl

theorem cd (hn : n ∈ M.orders) (hy : y ∈ whole 4) :
    ContDiffAt ℝ n (extend M b f a) y :=
  (((scaffold_bulk M).cd n hn _ hy).log (bulk_pos hy).ne').add
    ((h.patch_cd hn hy).add ((h.patch_cd hn (flip_mem hy)).comp y (f := flipK)
      (contDiffAt_fst.prodMk contDiffAt_snd.neg)))

theorem law (hy : y ∈ whole 4) (p : Pair M.p r s) :
    extend M b f a (dilate r s y) = log r + log s + extend M b f a y := by
  rw [extend, (scaffold_bulk M).log_dilate p hy (bulk_pos hy).ne',
    h.patch_law hy p, show flipK (dilate r s y) = dilate r s (flipK y) by simp [flipK, dilate],
    h.patch_law (flip_mem hy) p, extend]
  ring

omit h in
theorem even (y : Full) : extend M b f a (flipK y) = extend M b f a y := by
  simp [extend, flipK, bulk, add_comm]

theorem near (hy : 0 < raising M.g y) (hp : |proximity M y| ≤ a / 2) :
    extend M b f a y = log (b y) + (f - reference M b) (drop y) := by
  rw [extend, patch, patch, ite_eq_left hy, cutoff_one h.pos hp, raising_flip,
      ite_eq_right (neg_neg_of_pos hy).not_gt]
  ring

theorem on_cone (hz : Dom z) : extend M b f a (inject M.g z) = f z := by
  have q := M.ok.future hz
  have e : proximity M (inject M.g z) = 0 := by rw [proximity, q.null, zero_div]
  rw [h.near q.pos (by rw [e, abs_zero]; exact (half_pos h.pos).le), drop_inject,
    Pi.sub_apply, reference]
  ring

theorem cone_d (hz : Dom z) :
    fderiv ℝ (extend M b f a) (inject M.g z) (H M.g (inject M.g z)) =
      boost M.g z * gen M f z := by
  have d := (h.cd M.one (M.ok.future hz).mem).differentiableAt (by norm_num)
  have e : extend M b f a ∘ inject M.g =ᶠ[𝓝 z] f :=
    hz.eventually.mono fun _ => h.on_cone
  rw [M.ok.H_inject hz, map_smul, gen, ← e.fderiv_eq,
    fderiv_comp z d ((M.ok.cd1_inject hz).differentiableAt one_ne_zero)]
  rfl

theorem escape : Escape M.g M.p ν Timer.a (extend M b f a) := by
  refine ⟨fun _ hx => (Timer.cd_a hx).of_le (by simp), fun _ => h.cd M.one,
    fun _ => Timer.a_scale (dpos _) _, ?_, ?_, ?_⟩
  · intro x k hx hk
    change extend M b f a (dilate (dya M.p) (dya (- ↑M.p)) (x, k)) = _
    rw [h.law (y := (x, k)) ⟨hx, hk⟩ ⟨.inr rfl, dpos (- ↑M.p)⟩, dneg, log_inv,
      add_neg_cancel, zero_add]
  · intro x k t hx hk ht
    have e := h.law (y := (x, k)) ⟨hx, hk⟩ ⟨.inl rfl, abs_pos.mpr ht⟩
    rw [log_one, zero_add, dilate, one_smul] at e
    rw [← e]
    rcases ht.lt_or_gt with ht|ht
    · rw [← even (x, t • k), abs_of_neg ht, neg_smul]; rfl
    · rw [abs_of_pos ht]
  · intro x k hx hq hp
    have hy : Future M.g (x, k) := ⟨hx, hq, hp⟩
    let z := drop (x, k)
    have hz : Dom z := M.ok.dom_drop hy
    have j := M.ok.boost_pos hz
    have e : inject M.g z = (x, k) := M.ok.inject_drop hy
    have hh : (H M.g (x, k)).1 = boost M.g z • (vf M.g z).1 := by
      rw [← e, M.ok.H_inject hz, Prod.smul_fst, M.ok.fst_d_inject hz]
    have q := M.ok.forward hz
    have fw : Timer.Forward M.g x (H M.g (x, k)).1 := by
      rw [hh]
      exact ⟨q.base, hx, q.causal.smul j.le, smul_ne_zero j.ne' q.ne⟩
    have pace : Timer.form x (H M.g (x, k)).1 = boost M.g z := by
      rw [hh, map_smul]
      change _ • Timer.form z.1 _ = _
      rw [M.ok.unit hz, smul_eq_mul, mul_one]
    obtain ⟨d, le⟩ := fw.da
    rw [pace] at le
    refine ⟨d, ?_⟩
    have dv := h.cone_d hz
    rw [e] at dv
    rw [dv, abs_mul, abs_of_pos j, ← mul_assoc, mul_comm ν]
    exact (mul_le_mul_of_nonneg_right le (abs_nonneg _)).trans_lt
      (mul_lt_mul_of_pos_left (h.tuned.2 z hz) d)

end Build

/-! ## Clock prescription -/

def reading (Y : V 4 → V 4) (y : Full) := (-y.2) ⬝ᵥ Y y.1

structure Watch (M : Model) (Y : V 4 → V 4) : Prop extends
    Rig.Clock 1 M.p (met M.g) Y where
  high : ∀ n ∈ M.orders, ∀ x ∈ X, ContDiffAt ℝ n Y x

variable {Y : V 4 → V 4}

namespace Watch
open SmoothBranching.Extensions
variable (c : Watch M Y)
include c

theorem sc : Scaffold M (reading Y) := by
  constructor
  · intro y hy
    have hz := M.ok.dom_drop hy
    have m := M.ok.sliced hz
    rw [← M.ok.inject_drop hy, reading, inject, neg_neg, wav_dot m hz.p]
    refine mul_pos_of_neg_of_neg (aff_neg m hz.p) ?_
    refine m.good.bil_causal_time (tang_causal m hz.p) (c.time _ hz.x) ?_
    intro e; simpa using congrFun e 0
  · exact fun n hn _ hy =>
      contDiffAt_snd.neg.dotProduct ((c.high n hn _ hy.1).comp _ contDiffAt_fst)
  · intro y hy r s p
    have e : Y (r • y.1) = r • Y y.1 := by
      rcases p.first with e|e
      · simp [e]
      · rw [e]; exact c.echo _ hy.1
    rw [reading, dilate, e, ← smul_neg, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      smul_eq_mul, ← mul_assoc]
    rfl

theorem axis (hz : Dom z) (ht : z.1 0 < 0) (hs : sp z.1 = 0) :
    gen M (reference M (reading Y)) z = 0 := by
  have m := M.ok.sliced hz
  have push :
      pushCov (met M.g) z.1 z.2 ⬝ᵥ Y z.1 +
      wav (met M.g z.1) z.2 ⬝ᵥ fderiv ℝ Y z.1 (tang (met M.g z.1) z.2) = 0 := by
    rw [pushCov_dot (M.ok.regular hz.x) hz.p, hamVar, wav_dot m hz.p]
    have eq := (c.center _ ht).2
    rw [show tx (z.1 0) 0 = z.1 by rw [← hs, tx_sp]] at eq
    linear_combination (aff (met M.g z.1) z.2 / 2) * eq _ (tang_null m hz.p)
  let w (t : ℝ) := z + t • vf M.g z
  have w0 : w 0 = z := by simp [w]
  have d : HasDerivAt w (vf M.g z) 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const (vf M.g z)).const_add z
  have hz0 : Dom (w 0) := w0.symm ▸ hz
  have de := ((c.sc.reg.cd1 hz0).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt 0 d
  have di := ((M.ok.cd1_inject hz0).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt 0 d
  have dr := (deriv_snd di).neg.dotProduct
    (((c.cd _ hz0.x).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt 0 (deriv_fst d))
  rw [w0] at de
  rw [gen, de.unique (dr.log (c.sc.pos _ (M.ok.future hz0)).ne')]
  simp only [comp_apply, Pi.neg_apply, w0, M.ok.d_inject hz]
  rw [Prod.smul_snd, inject, neg_neg, smul_neg, neg_neg, smul_dotProduct,
      vf, Prod.smul_fst, map_smul, dotProduct_smul, ← smul_add, push, smul_zero, zero_div]

end Watch

theorem Build.cavity (h : Build M (reading Y) f ν a)
    (hr : 0 < r) (matchCavity : ∀ z, Dom z → z.1 ∈ Rig.cavity r →
      f z = reference M (reading Y) z) :
    ∃ δ > 0, ∀ x ∈ Rig.cavity δ, ∀ k ∈ X,
      |bil (met M.g x)⁻¹ k k| ≤ δ * rad k ^ 2 →
        extend M (reading Y) f a (x, k) = log |k ⬝ᵥ Y x| := by
  have ah := half_pos h.pos
  have near {y} (hy : y ∈ whole 4) (hc : y.1 ∈ Rig.cavity r)
      (hp : |proximity M y| ≤ a / 2) (hn : ¬raising M.g y < 0) :
      extend M (reading Y) f a y = log |y.2 ⬝ᵥ Y y.1| := by
    obtain ⟨e, d, _⟩ := (h.tube y hy (hp.trans (half_lt_self h.pos).le)).resolve_left hn
    rw [h.near e hp, Pi.sub_apply, matchCavity _ d hc, sub_self, add_zero,
        reading, neg_dotProduct, log_neg_eq_log, log_abs]
  refine ⟨min r (a / 2), lt_min hr ah, fun x hx k hk hk' => ?_⟩
  have hc := cavity_mono (min_le_left ..) hx
  have m : (x, k) ∈ whole 4 := ⟨cavity_ne hx, hk⟩
  have hp : |proximity M (x, k)| ≤ a / 2 := by
    refine le_trans ?_ (min_le_right r _)
    have pk := pow_pos (rad_pos_iff.mpr hk) 2
    rw [proximity, abs_div, abs_of_pos pk, div_le_iff₀ pk]
    exact hk'
  by_cases hn : raising M.g (x, k) < 0
  · rw [← Build.even, near (flip_mem m) hc (by rwa [prox_flip])
      (by rw [raising_flip]; exact (neg_pos.mpr hn).not_gt),
      flipK, neg_dotProduct, abs_neg]
  · exact near m hc hp hn

/-! ## Building escape functions -/

theorem universal [ChangeAPI] [TransferAPI] : Universal Timer.a where
  smooth _ := Timer.cd_a
  scale x _ hr := Timer.a_scale hr x
  exists_escape := by
    intro g ν p ma hp he cd
    let M : Model := ⟨g, p, Basic.strong ⟨ma.base, cd⟩ hp he, hp, he,
      {m | ∀ x ∈ X, ContDiffAt ℝ (m + 1) g x}, by rw [mem_ofPred]; exact cd, fun _ h => h⟩
    obtain ⟨f, hf⟩ := tuned (M := M) ma
    obtain ⟨a, ha, t⟩ := (scaffold_bulk M).tube
    have h : Build M bulk f ν a := ⟨scaffold_bulk M, ha, t, hf⟩
    exact ⟨_, h.escape, fun _ hn _ => h.cd hn⟩
  exists_escape_cavity := by
    intro g ν p Y ma hp he cd clock short
    let M : Model := ⟨g, p, Basic.strong ⟨ma.base, cd⟩ hp he, hp, he,
      {m | (∀ x ∈ X, ContDiffAt ℝ (m + 1) g x) ∧ (∀ x ∈ X, ContDiffAt ℝ m Y x)},
      by rw [mem_ofPred]; exact ⟨cd, clock.cd⟩, fun _ h => h.1⟩
    have c : Watch M Y := ⟨clock, fun _ h => h.2⟩
    obtain ⟨f, hf, r, hr, e⟩ := customize (M := M) ma short c.sc.reg (fun _ => c.axis)
    obtain ⟨a, ha, t⟩ := c.sc.tube
    have h : Build M (reading Y) f ν a := ⟨c.sc, ha, t, hf⟩
    exact ⟨_, h.escape, fun _ hg hy _ => h.cd ⟨hg, hy⟩, h.cavity hr e⟩

/-! ## Reading rates from escape functions

First we restrict any escape certificate to the paced generator, and
strengthen its strict inequality by compactness.
-/

structure Witness (M : Model) (ν : ℝ) where
  height : V 4 → ℝ
  fee : Full → ℝ
  cert : Escape M.g M.p ν height fee

namespace Witness

def R : Scalar := fun z => ell z.1

variable (w : Witness M ν)
def A : Scalar := fun z => w.height z.1
def F : Scalar := w.fee ∘ inject M.g

def slope (z : Pt) := gen M w.A z + 2 * w.A z * gen M R z

theorem cd_R (hz : Dom z) : ContDiffAt ℝ 1 R z :=
  (contDiffAt_ell hz.x).comp _ contDiffAt_fst

theorem cd_A (hz : Dom z) : ContDiffAt ℝ 1 w.A z :=
  (w.cert.cd_a _ hz.x).comp _ contDiffAt_fst

theorem cd_F (hz : Dom z) : ContDiffAt ℝ 1 w.F z :=
  (w.cert.cd_f _ (M.ok.future hz).mem).comp z (M.ok.cd1_inject hz)

theorem law_A (p : Pair M.p r s) (z) : w.A (dilate r s z) = w.A z := by
  rcases p.first with e|e
  · simp [e, A, dilate]
  · rw [e]; exact w.cert.echo_a z.1

theorem law_fee (p : Pair M.p r s) (hy : y ∈ whole 4) :
    w.fee (dilate r s y) = w.fee y + (log r + log s) := by
  rcases p.first with e|e
  · subst r
    rw [dilate, one_smul, w.cert.homo hy.1 hy.2 p.second.ne', abs_of_pos p.second,
        log_one, zero_add, add_comm]
  · have k : (r * s) • y.2 ≠ 0 := smul_ne_zero (mul_pos p.pos p.second).ne' hy.2
    have id : dy (- ↑M.p) ((r * s) • y.2) = s • y.2 := by
      change dya _ • _ = _
      rw [smul_smul, dneg, ← e, inv_mul_cancel_left₀ p.pos.ne']
    rw [dilate, ← id, show r • y.1 = dy M.p y.1 by rw [e]; rfl,
      w.cert.echo_f hy.1 k, w.cert.homo hy.1 hy.2 (mul_pos p.pos p.second).ne',
      abs_of_pos (mul_pos p.pos p.second), log_mul p.pos.ne' p.second.ne', add_comm]

theorem law_F (p : Pair M.p r s) (hz : Dom z) :
    w.F (dilate r s z) = w.F z + (log r + log s) := by
  rw [F, comp_apply, M.inject_dilate p, w.law_fee p (M.ok.future hz).mem]
  rfl

theorem strict (hz : Dom z) :
    0 < w.slope z ∧ 2 * |w.A z| * |gen M w.F z| < ν * w.slope z := by
  have q := M.ok.future hz
  let y := inject M.g z
  have d := (w.cert.cd_f _ q.mem).differentiableAt one_ne_zero
  have e : fderiv ℝ w.fee y (H M.g y) = boost M.g z * gen M w.F z := by
    rw [M.ok.H_inject hz, map_smul, gen, F, fderiv_comp z d
      ((M.ok.cd1_inject hz).differentiableAt one_ne_zero)]
    rfl
  have aux (a : V 4 → ℝ) (d : ContDiffAt ℝ 1 a z.1) :
      fderiv ℝ a y.1 (H M.g y).1 = boost M.g z * gen M (a ∘ Prod.fst) z := by
    rw [M.ok.H_inject hz, Prod.smul_fst, M.ok.fst_d_inject hz, map_smul, gen,
        fderiv_comp z (d.differentiableAt one_ne_zero) differentiableAt_fst,
        hasFDerivAt_fst.fderiv]
    rfl
  have s : Damping.D M.g w.height y = boost M.g z * w.slope z := by
    rw [Damping.D, aux _ (w.cert.cd_a _ hz.x), aux _ (contDiffAt_ell hz.x),
      mul_left_comm (2 * _) (boost M.g z), ← mul_add]; rfl
  have j := M.ok.boost_pos hz
  have h : 0 < Damping.D M.g w.height y ∧
      2 * |w.height y.1| * |fderiv ℝ w.fee y (H M.g y)| < ν * Damping.D M.g w.height y :=
    w.cert.strict q.x q.null q.pos
  rw [s, mul_pos_iff_of_pos_left j, e, abs_mul, abs_of_pos j,
      mul_left_comm _ (boost M.g z), mul_left_comm ν, mul_lt_mul_iff_right₀ j] at h
  exact h

theorem gen_law {c : ℝ} (hf : ∀ z, Dom z → ContDiffAt ℝ 1 f z)
    (p : Pair M.p r s) (hz : Dom z) (law : ∀ z, Dom z → f (dilate r s z) = f z + c) :
    gen M f (dilate r s z) = gen M f z := by
  have d {z} (hz : Dom z) : HasDerivAt (fun t => f (ψ M.g t z)) (gen M f z) 0 := by
    have h := ((hf _ (M.ok.ψ_dom hz 0)).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt
      0 (M.ok.ψ_deriv hz 0)
    rw [ψ_zero] at h; exact h
  have e := d (p.dom hz)
  simp_rw [motion_scale hz p, fun t => law _ (M.ok.ψ_dom hz t)] at e
  exact e.unique ((d hz).add_const _)

include w in
theorem ν_pos : 0 < ν := by
  let z : Pt := (1, 1)
  have hz : Dom z := ⟨one_ne_zero, one_ne_zero⟩
  obtain ⟨hp, h⟩ := w.strict hz
  exact pos_of_mul_pos_left (lt_of_le_of_lt (by positivity) h) hp.le

def Gain (b δ : ℝ) := ∀ z, Dom z →
  2 * (|w.A z| + δ)* |gen M w.F z| ≤ b * w.slope z

theorem margin : ∃ b ∈ Ioo 0 ν, ∃ δ > 0, w.Gain b δ := by
  have ev : ∀ᶠ δ in 𝓝 0, ∀ z ∈ whole 3,
      2 * (|w.A z| + δ) * |gen M w.F z| ≤ (ν - δ) * w.slope z := by
    apply uniform M.pos
    · intro δ y hy r s p
      have m := Motion.dom hy
      dsimp
      have la := gen_law (fun _ => w.cd_A) p m (c := 0)
        (fun _ _ => by rw [w.law_A p, add_zero])
      have lr := gen_law (fun _ => cd_R) p m (c := log r)
        (fun _ hm => by rw [R, R, dilate, Timer.ell_scale hm.x p.pos, add_comm])
      rw [gen_law (fun _ => w.cd_F) p m (fun _ => w.law_F p),
        slope, la, lr, w.law_A p]; rfl
    · intro y hy
      have m := Motion.dom hy
      have c {f} (d : ContDiffAt ℝ 1 f y) : ContinuousAt (gen M f) y :=
        (d.continuousAt_fderiv (by simp)).clm_apply (M.ok.cd1_vf m).continuousAt
      have ca := (w.cd_A m).continuousAt
      have cs : ContinuousAt w.slope y :=
        (c (w.cd_A m)).add ((continuousAt_const.mul ca).mul (c (cd_R m)))
      have d (f : Scalar) (c : ContinuousAt f y) :
          ContinuousAt (fun x : ℝ × Pt => f x.2) (0, y) :=
        ContinuousAt.comp (x := ((0 : ℝ), y)) (f := Prod.snd) c continuousAt_snd
      exact (((continuousAt_const.mul ((d _ ca).abs.add continuousAt_fst)).mul
        (d _ (c (w.cd_F m))).abs).eventually_lt
          ((continuousAt_const.sub continuousAt_fst).mul (d _ cs))
          (by simpa using (w.strict m).2)).mono fun _ h => h.le
  obtain ⟨δ, hd, g, h⟩ := ((frequently_gt_nhds (0 : ℝ)).and_eventually
    (ev.and (gt_mem_nhds w.ν_pos))).exists
  exact ⟨ν - δ, ⟨sub_pos.mpr h, sub_lt_self _ hd⟩, δ, hd, fun z hz => g z hz.mem⟩

/-! ## Chamber expressions

The corrected macro variable `B` and the logged frequency excess
are periodic. In particular they give bounded endpoint terms.
-/

open Timer hiding sign

def factor (side : Bool) (t : ℝ) (z : Pt) :=
  exp (2 * (R z - Timer.sign side * t))

def B (side : Bool) (t : ℝ) (z : Pt) := factor side t z * w.A z

def pack (side : Bool) (y : ChPt) :=
  let z := decode M.g side y
  (w.B side y.1 z, w.F z - ell y.2.2)

variable {side : Bool}

theorem law_F_dil (side) (hz : Dom z) :
    w.F (dilate (dil side M.p) (dil side M.p)⁻¹ z) = w.F z := by
  have h {z} (hz : Dom z) :
      w.F (dilate (dya M.p) (dya M.p)⁻¹ z) = w.F z := by
    rw [w.law_F ⟨.inr rfl, inv_pos.mpr (dpos M.p)⟩ hz, log_inv, add_neg_cancel, add_zero]
  cases side
  · have p := dpos M.p
    have m := (hz.scale (inv_pos.mpr p)).scaleP p
    change Dom (dilate _ _ _) at m
    have e : dil false M.p = (dya M.p)⁻¹ := by simp [dil, chamber, Ch.sgn, exp_neg, exp_shift, dya]
    rw [e, inv_inv, ← h m]
    simp [dilate, p.ne']
  · have e : dil true M.p = dya M.p := by simp [dil, chamber, Ch.sgn, exp_shift, dya]
    rw [e]; exact h hz

theorem shift_B (side) (t) (hz : Dom z) :
    w.B side (t + shift M.p) (dilate (dil side M.p) (dil side M.p)⁻¹ z) =
      w.B side t z := by
  simp only [B, factor, A, R, dilate, Timer.ell_scale hz.x (dil_pos side M.p),
    echo_dil w.cert.echo_a]
  simp only [dil, log_exp, Timer.sign]
  ring_nf

section
variable [ChangeAPI]

theorem compact_pack (side) :
    ∃ K, IsCompact K ∧ ∀ y, coreCond side y → w.pack side y ∈ K := by
  have c (y) (hu : y.2 ∈ unitCore side) : ContinuousAt (w.pack side) y := by
    have hy := core_unit hu
    have d := (M.ok.cd_decode hy).continuousAt
    have m := M.ok.decode_dom hy
    exact ((((continuousAt_const.mul (((cd_R m).continuousAt.comp d).sub
      (continuousAt_const.mul continuousAt_fst))).rexp).mul ((w.cd_A m).continuousAt.comp d)).prodMk
        (((w.cd_F m).continuousAt.comp d).sub
          ((contDiffAt_ell (m := 1) hy.2).continuousAt.comp (x := y)
            (f := fun y : ChPt => y.2.2) continuousAt_snd.snd)))
  refine ⟨_, periodic_image M.pos (compact_unitCore side) c ?_, ?_⟩
  · intro e ue t
    have hy : coreCond side (t, e) := core_unit ue
    have m := M.ok.decode_dom hy
    simp only [pack, decode_shift M.echo]
    rw [show ∀ r s z, scaleP r (scale s z) = dilate s r z from fun _ _ _ => rfl,
        w.shift_B side t m, w.law_F_dil side m]
  · intro y hy
    refine ⟨(y.1, normed y.2), ⟨trivial, hy.1, rad_normed hy.2⟩, ?_⟩
    obtain ⟨r, hr, e⟩ := exists_rescale y.2
    simp only [pack, e, M.ok.decode_rescale hy hr, rescale_snd, Timer.ell_scale hy.2 hr]
    refine Prod.ext rfl ?_
    have l := w.law_F ⟨.inl rfl, hr⟩ (M.ok.decode_dom hy)
    rw [show ∀ r z, scaleP r z = dilate 1 r z from fun r z => by rw [dilate, one_smul]; rfl,
        l, log_one, zero_add]
    ring

end

def chamberG (M : Model) (side) := back (chamber side) M.g

def Trail (M : Model) (side : Bool) (s : ℝ) (e : Phase) (t : ℝ) :=
  Through (chamberG M side) {x | sp x ∈ core side} s e t

def point (M : Model) (side : Bool) (s : ℝ) (e : Phase) (t : ℝ) :=
  decode M.g side (t, ray (chamberG M side) s e t)

def atSlice (g : Met) (s : ℝ) (e : Phase) (t : ℝ) : Pt :=
  (tx t (ray g s e t).1, (ray g s e t).2)

theorem slice_deriv {g : Met} {s t} {e} (l : Lives g s e t) :
    let z := atSlice g s e t
    HasDerivAt (atSlice g s e) (tang (g z.1) z.2, force g z.1 z.2) t :=
  l.base_deriv.prodMk (deriv_snd l.deriv)

namespace Trail

variable {t u : ℝ} {e : Phase} (h : Trail M side s e t)
include h

theorem core_mem (hu : u ∈ uIcc s t) :
    coreCond side (u, ray (chamberG M side) s e u) :=
  ⟨by simpa using h.mem u hu, (h.sub hu).lives.finish.2⟩

variable [ChangeAPI]

theorem dom_point (hu : u ∈ uIcc s t) : Dom (point M side s e u) :=
  M.ok.decode_dom (h.core_mem hu)

theorem diff (hu : u ∈ uIcc s t) : DifferentiableAt ℝ (point M side s e) u :=
  ((M.ok.cd_decode (h.core_mem hu)).differentiableAt one_ne_zero).comp u
    (f := fun v => (v, ray (chamberG M side) s e v))
    (differentiableAt_id.prodMk (h.sub hu).lives.deriv.differentiableAt)

theorem derivative (hi : u ∈ interior (uIcc s t)) :
    ∃ c ≥ (0 : ℝ), HasDerivAt (point M side s e) (c • vf M.g (point M side s e u)) u := by
  have hu := interior_subset hi
  let time v := (point M side s e v).1 0
  let C := atlas (chamber side)
  let g := chamberG M side
  let a := C.time (tx s e.1)
  let i := C.phase g s e
  have atC : ∀ x, sp x ∈ core side → C.At g (met M.g) x :=
    fun _ hx => M.ok.atlas_at hx
  have dc : DifferentiableAt ℝ time u := differentiableAt_pi.mp (h.diff hu).fst 0
  have mono : MonotoneOn time (uIcc s t) := by
    have m := h.strictMono_time atC
    simp only [show C.σ = 1 from rfl, one_mul] at m
    exact m.monotoneOn
  have hm := mem_interior_iff_mem_nhds.mp hi
  have nn : 0 ≤ deriv time u := by
    rw [← derivWithin_of_mem_nhds hm]
    exact mono.derivWithin_nonneg
  have eq v (hv : v ∈ uIcc s t) :
      atSlice (met M.g) a i (time v) = point M side s e v := by
    have k : ray (met M.g) a i (time v) = _ := (h.sub hv).ray_map atC
    rw [atSlice, k]
    exact Prod.ext (tx_sp _) rfl
  have l : Lives (met M.g) a i (time u) := ((h.sub hu).map atC).lives
  have d := (slice_deriv l).scomp u dc.hasDerivAt
  rw [eq u hu] at d
  have j := M.ok.jump_pos (h.dom_point hu)
  refine ⟨deriv time u / _, div_nonneg nn j.le, ?_⟩
  rw [vf, smul_smul, div_mul_cancel₀ _ j.ne']
  exact d.congr_of_eventuallyEq (mem_of_superset hm fun v hv => (eq v hv).symm)

end Trail

/-! ## Paying for frequency growth

Along a ray parametrized by chamber time we infer

`|F'| ≤ β / (2*(|B| + ε)) * (B' + 2*sign*B)`.

Here `B` is bounded on the chamber; so is `F - log(rad p)`. The
contribution with `B'` integrates to endpoint terms (`primitive`).
This leaves rate β. The argument works across zeros of `B`.
-/

def coeff (β ε x : ℝ) := β / (2 * (|x| + ε))

def primitive (β ε x : ℝ) := ∫ t in (0 : ℝ)..x, coeff β ε t

variable {β δ ε : ℝ}

theorem primitive_deriv (β) (he : 0 < ε) (x) :
    HasDerivAt (primitive β ε) (coeff β ε x) x := by
  have c : Continuous (coeff β ε) := continuous_const.div
    (continuous_const.mul (continuous_id.abs.add continuous_const)) (fun _ => by positivity)
  exact intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable ..)
    c.stronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt

theorem pay {D B v : ℝ} (side : Bool) (he : 0 < ε) (hb : 0 < β)
    (h : 2 * (|B| + ε) * |v| ≤ β * (D + 2 * Timer.sign side * B)) :
    |v| ≤ β + coeff β ε B * D := by
  have s : Timer.sign side * B ≤ |B| := by
    cases side <;> simp [neg_le_abs, le_abs_self]
  unfold coeff
  rw [div_mul_eq_mul_div, ← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
  linarith only [h, mul_pos hb he, mul_le_mul_of_nonneg_left s hb.le]

theorem pay_path {curve : ℝ → Pt} {c t : ℝ}
    (hz : Dom (curve t)) (hc : 0 ≤ c)
    (d : HasDerivAt curve (c • vf M.g (curve t)) t) (hb : 0 < β)
    (g : w.Gain β δ) (he : 0 < ε) (lo : ε ≤ factor side t (curve t) * δ) :
    ∃ v k, HasDerivAt (w.F ∘ curve) v t ∧
      HasDerivAt (fun u => primitive β ε (w.B side u (curve u))) k t ∧ |v| ≤ β + k := by
  let z := curve t
  let L := factor side t z
  let T := w.B side t z
  let D := L * c * w.slope z - 2 * Timer.sign side * T
  have dd {f : Scalar} (p : ContDiffAt ℝ 1 f z) :
      HasDerivAt (f ∘ curve) (c * gen M f z) t := by
    have k := (p.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t d
    rw [map_smul] at k; exact k
  have db : HasDerivAt (fun u => w.B side u (curve u)) D t := by
    convert! ((((dd (cd_R hz)).sub ((hasDerivAt_id' t).const_mul
      (Timer.sign side))).const_mul 2).exp).mul (dd (w.cd_A hz)) using 1
    simp only [D, T, B, L, slope, factor, Pi.sub_apply, comp_apply, z]
    ring
  refine ⟨_, _, dd (w.cd_F hz), (primitive_deriv β he _).comp t db, pay side he hb ?_⟩
  have lp : 0 < L := exp_pos _
  change 2 * (|L * w.A z| + ε) * _ ≤ β * (D + 2 * Timer.sign side * T)
  unfold D
  rw [sub_add_cancel, abs_mul, abs_of_pos lp, abs_mul, abs_of_nonneg hc]
  have low : L * |w.A z| + ε ≤ L * (|w.A z| + δ) := by rw [mul_add]; gcongr
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left low (by norm_num)) (by positivity)).trans ?_
  linarith only [mul_le_mul_of_nonneg_left (g z hz) (mul_nonneg lp.le hc)]

theorem account {f p : ℝ → ℝ} {s t : ℝ}
    (cf : ContinuousOn f (uIcc s t)) (cp : ContinuousOn p (uIcc s t))
    (h : ∀ u ∈ interior (uIcc s t),
      ∃ v k, HasDerivAt f v u ∧ HasDerivAt p k u ∧ |v| ≤ β + k) :
    |f t - f s| ≤ β * |t - s| + (|p s| + |p t|) := by
  have mono (a : ℝ) (ha : a = 1 ∨ a = -1) :
      MonotoneOn (fun u => β * u + p u + a * f u) (uIcc s t) := by
    let g u := β * u + p u + a * f u
    have d (u) (hu : u ∈ interior (uIcc s t)) :
        DifferentiableAt ℝ g u ∧ 0 ≤ deriv g u := by
      obtain ⟨v, k, df, dp, l⟩ := h u hu
      have dg : HasDerivAt g _ u :=
        (((hasDerivAt_id' u).const_mul β).add dp).add (df.const_mul a)
      rw [dg.deriv]
      refine ⟨dg.differentiableAt, ?_⟩
      rcases ha with rfl|rfl <;> linarith only [abs_le.mp l]
    exact monotoneOn_of_deriv_nonneg (convex_uIcc ..)
      (((continuousOn_const.mul continuousOn_id).add cp).add (continuousOn_const.mul cf))
      (fun u hu => (d u hu).1.differentiableWithinAt) (fun u hu => (d u hu).2)
  have plus := mono 1 (.inl rfl)
  have minus := mono (-1) (.inr rfl)
  rw [abs_le]
  rcases le_total s t with e|e
  · rw [abs_of_nonneg (sub_nonneg.mpr e)]
    constructor <;> linarith only [plus left_mem_uIcc right_mem_uIcc e,
      minus left_mem_uIcc right_mem_uIcc e, neg_le_abs (p s), le_abs_self (p t)]
  · rw [abs_of_nonpos (sub_nonpos.mpr e)]
    constructor <;> linarith only [plus right_mem_uIcc left_mem_uIcc e,
      minus right_mem_uIcc left_mem_uIcc e, le_abs_self (p s), neg_le_abs (p t)]

variable [ChangeAPI]

include w

theorem freq (side) : Freq ν (chamberG M side) (core side) := by
  obtain ⟨β, hb, δ, hd, g⟩ := w.margin
  obtain ⟨C, hC⟩ := Timer.ell_core_bound side
  let ε := exp (2 * (-C)) * δ
  have he : 0 < ε := mul_pos (exp_pos _) hd
  obtain ⟨K, hK, pack⟩ := w.compact_pack side
  have cp : Continuous (primitive β ε) :=
    continuous_iff_continuousAt.mpr fun _ => (primitive_deriv β he _).continuousAt
  obtain ⟨L, hL⟩ := (hK.image (((cp.comp continuous_fst).abs).add continuous_snd.abs)).bddAbove
  refine ⟨β, hb, 2 * L, fun s e t h => ?_⟩
  change Trail M side s e t at h
  let z := point M side s e
  let P u := primitive β ε (w.B side u (z u))
  have bd u (hu : u ∈ uIcc s t) :
      |P u| + |w.F (z u) - ell (ray (chamberG M side) s e u).2| ≤ L :=
    hL ⟨_, pack _ (h.core_mem hu), rfl⟩
  have a : |w.F (z t) - w.F (z s)| ≤ β * |t - s| + (|P s| + |P t|) := by
    apply account (f := fun u => w.F (z u))
    · exact fun u hu => ((w.cd_F (h.dom_point hu)).continuousAt.comp (f := z)
        (h.diff hu).continuousAt).continuousWithinAt
    · intro u hu
      have c : ContinuousAt z u := (h.diff hu).continuousAt
      have m := h.dom_point hu
      have cr := (cd_R m).continuousAt.comp (f := z) c
      have ca := (w.cd_A m).continuousAt.comp (f := z) c
      have cb : ContinuousAt (fun u => w.B side u (z u)) u :=
        (continuousAt_const.mul (cr.sub (continuousAt_const.mul continuousAt_id))).rexp.mul ca
      exact (cp.continuousAt.comp cb).continuousWithinAt
    · intro u hi
      obtain ⟨c, hc, d⟩ := h.derivative hi
      have hu := interior_subset hi
      apply w.pay_path (h.dom_point hu) hc d hb.1 g he
      refine mul_le_mul_of_nonneg_right (exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (abs_le.mp (hC u _ (h.core_mem hu).1)).1 (by norm_num))) hd.le
  have err u (hu : u ∈ uIcc s t) := abs_le.mp (le_sub_iff_add_le'.mpr (bd u hu))
  have x := err _ left_mem_uIcc
  simp at x
  have he0 : e.2 ≠ 0 := by simpa using (h.core_mem left_mem_uIcc).2
  rw [mult, log_div (rad_pos_iff.mpr he0).ne'
    (rad_pos_iff.mpr (h.core_mem right_mem_uIcc).2).ne']
  change |ell e.2 - ell (ray _ s e t).2| ≤ _
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp a, x, err t right_mem_uIcc]

theorem ma : Ma ν M.g :=
  ⟨M.ok.base, w.freq false, w.freq true⟩

end Witness

public theorem makeEscapeAPI [ChangeAPI] [TransferAPI] : EscapeAPI where
  alpha_universal := Classical.epsilon_spec (p := Universal) ⟨_, universal⟩
  ma_of_escape := by
    intro g p ν a f e hb hp he cd
    let M : Model := ⟨g, p, Basic.strong ⟨hb, cd⟩ hp he, hp, he, {1},
      rfl, fun n hn => by rw [mem_singleton_iff.mp hn]; exact cd⟩
    exact Witness.ma (M := M) ⟨a, f, e⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Damping.Motion.Frequency.makeEscapeAPI

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Damping.Motion.Frequency
