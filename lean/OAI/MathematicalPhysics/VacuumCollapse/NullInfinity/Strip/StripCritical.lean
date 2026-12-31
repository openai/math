module

public import OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Strip.Scene
public import OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Strip.Critical
import all OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.Strip
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.Est
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Critical transport estimate

Transport on a slice of constant height; the barrier is the critical
weight times a bounded correction absorbing integrable terms.
The shrinks in angle are likewise integrable.

1. Transport lemma `carry`.
2. Application to critical slots: `Scene.critical`.
3. Recover the desired sharp estimates in a scene (`comparison`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Strip

open scoped Extensions.Matrix

set_option autoImplicit false
set_option genInjectivity false
sb_fix_matrix

noncomputable section

open SmoothBranching SmoothBranching.Extensions
open scoped SmoothBranching.RealArith

section

open SmoothBranching.Far SmoothBranching.Far.Strip _root_.Set _root_.Filter Real
open scoped _root_.ContDiff Topology SmoothBranching.FastInstances

variable {ι : Type}

def residual (b : V 4 → V 2) (u : V 4 → ι → ℝ) (z : V 4) (i : ι) :=
  fderiv ℝ (fun x => u x i) z (nvec (z 0) (b z)) - u z i

/-! # Transporting at critical cost -/

/-! ## Slice and radius in log coordinates -/

def label (p : V 4) := p 1 - 2 * p 0
def correction (T : ℝ) (p : V 4) := 1 + exp ((p 1 - T) / 2) - exp (-p 0 / 8)
def radius (T : ℝ) (p : V 4) := 15 / 8 - correction T p / 8

lemma correction_diff (T) : Differentiable ℝ (correction T) := by
  unfold correction; fun_prop

variable {p : V 4} {G T : ℝ}

lemma eta_log (p) : η (fromLog p 0) = exp (-p 0 / 8) := η_s2Y _

lemma correction_bounds (hp : fromLog p 0 ≤ 1) (ht : p 1 < T) :
    correction T p ∈ Icc 0 2 := by
  unfold correction
  rw [← eta_log]
  have e : exp ((p 1 - T) / 2) ≤ 1 := exp_le_one_iff.mpr (by rarith [ht])
  exact ⟨by rarith [eta_small ⟨fromLog_pos p, hp⟩, exp_pos ((p 1 - T) / 2)],
    by rarith [e, η_pos (fromLog p 0)]⟩

lemma correction_growth (p T b) :
    pace T (fromLog p) / 16 ≤ fderiv ℝ (correction T) p (vLog b) := by
  unfold correction
  rw [pace, wt_eq, eta_log, show fromLog p 1 = p 1 from rfl]
  simp (disch := fun_prop) only [div_eq_mul_inv, fderiv_fun_add, fderiv_fun_sub,
    fderiv_exp, fderiv_fun_mul, fderiv_fun_neg,
    (hasFDerivAt_apply _ _).fderiv, (hasFDerivAt_const _ _).fderiv]
  simp
  rw [show vLog b 1 = 1 from rfl, show vLog b 0 = 1 / 2 from rfl]
  rarith [exp_pos ((p 1 - T) * 2⁻¹)]

lemma retreat (hp : ‖sp (sp p)‖ ≤ radius T p) {b : V 2}
    (hb : ‖b‖ ≤ pace T (fromLog p) / 256) :
    ∀ᶠ t : ℝ in 𝓝[>] 0,
      ‖sp (sp (p - t • vLog b))‖ ≤ radius T (p - t • vLog b) := by
  let F (y : V 4) := correction T y - 8 * ‖b‖ * y 1
  have d := ((correction_diff T p).hasFDerivAt).sub
    ((hasFDerivAt_apply (1 : Fin 4) p).const_smul (8 * ‖b‖))
  have pos : 0 < fderiv ℝ F p (vLog b) := by
    change 0 < fderiv ℝ (correction T - (8 * ‖b‖) • (fun y => y 1)) p _
    rw [d.fderiv]
    change 0 < fderiv ℝ (correction T) p (vLog b) - (8 * ‖b‖) * 1
    rarith [correction_growth p T b, hb, pace_pos T (fromLog p)]
  filter_upwards [follow (f := F) d.differentiableAt pos,
    self_mem_nhdsWithin] with t ht tp
  change correction T (p - t • vLog b) - (8 * ‖b‖) * (p 1 - t * 1) <
    correction T p - (8 * ‖b‖) * p 1 at ht
  rw [show sp (sp (p - t • vLog b)) = sp (sp p) - t • sp (sp (vLog b)) from rfl,
    show sp (sp (vLog b)) = b by rw [vLog, sp_tx, sp_tx]]
  refine (norm_sub_le ..).trans ?_
  rw [norm_smul, norm_of_nonneg (show 0 < t from tp).le]
  unfold radius at hp ⊢
  rarith [hp, ht]

def piece (G T q r : ℝ) : Set (V 4) :=
  {p | Y2s G ≤ p 0 ∧ p 1 ≤ r ∧ label p = q ∧ ‖sp (sp p)‖ ≤ radius T p}

lemma compact {r} (g : G ∈ Ioc 0 1) (rt : r < T) (q) :
    IsCompact (piece G T q r) ∧
      ∀ p ∈ piece G T q r, fromLog p ∈ zone G T 2 := by
  have zone_mem p (hp : p ∈ piece G T q r) : fromLog p ∈ zone G T 2 := by
    have y := (log_gate g.1).mpr hp.1
    have t := hp.2.1.trans_lt rt
    refine ⟨⟨fromLog_pos p, y⟩, t, ?_⟩
    rw [sp_fromLog]
    refine hp.2.2.2.trans_lt ?_
    rw [radius]
    rarith [(correction_bounds (y.trans g.2) t).1]
  have c : IsClosed (piece G T q r) := by
    unfold piece label radius correction
    refine (isClosed_le continuous_const (continuous_apply _)).inter
      ((isClosed_le (continuous_apply _) continuous_const).inter
        ((isClosed_eq ?_ continuous_const).inter
          (isClosed_le (continuous_sp.comp continuous_sp).norm ?_)))
    all_goals fun_prop
  let S := Icc (Y2s G) ((r - q) / 2) ×ˢ
    (Icc (q + 2 * Y2s G) r ×ˢ Metric.closedBall (0 : V 2) 2)
  have k : IsCompact S :=
    isCompact_Icc.prod (isCompact_Icc.prod (isCompact_closedBall ..))
  refine ⟨(k.image (continuous_fst.tx (continuous_snd.fst.tx continuous_snd.snd))).of_isClosed_subset
      c ?_, zone_mem⟩
  intro p hp
  have a := (zone_mem p hp).2.2
  rw [sp_fromLog] at a
  have q' := hp.2.2.1
  unfold label at q'
  refine ⟨(p 0, p 1, sp (sp p)), ⟨⟨hp.1, ?_⟩, ⟨?_, hp.2.1⟩, mem_closedBall_zero_iff.mpr a.le⟩, ?_⟩
  · change p 0 ≤ _
    rarith [q', hp.2.1]
  · change _ ≤ p 1
    rarith [q', hp.1]
  · change tx (p 0) (tx ((sp p) 0) _) = _
    rw [tx_sp, tx_sp]

lemma step {r q} (hp : p ∈ piece G T q r) (gt : Y2s G < p 0) {b : V 2}
    (hb : ‖b‖ ≤ pace T (fromLog p) / 256) :
    ∃ᶠ t : ℝ in 𝓝[>] 0, p - t • vLog b ∈ piece G T q r := by
  apply Eventually.frequently
  filter_upwards [retreat hp.2.2.2 hb, Ioo_mem_nhdsGT (sub_pos.mpr gt)] with t a ht
  refine ⟨?_, ?_, ?_, a⟩
  · change _ ≤ p 0 - t * (1 / 2)
    rarith [gt, ht.2]
  · change p 1 - t * 1 ≤ _
    rarith [hp.2.1, ht.1]
  · change p 1 - t * 1 - 2 * (p 0 - t * (1 / 2)) = _
    exact (show _ = p 1 - 2 * p 0 by ring).trans hp.2.2.1

/-! ## Barrier -/

def amp (A : Envelope) (q : ℝ) := A.f q * exp (-q / 2)

lemma price_eq (A : Envelope) {q} (hq : label p = q) :
    price A (fromLog p) = amp A q * exp (p 1) := by
  rw [price, log_height (fromLog_pos p), show fromLog p 1 = p 1 from rfl,
    wt_eq, fromLog_zero, s2Y, log_exp, ← exp_half, mul_div_assoc, ← exp_sub,
    amp, mul_assoc, ← exp_add]
  unfold label at hq
  rw [show p 1 + -2 * p 0 = q by rarith [hq],
    show p 1 / 2 - -2 * p 0 / 2 = -q / 2 + p 1 by rarith [hq]]

lemma barrier (A : Envelope) {C D : ℝ} (hc : 0 < C) (hd : 0 < D) (T q : ℝ) :
    ∃ ρ : V 4 → ℝ, Differentiable ℝ ρ ∧
    ∀ p, fromLog p 0 ≤ 1 → p 1 < T → label p = q →
      C * price A (fromLog p) ≤ ρ p ∧
      ρ p ≤ (C * exp (32 * D)) * price A (fromLog p) ∧
      ∀ b, D * pace T (fromLog p) * ρ p ≤ fderiv ℝ ρ p (vLog b) + -1 * ρ p := by
  refine ⟨fun p => (C * amp A q) * exp (p 1 + 16 * D * correction T p), ?_, ?_⟩
  · have := correction_diff T; fun_prop
  intro p y t e
  rw [price_eq A e]
  have a : 0 < C * amp A q := mul_pos hc (mul_pos (A.pos _) (exp_pos _))
  obtain ⟨l, u⟩ := correction_bounds y t
  dsimp only
  refine ⟨?_, ?_, fun b => ?_⟩
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by rarith [l * hd])) a.le
  · rw [mul_mul_mul_comm C, ← exp_add]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by rarith [u * hd])) a.le
  · have d := (((hasFDerivAt_apply (1 : Fin 4) p).add
      (((correction_diff T p).hasFDerivAt).const_smul (16 * D))).exp).const_smul
        (C * amp A q)
    erw [d.fderiv]
    set W := exp (p 1 + 16 * D * correction T p)
    change _ ≤ (C * amp A q) *
      (W * (1 + 16 * D * fderiv ℝ (correction T) p (vLog b))) + _
    have w : 0 < W := exp_pos _
    rarith [correction_growth p T b * hd * a * w]

/-! ## Maximum principle -/

variable [Fintype ι] {I : Type} {b : I → V 4 → V 2} {u : I → V 4 → ι → ℝ} {n : ℕ}

attribute [local irreducible] cnorm jnorm

lemma carry (A : I → Envelope) (g : G ∈ Ioc 0 1)
    (cb : ∀ i, ∀ z ∈ zone G T 2, ContDiffAt ℝ n (b i) z)
    (vb : ∀ i, ∀ z ∈ zone G T 2, cnorm n (b i) z ≤ pace T z / 256)
    (cu : ∀ i, ∀ z ∈ zone G T 2, ContDiffAt ℝ (↑(n + 1 : ℕ)) (u i) z)
    (gate : Jet (zone G T 2 ∩ {z | z 0 = G}) n u (fun i => price (A i)))
    (res : Jet (zone G T 2) n (fun i => residual (b i) (u i))
      (fun i => pace T * (price (A i) + cnorm n (u i)))) :
    Jet (zone G T (3 / 2)) n u (fun i => price (A i)) := by
  obtain ⟨R, hR, r⟩ := res.exists_pos
  obtain ⟨B, hB, ini⟩ := gate.exists_pos
  let C := 1 + B
  have hc : 0 < C := by unfold C; positivity
  let L := 1 + 2 * R
  have hl : 0 < L := by unfold L; positivity
  obtain ⟨m, m1, mp⟩ := Est.Transport.max_principle (Fin 4) n
  have hm := one_pos.trans_le m1
  have sub : zone G T (3 / 2) ⊆ zone G T 2 :=
    fun _ h => ⟨h.1, h.2.1, h.2.2.trans (by rarith)⟩
  have d j z (hz : z ∈ zone G T 2) := (cu j z hz).of_le (Nat.cast_le.mpr n.le_succ)
  refine ⟨fun hz => hz.1.1, fun j _ hz => d j _ (sub hz),
    m * (C * exp (32 * (m * L))), by positivity, ?_⟩
  rintro ⟨a, z⟩ hz
  specialize d a
  specialize cu a
  specialize cb a
  specialize vb a
  specialize r a
  specialize ini a
  let b := b a
  let u := u a
  let A := A a
  change z ∈ zone G T (3 / 2) at hz
  change ‖cnorm n u z‖ ≤ _ * price A z
  obtain ⟨q, rfl⟩ : ∃ q, fromLog q = z := ⟨_, fromLog_toLog hz.1.1⟩
  have qt : q 1 < T := hz.2.1
  let S := piece G T (label q) (q 1)
  have qs : q ∈ S := by
    refine ⟨(log_gate g.1).mp hz.1.2, le_rfl, rfl, ?_⟩
    have a := hz.2.2
    rw [sp_fromLog] at a
    rw [radius]
    rarith [a, (correction_bounds (hz.1.2.trans g.2) qt).2]
  obtain ⟨k, o⟩ := compact g qt (label q)
  obtain ⟨ρ, dρ, e⟩ := barrier A hc (mul_pos hm hl) T (label q)
  have e p (hp : p ∈ S) :=
    e p ((o p hp).1.2.trans g.2) (o p hp).2.1 hp.2.2.1
  have pos p (hp : p ∈ S) :=
    (mul_pos hc (price_pos A (o p hp).1.1)).trans_le (e p hp).1
  rw [Real.norm_of_nonneg (cnorm_nonneg ..), mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (e q qs).2.1 hm.le)
  refine (cnorm_pi_le_iff hz.1.1 (d _ (o q qs)) (mul_pos hm (pos q qs)).le).mpr
    (fun j => ?_)
  rw [cnorm_fromLog]
  refine mp (u := fun i p => u (fromLog p) i) k pos (fun p _ => dρ p)
    (fun i p hp => contDiffAt_pi.mp ((cu _ (o p hp)).comp p contDiff_fromLog.contDiffAt) i)
    ?_ j q qs
  intro i p hp
  have h := o p hp
  have y := h.1.1
  have pr := price_pos A y
  have pa := pace_pos T (fromLog p)
  rcases hp.1.eq_or_lt with eq | lt
  · have yg : fromLog p 0 = G := by rw [fromLog_zero, ← eq, s2Y_Y2s g.1]
    left
    exact (cnorm_fromLog n (fun z => u z i) p).symm.trans_le <| (cnorm_apply y (d _ h) i).trans <|
      (ini _ ⟨h, yg⟩).trans <| (mul_le_mul_of_nonneg_right
        (show B ≤ C from le_add_of_nonneg_left zero_le_one) pr.le).trans (e p hp).1
  let v := vLog ∘ b ∘ fromLog
  have cb' : ContDiffAt ℝ n (b ∘ fromLog) p :=
    (cb _ h).comp p contDiff_fromLog.contDiffAt
  have cv : ContDiffAt ℝ n v p :=
    contDiffAt_const.tx (contDiffAt_const.tx cb')
  have ha := mul_pos hl pa
  refine Or.inr ⟨v, vLog 0, -1, _, cv, ha,
    step hp lt ((norm_le_cnorm _ _ y).trans (vb _ h)), ?_, ?_, ?_⟩
  · rw [← mul_assoc m L]
    exact (e p hp).2.2 _
  · have budget : pace T (fromLog p) / 256 ≤ L * pace T (fromLog p) := by
      unfold L
      rarith [pa, hR * pa]
    apply (jnorm_pi_le_iff (cv.sub contDiffAt_const) ha.le).mpr
    intro i
    cases i using Fin.cases
    · simpa [v, vLog, jnorm_const] using ha.le
    rename_i i
    cases i using Fin.cases
    · change jnorm n (fun _ => (1 : ℝ) - 1) p ≤ _
      simpa [jnorm_const] using ha.le
    rename_i i
    simpa [v, vLog] using (jnorm_apply cb' i).trans
      ((cnorm_fromLog ..).symm.trans_le ((vb _ h).trans budget))
  · intro M hM hMu
    have low : price A (fromLog p) ≤ M := (le_mul_of_one_le_left pr.le
      (show 1 ≤ C from le_add_of_nonneg_right hB.le)).trans ((e p hp).1.trans hM)
    have high : cnorm n u (fromLog p) ≤ M :=
      (cnorm_pi_le_iff y (d _ h) (pr.le.trans low)).mpr fun j =>
        (cnorm_fromLog ..).trans_le (hMu j)
    have cu' : ContDiffAt ℝ 1 (fun z => u z i) (fromLog p) :=
      (contDiffAt_pi.mp (cu _ h) i).of_le (by simp)
    refine (jnorm_congr ?_).trans_le ((cnorm_fromLog n (fun z => residual b u z i) p).symm.trans_le
      ((cnorm_apply y (res.cd a h) i).trans ((r _ h).trans ?_)))
    · filter_upwards [(differentiable_fromLog p).continuousAt.eventually
        (cu'.eventually (by decide))] with x hx
      rw [neg_one_mul, ← sub_eq_add_neg]
      exact congrArg (· - u (fromLog x) i) (v_along (b := b) (hx.differentiableAt one_ne_zero))
    · simp only [Pi.add_apply, Pi.mul_apply]
      unfold L
      rarith [low * hR * pa, high * hR * pa, (pr.trans_le low) * pa]

end

/-!
# Critical envelope estimate

The drive for the critical slots has controlled difference (actual -
reference), with the `fee` bound, i.e. allowing some loss. In the
critical slot transport equations the loss is affordable because `fee`
is still smaller than `price` by an integrable factor. This gives the
estimate on the slots themselves at `price`.
-/

open Critical SmoothBranching.Far SmoothBranching.Far.Sys _root_.Set _root_.Filter
open scoped _root_.ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
open scoped _root_.Matrix Matrix.Norms.Elementwise

attribute [local irreducible] cnorm

namespace Scene
open Grade

variable {I : Type} (s : Scene I) {z : V 4}

lemma pair_b : s.Raw 240 (fun K => bsh ∘ K) :=
  s.pair bsh fun _ h => cd_b contDiffAt_id h.screen.det_ne

lemma pair_sh (a) : s.Raw 240 (fun K => sh K a) :=
  s.pair_b.app a

lemma pair_f : s.Raw 240 (fun K => f ∘ K) :=
  s.pair f fun _ _ => cd_f contDiffAt_id

lemma pair_f_inv : s.Raw 240 (fun K z => (f (K z))⁻¹) :=
  s.pair (fun m => (f m)⁻¹) fun _ h => (cd_f contDiffAt_id).inv h.lapse.ne'

lemma pair_vol : s.Raw 240 (fun K => vol K) :=
  s.pair _ fun _ h => ((contDiffAt_id.matrix_det.log h.det).div_const _).exp

lemma pair_area : s.Raw 240 (fun K => area K) :=
  s.pair_vol.mul s.pair_f_inv

lemma pair_sig (a b) : s.Raw 240 (fun K => sigm K a b) :=
  s.base.entry (ang a) (ang b)

lemma pair_si (a b) : s.Raw 240 (fun K => si K a b) :=
  (s.pair (fun m => (σ m)⁻¹) fun _ h =>
    (cd_σ contDiffAt_id).matrix_inv h.screen.det_ne).entry a b

lemma pair_tide (a b) : s.Raw 240 (fun K => tide K a b) :=
  s.pair_f.mul (s.screen.entry a b)

lemma pair_tr : s.Raw 240 (fun K => trS K) :=
  Pair.sum fun a => Pair.sum fun b => (s.pair_si a b).mul (s.screen.entry b a)

lemma pair_twist (c) : s.Raw 240 (fun K => pd 0 (sh K c)) :=
  (s.twist.app c).congr
    (fun _ _ hw => pd_apply hw.db c)

section

variable [CurvatureAPI] [BianchiAPI]

lemma pair_flux (a i) : s.Raw 240 (fun K => flux K a i) := by
  have e b : s.Raw 240 (fun K z => Coord.schouten K z (ang b) (tanIx i)) := by
    cases i using Fin.cases with
    | succ j => exact s.screen.entry b j
    | zero =>
      have d {K z} (h : Interior K z) :
          Coord.schouten K z (ang b) (tanIx 0) =
            mixed K z b - ∑ c, sh K c z * Saa K z b c := by
        rw [show tanIx 0 = 1 from rfl, schouten_eq h, h.s_sym.apply 0 (ang b)]
        rfl
      exact ((s.cross.app b).sub
        (Pair.sum fun c => (s.pair_sh c).mul (s.screen.entry b c))).congr
          (fun _ _ => d)
  exact s.pair_vol.mul (Pair.sum fun b => (s.pair_si a b).mul (e b))

lemma pair_drive (j) : s.Raw 239 (fun K z => drive K z j) := by
  have l : 239 ≤ 240 := by decide
  rcases j with i | ⟨a, b⟩ | _
  · simp only [drive, div_eq_mul_inv]
    have sum := Pair.sum fun a => Pair.sum fun b =>
      ((s.pair_si a b).tang i).mul ((s.screen.entry a b).lower l)
    exact ((s.pair_vol.lower l).mul ((s.pair_tr.tang i).sub
      (sum.mul (Pair.const (2 : ℝ)⁻¹)))).sub
        (Pair.sum fun a => (s.pair_flux a i).tang a.succ)
  · have t := s.pair_tide a b
    have d c (i : Fin 2) j := ((s.pair_twist c).tang i.succ).mul ((s.pair_sig c j).lower l)
    exact ((Pair.const (-2 : ℝ)).mul ((t.lower l).add t.euler)).sub
      (Pair.sum fun c => ((d c a b).add (d c b a)).add
        (((s.pair_twist c).lower l).mul ((s.pair_sig a b).tang c.succ)))
  · have p (a b) := Pair.sum fun c => (s.pair_si a c).mul (s.screen.entry c b)
    have t : s.Raw 240 tideTrace := by
      unfold tideTrace
      simp only [sq]
      exact s.pair_f.mul (Pair.sum fun a => Pair.sum fun b => (p a b).mul (p b a))
    exact ((t.lower l).add t.euler).sub
      (Pair.sum fun c => ((s.pair_twist c).lower l).mul (s.pair_tr.tang c.succ))

lemma pair_scaled (j) : s.Raw 239 (fun K z => z 0 * slots K z j) := by
  rcases j with i | ⟨a, b⟩ | _
  · simp only [slots, mul_left_comm ((_ : V 4) 0) (area _ _)]
    have l : 239 ≤ 240 := by decide
    refine (s.pair_area.lower l).mul ?_
    cases i using Fin.cases with
    | succ a => exact (s.cross.app a).lower l
    | zero =>
      have d {K z} (h : Interior K z) :
          z 0 * Coord.schouten K z 0 (tanIx 0) =
            (f (K z))⁻¹ * (z 0 * pd 0 (f ∘ K) z) -
            ∑ c, sh K c z * mixed K z c := by
        rw [show tanIx 0 = 1 from rfl, schouten_eq h, mul_sub, lapse_eq h,
          mul_left_comm (z 0) (f (K z)), inv_mul_cancel_left₀ h.fp.ne',
          Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..
      exact (((s.pair_f_inv.lower l).mul s.pair_f.euler).sub
        ((Pair.sum fun c => (s.pair_sh c).mul (s.cross.app c)).lower l)).congr
          (fun _ _ => d)
  · exact (s.pair_sig a b).euler
  · exact s.pair_tr.euler

end

lemma reference : Jet s.full 240 (fun _ : I => slots s.R) 1 := by
  apply Jet.pi
  rintro (i | ⟨a, b⟩ | _)
  · exact s.pair_area.ref.mul_left (s.schoutenR.entry 0 (tanIx i))
  · exact (s.normalR.entry (ang a) (ang b)).congr fun _ _ hz =>
      (s.inside hz).near.mono fun _ hw =>
        pd_matrix_elem (hw.m1.contDiffAt.differentiableAt one_ne_zero) _ _
  · exact s.traceR

def delta (p : I) := slots (s.K p) - slots s.R

variable [CurvatureAPI] [BianchiAPI]

def gap (z : V 4) := η (z 0) ^ (-(16 : ℤ))

lemma crude : Jet s.full 239 s.delta (fun p => gap * s.cost regular p) := by
  have a : Jet s.full 239 (fun _ : I => gap) (fun _ => gap) := by
    refine ⟨s.pos, fun _ _ hz => cd_eta_zpow (s.pos hz) _,
      _, etaFee_pos 239 (-(16 : ℤ)), fun z _ => ?_⟩
    rw [Real.norm_of_nonneg (cnorm_nonneg ..)]
    exact (cnorm_eta_zpow ..).le
  refine Jet.pi fun j => (a.mul (s.pair_scaled j).diff).congr (fun p _ hz => ?_)
  filter_upwards [eventually_pos (s.pos hz)] with z y
  change slots (s.K p) z j - slots s.R z j =
    η (z 0) ^ (-(16 : ℤ)) * (z 0 * slots (s.K p) z j - z 0 * slots s.R z j)
  rw [zpow_neg, zpow_ofNat, η_pow y, ← mul_sub, inv_mul_cancel_left₀ y.ne']

lemma start :
    Jet (s.full ∩ {z | z 0 = s.G}) 238 s.delta (fun p => price (s.A p)) := by
  refine ((s.crude.lower (by decide : 238 ≤ 239)).restrict inter_subset_left).trans
    ⟨_, zpow_pos (η_pos s.G) (-(16 : ℤ)), ?_⟩
  rintro ⟨p, z⟩ hz
  change ‖gap z * s.cost regular p z‖ ≤ _
  have e : z 0 = s.G := hz.2
  rw [gap, e]
  have a := zpow_pos (η_pos s.G) (-(16 : ℤ))
  have y := s.unit hz.1
  rw [Real.norm_of_nonneg (mul_pos a (s.cost_pos p hz.1)).le]
  exact mul_le_mul_of_nonneg_left ((min_le_right ..).trans (fee_le_price _ y)) a.le

/-! ## Transport of the actual-reference difference -/

omit [CurvatureAPI] [BianchiAPI] in
lemma stir_sub (w v : Fin 3 → Fin 2 → ℝ) (x y : Slot → ℝ) (j) :
    stir w x j - stir v y j = stir w (x - y) j + stir (w - v) y j := by
  rcases j with i | ⟨a, b⟩ | _ <;>
    simp only [stir, Pi.sub_apply, mul_sub, sub_mul,
      Finset.sum_add_distrib, Finset.sum_sub_distrib] <;> ring

def forcing (p : I) (z : V 4) (j : Slot) :=
  stir (wind (s.K p) z - wind s.R z) (slots s.R z) j +
  (drive (s.K p) z j - drive s.R z j) -
  ∑ a, (sh (s.K p) a z - sh s.R a z) * pd (ang a) (fun x => slots s.R x j) z

lemma identity (p : I) (hz : z ∈ s.full) (j) :
    (fun x => residual (bsh ∘ (s.K p)) (s.delta p) x j) =ᶠ[𝓝 z]
      (fun x => stir (wind (s.K p) x) ((s.delta p) x) j + s.forcing p x j) := by
  have cd := ((s.crude.app j).cd p hz).eventually (by decide)
  have cr := ((s.reference.app j).cd p hz).eventually (by decide)
  filter_upwards [cd, cr, (s.interior p hz).near, (s.inside hz).near]
    with x hd hr hx hy
  let u (x) := slots (s.K p) x j
  let v (x) := slots s.R x j
  have dv : DifferentiableAt ℝ v x := hr.differentiableAt (by decide)
  have du : DifferentiableAt ℝ u x := by
    rw [← sub_add_cancel u v]
    exact (hd.differentiableAt (by decide)).add dv
  have adv :
      D v x (T (s.K p) x) - D v x (T s.R x) =
        ∑ a, (sh (s.K p) a x - sh s.R a x) * pd (ang a) v x := by
    rw [D_sum, D_sum, ← Finset.sum_sub_distrib, Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp [T, nvec, ang, tanIx, sh, sub_mul]
    change 1 * pd 1 v x - 1 * pd 1 v x = 0
    exact sub_self _
  change fderiv ℝ (u - v) x (T (s.K p) x) - _ = _
  rw [fderiv_sub du dv, sub_apply]
  change D u x (T (s.K p) x) - D v x (T (s.K p) x) - (u x - v x) =
    stir _ (slots (s.K p) x - slots s.R x) _ + _
  unfold forcing
  rarith [adv, transport hx j, transport hy j,
    stir_sub (wind (s.K p) x) (wind s.R x) (slots (s.K p) x) (slots s.R x) j]

omit [CurvatureAPI] [BianchiAPI] in
lemma stir_jet {w : I → V 4 → Fin 3 → Fin 2 → ℝ} {x : I → V 4 → Slot → ℝ} {r t}
    (h : ∀ i a, Jet s.full 238 (fun p z => w p z i a) r)
    (g : Jet s.full 238 x t) (j) :
    Jet s.full 238 (fun p z => stir (w p z) (x p z) j) (r * t) := by
  rcases j with i | ⟨a, b⟩ | _
  · exact (Jet.sum fun a : Fin 2 =>
      ((h a.succ a).mul (g.app (.mixed i))).add
        ((h i a).mul (g.app (.mixed a.succ)))).neg
  · exact (Jet.sum fun c : Fin 2 =>
      ((h a.succ c).mul (g.app (.screen c b))).add
        ((h b.succ c).mul (g.app (.screen c a)))).neg
  · exact Jet.zero s.pos fun p _ hz => mul_nonneg ((h 0 0).nonneg p hz) (g.nonneg p hz)

lemma forcing_jet (j) : Jet s.full 238 (fun p z => s.forcing p z j) (s.cost regular) := by
  have l : 238 ≤ 239 := by decide
  have h i a := (((s.pair_sh a).tang i).lower l).diff
  have k := s.stir_jet (w := fun p => wind (s.K p) - wind s.R) h
    (s.reference.lower (by decide)) j
  rw [mul_one] at k
  exact (k.add ((s.pair_drive j).lower l).diff).sub
    (Jet.sum fun a => (((s.pair_sh a).lower (by decide)).diff).mul_right
      (((s.reference.app j).tang a.succ).lower l))

omit [CurvatureAPI] [BianchiAPI] in
lemma drift : Jet s.full 240 (fun p => bsh ∘ (s.K p)) (fun _ => pace s.top) :=
  ⟨s.pos, s.pair_b.left.cd, Bound.of_le fun ⟨p, z⟩ hz => by
    change ‖cnorm _ _ _‖ ≤ pace s.top z
    rw [Real.norm_of_nonneg (cnorm_nonneg ..)]
    rarith [s.slow p z hz, pace_pos s.top z]⟩

lemma bound :
    Jet (zone s.G s.top (3 / 2)) 238 s.delta (fun p => price (s.A p)) := by
  refine carry s.A s.gate (b := fun p => bsh ∘ (s.K p))
    (fun p _ => (s.drift.lower (by decide)).cd p)
    (fun p z hz => (cnorm_mono (by decide)).trans (s.slow p z hz))
    (fun p _ => (s.crude.lower (by decide)).cd p) s.start ?_
  have autoJet : Jet s.full 238 s.delta (fun p => cnorm 238 (s.delta p)) :=
    ⟨s.pos, (s.crude.lower (by decide)).cd,
      Bound.of_le fun _ _ => (Real.norm_of_nonneg (cnorm_nonneg ..)).le⟩
  have w i a : Jet s.full 238 (fun p z => wind (s.K p) z i a) (fun _ => pace s.top) :=
    ((s.drift.app a).tang i).lower (by decide)
  refine Jet.pi fun j => Jet.congr (Jet.add
    ((s.stir_jet w autoJet j).mono ?_)
    ((s.forcing_jet j).mono ?_)) (fun p _ hz => s.identity p hz j)
  · exact fun p z hz => mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (price_pos _ (s.pos hz)).le) (pace_pos ..).le
  · exact fun p z hz => ((min_le_right ..).trans (fee_le_eta _ (s.unit hz))).trans
      (mul_le_mul (le_add_of_nonneg_right (wt_pos ..).le)
        (le_add_of_nonneg_right (cnorm_nonneg ..))
        (price_pos _ (s.pos hz)).le (pace_pos ..).le)

/-- The critical envelope estimate. -/
lemma critical : s.Sharp 238 slots :=
  ⟨(s.reference.lower (by decide)).restrict s.sub, s.bound⟩

end Scene

/-!
# From critical slots to sharp comparison estimates

These include the whole normal derivative of the metric, as well as
the normal derivative of screen Schouten.
-/

attribute [local irreducible] jnorm

open SmoothBranching.Middle Grade

variable {I : Type}

public lemma yJet {s : Set (V 4)} {n : ℕ} (p : ∀ {z}, z ∈ s → 0 < z 0) :
    Jet s n (fun (_ : I) z => z 0) (fun _ z => z 0) :=
  ⟨p, fun _ _ _ => (contDiff_apply ..).contDiffAt,
    Bound.congr ((Bound.const _ (etaFee n 16)).mul_left
      (Bound.refl fun _ hz => (p hz).le)) fun _ hz => cnorm_Y _ (p hz)⟩

namespace Scene
variable (s : Scene I)

section
variable [CurvatureAPI] [BianchiAPI]

public lemma sy (i) : s.Sharp 238 (fun K => sSlot K 0 (tanIx i)) := by
  have h : s.Raw 240 (fun K z => (vol K z)⁻¹) :=
    s.pair _ fun _ g =>
      ((contDiffAt_id.matrix_det.log g.det).div_const _).exp.inv (Real.exp_ne_zero _)
  refine (((s.pair_f.mul h).lower (by decide)).mul (s.critical.app (.mixed i))).congr
    fun K z h => ?_
  rw [Function.comp_apply, slots, area, vol, sSlot]
  field_simp [h.fp.ne', Real.exp_ne_zero]

lemma ya : s.Sharp 238 Sya :=
  Pair.pi fun i => s.sy i.succ

public lemma kap : s.Sharp 238 kappa :=
  ((s.sy 0).add (Pair.sum fun a : Fin 2 =>
    ((s.pair_sh a).lower (by decide)).mul (s.sy a.succ))).congr
      fun _ _ h => (eq_sub_iff_add_eq.mp (schouten_eq h 0)).symm

end

/-! ## Reconstruct the metric -/

structure Good (u : Met → V 4 → ℝ) : Prop where
  base : s.Raw 238 u
  normal : s.Sharp 238 (fun K => pd 0 (u K))
  d {K z} : Interior K z → DifferentiableAt ℝ (u K) z

namespace Good
variable {s} {u v : Met → V 4 → ℝ}

lemma add (h : s.Good u) (g : s.Good v) : s.Good (fun K z => u K z + v K z) :=
  ⟨h.base.add g.base, (h.normal.add g.normal).congr
    (fun _ _ i => pd_add (h.d i) (g.d i)), fun i => (h.d i).add (g.d i)⟩

lemma mul (h : s.Good u) (g : s.Good v) : s.Good (fun K z => u K z * v K z) :=
  ⟨h.base.mul g.base,
    ((h.normal.mul_right g.base).add (h.base.mul g.normal)).congr
      (fun _ _ i => pd_fun_mul (h.d i) (g.d i)), fun i => (h.d i).mul (g.d i)⟩

lemma const (c : ℝ) : s.Good (fun _ _ => c) :=
  ⟨Pair.const _, (Pair.const 0).promote.congr fun _ _ _ => pd_const .., fun _ => differentiableAt_const _⟩

lemma sub (h : s.Good u) (g : s.Good v) : s.Good (fun K z => u K z - v K z) := by
  simpa [sub_eq_add_neg] using h.add ((const (-1)).mul g)

lemma sum {x : Fin 2 → Met → V 4 → ℝ} (h : ∀ i, s.Good (x i)) :
    s.Good (fun K z => ∑ i, x i K z) := by
  simp only [Fin.sum_univ_two]
  exact (h 0).add (h 1)

end Good

lemma good_y : s.Good (fun _ z => z 0) :=
  ⟨Pair.refl ((yJet s.pos).mono fun _ _ hz => (s.unit hz).2),
    (Pair.const 1).promote.congr (fun _ _ _ => by simp [pd_proj]),
    fun _ => diff_proj _⟩

lemma good_b (a) : s.Good (fun K => sh K a) :=
  ⟨(s.pair_sh a).lower (by decide), ((s.pair_twist a).lower (by decide)).promote,
    fun h => differentiableAt_pi.mp h.db a⟩

section
variable [CurvatureAPI] [BianchiAPI]

lemma good_f : s.Good (fun K => f ∘ K) :=
  let h := s.pair_f.lower (by decide : 238 ≤ 240)
  ⟨h, (h.mul s.kap).congr (fun _ _ hx => lapse_eq hx), fun i => i.df⟩

lemma good_sig (a b) : s.Good (fun K => sigm K a b) :=
  ⟨(s.pair_sig a b).lower (by decide), s.critical.app (.screen a b),
    fun h => (h.m1.contDiffAt.differentiableAt one_ne_zero).matrix_elem _ _⟩

def rebuild (v w : V 4) (K : Met) (z : V 4) :=
  form (z 0) (f (K z)) (σ (K z)) (bsh (K z)) v w

open Good in
lemma good (v w : V 4) : s.Good (rebuild v w) := by
  have n (v : V 4) := (const (v 0)).add (s.good_y.mul (const (v 1)))
  have p (v : V 4) a := (const (sp (sp v) a)).sub ((const (v 1)).mul (s.good_b a))
  exact (s.good_f.mul (((const (v 1)).mul (n w)).add ((n v).mul (const (w 1))))).add
    (Good.sum fun a => (p v a).mul (Good.sum fun b => (s.good_sig a b).mul (p w b)))

public lemma normal : s.Sharp 238 (fun K => pd 0 K) := by
  let e (i) : V 4 := Pi.single i 1
  refine Pair.pi fun i => Pair.pi fun j =>
    (s.good (e i) (e j)).normal.congr fun K z h => ?_
  have g : (fun x => K x i j) =ᶠ[𝓝 z] rebuild (e i) (e j) K :=
    h.near.mono fun _ hx => (bil_single ..).symm.trans (hx.shape.bil_eq ..)
  exact (pd_matrix_elem (h.m1.contDiffAt.differentiableAt one_ne_zero) i j).symm.trans g.pd_eq

end

/-! ## Normal derivative of screen Schouten -/

lemma dAng (a i j) : s.Raw 237 (fun K => pd (ang a) (entry K i j)) :=
  ((s.base.entry i j).lower (by decide)).tang a.succ

lemma angular (a b c) : s.Raw 237 (fun K => lower K (ang a) (ang b) (ang c)) := by
  unfold lower
  simp only [div_eq_mul_inv]
  exact (((s.dAng a _ _).add (s.dAng b _ _)).sub (s.dAng c _ _)).mul (Pair.const _)

variable [CurvatureAPI] [BianchiAPI]

lemma lowerY (a b) : s.Sharp 237 (fun K => lower K 0 (ang a) (ang b)) := by
  unfold lower
  simp only [div_eq_mul_inv]
  have h := (s.critical.app (.screen a b)).lower (by decide : 237 ≤ 238)
  exact ((h.add (s.dAng a _ _).promote).sub (s.dAng b _ _).promote).mul_right (Pair.const _)

lemma rotate (a b) : s.Sharp 237 (fun K => turn K a b) := by
  have l : 237 ≤ 238 := by decide
  have j : 237 ≤ 240 := by decide
  have i c d := (s.pair_si c d).lower j
  have h := s.screen.lower j
  have v c : s.Sharp 238 (fun K => sSlot K (ang c) 0) :=
    (s.ya.app c).congr fun _ _ hx => hx.s_sym.apply ..
  exact (((v a).tang b.succ).add
    ((Pair.sum fun c => Pair.sum fun d =>
      ((i c d).mul (s.lowerY a d)).mul_right (h.entry c b)).add
        (((s.cross.app a).lower j).mul ((s.ya.app b).lower l)))).sub
    ((Pair.sum fun c => Pair.sum fun d =>
      ((i c d).mul (s.angular b a d)).mul ((v c).lower l)).add
        ((h.entry b a).mul (s.kap.lower l)))

lemma residue_bound : s.Sharp 237 residue := by
  have l : 237 ≤ 240 := by decide
  have i c d := (s.pair_si c d).lower l
  have t := s.critical.lower (by decide : 237 ≤ 238)
  exact ((t.app .trace).add (Pair.sum fun a => Pair.sum fun b =>
    Pair.sum fun c => Pair.sum fun d =>
      (((i a c).mul (t.app (.screen c d))).mul_right (i d b)).mul_right
        ((s.screen.entry a b).lower l))).sub
      (Pair.sum fun a => Pair.sum fun b => (i a b).mul (s.rotate a b))

lemma schouten : s.Sharp 237 (fun K => pd 0 (Saa K)) := by
  refine Pair.pi fun a => Pair.pi fun b => ?_
  have h := ((s.rotate a b).add (s.rotate b a)).add
    (s.residue_bound.mul_right ((s.pair_sig a b).lower (by decide)))
  refine (h.mul_right (Pair.const (2 : ℝ)⁻¹)).congr fun K z hx => ?_
  have d : DifferentiableAt ℝ (Saa K) z :=
    (cd_σ (hx.met.schouten_contDiffAt (by decide))).differentiableAt one_ne_zero
  rw [← pd_matrix_elem d, ← div_eq_mul_inv]
  exact normal_S hx a b

/-! ## Extract comparison on a patch -/

omit [CurvatureAPI] [BianchiAPI] in
lemma each {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : Met → V 4 → E} (h : s.Sharp 230 u) :
    ∀ᶠ C in atTop, ∀ i (D : Envelope), (∀ t, C * (s.A i).f t ≤ D.f t) →
      ∀ z ∈ s.dom sharp, cnorm 230 (u (s.K i) - u s.R) z ≤ price D z := by
  filter_upwards [h.diff.bound.eventually] with C b i D f z hz
  refine (le_abs_self _).trans ((b (i, z) hz).trans ?_)
  change C * price (s.A i) z ≤ price D z
  rw [price, price, ← mul_div_assoc, ← mul_assoc]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (f _) (wt_pos ..).le) (Real.sqrt_nonneg _)

public lemma comparison :
    ∀ᶠ C in atTop, ∀ i (D : Envelope), (∀ t, C * (s.A i).f t ≤ D.f t) →
      (∀ z ∈ zone s.G s.top 8, LocalVac 400 (s.K i) z) →
      GateBound s.G s.top s.R (s.K i) (s.A i) →
      Comparison s.G s.top s.R (s.K i) D := by
  have l : 230 ≤ 238 := by decide
  filter_upwards [s.each (s.normal.lower l), s.each (s.kap.lower l),
    s.each (s.ya.lower l), s.each (s.schouten.lower (by decide)), eventually_ge_atTop 1]
    with C a b c e p i D h vac gate
  refine ⟨vac, fun z y t r => (gate z y t r).trans ?_, fun z hz =>
    ⟨a i D h z hz, b i D h z hz, c i D h z hz, e i D h z hz⟩⟩
  exact mul_le_mul_of_nonneg_right
    ((le_mul_of_one_le_left ((s.A i).pos _).le p).trans (h _)) (wt_pos ..).le

end Scene

end

end OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Strip
