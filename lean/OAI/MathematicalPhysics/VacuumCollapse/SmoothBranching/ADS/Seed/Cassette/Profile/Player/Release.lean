module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Cassette.Profile.Player.Soundcheck
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear

/-!
# Two-pulse output

Assembling the rectangle contract. Besides the main short time scale, there are
two small parameters here with separate roles:

* pulse scale: write eps as h^10. Expenses in a pulse are eps; off the pulses,
  h^22. Thus the last tuning (h^21) and the gap yaw (scale h^20) are resolved.
* boost scale: fixing a standard rectangle from this construction, we can
  arrange opening on another, still shorter scale, with control of how much
  this changes the early geometry.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Cassette.Profile.Player

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix
open _root_.Set _root_.Filter
open scoped Topology _root_.ContDiff
open scoped FastInstances
open _root_.Matrix
open scoped Matrix.Norms.Elementwise
open scoped FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open Ultra

variable {m : Player} {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma jet_step {k : ℕ} {f : E → F} {S : Set E} {v : E} {C : ℝ}
    (h : Convex ℝ S) (h0: (0 : E) ∈ S) (hv : v ∈ S)
    (jets : ∀ x ∈ S, ContDiffAt ℝ ↑(k + 1) f x ∧ jnorm (k + 1) f x ≤ C) :
    ContDiffAt ℝ k ((fun x => f (v + x)) - f) 0 ∧
      jnorm k ((fun x => f (v + x)) - f) 0 ≤ C * ‖v‖ := by
  have cd : ContDiffAt ℝ k f 0 := (jets _ h0).1.of_le (by simp)
  have cv : ContDiffAt ℝ k (fun x => f (v + x)) 0 := by
    refine ContDiffAt.comp (g := f) _ ?_ ((contDiffAt_const (c := v)).add contDiffAt_id)
    rw [add_zero]
    exact (jets _ hv).1.of_le (by simp)
  refine ⟨cv.sub cd, jnorm_le_iff.mpr fun i hi => ?_⟩
  rw [iteratedFDeriv_sub_apply (cv.of_le (by exact_mod_cast hi)) (cd.of_le (by exact_mod_cast hi)),
    iteratedFDeriv_comp_add_left, add_zero]
  conv_rhs => rw [← sub_zero v]
  refine h.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) ?_ ?_ h0 hv
  · exact fun x hx => (jets x hx).1.differentiableAt_iteratedFDeriv
      (by exact_mod_cast Nat.lt_succ_of_le hi)
  intro x hx
  have := jnorm_le_iff.mp (jets x hx).2 (i + 1) (Nat.succ_le_succ hi)
  rwa [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, LinearIsometryEquiv.norm_map] at this

lemma jet_slide {f : Hy (E → F)} {S : Hy (Set E)} {v : Hy E}
    (h : Ev (Convex ℝ S ∧ (0 : E) ∈ S ∧ v ∈ S))
    (jets : ∀ x : Hy E, Ev (x ∈ S) → AllJetAt .base 1 f x) :
    AllJetAt .base ‖v‖ (fun x => f (v + x) - f x) 0 := by
  intro k
  obtain ⟨C, hC, _, e⟩ := jetAt_uniform .base (fun x => x ∈ S) (fun _ => k + 1) (fun _ => 1)
    (fun _ => f) (fun x => x) (fun x hx => jets x hx (k + 1))
  refine JetAt.of_bound (B := C * ‖v‖) ?_ ?_
  · exact (hC.mul (.refl _)).trans (bound_eq (Ev.of_forall (one_mul _)))
  filter_upwards [h, e] with i hh ee
  apply jet_step hh.1 hh.2.1 hh.2.2
  simpa only [abs_one, mul_one] using ee

lemma plug {f : Hy (Pod → F)} {w : Hy ℝ}
    {g : Hy (E → Pod)} {x : Hy E} (hf : Amp w f) (hg : AllJetAt .base 1 g x)
    (e : Ev (g x = 0)) : AllJetAt .base w (fun y => f (g y)) x :=
  hg.comp_left (hf.congr_point (e.mono Eq.symm))

lemma feed {w a : Hy ℝ} {f : Hy (E → F)} {x : Hy E}
    (ha : a ≲[.base] w) (hf : AllJetAt .base 1 f x) :
    AllJetAt .base w (fun y => a • f y) x :=
  (hf.const_smul ha).mono (bound_eq (Ev.of_forall (mul_one _)))

lemma pair_up {a : Hy (E → ℝ)} {b : Hy (E → V 3)} {x : Hy E} (ha : AllJetAt .base 1 a x)
    (hb : AllJetAt .base 1 b x) :
    AllJetAt .base 1 (fun y => tx (a y) (b y)) x :=
  (ha.prodMk hb).map (txCLE 3).toContinuousLinearMap

/-! ## Changing the parameter -/

def lane := Metric.ball (0 : V 4) 2 ×ˢ {(0 : V 4)}

section
variable [Align.EndAPI] {i : Hy Patch} (w : m.Session i)
include w

lemma run_level (a : Hy Pod) (ha : Ev (a ∈ lane)) :
    AllJetAt .base 1 (fun x : Pod => m.record i.r x.1 (i.loc x)) a := by
  let j : Hy Patch := ⟨i.r, i.z, a.1⟩
  have ss : m.Session j := ⟨(w.ok.and ha).mono fun ⟨h, b⟩ =>
    ⟨h.small, mem_ball_zero_iff.mp b.1, h.mem⟩⟩
  refine (AllJetAt.comp_add_left (x := a) (-a) (ss.mixdown.level.congr_point ?_)).congr ?_
  · exact Ev.of_forall (neg_add_cancel _).symm
  filter_upwards [ha] with n b
  have e : a.2 = 0 := b.2
  exact Eventually.of_forall fun x => by simp [Patch.loc, Patch.par, Patch.δ, j, e]

lemma run_change :
    Amp ‖i.p‖ (fun x => m.record i.r (i.p + x.1) (i.loc x) - m.record i.r x.1 (i.loc x)) := by
  have f : Ev (Convex ℝ lane ∧ (0 : Pod) ∈ lane ∧ (i.p, 0) ∈ lane) :=
    w.ok.mono fun h =>
      ⟨(convex_ball _ _).prod (convex_singleton _),
        ⟨Metric.mem_ball_self (by norm_num), rfl⟩, mem_ball_zero_iff.mpr h.par, rfl⟩
  have := jet_slide f (run_level w)
  simpa only [Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _), Patch.loc,
    Prod.fst_add, Prod.snd_add, zero_add] using! this

lemma run_zoom {d : Hy ℝ} (e : Ev (i.δ = d)) :
    TiltAt .base ‖i.p‖ (fun _ => d⁻¹) (m.record i.r i.p - m.record i.r 0) i.z := by
  have s : AllJetAt .base 1 (fun x : V 4 => x) 0 := .id (.const _)
  have t : i.δ ≲[.base] 1 :=
    bounded_by 1 (w.tick.mono fun h => (abs_of_pos h.1).trans_le h.2)
  have q : AllJetAt .base 1 (fun x : V 4 => tx (x 0) (i.δ • sp x)) 0 :=
    pair_up (s.apply 0) (feed t (s.map (spCLM 3)))
  apply (TiltAt.iso_zoom_iff ?_).mpr
  · refine (plug (run_change w) (AllJetAt.zero.prodMk q) ?_).congr ?_
    · exact Ev.of_forall (by simp)
    filter_upwards [e] with n he
    exact Eventually.of_forall fun x => by simp [Patch.loc, he, tx_smul, tx_sp]
  · exact (e.and w.tick).mono fun ⟨h, b⟩ => inv_ne_zero (h ▸ b.1.ne')

end

lemma faint_power {a : Hy ℝ} (tiny : a ≺ 1) {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    Ev (a ^ b ≤ c) := by
  have h := Near.map_nhds (near_zero_iff.mpr tiny)
    (continuousAt_id.rpow_const (Or.inr hb.le))
  simp only [id_eq, Real.zero_rpow hb.ne'] at h
  exact h.mem (ge_mem_nhds hc)

/-! ## Boost -/

def lever (a : ℝ) : V 4 := Pi.single 0 a

lemma solo_place {r : Reel} (h : r.Ok) : 1.9 * r.U ≤ r.solo := by linarith [h.solo_lower]

/-- Algebraic condition sufficient to boost the intro to the desired level. -/
lemma rise {r : Reel} (h : r.Ok) (hθ : r.θ = 1) {s b : ℝ} (hs : 0 < s)
    (ht : r.τ = s ^ b) (ha : s ^ (0.2 - 0.15 - (b + b)) ≤ r.h ^ 22) {u : ℝ} (hu : r.τ ≤ u) :
    s ^ (0.2 : ℝ) ≤ atY (u, lever (s ^ (0.15 : ℝ))) r.intro := by
  refine le_trans ?_ (h.intro_fast _ hu)
  rw [hθ, one_mul, lever, Pi.single_eq_same, ht]
  rw [Real.rpow_sub hs, Real.rpow_sub hs, Real.rpow_add hs, div_le_iff₀ (by positivity),
    div_le_iff₀ (by positivity)] at ha
  exact ha.trans_eq (by ring)

lemma lever_norm {a : ℝ} (ha : 0 ≤ a) : ‖lever a‖ = a := by
  simp [lever, Pi.norm_single, abs_of_nonneg ha]

lemma Small.primed [Align.EndAPI] [RicAPI] [CurvatureAPI] [ConformalAPI]
    {r : Reel} (h : m.Small r) (hθ : r.θ = 0) (p : Tap) :
    Primed r.U (m.record r p.val) := by
  intro s hs tiny b hb
  let q : Hy Reel := Reel.boosted r.U r.h (s ^ b)
  have small : Ev (m.Small q) := by
    filter_upwards [hs, faint_power tiny hb.1 (div_pos h.ok.u_pos (by norm_num : (0 : ℝ) < 8))]
      with _ hpos ht
    exact ⟨⟨h.ok.u_pos, h.ok.u_le, h.ok.h_pos, h.ok.h_le, h.ok.yaw_le,
      ⟨zero_le_one, le_rfl⟩, Real.rpow_pos_of_pos hpos _, ht⟩, h.scale⟩
  let v : Hy (V 4) := lever (s ^ (0.15 : ℝ))
  have cost : Ev (‖v‖ = s ^ (0.15 : ℝ)) := hs.mono fun g => lever_norm (by positivity)
  have range : Ev (‖v‖ < 2 ∧ q.Armed v) := by
    filter_upwards [cost, faint_power tiny (by norm_num : (0 : ℝ) < 0.15) zero_lt_one] with _ e l
    refine ⟨e.trans_le l |>.trans_lt (by norm_num), ?_⟩
    change 1 * _ ∈ _
    simp only [one_mul, v, lever, Pi.single_eq_same]
    exact ⟨e ▸ norm_nonneg v, l⟩
  refine ⟨m.record q v, ?_, ?_, ?_⟩
  · exact (small.and range).mono fun ⟨g, c⟩ =>
      g.sails c.1 ((solo_place g.ok).trans g.ok.solo_end.le)
  · have gap : 0 < 0.2 - 0.15 - (b + b) := by linarith [hb.2]
    filter_upwards [small, range, hs, faint_power tiny gap (h.ok.hp 22)] with _ g c a d
    exact g.launch c.1 c.2 (solo_place g.ok) (fun _ hu _ => rise g.ok rfl a rfl d hu)
  intro z hz
  let i : Hy Patch := ⟨q, z, v⟩
  have place : Ev (z ∈ harbor q.solo) :=
    (hz.and small).mono fun ⟨a, g⟩ => wider (solo_place g.ok) a
  have w : m.Session i := ⟨by
    filter_upwards [small, range, place] with _ g c a
    exact g.spot c.1 a⟩
  have e : Ev (i.δ = s ^ b) :=
    (place.and small).mono fun ⟨a, g⟩ => (g.ok.gap_solo a.1.2.le).clock
  refine ((run_zoom w e).mono (bound_eq cost)).congr ?_
  filter_upwards [place, small] with _ a g
  filter_upwards [(water _).mem_nhds a] with x hx
  have t := g.rewind (p := 0) (by norm_num) h (tap_room p) rfl rfl (by simp) (by simp [hθ]) hx
  rw [Pi.sub_apply, t]
  rfl

/-! ## Tail algebra -/

lemma slot_add (x y : V 3) : tx 0 (x + y) = tx 0 x + tx 0 y := by rw [← tx_add, zero_add]

lemma slot_scale (a : ℝ) (x : V 3) : tx 0 (a • x) = a • tx 0 x := by rw [← tx_smul, mul_zero]

lemma tail_add (p q z) : tailEnd (p + q) z = tailEnd p z + tailEnd q z := by
  simp only [tailEnd, sp_add, map_add, LinearMap.add_apply, Pi.add_apply, smul_add, slot_add,
    vecMulVec_add, add_vecMulVec, add_smul]
  abel

lemma tail_scale (a : ℝ) (p z) : tailEnd (a • p) z = a • tailEnd p z := by
  unfold tailEnd
  simp only [sp_smul, map_smul, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul]
  rw [smul_comm _ a, slot_scale, smul_vecMulVec, vecMulVec_smul, mul_smul, ← smul_add,
    ← smul_add, smul_comm]

lemma swirl_cd {a : Pod} (hz : a.2 ∈ pad) :
    ContDiffAt ℝ ∞ (fun x : Pod => crossProduct (sp x.1) (dir (sp x.2))) a := by
  let L : V 3 →L[ℝ] V 3 →L[ℝ] V 3 :=
    LinearMap.toContinuousLinearMap
      (LinearMap.toContinuousLinearMap.toLinearMap.comp crossProduct)
  change ContDiffAt _ _ (fun x => L (sp x.1) (normal x.2)) a
  exact (L.contDiff.contDiffAt.comp _ contDiffAt_fst.sp).clm_apply
    ((normal_cd (pad_positive hz)).comp _ contDiffAt_snd)

lemma tensor_cd {a : Pod} {v : Pod → ℝ} {w : Pod → V 4}
    (d : ContDiffAt ℝ ∞ v a) (y : ContDiffAt ℝ ∞ w a) (u : V 4) :
    ContDiffAt ℝ ∞ (fun x : Pod => v x ^ 3 •
      (x.1 0 • vecMulVec u u + vecMulVec u (w x) + vecMulVec (w x) u)) a := by
  refine contDiffAt_matrix.mpr (fun i j => ?_)
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, vecMulVec_apply]
  exact (d.pow 3).mul
    ((((contDiffAt_pi.mp contDiffAt_fst 0).mul contDiffAt_const).add
      (contDiffAt_const.mul (contDiffAt_pi.mp y j))).add
      ((contDiffAt_pi.mp y i).mul contDiffAt_const))

lemma tail_cd {a : Pod} (hz : a.2 ∈ pad) :
    ContDiffAt ℝ ∞ (Function.uncurry tailEnd) a := by
  have h := pad_positive hz
  have d : ContDiffAt ℝ ∞ (fun x : Pod => R x.2) a :=
    (contDiffAt_rad (by intro e; rw [e] at h; simp at h)).comp _ contDiffAt_snd.sp
  have y := (contDiffAt_const (c := 0)).tx ((d.inv h.ne').smul (swirl_cd hz))
  exact tensor_cd ((v_cd h).comp a contDiffAt_snd) y (tx 1 0)

lemma tail_jets {p z : Hy (V 4)} (K : ℝ) (hp : Ev (‖p‖ ≤ K)) (hz : Ev (z ∈ pad)) :
    AllJetAt .base 1 (tailEnd p) z := by
  have c : AllJetAt .base 1 (fun _ : V 4 => p) z :=
    .const (bounded_by K (hp.mono fun h => (abs_of_nonneg (norm_nonneg _)).trans_le h))
  have a : AllJetAt .base 1 (fun x => x) z :=
    .of_compact pad_compact (fun _ _ => contDiffAt_id) hz
  refine (c.prodMk a).comp_left (g := Function.uncurry tailEnd) ?_
  exact .of_compact ((isCompact_closedBall 0 K).prod pad_compact)
    (fun _ h => tail_cd h.2)
    ((hp.and hz).mono fun h => ⟨mem_closedBall_zero_iff.mpr h.1, h.2⟩)

def spinKnob : V 4 := tx 0 (-yaw • pole)

lemma splice {r : Reel} {p z : V 4} {a : ℝ} {v : V 4}
    (m : r.mass (z 0) p = a + v 0 / 2)
    (s : r.whirl (z 0) p = sp v) :
    demo r p z = vaidyaEnd a z + tailEnd v z := by
  unfold demo vaidyaEnd
  rw [m, s, add_assoc, ← tail_add,
    show 2 * (a + v 0 / 2) - 2 = (2 * a - 2) + v 0 by ring,
    ← zero_add (sp v), tx_add, tx_sp]

def soloGain (r : Reel) (u : ℝ) := r.span * (r.pass First u - r.pass Last u)
def lastGain (r : Reel) (u : ℝ) := r.h ^ 21 * r.pass Last u

lemma slice (r : Reel) (p : Tap) (z : V 4) :
    demo r p.val z = vaidyaEnd (r.mass0 (z 0)) z +
      (soloGain r (z 0) • tailEnd spinKnob z + lastGain r (z 0) • tailEnd p.val z) := by
  rw [← tail_scale, ← tail_scale, ← tail_add]
  apply splice
  · simp [Reel.mass, squash_eq p.property, spinKnob, lastGain, mul_comm]
  · rw [Reel.whirl, squash_eq p.property, sp_add, sp_smul, sp_smul, spinKnob,
      sp_tx, smul_smul, soloGain, lastGain]
    congr 2 <;> ring

lemma slice_small {r : Reel} (h : r.Ok) (u) :
    |soloGain r u| ≤ r.eps ∧ |lastGain r u| ≤ r.eps := by
  obtain ⟨a, b⟩ := r.pass_range First u
  obtain ⟨c, d⟩ := r.pass_range Last u
  rw [soloGain, lastGain, abs_mul, abs_mul, abs_of_pos h.span_pos,
    abs_of_pos (h.hp 21), abs_of_nonneg c]
  constructor
  · refine (mul_le_of_le_one_right h.span_pos.le
      (abs_le.mpr ⟨by linarith, by linarith⟩)).trans ?_
    rw [Reel.span, sq]
    exact mul_le_of_le_one_right h.eps_pos.le h.eps_one
  · exact (mul_le_of_le_one_right (h.hp 21).le d).trans
      (pow_le_pow_of_le_one h.h_pos.le h.h_one (by decide : 10 ≤ 21))

/-! ## The plain reel -/

def album (U e : ℝ) := Reel.plain U (e ^ (0.1 : ℝ))

def track (m : Player) (U e : ℝ) (p : Tap) := m.record (album U e) p.val

structure Pressed (m : Player) (U e : ℝ) : Prop where
  pos : 0 < e
  small : m.Small (album U e)

namespace Pressed
variable {U e : ℝ} (h : Pressed m U e)
include h

lemma ok : (album U e).Ok := h.small.ok

lemma eps : (album U e).eps = e := by
  change (e ^ (0.1 : ℝ)) ^ 10 = e
  rw [← Real.rpow_mul_natCast h.pos.le]; norm_num

lemma brief : (album U e).h ^ 21 = e ^ (2.1 : ℝ) := by
  change (e ^ (0.1 : ℝ)) ^ 21 = _
  rw [← Real.rpow_mul_natCast h.pos.le]; norm_num

lemma faint : (album U e).h ^ 22 = e ^ (2.2 : ℝ) := by
  change (e ^ (0.1 : ℝ)) ^ 22 = _
  rw [← Real.rpow_mul_natCast h.pos.le]; norm_num

lemma span : (album U e).span = e ^ 2 := by rw [Reel.span, h.eps]

lemma mass (u) : pulseMass U e u = (album U e).mass0 u := by
  unfold pulseMass
  rw [← h.span, show (0.5 : ℝ) = 1 / 2 by norm_num]
  rfl

lemma solo : (album U e).solo = 2 * U - e ^ 2 / 2 := by rw [Reel.solo, h.span]; rfl

lemma launch (p : Tap) :
    Opening (2 * U - e ^ 2 / 2) (0.25 * U) (0.1 * e ^ (2.2 : ℝ)) (track m U e p) := by
  have a : (album U e).Armed p.val := by
    change 0 * _ ∈ _
    simp
  rw [← h.solo, ← h.faint]
  exact h.small.launch (tap_room p) a le_rfl (fun _ hu ht =>
    h.ok.intro_main a ht.le (by change U / 4 ≤ _; linarith))

/-! Gap models are exact near the given retarded time -/

def Plays (U e : ℝ) (z : V 4) (p : Tap) (f : V 4 → Mat 4 4) :=
  (album U e).Gap (z 0) ∧ demo (album U e) p.val =ᶠ[𝓝 z] f

variable (p : Tap) {z : V 4}

lemma early (t : z 0 ≤ 2 * U - e ^ 2) : Plays U e z p Align.schwEnd := by
  have a : z 0 ≤ (album U e).solo := by rw [h.solo]; linarith [sq_nonneg e]
  refine ⟨h.ok.gap_solo a, ?_⟩
  filter_upwards [(continuous_apply 0).continuousAt.eventually (h.ok.pre a)] with y g
  exact demo_schw (g _).1 (g _).2

lemma gap (t : z 0 ∈ Icc (2 * U + e ^ 2) (4 * U - e ^ 2)) :
    Plays U e z p (vaidyaEnd 0.5 + e ^ 2 • tailEnd spinKnob) := by
  rw [← h.span] at t ⊢
  obtain ⟨l, k⟩ := h.ok.mid t.1 t.2
  refine ⟨l, ?_⟩
  filter_upwards [(continuous_apply 0).continuousAt.eventually k] with y g
  obtain ⟨a, b⟩ := g p.val
  rw [Pi.add_apply, Pi.smul_apply, ← tail_scale]
  exact splice (by rw [a]; norm_num [spinKnob])
    (by rw [b, sp_smul, spinKnob, sp_tx])

lemma late (t : 4 * U + e ^ 2 ≤ z 0) :
    Plays U e z p (vaidyaEnd 0 + e ^ (2.1 : ℝ) • tailEnd p.val) := by
  rw [← h.span] at t
  obtain ⟨l, k⟩ := h.ok.tail t
  refine ⟨l, ?_⟩
  filter_upwards [(continuous_apply 0).continuousAt.eventually k] with y g
  obtain ⟨a, b⟩ := g p.val p.property
  rw [Pi.add_apply, Pi.smul_apply, ← tail_scale, ← h.brief]
  exact splice (by rw [a, zero_add]; rfl) (by rw [b, sp_smul])

lemma reach : 4 * U + e ^ 2 ≤ 5 * U := by
  rw [← h.span]
  change 4 * (album U e).U + _ ≤ 5 * (album U e).U
  linarith [h.ok.u_pos, h.ok.span_le]

end Pressed

lemma offset_jet (x : Hy E) : AllJetAt .base 1 (fun y => -x + y) x :=
  .comp_add_left (-x)
    ((AllJetAt.id (.const _)).congr_point (Ev.of_forall (neg_add_cancel x).symm))

lemma Session.full [Align.EndAPI] {i : Hy Patch} (w : m.Session i)
    (D : ℝ) (e : Ev (i.δ = D)) :
    AllJetAt .base i.σ (m.record i.r i.p - demo i.r i.p) i.z := by
  have j := offset_jet i.z
  have f : AllJetAt .base 1 (fun x : V 4 =>
      tx (D⁻¹ • ((-i.z + x) 0)) (sp (-i.z + x))) i.z :=
    pair_up (feed (.const _) (j.apply 0)) (j.map (spCLM 3))
  refine (plug w.mixdown.error (AllJetAt.zero.prodMk f) ?_).congr ?_
  · exact Ev.of_forall (by simp)
  filter_upwards [e, w.tick] with _ a h
  exact Eventually.of_forall fun x => by
    rw [← a]
    simp only [Patch.loc, Patch.par, smul_eq_mul, add_zero, sp_tx]
    rw [tx_zero, mul_inv_cancel_left₀ h.1.ne', tx_sp, add_neg_cancel_left]
    rfl

lemma Session.spatial [Align.EndAPI] {i : Hy Patch} (w : m.Session i) :
    AllJetAt .base i.σ (fun x : V 3 =>
      (m.record i.r i.p - demo i.r i.p) (tx (i.z 0) x)) (sp i.z) := by
  have f := pair_up AllJetAt.zero (offset_jet (sp i.z))
  refine (plug w.mixdown.error (AllJetAt.zero.prodMk f) ?_).congr ?_
  · exact Ev.of_forall (by simp)
  exact Ev.of_forall (Eventually.of_forall fun x => by
    have a : i.z + tx 0 (-sp i.z + x) = tx (i.z 0) x := by
      calc
        _ = tx (i.z 0) (sp i.z) + tx 0 (-sp i.z + x) := by rw [tx_sp]
        _ = _ := by rw [← tx_add, add_zero, add_neg_cancel_left]
    simp [Patch.loc, Patch.par, a])

lemma plane_jet {z : Hy (V 4)} (hz : Ev (z ∈ pad)) :
    AllJetAt .base 1 (fun x : V 3 => tx (z 0) x) (sp z) := by
  have j : AllJetAt .base 1 (fun x => x) z :=
    .of_compact pad_compact (fun _ _ => contDiffAt_id) hz
  exact pair_up (.const (j.apply 0).val) (.id (j.map (spCLM 3)).val)

structure Stamp (m : Player) (U : ℝ) (e : Hy ℝ) : Prop where
  tiny : e ≺ 1
  made : Ev (Pressed m U e)

variable {U : ℝ} {e : Hy ℝ}

lemma Scale.stamp (s : m.Scale U) (pos : Ev (0 < e)) (tiny : e ≺ 1) :
    Stamp m U e := by
  refine ⟨tiny, ?_⟩
  have u : 0 < U / 8 := div_pos s.pos (by norm_num)
  have h : (0 : ℝ) < 0.1 := by norm_num
  filter_upwards [pos, faint_power tiny h u, faint_power tiny h yaw_pos] with _ a b c
  exact ⟨a, ⟨s.pos, s.small, Real.rpow_pos_of_pos a _, b, c, ⟨le_rfl, zero_le_one⟩, u, le_rfl⟩, s⟩

namespace Stamp
open Ultra.Extensions
variable (h : Stamp m U e)
include h

lemma relax : e ^ (2.2 : ℝ) ≲[.base] e ^ (2.1 : ℝ) := by
  apply Ultra.Budget.Bound.of_abs_le
  filter_upwards [h.made] with _ g
  rw [abs_of_pos (Real.rpow_pos_of_pos g.pos _)]
  exact (Real.rpow_le_rpow_of_exponent_ge g.pos (g.eps ▸ g.ok.eps_one)
    (by norm_num : (2.1 : ℝ) ≤ 2.2)).trans (le_abs_self _)

variable (p : Hy Tap) {z : Hy (V 4)}

lemma check (hz : Ev (z ∈ harbor (10 * U))) :
    m.Session ⟨album U e, z, p.val⟩ :=
  ⟨(h.made.and hz).mono fun ⟨g, b⟩ => ⟨g.small, tap_room _, b⟩⟩

variable [Align.EndAPI]

lemma full (hz : Ev (z ∈ harbor (10 * U))) {f : Hy (V 4 → Mat 4 4)}
    (model : Ev (Pressed.Plays U e z p f)) :
    AllJetAt .base (e ^ (2.2 : ℝ)) (track m U e p - f) z := by
  refine (((h.check p hz).full (U / 8) ?_).mono (bound_eq ?_)).congr ?_
  · exact model.mono fun g => g.1.clock
  · exact (model.and h.made).mono fun ⟨g, b⟩ => g.1.wide.trans b.faint
  exact model.mono fun g => (EventuallyEq.refl _ _).sub g.2.symm

lemma tail (hz : Ev (z ∈ harbor (10 * U) ∧ 4 * U + e ^ 2 ≤ z 0)) :
    AllJetAt .base (e ^ (2.2 : ℝ))
      (track m U e p - vaidyaEnd 0 - e ^ (2.1 : ℝ) • tailEnd p.val) z := by
  simp only [sub_sub]
  exact h.full p (hz.mono And.left) ((h.made.and hz).mono fun ⟨g, b⟩ => g.late p b.2)

lemma late (hz : Ev (z ∈ harbor (10 * U) ∧ 4 * U + e ^ 2 ≤ z 0)) :
    AllJetAt .base (e ^ (2.1 : ℝ)) (track m U e p - vaidyaEnd 0) z := by
  have b : Ev (z ∈ pad) := (h.check p (hz.mono And.left)).center
  refine (((h.tail p hz).mono h.relax).add
    (feed (.refl _) (tail_jets 1 (Ev.of_forall p.property) b))).congr ?_
  exact Ev.of_forall (Eventually.of_forall fun x => by simp)

omit h [Align.EndAPI] in
lemma knob_eq : vec4 0 0 0 (-yaw) = spinKnob := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  rw [spinKnob, tx_succ]
  fin_cases j <;> simp [pole]

lemma middle (hz : Ev (z ∈ harbor (10 * U) ∧ z 0 ∈ Icc (2 * U + e ^ 2) (4 * U - e ^ 2))) :
    AllJetAt .base (e ^ (2.2 : ℝ))
      (track m U e p - vaidyaEnd 0.5 - e ^ 2 • tailEnd (vec4 0 0 0 (-yaw))) z := by
  simp only [sub_sub, knob_eq]
  exact h.full p (hz.mono And.left) ((h.made.and hz).mono fun ⟨g, b⟩ => g.gap p b.2)

omit [Align.EndAPI] in
lemma solo_size (u : Hy ℝ) :
    soloGain (album U e) u ≲[.base] e :=
  .of_abs_le (h.made.mono fun g =>
    ((slice_small g.ok u).1.trans_eq g.eps).trans (le_abs_self _))

omit [Align.EndAPI] in
lemma tail_size (u : Hy ℝ) :
    lastGain (album U e) u ≲[.base] e :=
  .of_abs_le (h.made.mono fun g =>
    ((slice_small g.ok u).2.trans_eq g.eps).trans (le_abs_self _))

lemma spatial (hz : Ev (z ∈ harbor (10 * U))) :
    AllJetAt .base e
      (fun x : V 3 =>
        (track m U e p - vaidyaEnd (pulseMass U e (z 0))) (tx (z 0) x))
      (sp z) := by
  have w := h.check p hz
  have b : Ev (z ∈ pad) := w.center
  have j := (feed (h.solo_size (z 0))
      (tail_jets ‖spinKnob‖ (p := spinKnob) (Ev.of_forall le_rfl) b)).add
    (feed (h.tail_size (z 0)) (tail_jets 1 (Ev.of_forall p.property) b))
  have t := (plane_jet b).comp_left (j.congr_point (Ev.of_forall (tx_sp z).symm))
  refine ((w.spatial.mono (Ultra.Budget.Bound.of_abs_le ?_)).add t).congr ?_
  · exact (h.made.and w.faint).mono fun ⟨g, d⟩ => (abs_of_pos d.1).trans_le
      (((g.ok.wide_high _).trans_eq g.eps).trans (le_abs_self _))
  filter_upwards [h.made] with _ g
  apply Eventually.of_forall
  intro x
  beta_reduce
  rw [Pi.sub_apply, Pi.sub_apply, g.mass, slice, tx_zero, ← sub_sub, sub_add_cancel]
  rfl

lemma models (hz : Ev (z ∈ harbor (10 * U))) :
    ∃ a ∈ Icc (0 : ℝ) 1, ‖track m U e p z - vaidyaEnd a z‖ ≺ 1 := by
  let v : Hy ℝ := pulseMass U e (z 0)
  have b : Ev (v ∈ Icc (0 : ℝ) 1) :=
    h.made.mono fun g => by rw [show v = _ from g.mass (z 0)]; exact Reel.mass0_range ..
  obtain ⟨a, ha, near⟩ := isCompact_Icc.exists_near b
  obtain ⟨x, hx, n⟩ := pad_compact.exists_near (show Ev (z ∈ pad) from (h.check p hz).center)
  let k : ℝ → V 4 := fun c => tx (2 * c - 2) 0
  have cd : ContDiff ℝ ∞ k :=
    ((contDiff_const.mul contDiff_id).sub contDiff_const).tx contDiff_const
  have d := (tail_cd (a := (k a, x)) hx).continuousAt
  have l := ((near.map_nhds cd.continuous.continuousAt).prodMk n).map_nhds d
  have r := ((Near.const (k a)).prodMk n).map_nhds d
  have w : ‖track m U e p z - vaidyaEnd v z‖ ≺ 1 := by
    have g := (Ultra.Budget.bound_base.mp (h.spatial p hz).val).trans_strict h.tiny
    simpa only [Pi.sub_apply, tx_sp] using! g
  have diff : Near (𝓝 0) (track m U e p z - vaidyaEnd v z) := by
    simpa only [near_nhds_iff, dist_zero_right] using w

  have t := diff.add (l.sub r)
  rw [sub_self, zero_add] at t
  have g : Near (𝓝 0) (track m U e p z - vaidyaEnd a z) := by
    apply t.congr
    exact Ev.of_forall (by intro; simp only [Function.uncurry, vaidyaEnd, k]; abel)
  exact ⟨a, ha, by simpa only [dist_zero_right] using near_nhds_iff.mp g⟩

lemma motion : Motion U e (track m U e p) where
  launch := h.made.mono fun g => g.launch p
  spatial := h.spatial p
  early hz := h.full p (hz.mono And.left)
    ((h.made.and hz).mono fun ⟨g, b⟩ => g.early p b.2)
  gap := ⟨yaw, yaw_pos, fun _ => h.middle p⟩
  late := h.late p

lemma drum [RicAPI] [CurvatureAPI] [ConformalAPI] :
    Drum U e (track m U e) where
  pos := h.made.mono Pressed.pos
  tiny := h.tiny
  wake := h.made.mono fun g p => g.small.wake (tap_room p) rfl
  runs := h.made.mono fun g => g.small.runs.mono (fun _ a => a.1)
  models p := h.models p
  tail p hz := h.tail p ((h.made.and hz).mono fun ⟨g, b⟩ =>
    ⟨b.1, g.reach.trans b.2.le⟩)

end Stamp

/-- Deliver the two-pulse vacuum rectangles. -/
public theorem cassetteAPI [SeriesAPI] [RicAPI] [Align.EndAPI]
    [CurvatureAPI] [ConformalAPI] : CassetteAPI where
  pulse := by
    obtain ⟨d⟩ := player
    filter_upwards [d.scale_eventually] with U s
    intro e pos tiny
    have h := s.stamp pos tiny
    exact ⟨d.track U e, h.drum, fun p => h.motion p, h.made.mono fun g p => g.small.primed rfl p⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Seed.Cassette.Profile.Player.cassetteAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Cassette.Profile.Player
