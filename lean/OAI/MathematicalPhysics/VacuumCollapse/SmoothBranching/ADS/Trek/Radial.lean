module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Trek.Annular
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Past.LR.LegAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Trek.Capsule

/-!
# The leg: radial estimates

The reference inverse differs from Minkowski by order m·t + 1/t.
After allowing a conformal correction we get, on longitudinal
contraction, the better cost m + u/t² (u = shifted retarded time)
in conormal jets. We use:

* the centered Gauss identity of the fill;
* the expansion on the annulus: in the exterior minus fill, the
  term of order 1/t is aligned with the outgoing front.

This also gives an estimate of the `sway`: the raised null form
(modulo a radial vector), in the front region.

Includes applications to the exterior: radial estimate, and output
in the exit regime (`Compass`, `Capsule`).

As a further application we can now use the dispersive estimate
(`Trial.speed`). We gain especially on sway *relative* to the exterior,
getting cost 1/t² in bounded retarded time.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Trek

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

sb_fix_matrix

@[expose] public section
noncomputable section

section
open scoped Ultra.Auction Ultra.JPrice

open Set Filter Ultra Past Align Exit
open Past.LR (t Q η)
open Launch (bh)
open scoped ContDiff Real Matrix Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

/-! ## The radial structure of the reference -/

section
open scoped RealLinear

/-! ### Algebra -/

/-- Measure a vector modulo the outgoing radial direction. -/
def side (q v : V 4) : V 3 := sp v - t v • ang q

def longitudinal (c : V 4 → ℝ) (g : Rep) (q : V 4) :=
  (g q - c q • eta 4) *ᵥ q

def raised (c : V 4 → ℝ) (g : Rep) (q : V 4) :=
  c q • (g q)⁻¹ - eta 4

section

open Matrix

theorem side_sub (q v w : V 4) : side q (v - w) = side q v - side q w := by
  simp only [side, sp_sub, LR.t, Pi.sub_apply, sub_smul]
  exact sub_sub_sub_comm ..

theorem side_smul (q : V 4) (a : ℝ) (v : V 4) : side q (a • v) = a • side q v := by
  rw [side, side, sp_smul, t_smul, mul_smul, smul_sub]

theorem tx_dot (s : ℝ) (x : V 3) (v : V 4) :
    tx s x ⬝ᵥ v = s * t v + x ⬝ᵥ sp v := by
  rw [dotProduct, Fin.sum_univ_succ]
  rfl

theorem dir_dot (x : V 3) : dir x ⬝ᵥ x = rad x := by
  rw [dir, smul_dotProduct, ← rad_sq, smul_eq_mul, sq]
  rw [← mul_assoc, inv_mul_mul_self]

theorem nullForm_dot (q : V 4) : nullForm q ⬝ᵥ q = ret q := by
  rw [nullForm, tx_dot, one_mul, neg_dotProduct, ang, dir_dot]
  rfl

private theorem η_eq {q : V 4} (ht : 0 < t q) :
    η q = (t q)⁻¹ • (eta 4 *ᵥ q) := by
  change η q = (t q)⁻¹ • Canvas.timeFlip q
  apply LR.t_sp_ext
  · rw [LR.η, LR.t_tx, t_smul]
    rw [show t (Canvas.timeFlip q) = -t q from Canvas.timeFlip_coord q,
      mul_neg, inv_mul_cancel₀ ht.ne']
  · rw [LR.η, sp_tx, sp_smul, Canvas.sp_timeFlip]; rfl

private theorem raised_mul {q : V 4} (ht : 0 < t q) {g : Rep} (hg : IsUnit (g q).det)
    (c : V 4 → ℝ) :
    raised c g q *ᵥ η q = (t q)⁻¹ • (-((g q)⁻¹ *ᵥ longitudinal c g q)) := by
  rw [η_eq ht, mulVec_smul, raised, sub_mulVec, smul_mulVec, longitudinal,
    sub_mulVec, smul_mulVec, mulVec_sub, mulVec_smul,
    mulVec_mulVec _ (eta 4), eta_mul_eta, one_mulVec,
    mulVec_mulVec _ (g q)⁻¹ (g q), nonsing_inv_mul _ hg, one_mulVec, neg_sub]

private theorem side_eta (q : V 4) : side q (eta 4 *ᵥ nullForm q) = 0 := by
  change side q (Canvas.timeFlip (tx 1 _)) = _
  rw [Canvas.timeFlip_tx, side, sp_tx, LR.t_tx, neg_one_smul, sub_self]

theorem side_raised (c : V 4 → ℝ) (g : Rep) (q : V 4) :
    side q (raised c g q *ᵥ nullForm q) = c q • sway g q := by
  rw [raised, sub_mulVec, side_sub, side_eta, sub_zero, smul_mulVec, side_smul]
  rfl

private theorem forms_add {q : V 4} (ht : 0 < t q) :
    nullForm q + η q = tx 0 (-((t q)⁻¹ * ret q) • ang q) := by
  have hx : r q • ang q = sp q := rad_smul_dir _
  rw [nullForm, LR.η, ← tx_add, add_neg_cancel, ret_eq, mul_sub,
    inv_mul_cancel₀ ht.ne', neg_sub, sub_smul, mul_smul, hx, one_smul]
  rw [LR.n, neg_add_eq_sub]

end

variable [Request] [Design]

section

variable [Moment]

open Matrix

private theorem mass_contract (b : Band) (μ : ℝ) (q : V 4) :
    massFront μ (rise b q) *ᵥ q = (2 * μ * (r q)⁻¹ * ret q) • nullForm q := by
  have hd : Launch.du (rise b q) = nullForm q := by
    calc
      _ = nullForm (rise b q) := by
        rw [Launch.du, neg_smul]; rfl
      _ = _ := by rw [nullForm, ang_rise]; rfl
  have hr : m / r (rise b q) = (r q)⁻¹ := by
    rw [r_rise, div_mul_eq_div_div, div_self m_pos.ne', one_div]
  unfold r at hr
  rw [massFront, hd, hr, smul_mulVec, vecMulVec_mulVec, nullForm_dot,
    op_smul_eq_smul, smul_smul]

private theorem gauss_contract (b : Band) (u : Use) (a : Arena)
    (hc : Centered (Canvas.phys 1 (a.orientedFill u)) (a.orientedGauss u))
    {q : V 4} (hq : rise b q ∈ central) :
    longitudinal (color b u a) (inner b u a) q =
      -((inner b u a q - color b u a q • eta 4) *ᵥ tx (-b.shift) 0) := by
  let M := inner b u a q - color b u a q • eta 4
  have h : M *ᵥ rise b q = 0 := by
    unfold M
    rw [sub_mulVec, smul_mulVec, sub_eq_zero]
    exact hc.normal _ hq
  rw [rise, tag, Band.unshifted, mulVec_smul, mulVec_add] at h
  exact eq_neg_of_add_eq_zero_left ((smul_eq_zero.mp h).resolve_left m_pos.ne')

end

/-! ### Regions -/

variable [Scene]

/-- Interior estimates. -/
structure Course (p : Hy (V 4)) : Prop extends Hub p where
  ray : Ev (1 ≤ ret p)

/-- Interior, along bounded retarded times. -/
structure Front (p : Hy (V 4)) : Prop extends Course p where
  bounded : ret p ≲ 1

variable {p : Hy (V 4)}

theorem course (ht : Medium (t p)) (hu : Ev (1 ≤ ret p)) : Course p :=
  ⟨hub_inside ht (good_of_one hu), hu⟩

theorem Course.good (hp : Course p) : LR.Good p := good_of_one hp.ray

theorem Front.wide (hp : Front p) : Ev (0.8 * t p ≤ r p) := by
  aprice [hp.bounded, hp.time, costs hp.good]

theorem Front.rim (hp : Front p) : Rim p := hp.toHub.rim hp.bounded

theorem Rim.compare (hp : Rim p) : t p ≲ r p := by
  aprice [hp.lo, hp.pos]

theorem Rim.form (hp : Rim p) (hg : LR.Good p) (n : ℕ) : LR.J n 1 nullForm p := by
  unfold nullForm
  ajprice [j_ang n hg hp.compare]

theorem Front.angle (hp : Front p) (n : ℕ) : LR.J n 1 ang p :=
  j_ang n hp.good hp.rim.compare

theorem Front.form (hp : Front p) (n : ℕ) : LR.J n 1 nullForm p :=
  hp.rim.form hp.good n

theorem Front.form_sum (hp : Front p) (n : ℕ) :
    LR.J n (t p)⁻¹ (fun q => nullForm q + η q) p := by
  have h : LR.J n (t p)⁻¹
      (fun q => tx 0 (-((t q)⁻¹ * ret q) • ang q)) p := by
    ajprice [LR.j_t (k := n) p, center hp.good, hp.pos, hp.bounded, hp.angle n,
      j_ret n hp.good hp.rim.compare]
  exact h.congr_inside hp.good fun _ hq => forms_add hq.t_pos

theorem Front.side {n : ℕ} {a : Hy ℝ} {f : Hy (V 4 → V 4)}
    (hp : Front p) (hf : CJ bh n a f p) :
    CJ bh n a (fun q => side q (f q)) p := by
  unfold Trek.side LR.t
  ajprice [hf, hp.angle n]

/-! ### Longitudinal gain -/

variable [Sparse] [Arenas] [ArenaAPI]

omit [Sparse] [ArenaAPI] in
theorem Front.outer_ref (hp : Front p) (b : Band) (u : Use) :
    Ev (reference b u arena =ᶠ[𝓝 p] outer b u arena) :=
  (hp.pos.and hp.wide).mono fun h => reference_outer _ _ _ h.1 h.2

private theorem Course.gap_mass (hp : Course p) (hr : Rim p)
    (b : Band) (u : Use) (n : ℕ) :
    CJ bh n (m * t p + ret p / t p)
      (fun q => (outer b u arena q - inner b u arena q) *ᵥ q) p := by
  have hm : CJ bh n (ret p / t p) (fun q => massFront arena.mass (rise b q) *ᵥ q) p := by
    have h : CJ bh n (ret p / t p)
        (fun q => (2 * arena.mass * (r q)⁻¹ * ret q) • nullForm q) p := by
      ajprice [hr.form hp.good n, j_ret n hp.good hr.compare, j_r n hp.good hr.compare,
        center hp.good, hr.lo, hr.pos, ArenaAPI.mass]
    exact h.congr hp.good (.of_forall (.of_forall (mass_contract _ _)))
  let d : Hy Rep := outer b u arena - inner b u arena - massFront arena.mass ∘ rise b
  have hd : CJ bh n (m + (t p)⁻¹ ^ 2) d p :=
    (hr.mass_gap hp.good b u).cj hp.good n
  have h : CJ bh n (m * t p + ret p / t p)
      (fun q => d q *ᵥ q + massFront arena.mass (rise b q) *ᵥ q) p := by
    ajprice [hd, hm, hp.good.j_id (k := n), hp.ray, hp.time.brief]
  apply h.congr hp.good
  exact .of_forall (.of_forall fun q => by
    dsimp only [d, Pi.sub_apply, Function.comp_apply]
    rw [← Matrix.add_mulVec, sub_add_cancel])

variable [Canvas.API] [Canvas.EmptyAPI]

namespace Course
open SmoothBranching.Extensions

private theorem long_inner (hp : Course p) (b : Band) (u : Use) (n : ℕ) :
    CJ bh n (m * t p)
      (longitudinal (color b u arena) (inner b u arena)) p := by
  have h : CJ bh n (m * t p)
      (fun q => -((LR.dev (inner b u arena) q -
        (color b u arena q - 1) • eta 4) *ᵥ tx (-b.shift) 0)) p := by
    ajprice [(hp.inner_quiet b u).dev.cj hp.good n, (hp.color_est b u).cj hp.good n]
  apply h.congr hp.good
  filter_upwards [(ArenaAPI.alignment u).centered, hp.central_near b] with i hc he
  filter_upwards [he] with q hq
  rw [gauss_contract _ _ _ hc hq, LR.dev, sub_smul, one_smul, sub_sub_sub_cancel_right]

private theorem long_ref (hp : Course p) (b : Band) (u : Use) (n : ℕ) :
    CJ bh n (m * t p + ret p / t p)
      (longitudinal (color b u arena) (reference b u arena)) p := by
  have hi := hp.long_inner b u n
  rcases hp.rim_cases b u with hr | he
  · have h : CJ bh n (m * t p + ret p / t p)
        (fun q => longitudinal (color b u arena) (inner b u arena) q +
          taper q • ((outer b u arena q - inner b u arena q) *ᵥ q)) p := by
      ajprice [hi.jet, hp.gap_mass hr b u n, hr.taper_jet.cj hp.good n, hp.ray, hp.time.brief]
    apply h.congr hp.good
    refine .of_forall (.of_forall fun q => ?_)
    dsimp only [longitudinal]
    rw [reference, Pi.add_apply, add_sub_right_comm, Matrix.add_mulVec, Pi.smul_apply',
      Matrix.smul_mulVec]
    rfl
  · apply (hi.mono (by aprice [hp.ray, hp.time.brief])).congr hp.good
    exact he.mono fun h => h.mono fun q hq => by rw [longitudinal, hq]; rfl

/-- Gain on longitudinal contraction of the inverse. -/
theorem gain (hp : Course p) (b : Band) (u : Use) (n : ℕ) :
    CJ bh n (m + ret p / t p ^ 2)
      (fun q => raised (color b u arena) (reference b u arena) q *ᵥ η q) p := by
  let g : Hy Rep := reference b u arena
  have hg : Quiet (m * t p + (t p)⁻¹) g p := hp.ref_quiet b u
  have h : CJ bh n (m + ret p / t p ^ 2)
      (fun q => (t q)⁻¹ • (-((g q)⁻¹ *ᵥ longitudinal (color b u arena) g q))) p := by
    ajprice [hp.long_ref b u n, hg.inverse.cj hp.good n, LR.j_t (k := n) p, center hp.good,
      hp.ray, hp.time.brief]
  apply h.congr hp.good
  filter_upwards [hp.pos, hg.metric] with i ht hm
  filter_upwards [continuous_t.continuousAt.eventually (lt_mem_nhds ht),
    hm.contDiffAt.continuousAt.matrix_det.eventually_ne hm.det_ne] with q htq hq
  exact raised_mul htq (isUnit_iff_ne_zero.mpr hq) _

end Course

namespace Front

private theorem coarse (hp : Front p) (b : Band) (u : Use) (n : ℕ) :
    CJ bh n (m * t p + (t p)⁻¹) (raised (color b u arena) (reference b u arena)) p := by
  let g : Hy Rep := reference b u arena
  have hg : Quiet (m * t p + (t p)⁻¹) g p := hp.ref_quiet b u
  have h : CJ bh n (m * t p + (t p)⁻¹)
      (fun q => (color b u arena q - 1) • (g q)⁻¹ + ((g q)⁻¹ - eta 4)) p := by
    ajprice [(hp.color_est b u).cj hp.good n, hg.inverse.cj hp.good n,
      hg.inv_dev.cj hp.good n, hp.time.brief]
  simpa only [sub_smul, one_smul, sub_add_sub_cancel] using! h

private theorem scaled (hp : Front p) (b : Band) (u : Use) (n : ℕ) :
    CJ bh n (m + (t p)⁻¹ ^ 2)
      (fun q => color b u arena q • sway (reference b u arena) q) p := by
  let rG : Hy Rep := raised (color b u arena) (reference b u arena)
  have h : CJ bh n (m + (t p)⁻¹ ^ 2)
      (fun q => rG q *ᵥ (nullForm q + η q) - rG q *ᵥ η q) p := by
    ajprice [hp.coarse b u n, hp.form_sum n, hp.gain b u n, hp.ray, hp.bounded, hp.time.brief]
  simpa only [Matrix.mulVec_add, add_sub_cancel_right, rG, side_raised] using hp.side h

theorem ref_sway (hp : Front p) (b : Band) (u : Use) (n : ℕ) :
    CJ bh n (m + (t p)⁻¹ ^ 2) (sway (reference b u arena)) p := by
  let c : Hy (V 4 → ℝ) := color b u arena
  have hc : CJ bh n (m * t p) (fun q => c q - 1) p := (hp.color_est b u).cj hp.good n
  have hc' : CJ bh n 1 c p := by
    simpa only [sub_add_cancel] using
      (show CJ bh n 1 (fun q => (c q - 1) + 1) p by ajprice [hc, hp.time.brief])
  have h : CJ bh n (m + (t p)⁻¹ ^ 2)
      (fun q => (c q)⁻¹ • c q • sway (reference b u arena) q) p := by
    ajprice [hc', hp.scaled b u n, hc.jet.val, hp.time.brief]
  apply h.congr hp.good
  filter_upwards [hp.central_near b, (ArenaAPI.alignment u).centered] with i hi hcent
  exact hi.mono fun q hq => (inv_smul_smul₀ (hcent.positive _ hq).ne' _).symm

theorem outer_sway (hp : Front p) (b : Band) (u : Use) (n : ℕ) :
    CJ bh n (m + (t p)⁻¹ ^ 2) (sway (outer b u arena)) p :=
  (hp.ref_sway b u n).congr hp.good ((hp.outer_ref b u).mono fun h =>
    h.symm.mono fun _ hq => by rw [sway, hq]; rfl)

end Front

/-! ### Applications to the exterior -/

namespace CompassProof

private theorem radial (u : Use) (y : Hy (V 3)) (hy : Ev (rad y ∈ Icc 1.95 3.8)) :
    AllJetAt bh m (fun z => Layer.bad (arena.ext u) (tx 0 z)) y := by
  let b : Band := ⟨true, 0, fun _ => 0, 1⟩
  have hs : b.shift = 1 := sub_zero _
  let v : Hy (V 3 → V 4) := fun z => sink b (tx (r0 * rad z) (r0 • z))
  have hu : Ev (∀ z, ret (v z) = 1) := by
    refine .of_forall fun z => ?_
    unfold v
    rw [ret_sink, ret_tx, rad_smul, abs_of_pos r0_pos,
      sub_self, mul_zero, zero_add, hs]
  have ht : Ev (t (v y) = m⁻¹ * (r0 * rad y) + 1) :=
    .of_forall (by intro; unfold v; rw [t_sink, LR.t_tx, hs])
  have hry : Ev (1.95 ≤ rad y ∧ rad y ≤ 3.8 ∧ ‖y‖ ≤ rad y) :=
    hy.mono fun h => ⟨h.1, h.2, norm_le_rad _⟩
  have e : Ev (ret (v y) = 1) := hu.mono fun h => h y
  have ht' : Ev (m * t (v y) = r0 * rad y + m) := by
    filter_upwards [ht] with i hi
    rw [hi, mul_add, mul_inv_cancel_left₀ m_pos.ne', mul_one]
  have he : Ev (m * t (v y) ≤ 100 * r0) := by
    filter_upwards [ht', hy, (show Ev (m ≤ r0) by aprice [scales])] with i hi hy hm
    rw [hi]
    rlinear [mul_le_mul_of_nonneg_left hy.2 r0_pos.le, r0_pos, hm]
  have hm : Medium (t (v y)) := by aprice [scales, hry, ht, he]
  have hp : Front (v y) := ⟨course hm (e.mono Eq.ge), by aprice [e]⟩
  intro n
  have hv : JetAt bh n (t (v y)) v y := by
    refine JetAt.mono (A := r0 / m) ?_ (by aprice [ht', hry, scales])
    unfold v sink Band.shifted
    ajprice [hry, ht, hs, scales]
  have hvu : JetAt bh n (ret (v y)) (ret ∘ v) y :=
    (show JetAt bh n (ret (v y)) (fun _ => (1 : ℝ)) y by ajprice [e]).congr
      (hu.mono fun h => .of_forall h)
  have hj := (hp.outer_sway b u n).jet_ret hp.good (.of_forall rfl) hv hvu
  refine (hj.mono (by aprice [ht, hry, scales])).congr ?_
  refine .of_forall (.of_forall fun z => ?_)
  dsimp only [Layer.bad, Layer.physAnn, Layer.ann, Layer.radius, Layer.angle,
    sway, outer, Function.comp_apply, nullForm, v]
  rw [inCore_sink, ang_sink, tx_zero, mul_zero, add_zero, sp_tx, ang_tx,
    dir_smul r0_pos]

omit [Arenas] [ArenaAPI] [Canvas.API] [Canvas.EmptyAPI] [Sparse] in
private theorem med (hp : Ev (0 < t p ∧ t p ≤ 5 * r0 / m)) (hl : 1 ≺[bh] t p) :
    Medium (t p) := by
  refine ⟨hl, hp.mono fun h => ⟨h.1, ?_⟩⟩
  exact ((le_div_iff₀' m_pos).mp h.2).trans (by rlinear [r0_pos])

theorem provide : Compass where
  quiet b u p hp hl := by
    have hm := med (hp.mono fun h => ⟨h.1, h.2.1⟩) hl
    have hr : Rim p :=
      ⟨⟨hm, hp.mono (·.2.2.2)⟩, hp.mono fun h => by rlinear [h.1, h.2.2.1]⟩
    refine ⟨?_, (((hr.outer_gap b u).pd hr.pos 0).mono (by aprice [])).val⟩
    filter_upwards [(hr.outer_quiet b u).reg, (hr.inner_quiet b u).reg] with i h1 h2
      using ⟨h1.1, h2.1⟩
  slow b u p hp hl n := by
    have hg := good_of_one (hp.mono (·.1))
    have hm := med (hg.t_pos.and (hp.mono (·.2.1))) hl
    have hr : Rim p := ⟨hub_inside hm hg, by aprice [hg.t_pos, hp]⟩
    exact (((hr.outer_quiet b u).pd 0).cj hg n).mono (by aprice [hm.brief])
  radial := radial

end CompassProof

namespace CapsuleProof

section

omit [Arenas] [ArenaAPI] [Canvas.API] [Canvas.EmptyAPI] [Sparse]

private theorem from_quiet (b : Band) {R : Hy ℝ}
    (hrs : t (b.shifted p) ≐ R)
    (hp : Front (b.shifted p)) {g : Hy Rep}
    (hg : Quiet (t (b.shifted p))⁻¹ (Canvas.shift (-b.shift) g) (b.shifted p)) :
    ExitBounds ∞ b R g p ∧ ClearSignal ∞ b g 0 p ∧
    ‖screenSignal g p‖ ≺[bh] 1 := by
  let s := (b.shifted p : Hy (V 4))
  let f : Hy Rep := Canvas.shift (-b.shift) g
  have he : Ev (signalError g 0 ∘ b.unshifted = screenSignal f) := by
    refine .of_forall ?_
    intro
    funext q
    simp only [Function.comp_apply, signalError, Pi.zero_apply, sub_zero, screenSignal,
      b.sp_unshifted]
    unfold f Canvas.shift Band.unshifted pd
    rw [fderiv_comp_add_right]
  have hj (n : ℕ) : CJ bh n (t s)⁻¹ (signalError g 0 ∘ b.unshifted) s := by
    refine CJ.congr ?_ hp.good (he.mono fun h => .of_forall (congrFun h))
    change CJ bh n (t s)⁻¹ (fun q => r q • scrTF (ang q) (pd 0 f q)) s
    unfold scrTF scrProj
    ajprice [(hg.pd 0).cj hp.good n, hp.angle n, j_r n hp.good hp.rim.compare, hp.pos]
  refine ⟨fun n _ => ⟨?_, ?_⟩, fun n _ => ?_, ?_⟩
  · exact ((hg.dev.cj hp.good n).mono (by aprice [hrs])).jet
  · exact ((hg.gauge.cj hp.good n).mono (by aprice [hrs])).jet
  · obtain ⟨a, ha, h⟩ := (hj n).basic
    exact ⟨a, by aprice [ha, hg.tiny], h⟩
  · have hv := (hj 0).val hp.good
    simp only [Function.comp_apply, signalError, Pi.zero_apply, sub_zero, s,
      b.unshifted_shifted] at hv
    aprice [hv, hg.tiny]

end

theorem provide : Capsule where
  estimates u b R hr p hp hc := by
    have he : Ev (R ≤ p 0 ∧ p 0 ≤ 4 * R ∧
        t (b.shifted p) = p 0 + b.shift) :=
      hp.mono fun h => ⟨h.1.1, h.1.2, b.time_shifted p⟩
    have hrs : t (b.shifted p) ≐ R := by aprice [he, hr.large, hr.positive]
    have hme : Medium (t (b.shifted p)) := by
      aprice [scales, fresh_R hr, he]
    have hu : Ev (1 ≤ ret (b.shifted p) ∧ ret (b.shifted p) = ret p + b.shift) :=
      hp.mono fun h => by
        rw [b.ret_shifted, Band.shift]
        rlinear [h.2]
    have hf : Front (b.shifted p) :=
      ⟨course hme (hu.mono (·.1)), by aprice [hc, hu]⟩
    apply from_quiet b hrs hf
    have hg : Quiet (t (b.shifted p))⁻¹ (outer b u arena) (b.shifted p) :=
      (hf.rim.outer_quiet b u).mono (by aprice [scales, hrs, fresh_R hr, hf.pos])
        (by aprice [hme.brief])
    exact hg.congr (.of_forall (.of_forall fun q =>
      congrFun (inCore_shift b (arena.ext u)).symm q))

end CapsuleProof

end

/-! ## The dispersive estimate in this setting -/

variable [Request] [Design]

def setup [Moment] (b : Band) (u : Use) (a : Arena) (s : LR.Slab) (g : Rep) :
    LR.Setup :=
  ⟨s, reference b u a, g, lambda, color b u a⟩

def gap (e g : Rep) := LR.H g - LR.H e

variable [Scene] [Arenas]

/-- Inputs for a trial of the dispersive estimate. -/
structure Trial (b : Band) (u : Use) (s : Hy LR.Slab) (g : Hy Rep) (n : ℕ) : Prop where
  high : 12 ≤ n
  lo : Medium s.a
  hi : Medium s.b
  sector : LR.Sector s
  regular : Ev (∀ p, s.here p → (setup b u arena s g).Regular n p)
  collar : Ev (∀ p, s.here p → LR.nearEdge p → g =ᶠ[𝓝 p] reference b u arena)
  gauge {p : Hy (V 4)} (hp : Ev (s.here p)) :
    CJ bh (n + 1) ((t p)⁻¹ ^ 2) (gap (reference b u arena) g) p
  initial {p : Hy (V 4)} (hp : Ev (s.here p)) (ht : Ev (t p = s.a)) :
    CJ bh (n + 1) (t p)⁻¹ (g - reference b u arena) p

/-- Output. -/
structure Speed (b : Band) (u : Use) (g : Hy Rep) (n : ℕ) (p : Hy (V 4)) : Prop where
  course : Course p
  field : CJ bh n (t p)⁻¹ (g - reference b u arena) p
  inverse : CJ bh n (m * t p + (t p)⁻¹) (fun q => (g q)⁻¹ - eta 4) p
  relative (hu : ret p ≲ 1) :
    CJ bh n ((t p)⁻¹ ^ 2) (sway g - sway (reference b u arena)) p
  wave (i j : Fin 3) (l : ℕ) :
    LR.J n (h ^ l / t p ^ 2) (projected i j (g - reference b u arena)) p

variable {b : Band} {u : Use} {s : Hy LR.Slab} {g : Hy Rep} {n : ℕ} {p : Hy (V 4)}

/-!
### Setting up budget losses

`LR.Leg.Estimate` uses two parameters. For its loss parameter
we pay for three inputs here (as well as a logarithmic loss) and
check that the combined loss is still within the budget. Then the
smallness parameter can be chosen to give any desired power of h.
-/

section
omit [Arenas]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem CJ.pay {a d : Hy ℝ} {f : Hy (V 4 → E)}
    (hf : CJ bh n a f p) (ha : a ≺[bh] d) : LR.J n d f p :=
  let ⟨_, hb, h⟩ := hf.basic
  h.mono (by aprice [ha, hb])

private theorem pay_batch (U : Hy (V 4 → Prop)) (a : Hy (V 4 → ℝ))
    {f : Hy (V 4 → E)}
    (hf : ∀ p : Hy (V 4), Ev (U p) → CJ bh n (a p) f p) :
    ∃ C : Hy ℝ, (Ev (0 < C) ∧ C ≲[bh] 1) ∧
      ∀ p : Hy (V 4), Ev (U p) → LR.J n (C * a p) f p := by
  obtain ⟨C, hc, hc', h⟩ :=
    jetAt_uniform bh U (fun _ => n) a (fun p => f ∘ LR.chart p) (fun _ => 0) hf
  refine ⟨C, ⟨hc', hc⟩, fun p hp => ?_⟩
  refine ⟨(hf p hp).jet.cd, ?_⟩
  have hv : Ev (0 ≤ jnorm n (f ∘ LR.chart p) 0 ∧ jnorm n (f ∘ LR.chart p) 0 ≤ C * |a p|) :=
    (h.and hp).mono fun h => ⟨jnorm_nonneg .., (h.1 p h.2).2⟩
  change jnorm n (f ∘ LR.chart p) 0 ≲[Budget.base] C * a p
  aprice [hv, hc']

/-- Between two medium times. -/
theorem Medium.between {x y z : Hy ℝ} (hx : Medium x) (hy : Medium y)
    (hz : Ev (z ∈ Icc x y)) : Medium z := by
  have he : Ev (x ≤ z ∧ z ≤ y) := hz
  have hm : Ev (0 < m) := .of_forall m_pos
  aprice [hx, hy, he, hm]

end

theorem Trial.course (h : Trial b u s g n) (hp : Ev (s.here p)) : Course p := by
  apply Trek.course (h.lo.between h.hi (hp.mono (·.1.1)))
  exact hp.mono fun h => le_sub_comm.mp h.1.2

variable [Sparse] [ArenaAPI] [Canvas.API] [Canvas.EmptyAPI]

private theorem background (hp : Course p) {σ ν : Hy ℝ}
    (hσ : σ ≐[bh] 1) (hν : ν ≐[bh] 1) :
    LR.Background (setup b u arena s g) n σ ν p := by
  have hr := hp.ref_quiet b u
  have hc := hp.color_est b u
  have ht := hp.time.brief
  have hl : m + ret p / t p ^ 2 ≺[bh] LR.θ p ∧ LR.θ p ≲ 1 := by
    have he : Ev (t p * LR.θ p = Q p) := .of_forall (LR.t_mul_θ p)
    aprice [ht, hp.ray, costs hp.good, he]
  have hv := hp.gain b u n
  constructor
  · exact (hr.dev.cj hp.good n).pay (by aprice [ht, hν])
  · exact (hr.grad.cj hp.good n).pay (by aprice [ht, hν])
  · exact ((hr.grad.grad hp.pos).cj hp.good n).pay (by aprice [ht, hν])
  · change -3 * m ^ 2 ≲ _
    aprice [ht, hν]
  · exact (hc.cj hp.good n).pay (by aprice [ht, hν])
  · have h : AJ (m * t p / t p) (grad (color b u arena)) p :=
      (hc.grad hp.pos).congr (.of_forall (.of_forall fun _ =>
        funext fun _ => (pd_sub_const _).symm))
    exact (h.cj hp.good n).pay (by aprice [ht, hν])
  · have h : CJ bh n (m + ret p / t p ^ 2)
        (fun q => η q ⬝ᵥ raised (color b u arena) (reference b u arena) q *ᵥ η q) p := by
      ajprice [hv.jet, hp.good.j_η (k := n)]
    exact h.pay (by aprice [hl, hν])
  · exact hv.pay (by aprice [hl, hσ, hp.good.θ_pos])

omit [Arenas] [ArenaAPI] [Canvas.API] [Canvas.EmptyAPI] in
private theorem choose_loss {x y z : Hy ℝ}
    (hx : Ev (0 < x) ∧ x ≲[bh] 1)
    (hy : Ev (0 < y) ∧ y ≲[bh] 1)
    (hz : Ev (0 < z) ∧ z ≲[bh] 1) :
    ∃ σ : Hy ℝ,
      (Ev (0 < σ) ∧ σ ≲ h ∧ σ ≐[bh] 1) ∧ x ≲ σ⁻¹ ∧ y ≲ σ⁻¹ ∧ z ≲ σ⁻¹ := by
  exact ⟨(h⁻¹ + x + y + z)⁻¹, by aprice [loss, hx, hy, hz]⟩

private theorem Trial.solution (ht : Trial b u s g n) (l : ℕ) :
    ∃ σ ε : Hy ℝ, σ ≐[bh] 1 ∧ ε ≲ h ^ l ∧
      LR.Leg.Solution (setup b u arena s g) n σ ε := by
  obtain ⟨x, hx, hd⟩ := pay_batch s.here (fun q => (t q)⁻¹ ^ 3)
    (fun _ hp =>
      let hc := ht.course hp
      (hc.ref_defect b u).cj hc.good n)
  obtain ⟨y, hy, hg⟩ := pay_batch s.here (fun q => (t q)⁻¹ ^ 2) (fun _ hp => ht.gauge hp)
  obtain ⟨z, hz, hi⟩ := pay_batch (fun q => s.here q ∧ t q = s.a) (fun q => (t q)⁻¹)
    (fun _ hp => ht.initial (hp.mono (·.1)) (hp.mono (·.2)))
  obtain ⟨σ, hσ, hx, hy, hz⟩ := choose_loss hx hy hz
  let ε : Hy ℝ := σ ^ 64 * h ^ l
  have he : Ev (0 < ε ∧ ε ≤ σ ^ 64) ∧ ε ≐[bh] 1 ∧ ε ≲ h ^ l := by
    unfold ε
    aprice [hσ, loss]
  refine ⟨σ, ε, hσ.2.2, he.2.2, ?_⟩
  refine ⟨ht.high, by aprice [hσ, loss], ?_, ?_, ht.sector, ht.regular, ht.collar, ?_, ?_, ?_, ?_⟩
  · change Ev (0 < σ ∧ 0 < ε ∧ ε ≤ σ ^ 64 ∧ ε⁻¹ ^ 8 ≤ s.a)
    aprice [he, hσ.1, ht.lo]
  · change σ * Real.log s.b ≲ 1
    aprice [ht.hi.log.1, hσ.2.1]
  · exact fun hp => background (ht.course hp) hσ.2.2 (by aprice [he.2.1])
  · exact fun hp => (hd _ hp).mono (by aprice [hx])
  · exact fun hp => (hg _ hp).mono (by aprice [hy])
  · exact fun hp he => (hi _ (hp.and he)).mono (by aprice [hz])

/-!
### Extracting the relative radial estimate

Compensate for a trace term, along the lines of the dispersive
estimate. Also allow for a change of form (η versus minus null form)
of order 1/t in this region.
-/

private def traceTerm (w : LR.Setup) (q : V 4) :=
  (w.A q * w.h q).trace / 2

private def compensated (w : LR.Setup) (q : V 4) : V 4 :=
  w.B q *ᵥ nullForm q + traceTerm w q • (w.A₀ q *ᵥ nullForm q)

section

omit [Request] [Design] [Scene] [Sparse] [Arenas] [ArenaAPI] [Canvas.API] [Canvas.EmptyAPI]
open Matrix

private theorem compensate (w : LR.Setup) (q : V 4) :
    compensated w q =
    w.B q *ᵥ (nullForm q + η q) + traceTerm w q • (w.A q *ᵥ (nullForm q + η q))
      - w.corrected q - traceTerm w q • (w.B q *ᵥ nullForm q) := by
  rw [mulVec_add, mulVec_add, smul_add, add_add_add_comm, compensated]
  change _ = _ + w.corrected q - w.corrected q - _
  rw [add_sub_cancel_right, add_sub_assoc, ← smul_sub, ← sub_mulVec,
    show w.A q - w.B q = w.A₀ q from sub_sub_cancel _ _]

private theorem project (w : LR.Setup) (q : V 4) :
    (sway w.g - sway w.g₀) q =
    side q (compensated w q) - traceTerm w q • sway w.g₀ q := by
  change side q (w.A q *ᵥ _) - side q (w.A₀ q *ᵥ _) =
    _ - traceTerm w q • side q (w.A₀ q *ᵥ _)
  rw [← side_sub, ← side_smul, ← side_sub, compensated, add_sub_cancel_right, ← sub_mulVec]
  rfl

end

omit [Sparse] [Arenas] [ArenaAPI] [Canvas.API] [Canvas.EmptyAPI] in
private theorem comp_est (hp : Front p) {w : Hy LR.Setup}
    (hh : CJ bh n (t p)⁻¹ w.h p)
    (hb : CJ bh n (t p)⁻¹ w.B p)
    (hc : CJ bh n ((t p)⁻¹ ^ 2) w.corrected p)
    (ha : CJ bh n 1 w.A p)
    (hs : CJ bh n (t p)⁻¹ (sway w.g₀) p) :
    CJ bh n ((t p)⁻¹ ^ 2) (sway w.g - sway w.g₀) p := by
  have ht : CJ bh n (t p)⁻¹ (traceTerm w) p := by
    unfold traceTerm
    ajprice [hh, ha]
  have hv : CJ bh n ((t p)⁻¹ ^ 2) (compensated w) p := by
    simp only [funext (compensate _)]
    ajprice [hb, hc, ha, ht, hp.form_sum n, hp.form n]
  simp only [funext (project _)]
  ajprice [hp.side hv, ht, hs]

theorem Trial.speed [LR.Leg.Estimate] (ht : Trial b u s g n) (hp : Ev (s.here p))
    (hw : Ev (t p = s.a) ∨ Ev (setup b u arena s g).Wall) :
    Speed b u g (n - 6) p := by
  let w : Hy LR.Setup := setup b u arena s g
  have hc := ht.course hp
  obtain ⟨σ, ε, hσ, -, hs⟩ := ht.solution 0
  have hd := LR.Leg.Estimate.decay hs p hp hw
  have hh : CJ bh (n - 6) (t p)⁻¹ w.h p :=
    (CJ.of_J hd.field).mono (by aprice [hσ])
  have hb : CJ bh (n - 6) (t p)⁻¹ w.B p :=
    (CJ.of_J hd.inverse).mono (by aprice [hσ])
  have hr := hc.ref_quiet b u
  have ha₀ : CJ bh (n - 6) (m * t p + (t p)⁻¹)
      (fun q => w.A₀ q - eta 4) p := hr.inv_dev.cj hc.good _
  have ha : CJ bh (n - 6) (m * t p + (t p)⁻¹)
      (fun q => w.A q - eta 4) p := by
    have h : CJ bh (n - 6) (m * t p + (t p)⁻¹)
        (fun q => w.B q + (w.A₀ q - eta 4)) p := by
      ajprice [hb, ha₀, hc.time.brief]
    simpa only [LR.Setup.B, sub_add_sub_cancel] using h
  refine ⟨hc, hh, ha, ?_, ?_⟩
  · intro hu
    have hf : Front p := ⟨hc, hu⟩
    apply comp_est hf hh hb
    · exact (CJ.of_J hd.corrected).mono (by aprice [hσ, hu, costs hc.good])
    · simpa only [sub_add_cancel] using
        (show CJ bh (n - 6) 1 (fun q => (w.A q - eta 4) + eta 4) p by
          ajprice [ha, hc.time.brief])
    · exact (hf.ref_sway b u _).mono (by aprice [hc.time.brief])
  · intro i j l
    obtain ⟨_, _, -, he, hs⟩ := ht.solution l
    exact ((LR.Leg.Estimate.decay hs p hp hw).projected i j).mono (by aprice [he])

section
omit [Request] [Design] [Scene] [Sparse] [Arenas] [ArenaAPI] [Canvas.API] [Canvas.EmptyAPI]

theorem sway_congr {f g : Rep} {p : V 4} (h : f =ᶠ[𝓝 p] g) : sway f =ᶠ[𝓝 p] sway g :=
  h.mono fun _ hq => by rw [sway, hq]; rfl

theorem projected_congr (i j : Fin 3) {f g : Rep} {p : V 4} (h : f =ᶠ[𝓝 p] g) :
    projected i j f =ᶠ[𝓝 p] projected i j g :=
  h.eventuallyEq_nhds.mono fun _ hq => by rw [projected, wavePrincipal_congr _ hq]; rfl

end

namespace Speed

omit [Sparse] [ArenaAPI] [Canvas.API] [Canvas.EmptyAPI] in
theorem of_le (hs : Speed b u g n p) {k : ℕ} (hk : k ≤ n) : Speed b u g k p :=
  ⟨hs.course, hs.field.of_le hk, hs.inverse.of_le hk,
    fun hu => (hs.relative hu).of_le hk, fun _ _ _ => (hs.wave ..).of_le hk⟩

theorem sharp (hs : Speed b u g n p) (hu : ret p ≲ 1) :
    CJ bh n (m + (t p)⁻¹ ^ 2) (sway g) p := by
  have hf : Front p := ⟨hs.course, hu⟩
  have h : CJ bh n (m + (t p)⁻¹ ^ 2)
      (fun q => (sway g - sway (reference b u arena)) q + sway (reference b u arena) q) p := by
    ajprice [hs.relative hu, hf.ref_sway b u n, hf.time.brief]
  simpa only [Pi.sub_apply, sub_add_cancel] using h

omit [Canvas.API] [Canvas.EmptyAPI] in
theorem fill (hs : Speed b u g n p) :
    CJ bh n (t p)⁻¹ (g - inner b u arena) p := by
  have h : CJ bh n (t p)⁻¹ (fun q =>
      (g - reference b u arena) q + (reference b u arena - inner b u arena) q) p := by
    ajprice [hs.field, (hs.course.ref_gap b u).cj hs.course.good n]
  simpa only [Pi.sub_apply, sub_add_sub_cancel] using! h

theorem drift {z : Hy Rep} (hs : Speed b u g n p)
    (he : Ev (inCore b z =ᶠ[𝓝 p] g)) : Drift u b z n p := by
  have hg := hs.course.good
  have ho (hr : Ev (0.8 * t p ≤ r p)) :
      Ev (inCore b z - inCore b (arena.ext u) =ᶠ[𝓝 p] g - reference b u arena) :=
    (he.and (hs.course.pos.and hr)).mono fun h =>
      h.1.sub (reference_outer _ _ _ h.2.1 h.2.2).symm
  constructor
  · exact hs.fill.congr hg (he.mono fun h => h.sub (.refl ..))
  · exact hs.inverse.congr hg (he.mono fun h => h.mono fun _ hq =>
      congrArg (fun G => G⁻¹ - eta 4) hq)
  · exact fun hr => hs.field.congr hg (ho hr)
  · exact fun hr i j l => (hs.wave i j l).congr hg
      ((ho hr).mono fun h => projected_congr i j h)
  · exact fun hu => (hs.sharp hu).congr hg (he.mono fun h => sway_congr h)
  · intro hu
    have hf : Front p := ⟨hs.course, hu⟩
    exact (hs.relative hu).congr hg ((he.and (hf.outer_ref b u)).mono fun h =>
      (sway_congr h.1).sub (sway_congr h.2.symm))

theorem dev (hs : Speed b u g n p) :
    CJ bh n (m * t p + (t p)⁻¹) (LR.dev g) p := by
  have h : CJ bh n (m * t p + (t p)⁻¹)
      (fun q => (g - reference b u arena) q + LR.dev (reference b u arena) q) p := by
    ajprice [hs.field, (hs.course.ref_quiet b u).dev.cj hs.course.good n, hs.course.time.brief]
  simpa only [Pi.sub_apply, LR.dev, sub_add_sub_cancel] using! h

theorem tiny (hs : Speed b u g n p) : ‖g p - eta 4‖ ≺ 1 := by
  change ‖LR.dev g p‖ ≺ 1
  aprice [hs.dev.val hs.course.good, hs.course.time.brief]

theorem tiny_grad (hs : Speed b u g n p) (hn : 1 ≤ n) : ‖grad g p‖ ≺ 1 := by
  have hg := hs.course.good
  have hv := ((hs.dev.of_le hn).grad (k := 0) hg).val hg
  have he : Ev (‖grad g p‖ = ‖grad (LR.dev g) p‖) :=
    .of_forall (congrArg _ (funext fun _ => (pd_sub_const _).symm))
  aprice [hv, he, costs hg, hs.course.ray, hs.course.time.brief]

end Speed

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Trek.CompassProof.provide
  SmoothBranching.ADS.Trek.CapsuleProof.provide

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Trek
