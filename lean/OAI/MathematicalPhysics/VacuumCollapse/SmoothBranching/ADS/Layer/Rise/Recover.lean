module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Layer.Rise.Trial
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIFT

/-!
# Completing the incident PEC solve

Return the scale to the X gauge after propagation; finish `RiseAPI`
(ADh4 up to the curvature transport argument).

Some points in the argument:

* Through the bottom, the scale is exactly X (germ). Thus we
  can extend the reset by identity to the whole region below
  the bottom. Then ordinary near-identity inversion works.
* A target above the bottom comes from above the bottom
  (`Launched.before`), and if late, the preimage is in the
  protected region where the full equations were recovered
  (`Step.guard`). The scale there came out positive even if the
  original coordinate depth of the preimage is negative.
* The comparison at different points needed to control the
  readout can be done on the guide, available even through
  negative depth (`Launched.close_after`). Right at positive depth
  the guide corresponds exactly to the reference (`tracks_after`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Layer.Rise

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

section
open scoped VacuumCollapse.Extensions.Matrix
open Set Filter Ultra
open scoped Topology ContDiff Real Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open CEFE Sweep Cartan

open SmoothBranching.Extensions Ultra.Extensions
open scoped DecArith PolyFamily RealArith
open Lift

/-! ## The local inverse near identity -/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Choose the nearest preimage, if any. -/
def closest (f : E → E) (y : E) :=
  Classical.epsilon fun x => f x = y ∧ ∀ z, f z = y → dist x y ≤ dist z y

variable {k : ℕ} {n : ℕ∞ω}

omit [CompleteSpace E] [NormedSpace ℝ E] in
lemma closest_eq {f : E → E} (x : E)
    (h : ∀ z, f z = f x → dist z (f x) ≤ dist x (f x) → z = x) :
    closest f (f x) = x := by
  have ht : ∃ y, f y = f x ∧ ∀ z, f z = f x → dist y (f x) ≤ dist z (f x) := by
    refine ⟨x, rfl, fun z hz => le_of_not_gt fun hl => ?_⟩
    exact (ne_of_lt hl) (congrArg (dist · (f x)) (h z hz hl.le))
  have h' := Classical.epsilon_spec ht
  exact h _ h'.1 (h'.2 x rfl)

lemma inverse_cd {f g : E → E} {x : E} (h : ContDiffAt ℝ n f x)
    (hn : 1 ≤ n) (hi : (fderiv ℝ f x).IsInvertible)
    (hg : ∀ᶠ y in 𝓝 x, g (f y) = y) : ContDiffAt ℝ n g (f x) :=
  ((h.tendsCAt (l := pure ())).inverse (g := fun _ => g) hn hi (tendsto_snd.eventually hg) hg).contDiffAt

variable {f : Hy (E → E)} {x₀ : E}
variable (h : TendsCAt k uf @f id x₀) (hk : 1 ≤ (k : ℕ∞ω))

include h hk

lemma closest_inverse (hn : 1 ≤ n)
    (hc : ∀ x : Hy E, Near (𝓝 x₀) x → Ev (ContDiffAt ℝ n f x))
    {x : Hy E} (hx : Near (𝓝 x₀) x) :
    NearJet k (closest f) id x x₀ ∧
    Ev (∀ᶠ y in 𝓝 x, ContDiffAt ℝ n (closest f) y ∧ f (closest f y) = y ∧
      closest f (f y) = y) := by
  have hd : (fderiv ℝ id x₀).IsInvertible := by rw [fderiv_id]; exact ⟨.refl .., rfl⟩
  have hleft : ∀ᶠ z in uf ×ˢ 𝓝 x₀, closest (@f z.1) (@f z.1 z.2) = z.2 := by
    obtain ⟨s, hs, hi⟩ := h.eventually_injOn hk hd
    obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp hs
    have hr' : 0 < r/4 := by rarith [hr]
    filter_upwards [tendsto_fst.eventually hi, tendsto_snd.eventually
      (Metric.ball_mem_nhds x₀ hr'), h.tendsto.eventually (Metric.ball_mem_nhds x₀ hr')]
      with ⟨i, t⟩ hi ht hu
    change dist t x₀ < _ at ht
    change dist (f t) x₀ < _ at hu
    refine closest_eq t fun z hz hd => hi (hb ?_) (hb (show dist t x₀ < _ by rarith [ht, hr])) hz
    change dist z x₀ < _
    rarith [dist_triangle z (f t) x₀, hd, dist_triangle t x₀ (f t),
      dist_comm x₀ (f t), ht, hu, hr]
  refine ⟨(h.inverse hk hd (g := fun i => closest (@f i)) hleft
    (Eventually.of_forall fun _ => rfl)).nearJet hx, ?_⟩
  have hr : ∀ᶠ z in uf ×ˢ 𝓝 x₀, ContDiffAt ℝ n (closest (@f z.1)) z.2 ∧
      @f z.1 (closest (@f z.1) z.2) = z.2 := by
    rw [← show _ = uf ×ˢ 𝓝 x₀ from h.map_eq hk hd, eventually_map]
    filter_upwards [hleft.eventually_snd, (eventually_prod_near (ContDiffAt ℝ n f)).mpr hc,
      h.eventually_invertible hk hd] with ⟨i, t⟩ hleft hc hi
    exact ⟨inverse_cd hc hn hi hleft, congrArg f hleft.self_of_nhds⟩
  exact hx.index_pair.ev ((hr.and hleft).mono fun _ => and_assoc.mp).eventually_snd

end

open Sweep.Gauge CEFE.Gauge

variable {L : Plan} {t₀ : V 4} {k l : ℕ}

structure Slack (L : Plan) (t : V 4) : Prop where
  pos : 0 < radius t
  low : depth t < 0.46
  field : ∀ᶠ z in 𝓝 t, 0 ≤ gap L z → z ∈ Rise.field L

lemma slack (ho : L.Ok l) (ht : t₀ ∈ L.block) (hd : depth t₀ ≤ 0.45)
    (hh : t₀ 0 ≤ L.upper 64 t₀) : Slack L t₀ := by
  have hp := radius_of_nonneg ht.2.1
  have hf : floor L t₀ < 0 := by
    have hg : gap L t₀ / (16*L.D) < 1/8 := by
      rw [div_lt_iff₀ (by rarith [ho.D_pos])]
      unfold gap
      rarith [ho.bottom_le ht.2.1, ht.1.2, ho.length, show L.a = _ from Plan.a.eq_def L]
    unfold floor
    rarith [hg, ht.2.1]
  have hd' : depth t₀ < 0.46 := by darith [hd]
  refine ⟨hp, hd', ?_⟩
  filter_upwards [(continuous_floor L).continuousAt.eventually (ge_mem_nhds hf),
    continuous_depth.continuousAt.eventually (ge_mem_nhds hd'),
    (continuous_apply 0).continuousAt.eventually_lt (ho.cd_upper hp).continuousAt
      (hh.trans_lt (ho.upper_lt (by rarith : (64:ℝ) < 72)))]
    with z hf hd hh hg using ⟨⟨⟨hg, hf⟩, hd⟩, hh.le⟩

variable [Request] [Design]

lemma find_slack [Scene] (ho : L.Ok l) {t : Hy (V 4)} (ht : Ev (t ∈ L.rise)) :
    ∃ t₀, Slack L t₀ ∧ Near (𝓝 t₀) t := by
  obtain ⟨t₀, hb, hn⟩ := L.compact_block.exists_near (ht.mono (fun ht => (ho.rise_bounds ht).mem))
  refine ⟨_, slack ho hb ((hn.map_nhds continuous_depth.continuousAt).le (.const _)
      (ht.mono (fun ht => (ho.rise_bounds ht).shallow.le)))
    ((hn.apply 0).le (hn.map_nhds (ho.cd_upper (radius_of_nonneg hb.2.1)).continuousAt)
      (ht.mono (fun ht => ht.2.2.1))), hn⟩

lemma Slack.zone [Scene] [Sparse] (ho : L.Ok l) (ht : Slack L t₀) {t : Hy (V 4)}
    (hn : Near (𝓝 t₀) t) : Zone L t t₀ :=
  ⟨home ho hn ht.pos, ht.low.trans (by darith)⟩

/-! ## Reset in tags -/

section
variable [Moment]

def move (L : Plan) (u : V 4 → Kit) (t : V 4) :=
  resetX (t, scale (u (L.inc.cast t)))

def reset (L : Plan) (u : V 4 → Kit) (t : V 4) :=
  if 0 ≤ gap L t then move L u t else t

def pre (L : Plan) (u : V 4 → Kit) :=
  closest (reset L u)

variable {t : V 4} {u : V 4 → Kit}

lemma stationary (ht : L.inc.Site t)
    {A : Rep} {n : ℕ∞ω} (h : Key L.inc n A u (L.inc.cast t)) :
    move L u =ᶠ[𝓝 t] id := by
  filter_upwards [ht.eventually, ht.continuous.eventually h.scale]
    with z hz (he : scale (u (L.inc.cast z)) = _)
  rw [move, he, hz.omega, resetX, label_depth]
  rfl

lemma stationary_reset (h : move L u =ᶠ[𝓝 t] id) : reset L u =ᶠ[𝓝 t] id := by
  filter_upwards [h] with z he
  simp [reset, he]

lemma reset_bottom (h : gap L t < 0) : reset L u =ᶠ[𝓝 t] id := by
  filter_upwards [(continuous_gap L).continuousAt.eventually (gt_mem_nhds h)] with z hz
    using ite_eq_right hz.not_ge

lemma reset_top (h : 0 < gap L t) : reset L u =ᶠ[𝓝 t] move L u := by
  filter_upwards [(continuous_gap L).continuousAt.eventually (le_mem_nhds h)] with z hz
    using ite_eq_left hz

end

namespace Launched

variable [Scene] [Sparse]
variable {u g : Hy (V 4 → Kit)} {A B : Hy Rep} {s : Bool} {t : Hy (V 4)}
variable (h : Launched L s k A B u g) (ho : L.Ok l) (ht : Slack L t₀)
include h ho ht

lemma move_eq (hn : Near (𝓝 t₀) t) (hf : Ev (t ∈ field L)) :
    Ev (reset L u =ᶠ[𝓝 t] move L u) := by
  have hz := ht.zone ho hn
  filter_upwards [hf, hz.home.site, h.guide.key hz, h.early, h.late] with i hf hs hk he hl
  rcases hf.1.1.1.lt_or_eq with hp|heq
  · exact reset_top hp
  have hm : move L u =ᶠ[𝓝 t] id := by
    rcases le_total (t 0) (L.a+2) with hu | hu
    · exact stationary hs (key_congr (he _ hf (by rarith [hu])) hk)
    · exact stationary hs (hl _ hf hu heq.symm)
  exact (stationary_reset hm).trans hm.symm

lemma controlled (hn : Near (𝓝 t₀) t) :
    Jump false k (reset L u) id id t t₀ ∧ Ev (ContDiffAt ℝ (grade s k) (reset L u) t) := by
  have halt : Ev (gap L t < 0 ∨ t ∈ field L) :=
    (hn.ev ht.field).mono fun h => or_iff_not_imp_left.mpr (h <| not_lt.mp ·)
  rcases ev_or.mp halt with hp | hf
  · exact ⟨(Jump.id hn).congr (hp.mono (fun h => (reset_bottom h).symm))
      (.of_forall .rfl) .rfl,
      hp.mono fun h => contDiffAt_id.congr_of_eventuallyEq (reset_bottom h)⟩
  have hz := ht.zone ho hn
  have hm := h.move_eq ho ht hn hf
  have hc := ((Jump.id hn).prodMk ((h.close hf hz).post cd_scale.contDiffAt)).post
    (cd_resetX ht.pos)
  constructor
  · exact hc.congr (hm.mono (fun e => e.symm))
      ((hz.home.site.and (h.guide.key hz)).mono fun h => stationary h.1 h.2)
      (Eventually.of_forall fun y => label_depth y)
  · filter_upwards [hf, hz.home.site, h.sol, hm] with i hf hs hu hm
    have hc := (hu _ hf).1.self_of_nhds
    exact ((cd_resetX hs.source.pos).comp _ (contDiffAt_id.prodMk
      (cd_scale.contDiffAt.comp _ (hc.comp _ hs.cd_cast)))).congr_of_eventuallyEq hm

lemma pre_controlled (hk : 1 ≤ k) (hn : Near (𝓝 t₀) t) :
    Jump false k (pre L u) id id t t₀ ∧
    Ev (∀ᶠ y in 𝓝 t, ContDiffAt ℝ (grade s k) (pre L u) y ∧
      reset L u (pre L u y) = y ∧ pre L u (reset L u y) = y) := by
  obtain ⟨hc, hr⟩ := closest_inverse
    (TendsCAt.of_nearJet (fun _ hy => (h.controlled ho ht hy).1.left))
    (by exact_mod_cast hk) (le_grade s hk) (fun _ hy => (h.controlled ho ht hy).2) hn
  refine ⟨Jump.of_right (.id hn) ?_, hr⟩
  have hd := (h.controlled ho ht hc.near).1.diff
  refine ((jet_of_near hc).comp_left hd (.const _)).neg.congr ?_
  filter_upwards [hr] with i hr
  filter_upwards [hr] with y hr
  rw [hr.2.1, neg_sub]
  rfl

end Launched

/-! ## Change of variables in PEC -/

section
variable [Moment]

def back (L : Plan) (u : V 4 → Kit) (x : V 4) :=
  L.inc.cast (pre L u (L.inc.tag x))

def shift (L : Plan) (p : V 4 × V 4) :=
  (depth p.1 - depth p.2) • L.first.vD (angle p.2)

structure Step (L : Plan) (u : V 4 → Kit) (n : ℕ∞ω) (t : V 4) : Prop where
  site : L.inc.Site t
  before : L.inc.Site (pre L u t)
  cd : ContDiffAt ℝ n (pre L u) t
  go : move L u (pre L u t) = t
  low : 0 < 1 + scale (u (L.inc.cast (pre L u t)))

namespace Step
variable {u : V 4 → Kit} {t : V 4} {n : ℕ∞ω}
variable (h : Step L u n t)
include h

lemma time : pre L u t 0 = t 0 :=
  congrArg (fun t => t 0) h.go

lemma angle_eq : angle (pre L u t) = angle t := by
  nth_rw 2 [← h.go]
  exact (angle_label h.low (rad_angle h.before.source.pos)).symm

lemma scale_eq : scale (u (L.inc.cast (pre L u t))) = depth t := by
  nth_rw 2 [← h.go]
  exact (depth_label h.low (rad_angle h.before.source.pos)).symm

lemma tag : L.inc.tag (L.inc.cast t) = t := h.site.source.tag_cast

lemma back_cast : back L u (L.inc.cast t) = L.inc.cast (pre L u t) := by rw [back, h.tag]

lemma back_scale : scale (u (back L u (L.inc.cast t))) = L.inc.Ω (L.inc.cast t) := by
  rw [h.back_cast, h.scale_eq, h.site.omega]

lemma cd_back : ContDiffAt ℝ n (back L u) (L.inc.cast t) := by
  unfold back
  refine ContDiffAt.comp _ ?_ (ContDiffAt.comp _ ?_
    (show ContDiffAt ℝ n L.inc.tag _ from L.first.cd_tag h.site.source.target.pos))
  · rw [h.tag]; exact h.before.cd_cast
  · rw [h.tag]; exact h.cd

lemma shift_eq :
    back L u (L.inc.cast t) - L.inc.cast t = shift L (pre L u t, t) := by
  rw [h.back_cast]
  change L.first.cast √eps _ - L.first.cast √eps _ =
    (depth (pre L u t) - depth t) • L.first.vD _
  rw [Rig.cast, Rig.cast, ← tx_sub, h.angle_eq, ← sub_smul, Rig.vD, ← tx_smul, smul_smul]
  have et : L.first.T (pre L u t) - L.first.T t =
      (depth (pre L u t) - depth t) * -L.first.C := by
    unfold Rig.T; rw [h.time]; rarith
  unfold Rig.R Rig.L
  rw [h.time, add_sub_add_left_eq_sub, sub_sub_sub_cancel_right, et]

lemma guard (hf : pre L u t ∈ field L) (hr : t ∈ L.rise)
    (hu : L.a + 2 ≤ t 0) :
    pre L u t ∈ protectedSet L u := by
  refine ⟨⟨hf, by rwa [h.time]⟩, ?_⟩
  rw [wall, h.scale_eq, show L.first.U √eps (L.inc.cast (pre L u t)) = _ from h.before.source.U_cast,
    h.time]
  exact sub_nonpos.mpr hr.2.2.2

end Step
end

namespace Launched
variable [Scene] [Sparse]
variable {u g : Hy (V 4 → Kit)} {A B : Hy Rep} {s : Bool} {t : Hy (V 4)}
variable (h : Launched L s (k+1) A B u g) (ho : L.Ok l) (ht : Slack L t₀)
include h ho ht
variable (hn : Near (𝓝 t₀) t) (hr : Ev (t ∈ L.rise))
include hn hr

lemma before : Ev (pre L u t ∈ field L) := by
  obtain ⟨hc, hi⟩ := h.pre_controlled ho ht (by omega) hn
  filter_upwards [hc.left.near.ev ht.field, hi, hr] with i hf hi hr
  apply hf
  by_contra! hp
  have he := hi.self_of_nhds.2.1
  rw [reset, ite_eq_right hp.not_ge] at he
  rw [he] at hp
  exact hp.not_ge (sub_nonneg.mpr hr.2.1)

lemma step : Ev (∀ᶠ z in 𝓝 t, Step L u (grade s (k+1)) z) := by
  obtain ⟨hc, hi⟩ := h.pre_controlled ho ht (by omega) hn
  have hf := h.before ho ht hn hr
  have hz := ht.zone ho hc.left.near
  have hs : Near (𝓝 (depth t₀)) (scale (u (L.inc.cast (pre L u t)))) :=
    ((h.close hf hz).left.post cd_scale.contDiffAt).near
  filter_upwards [hi, hf, h.move_eq ho ht hc.left.near hf,
    (ht.zone ho hn).home.site, hz.home.site, h.sol, ((Near.const (1:ℝ)).add hs).ev_pos
      (by rw [one_add_depth]; exact ht.pos)]
    with i hi hf hm ht hb hu hp
  have he := hi.self_of_nhds.1.continuousAt
  have hu' := (cd_scale.contDiffAt.comp _ (hu _ hf).1.self_of_nhds).continuousAt
  filter_upwards [hi, ht.eventually, he.eventually hb.eventually, he.eventually hm,
      (continuousAt_const.add ((hu'.comp hb.continuous).comp he)).eventually (lt_mem_nhds hp)]
    with z hi ht hb hm hp using ⟨ht, hb, hi.1, hm.symm.trans hi.2.1, hp⟩

lemma displacement :
    Jump false (k+1) (L.inc.atTag fun x => back L u x - x)
      (L.inc.atTag fun _ => 0) (fun _ => 0) t t₀ := by
  have hc := (h.pre_controlled ho ht (by omega) hn).1
  have cd : ContDiffAt ℝ ((k+1 : ℕ)+1 : ℕ∞ω) (shift L) (t₀, t₀) :=
    (((cd_depth ht.pos).comp (t₀, t₀) contDiffAt_fst).sub ((cd_depth ht.pos).comp (t₀, t₀) contDiffAt_snd)).smul
      (L.first.cd_vD.contDiffAt.comp _ ((cd_angle ht.pos).comp (t₀, t₀) contDiffAt_snd))
  have he (y) : shift L (y, y) = 0 := by simp [shift]
  exact ((hc.prodMk (.id hn)).post cd).congr
    ((h.step ho ht hn hr).mono fun h => h.mono fun _ h => h.shift_eq.symm)
    (.of_forall (Eventually.of_forall he)) (Eventually.of_forall he)

def plus (v : Fin 4 → V 4) : Mat 4 4 := Matrix.of (fun j i => v i j) + 1

lemma jac :
    Jump false k (L.inc.atTag (jacmat (back L u))) (fun _ => 1) (fun _ => 1) t t₀ := by
  have hc := (h.displacement ho ht hn hr).gradient_fixed (ht.zone ho hn).home le_rfl
  have cd : ContDiff ℝ ((k : ℕ∞ω)+1) plus := by poly_fam
  refine (hc.post cd.contDiffAt).congr ?_ ?_ ?_
  · filter_upwards [h.step ho ht hn hr] with i hs
    filter_upwards [hs] with y hs
    have hd := (hs.cd_back.of_le (le_grade s (by omega : 1 ≤ k+1))).differentiableAt one_ne_zero
    ext j i
    change pd i (back L u - id : V 4 → V 4) (L.inc.cast y) j + (1 : Mat 4 4) j i = _
    rw [pd_sub hd differentiableAt_id, ← jacmat_id (z := L.inc.cast y)]
    exact sub_add_cancel ..
  · refine .of_forall (Eventually.of_forall fun y => ?_)
    ext j i; simp [plus, Boost.atTag, grad, pd_const]
  · exact Eventually.of_forall fun _ => zero_add (1 : Mat 4 4)

lemma close_after : Together L k (u ∘ back L u) g t t₀ := by
  have hp := ((h.pre_controlled ho ht (by omega) hn).1.of_le (Nat.le_succ _))
  have hc := (h.close (h.before ho ht hn hr) (ht.zone ho hp.left.near)).of_le (Nat.le_succ _)
  have hd : PairAt P k eps (L.inc.atTag g) (L.inc.atTag g) (pre L u t) t := by
    refine .of_segment (fun z hz => jet_of_near (h.guide.trace (ht.zone ho ?_) _)) hp.pair.val
    intro s hs
    obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp hs
    change Ev (z ∈ s)
    filter_upwards [hp.left.near.mem (Metric.ball_mem_nhds t₀ hr),
      hn.mem (Metric.ball_mem_nhds t₀ hr), hz]
      with i h₁ h₂ hz using hb ((convex_ball ..).segment_subset h₁ h₂ hz)
  refine Jump.of_right (h.guide.trace (ht.zone ho hn) _)
    ((hp.pair.comp_left (hc.pair.trans hd)).sub_jet.congr ?_)
  filter_upwards [h.step ho ht hn hr] with i hs
  filter_upwards [hs] with y hs
  rw [Boost.atTag, Function.comp_apply, hs.back_cast]
  rfl

end Launched

/-! ## Pullback to an exact solution -/

section
omit [Request] [Design]

/-- The PEC readout, pulling back by the inverse scale-reset. -/
lemma pull_exact [BridgeAPI] [ConformalAPI] [CurvatureAPI]
    {b : Boost} {n : ℕ∞ω} {x : V 4} {f : V 4 → V 4} {u : V 4 → Raw}
    (hn : 3 ≤ n)
    (hc : RegNear n u (f x))
    (he : ∀ᶠ y in 𝓝 (f x), Exact u b.κ y 0)
    (hf : RegNear (n+1) f x)
    (hd : (jacmat f x).det ≠ 0)
    (hp : ∀ᶠ z in 𝓝 x, 0 < b.Ω z)
    (ha : (cap u).Ω ∘ f =ᶠ[𝓝 x] b.Ω) :
    Sound b.Ω b.κ n (Coord.pullback f (cap u).g) x ∧
    b.divided (Coord.pullback f (cap u).g) =ᶠ[𝓝 x]
      fun z => pull4 ((cap u).d (f z)) (jacmat f z) := by
  have hs := toSound hn hc he
  have hct := hf.self_of_nhds.continuousAt
  have hi := ((hf.self_of_nhds.jacmat le_rfl).continuousAt.matrix_det).eventually_ne hd
  have hr := hct.eventually hs.eventually
  have hk : 2 ≤ n := le_trans (by decide) hn
  have hk' : 3 ≤ n+1 := hn.trans (self_le_add_right ..)
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · filter_upwards [hr, hf, hi] with z hs hf hi using (hs.metric.pullback hf hi).contDiffAt
  · filter_upwards [hr, hi] with z hs hi using hs.lor.pull hi
  · have ha' : physical b.Ω (Coord.pullback f (cap u).g) =ᶠ[𝓝 x]
        Coord.pullback f (physical (cap u).Ω (cap u).g) := by
      filter_upwards [ha] with z ha
      rw [physical, ← ha, Coord.pullback, Coord.pullback, physical, smul_pull]
      rfl
    filter_upwards [hr, hf, hi, hct.eventually hc, ha, ha'.eventuallyEq_nhds]
      with z hs hf hi hc ha he hp
    have hp' : 0 < (cap u).Ω (f z) := lt_of_lt_of_eq hp ha.symm
    have hm := (hs.of_le hk).physical_metric (cd_rawIΩ (hc.of_le hk)) hp'
    rw [Coord.ricci_congr he, he.eq_of_nhds,
      hm.ricci_pullback (hf.of_le hk') hi, Coord.pullback, hs.ric hp', smul_pull]
    rfl
  · filter_upwards [hr, hf, hi, hct.eventually hc, hct.eventually he.eventually_nhds, hp, ha]
      with z hs hf hi hc he hp ha
    rw [Boost.divided, (hs.of_le hk).metric.weyl_pullback (hf.of_le hk') hi,
      toDivided (hc.of_le hn) he (lt_of_lt_of_eq hp ha.symm), smul_pull4, ← ha]
    rfl

end

def metricOut (x : Kit × Mat 4 4) := pull (raw x.1).metric x.2
def curvOut (x : Kit × Mat 4 4) := pull4 (raw x.1).d x.2

omit [Request] [Design] in
lemma cd_metricOut {n : ℕ∞ω} : ContDiff ℝ n metricOut := by poly_fam

omit [Request] [Design] in
lemma cd_curvOut {n : ℕ∞ω} : ContDiff ℝ n curvOut := by poly_fam

section
variable [Moment]

def out (L : Plan) (u : V 4 → Kit) : Rep :=
  Coord.pullback (back L u) (cap (raw ∘ u)).g

def curvature (L : Plan) (u : V 4 → Kit) (x : V 4) :=
  curvOut (u (back L u x), jacmat (back L u) x)

lemma positive_region {t : V 4} (hs : L.inc.Site t) (hr : t ∈ L.rise)
    (hu : L.a + 2 ≤ t 0) :
    ∀ᶠ x in 𝓝 (L.inc.cast t), 0 < L.inc.Ω x := by
  refine (hs.cd_omega (n := 0)).continuousAt.eventually (lt_mem_nhds ?_)
  rw [hs.omega]
  exact (mul_pos zeta_pos (by rarith [hu])).trans_le hr.2.2.2

end

namespace Launched
variable [Scene] [Sparse]
variable {u g : Hy (V 4 → Kit)} {A B : Hy Rep} {s : Bool} {t : Hy (V 4)}
variable (h : Launched L s (k+1) A B u g) (ho : L.Ok l) (ht : Slack L t₀)
include h ho ht
variable (hk : 3 ≤ k) (hn : Near (𝓝 t₀) t) (hr : Ev (t ∈ L.rise))
include hk hn hr
variable [Patch.API] [BridgeAPI] [ConformalAPI] [CurvatureAPI]
variable (hu : Ev (L.a + 2 ≤ t 0))
include hu

lemma exact_after :
    Ev (L.inc.Exact (grade s k) (out L u) t ∧
      L.inc.divided (out L u) =ᶠ[𝓝 (L.inc.cast t)] curvature L u) := by
  have hd := ((h.jac ho ht hn hr).left.near.map_nhds
    continuousAt_id.matrix_det).ev_ne (.const 0) (by simp)
  filter_upwards [hd, h.step ho ht hn hr, h.before ho ht hn hr, hr, hu,
    h.sol, h.exact ho (by omega)] with i hd hs hf hr hu hs' he
  have hp := hs.self_of_nhds
  have hk' : grade s k + 1 ≤ grade s (k+1) := by
    cases s <;> simp [grade]
  refine pull_exact (u := raw ∘ u) (le_grade s hk) ?_ ?_ ?_ hd
    (positive_region hp.site hr hu)
    (hp.site.cast_iff.mpr (hs.mono fun _ h => h.back_scale))
  · rw [hp.back_cast]
    exact ((hs' _ hf).1.of_le (grade_mono _ (Nat.le_succ _))).mono
      fun _ h => cd_raw.contDiffAt.comp _ h
  · rw [hp.back_cast]
    exact he _ (hp.guard hf hr hu)
  · exact hp.site.cast_iff.mpr (hs.mono fun _ h => h.cd_back.of_le hk')

lemma tracks_after : L.Tracks s k B (out L u) t := by
  have he := h.exact_after ho ht hk hn hr hu
  have hc := (h.close_after ho ht hn hr).prodMk (h.jac ho ht hn hr)
  have hz := ht.zone ho hn
  have hb : Ev (∀ᶠ z in 𝓝 t, Realizes L.inc B g (L.inc.cast z) ∧
      L.inc.divided (out L u) (L.inc.cast z) = curvature L u (L.inc.cast z)) := by
    filter_upwards [he, hz.home.site, h.guide.key hz, hr, hu] with i he hs hk hr hu
    exact hs.continuous.eventually
      (((hk.realizes.and (positive_region hs hr hu)).mono fun _ h => h.1 h.2).and he.2)
  refine ⟨he.mono (fun h => h.1), (hc.post cd_metricOut.contDiffAt).diff.congr ?_,
    fun _ => (hc.post cd_curvOut.contDiffAt).diff.congr ?_⟩
  · refine hb.mono fun hb => hb.mono fun z h => ?_
    rw [Boost.atTag, ← h.1.metric]
    dsimp only [metricOut]
    rw [pull_one]
    rfl
  · refine hb.mono fun hb => hb.mono fun z h => ?_
    rw [Boost.atTag, h.2, ← h.1.divided]
    dsimp only [curvOut]
    rw [pull4_one]
    rfl

end Launched

/-! ## Matching and assembly -/

section
variable [Moment]

/-- Use the actual reference in the early region (so we restore its
germs even through the wall). -/
def result (L : Plan) (B : Rep) (u : V 4 → Kit) : Rep :=
  fun x => if L.inc.tag x 0 ≤ L.a + 2 then B x else out L u x

variable {A B : Rep} {u : V 4 → Kit} {t : V 4}

lemma match_out {n : ℕ∞ω}
    (hs : L.inc.Site t) (hr : t ∈ L.rise) (hu : L.a + 2 ≤ t 0)
    (hi : ∀ᶠ z in 𝓝 t, pre L u (reset L u z) = z)
    (hk : Key L.inc n A u (L.inc.cast t)) :
    out L u =ᶠ[𝓝 (L.inc.cast t)] A := by
  have hb : back L u =ᶠ[𝓝 (L.inc.cast t)] id := by
    apply hs.cast_iff.mpr
    filter_upwards [hi, stationary_reset (stationary hs hk), hs.eventually] with z hi hz h
    rw [back, show L.inc.tag (L.inc.cast z) = z from h.source.tag_cast,
      show pre L u z = z by rw [hz] at hi; exact hi]
    rfl
  filter_upwards [hb.eventuallyEq_nhds, hk.realizes, positive_region hs hr hu] with x hb hk hp
  rw [out, Coord.pullback, hb.jacmat_eq, jacmat_id, pull_one, hb.eq_of_nhds]
  exact (hk hp).metric

structure Match (L : Plan) (A B : Rep) (u : V 4 → Kit) (t : V 4) : Prop where
  early (he : t 0 ≤ L.a + 2) : result L B u =ᶠ[𝓝 (L.inc.cast t)] B
  late (hl : L.a + 2 ≤ t 0) : result L B u =ᶠ[𝓝 (L.inc.cast t)] out L u
  bottom (hz : t 0 = L.b (depth t)) : result L B u =ᶠ[𝓝 (L.inc.cast t)] A

lemma matched (hs : L.inc.Site t)
    (he : t 0 = L.a + 2 → out L u =ᶠ[𝓝 (L.inc.cast t)] B)
    (hb : t 0 = L.b (depth t) → t 0 ≤ L.a + 2 → A =ᶠ[𝓝 (L.inc.cast t)] B)
    (hl : t 0 = L.b (depth t) → L.a + 2 ≤ t 0 → out L u =ᶠ[𝓝 (L.inc.cast t)] A) :
    Match L A B u t := by
  have h := ((continuous_apply 0).tendsto t).comp (tag_near hs)
  rcases lt_trichotomy (t 0) (L.a+2) with hu|hu|hu
  · have e : result L B u =ᶠ[𝓝 (L.inc.cast t)] B :=
      (h.eventually (ge_mem_nhds hu)).mono fun _ ht => ite_eq_left ht
    exact ⟨fun _ => e, fun hl => (hu.not_ge hl).elim, fun hz => e.trans (hb hz hu.le).symm⟩
  · have e : result L B u =ᶠ[𝓝 (L.inc.cast t)] B := by
      filter_upwards [he hu] with x he
      simp [result, he]
    exact ⟨fun _ => e, fun _ => e.trans (he hu).symm, fun hz => e.trans (hb hz hu.le).symm⟩
  · have e : result L B u =ᶠ[𝓝 (L.inc.cast t)] out L u :=
      (h.eventually (lt_mem_nhds hu)).mono fun _ ht => ite_eq_right ht.not_ge
    exact ⟨fun hb => (hu.not_ge hb).elim, fun _ => e, fun hz => e.trans (hl hz hu.le)⟩

end

section
variable [Scene] {t : Hy (V 4)} {A B G : Hy Rep} {s : Bool}

lemma tracks_congr (hs : Ev (L.inc.Site t)) (ha : L.Tracks s k B A t)
    (he : Ev (G =ᶠ[𝓝 (L.inc.cast t)] A)) :
    L.Tracks s k B G t where
  sound := (ha.sound.and he).mono fun h => Sound.congr h.1 h.2
  metric := ha.metric.congr ((hs.and he).mono fun h =>
    (h.1.continuous.eventually h.2).mono fun _ e => congrArg (· - _) e)
  curvature hp := by
    refine (ha.curvature hp).congr ?_
    filter_upwards [hs, he] with i hs he
    filter_upwards [hs.continuous.eventually he.eventuallyEq_nhds] with z he
    simp only [Boost.atTag, Boost.divided, Coord.weyl_congr he]

lemma tracks_ref (ht : IncidentTag t t₀) (hb : L.IncRef B) : L.Tracks s k B B t where
  sound := (hb.sound _ _ ht).mono fun h => Sound.of_le h (grade_le ..)
  metric := by simp only [sub_self]; exact .zero
  curvature _ := by simp only [sub_self]; exact .zero

end

namespace Launched
variable [Scene] [Sparse]
variable {u g : Hy (V 4 → Kit)} {A B : Hy Rep} {s : Bool} {t : Hy (V 4)}
variable (h : Launched L s (k+1) A B u g) (ho : L.Ok l) (ha : L.Incoming s l B A)
include h ho ha

lemma matching : Ev (∀ t ∈ L.rise, Match L A B u t) := by
  refine ev_forall.mpr fun t => ev_imp.mpr fun hr => ?_
  obtain ⟨t₀, ht, hn⟩ := find_slack ho hr
  have hz := ht.zone ho hn
  filter_upwards [hr, hn.ev ht.field, hz.home.site, h.guide.key hz, h.early, h.late, ha.early,
      (h.pre_controlled ho ht (by omega) hn).2]
    with i hr hf hs hb he hl ha hi
  have hf := hf (sub_nonneg.mpr hr.2.1)
  have hi := hi.mono fun _ h => h.2.2
  refine matched hs (fun hu => match_out hs hr hu.ge hi
    (key_congr (he _ hf (by rarith [hu])) hb)) (fun hz hu => ha _ ?_ (by rarith [hu]))
    (fun hz hu => match_out hs hr hu hi (hl _ hf hu (sub_eq_zero.mpr hz)))
  exact ⟨hr.1, by simp [hz], hr.2.2.1.trans (ho.upper_mono (by rarith))⟩

lemma rising [Patch.API] [BridgeAPI] [ConformalAPI] [CurvatureAPI] (hk : 3 ≤ k)
    (hb : L.IncRef B) : L.Rising s k B A (result L B u) where
  bottom := (h.matching ho ha).mono fun h _ hr => (h _ hr).bottom
  early := (h.matching ho ha).mono fun h _ hr => (h _ hr).early
  tracks t hr := by
    obtain ⟨t₀, ht, hn⟩ := find_slack ho hr
    have hz := ht.zone ho hn
    have hm := ((h.matching ho ha).and hr).mono fun h => h.1 _ h.2
    have hu : Ev (t 0 ≤ L.a + 2 ∨ L.a + 2 ≤ t 0) := .of_forall (le_total ..)
    rcases ev_or.mp hu with hu | hu
    · exact tracks_congr hz.home.site (tracks_ref (hz.inc (hr.mono (fun h => h.1.1))) hb)
        ((hm.and hu).mono fun h => h.1.early h.2)
    · exact tracks_congr hz.home.site (h.tracks_after ho ht hk hn hr hu)
        ((hm.and hu).mono fun h => h.1.late h.2)

end Launched

public theorem giveRise [Scene] [Sparse] [StateAPI] [DecodeAPI] [ManufacturingAPI]
    [BridgeAPI] [ConformalAPI] [CurvatureAPI] [Seeley.Theory] [Patch.API] [Propagation] :
    RiseAPI := by
  constructor
  intro L s k hk ho B A hb ha
  obtain ⟨_, _, h⟩ := launch (k := k+1) ho (by unfold price; omega) hb ha
  exact ⟨_, h.rising ho ha (by omega) hb⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Layer.Rise.giveRise

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Layer.Rise
