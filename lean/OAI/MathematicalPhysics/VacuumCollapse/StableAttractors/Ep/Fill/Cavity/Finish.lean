module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Cavity.Estimates
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketBurstPatch
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketNomClip
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutHost

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewBlurPower
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewFog
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewRegular
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthChannelsFIRAPI
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdFillBase
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeWorldAPI

/-!
# Supported correction and nominal estimates

Here we complete the geometric field construction of EFill. The plan:

* Start with `remainder`, the raw residual after slots: tiny on
  the wedge, controllably small on the remainder of the cylinder.
* Solve for the acceleration target `aim`, by a finite nonlinear
  iteration supported off the wedge, culminating in `corrects`.
  Uses `Cavity.Estimates` for the HFMax interface and linear solving.
* After this correction, globalise by cutoff, and apply a common
  local smoothing with cone narrowing. We get the two fields (actual
  nominal metric and the regular template).
* Record the estimates both globally and in each zone. Show filling
  preserving the fields precisely where relevant (readings, germs,
  vacuum zones) and achieving residual targets.
* Finish constraint and Einstein estimates using one more supported
  propagation, exploiting Bianchi for the constraint wave.

This is an implementation file as in `Cavity.Reference`,
internal to `Nominal`, `SlotLink` and `Lift`.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Cavity

set_option autoImplicit false

open scoped Dominance Price

open Cyl ER Set Filter Topology

open scoped Accelerate

/-- Inputs for filling. -/
class Given [Epoch] [Ladder] : Prop extends Env, Budget where
  clip : ClipPatch
  nom : NomClip gClip flare
  book : UncutBook tuned

variable [Epoch]

abbrev D₈ : ℋ Zone := work 80
abbrev W₈ : ℋ Zone := wedge 80
abbrev D₇ : ℋ Zone := work 76
abbrev W₇ : ℋ Zone := wedge 76

/-- Order available for smoothing. -/
@[price_unfold] abbrev spare := through + 240
/-- Through this order the actual filling retains the fine estimate. -/
@[price_unfold] abbrev fine := root - 120
/-- Reserve for the actual coefficients and expressions. -/
@[price_unfold] abbrev reserve := root - 200
abbrev nice : ℋ TenF := gUNiceOn tuned

variable [Ladder] [Given]
variable {z : ℋ (X 4)}

omit [Given] in
lemma reserve_lt : reserve + 2 ≤ fine := by price only

omit [Ladder] [Given] in
lemma subD₇ : Ev (D₇ ⊆ D₈) := ev_mono_work (.all (by norm_num))

lemma subW₇ : Ev (W₇ ⊆ W₈) := lv76.mono lv80 (.all (by norm_num))

lemma midW : Ev (wedge 60 ⊆ W₇) := lv60.mono lv76 (.all (by norm_num))

lemma inside₈ (hz : Ev (z ∈ W₈)) : EuInside tuned z :=
  Env.wedges.to_uncut (by norm_num [levels]) (by norm_num [levels]) (by norm_num) hz

lemma clips : (V W₈).Sub spliceV := fun _ hz => ⟨inside₈ hz, .refl⟩

/-! ## Clipping and settings -/

lemma Clear.clip (h : Clear z) : Ev (gClip =ᶠ[𝓝 z] gU) := by
  evt [Given.clip.uncut, h.size] with h hx
  exact h z hx

lemma patch_clip : Ev (∀ z ∈ readPatch, gClip =ᶠ[𝓝 z] gU) := by
  refine Ev.forall_imp.mpr fun z hz => ?_
  exact (clear_uncut ((patch_uncut.and hz).mono fun h => h.1 h.2)).clip

variable {D : ℋ Zone} {n : ℕ} {c : ℝ}

omit [Epoch] [Ladder] [Given] in
lemma evap_low {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℋ (X 4 → E)} (h : ∀ z : ℋ (X 4), Ev (z ∈ D) → Evap n f z) :
    (V D).Low n c f :=
  .intro (fun z hz => (h z hz).uc) fun w hw =>
    View.bd_of.mpr fun z hz => (h z hz).bound w (by exact_mod_cast hw) _

lemma nice_low : (V D).Low kHost c (nice - gU) :=
  evap_low fun z _ => Given.book.smooth.u z

lemma raw_C_low : (V W₈).Low (kHost-5) c ((station.law .inner).C gU) :=
  evap_low fun _ hz => (Given.book.raw.vacuum (inside₈ hz)).vec

abbrev rawLaw [Cur] := (station.law .inner).freeze gU

private lemma raw_a : (V D).Null (rawLaw.a - bg.a) := by
  apply View.Null.symm
  simp only [rawLaw, bg, Law.freeze, Law.pre, add_sub_add_left_eq_sub]
  exact Env.fir.ia.null_sub (samples (V D))
    (fun z _ => (Given.book.nice.u.low z).uc.continuous)
    (fun z _ => (Given.book.raw.u.low z).uc.continuous)
    (fun _ => nice_low.bd)

lemma raw_data : (V (tube 1)).Null (rawLaw.data - bg.data) := by
  refine data_diff (soft_of bg_smooth) raw_a ?_ ?_
  · apply (null_refl bg.lam).congr
    evt [Env.fir.lam] with h
    funext
    simp [rawLaw, bg, Law.freeze, Law.pre, h]
  · have h := Env.fir.ic.null (samples (V (tube 1)))
      (fun _ => raw_C_low.bd.restrict (View.of_sub lv80.patch))
    apply h.neg.congr
    evt [Env.fir.cap, Env.fir.f] with hc hf
    funext
    simp [rawLaw, bg, Law.freeze, Law.pre, hc, hf]

lemma clip_data : (V (tube 1)).Null
    (((station.law .inner).freeze gClip).data - bg.data) := by
  apply raw_data.congr
  evt [Env.fir.freeze_congr, patch_clip] with he hc
  rw [he _ _ hc]

/-! ## Estimates on the raw pair -/

lemma top_profile : Profile D₈ spare (2*p) 0 pretop where
  zone := lv80.D
  firm := pretop_mild.aligned.firm tubeD
  ok := le_rfl
  band := Env.raw.band.mono (by price only) (by price only) le_rfl

lemma clip_null : (V W₈).Null (preg - gClip) :=
  lv80.W.eq_null (Soft.restrict (fun _ hz => Env.raw.reg hz) lv80.sub)
    (Given.nom.band.restrict clips).uc Env.raw.wedge_eq

lemma G_low : (V W₈).Low (root/6) (-300*theta) (preg - gU) :=
  View.Low.sub_trans (clip_null _ _) (Given.nom.low.restrict clips)

/-- Recall: this preliminary agreement even holds for varying sub-wedges. -/
lemma raw_pair {r : ℋ ℝ} (hr : Ev (r ∈ Icc 0.1 80)) (z : ℋ (X 4))
    (hz : Ev (z ∈ CavityZone r)) : Ev (preg =ᶠ[𝓝 z] pretop) := by
  evt [hr, hz, Env.raw.match_cavity] with hr hz he
  exact he r hr z hz

lemma pair₈ : (V (CavityZone 80)).Null (preg - pretop) :=
  null_germs (raw_pair (.all (by norm_num)))

omit [Epoch] [Ladder] [Given] in
lemma cav_view {D W : ℋ Zone} : (V (D \ W)).Sub (V D) :=
  View.of_sub (.all fun h => h.1)

lemma G_band : (V D₈).Band fine (2*p) scuff preg := by
  apply band_split (W := W₈)
  · exact ((Given.nom.better.restrict clips).of_null clip_null.symm).grow (by price only)
  · exact (((top_profile.band.lower (by price only)).restrict
      cav_view).of_null pair₈.symm).grow (by price only)

lemma G_profile : Profile D₈ reserve (2*p) scuff preg where
  zone := lv80.D
  firm := (Aligned.of_bd Env.raw.close (by price only)).firm tubeD
  ok := by price only
  band := G_band.lower reserve_lt

/-! ## Acceleration target

On the wedge the clipping residual after slots is already tiny;
therefore so is the residual using `bg`, since coefficients only
change negligibly (patch reading agreement). On the complementary
cavity it is the weaker raw estimate telling us how much to correct.
-/

lemma rem_w : (V W₈).Low spare (-300*theta) remainder :=
  View.Low.sub_trans
    (((G_profile.restrict lv80.W lv80.sub).F_null clip_null.symm
      (clip_data.restrict (View.of_sub lv80.W.sub))).symm _ _)
    ((Given.nom.error.restrict clips).low.lower (by price only))

lemma rem_cav : (V (CavityZone 80)).Low spare (-0.40*a) remainder := by
  apply ((Env.raw.cavity_error 80 (.all (by norm_num))).lower
    (by price only)).germ
  intro z hz
  have he := raw_pair (.all (by norm_num)) z hz
  evt [hz, he, off_patch_data, lv80.patch, Given.clip.off_flare]
    with hz he hd hp hf
  have e := F_germ he (hd z (fun h => hz.2 (hp h)))
  exact ((e.sub (hf 80 (by norm_num) z hz.2)).trans (by simp)).symm

lemma rem_band : (V D₈).Band spare (2*p) (-0.40*a) remainder := by
  refine lv80.D.reg.renew ?_ (low_split (rem_w.grow (by price only)) rem_cav)
  exact (G_profile.cap pay_F).sub
    (Given.clip.band_flare.cap.restrict View.of_sub_all)

lemma aim_band : (V D₈).Band spare (2*p) 0 aim :=
  top_profile.F.sub (rem_band.grow (by price only))

lemma aim_per : Ev (Periodic aim Δ) := by
  evt [F_per Env.raw.per_t, F_per Env.raw.per_g, Given.clip.per_flare]
    with ht hg hf
  exact ht.sub (hg.sub hf)

/-! ## Softening for a step

We use accuracy exponent d, smoothing at inverse length K^(d/100),
to keep two powers of accuracy in the Newton step at a cost of about
200 orders of derivative reserve in the fixed backgrounds. We put
a cone-narrower into the softened template.
-/

variable {d : ℝ}

/-- Frequency cap during a Newton step. -/
def tick (d : ℝ) := min (2*p) (d/100)

/-- Softening either the pretemplate or the target acceleration. We need
two powers of accuracy. On the pretemplate we first get slightly better
accuracy in value in order to add a conspicuous narrowing form. -/
structure Softened (d : ℝ) (f u : ℋ TenF) : Prop where
  smooth : Ev (COn ⊤ u D₇)
  per : Ev (Periodic u Δ)
  band : (V D₇).Band spare (tick d) 0 u
  close : (V D₇).Low (through+2) (-2*d) (u - f)

private lemma access (hd : 0 < d) :
    (V D₇).Access (V D₈) (BlurWindow.omni.reach (K.val ^ (-d))) := by
  have hh : Ev (K.val ^ (-d) ≤ (80-76)*rimDelta / geomConst) := by
    dominance only [hd, rimDeltaJump.mag, rimDeltaJump.pos, geom_pos,
      show (0 : ℝ) < 80 - 76 by norm_num]
  intro x hx y hy
  refine ⟨?_, .refl⟩
  evt [hx, hy, lv76.props, hh] with hx hy hp hh
  rw [BlurWindow.omni_reach (Real.rpow_nonneg K.pos.le _)] at hy
  exact interior_subset <| hp.margin 80 (by norm_num [levels]) (by norm_num) _ hx
    (Metric.closedBall_subset_closedBall hh hy)

variable {f : ℋ TenF}

lemma soften (hd : 0 < d) (hf : (V D₈).Band spare (2*p) 0 f)
    (hp : Ev (Periodic f Δ)) :
    ∃ u : ℋ TenF, Softened d f u ∧ (V D₇).Bd (-2.3*d) (u - f) := by
  let h : ℋ ℝ := K.val ^ (-(d/100))
  have hh : Ev (0 < h) := .all (Real.rpow_pos_of_pos K.pos _)
  have hm : K.Mag (-(d/100)) h := by unfold h; dominance only
  have ha := access (show 0 < d/100 by positivity)
  let u : ℋ TenF := K.blur .omni h f
  have he : (V D₇).Low (through+2) (-2.3*d) (u - f) :=
    (hf.low.blur_error K.blurry_omni hh (by positivity) hm.1 ha
      (by price only)).grow (by price only [hd])
  refine ⟨u, ⟨?_, hp.mono (fun hx => K.blur_periodic _ _ hx), ?_,
    he.grow (by price only [hd])⟩, he.bd⟩
  · exact Ev.forall_imp.mpr fun z hz =>
      hf.low.blur_cAt K.blurry_omni hh ha.of_reach z hz
  · unfold tick
    rcases min_choice (2*p) (d/100) with h | h <;> rw [h]
    · exact hf.blur K.blurry_omni hh ha.of_reach
    · exact hf.low.blur_band K.blurry_omni hh hm.2 ha.of_reach

def Narrower (u : ℋ TenF) : Prop :=
  Ev (∀ x ∈ W₇, Narrows (tensor pretop x) (tensor u x))

lemma soften_top (hd : 0 < d) :
    ∃ t : ℋ TenF, Softened d pretop t ∧ Narrower t := by
  obtain ⟨u, hu, he⟩ := soften hd (top_profile.band.lower (by price only)) Env.raw.per_t
  let b : ℋ ℝ := K.val ^ (-2*d)
  let boost : ℋ TenF := fun _ => b • pack (Mat.one 4)
  have hb : Ev (0 < b) := .all (Real.rpow_pos_of_pos K.pos _)
  have hband : (V D₇).Band spare (tick d) (-2*d) boost :=
    (View.Band.const (by unfold b; dominance only)).restrict View.of_sub_all
  refine ⟨u + boost, ⟨?_, ?_, hu.band.add (hband.grow (by price only [hd])), ?_⟩, ?_⟩
  · exact hu.smooth.mono fun h x hx => (h x hx).add (CAt.const _)
  · exact hu.per.mono fun h => h.add (fun _ => rfl)
  · apply View.Low.sub_trans _ hu.close
    simp only [add_sub_cancel_left]
    exact hband.low.lower (by price only)
  refine Ev.forall_imp.mpr fun z hz => ?_
  -- Narrowing argument as for `narrow_pos`, here on a polynomial scale.
  have he := he.of_val z ((lv76.sub.and hz).mono fun h => h.1 h.2)
  refine (boost_pos (u := u z) (t := pretop z) hb ?_).mono fun h => .of_pd h
  change Cv (b⁻¹ • ((u - pretop) z)) 0
  rw [cv_zero_iff]
  unfold b
  dominance only [hd, he]

/-! ## The correction iteration

The bias is written with a sign convenient for calling the linear
solver. We increase accuracy d to 1.5d. This allows indefinitely
many steps at the same derivative levels: the new correction, a
supported field, has compensated bounds obtained by trading its
cap for a few derivatives. No diagonal needed since we stop as
soon as target accuracy is reached.
-/

def bias [Cur] (t j v : TenF) := j - bg.F (t+v)

/-- Budget on a supported correction (also for comparing iterates). -/
structure Paid (d : ℝ) (v : ℋ TenF) : Prop extends Supported v where
  band : (V D₇).Band (through+8) (tick d) (-0.32*a) v

/-- Iteration invariant: accuracy `d`. -/
structure Step (d : ℝ) (v : ℋ TenF) : Prop extends Paid d v where
  error : (V D₇).Low through (-d) (bias pretop aim v)

variable {v t j : ℋ TenF}

lemma Supported.w_null (hv : Supported v) :
    (V W₇).Null v :=
  lv76.W.zero_null ((soft_of hv.smooth).restrict lv76.sub) hv.zero

lemma Supported.err_w (hv : Supported v) :
    (V W₇).Low through (-300*theta) (bias pretop aim v) := by
  have he := (top_profile.restrict lv76.W
    ((subD₇.and lv76.sub).mono fun h => h.2.trans h.1)).F_null
    (g' := pretop+v) (by simpa using hv.w_null) (null_refl bg.data)
  have h₁ := (rem_w.restrict (View.of_sub subW₇)).lower
    (show through ≤ spare by price only)
  exact ((he.symm _ _).sub h₁).congr (.all (sub_right_comm ..))

/-- Backgrounds at one step. -/
structure Surface (d : ℝ) (t j : ℋ TenF) : Prop where
  lo : 0.40*a ≤ d
  hi : d ≤ 100*theta
  top : Softened d pretop t
  narrower : Narrower t
  target : Softened d aim j

namespace Surface

variable (s : Surface d t j)
include s

omit [Ladder] [Given] in
lemma pos : 0 < d := lt_of_lt_of_le (by price only [a_pos]) s.lo

/-- The current template is suitable for a supported solve. -/
lemma chamber (h : Paid d v) : Chamber 76 through (tick d) (t+v) := by
  have hm : Mild D₇ t :=
    (pretop_mild.mono subD₇).near s.top.close (by price only [s.pos])
  have hb := h.band.lower (show through+2 ≤ through+8 by price only)
  have hm' : Mild D₇ (t+v) := hm.near (hb.low.congr (.all (by simp))) (by price only)
  have hg : Ev (Guarded pretop 76) := Env.raw.guard.mono fun h =>
    (h 76 (by norm_num)).1
  have sf : Ev (Safe (t+v) 76) := by
    apply hm'.aligned.safe lv76 hg
    evt [h.zero, s.narrower] with hz hn
    intro x hx
    simpa only [tensor, Pi.add_apply, hz hx, Pi.zero_apply, add_zero] using hn x hx
  obtain ⟨hD, hW⟩ := scenes lv76 hm'
    ((s.top.smooth.and h.smooth).mono fun h x hx => (h.1 x hx).add (h.2 x hx)) sf
  exact ⟨lv76, hD, hW,
    (s.top.band.lower (by price only)).add (hb.grow (by price only)),
    by price only, le_rfl⟩

/-- Softening costs at most the square of the target accuracy. -/
lemma bias_move (h : Paid d v) :
    (V D₇).Low through (-2*d) (bias t j v - bias pretop aim v) := by
  have he : (V D₇).Low through (-2*d) (bg.F (t+v) - bg.F (pretop+v)) :=
    View.Low.sub_symm <| (s.chamber h).profile.F_diff
      (View.Low.sub_symm (by simpa using s.top.close)) (by price only [s.pos])
  exact ((s.target.close.lower (by price only)).sub he).congr (.all (sub_sub_sub_comm ..))

lemma bias_band (h : Step d v) :
    (V D₇).Band through (tick d) (-d) (bias t j v) :=
  lv76.D.reg.renew (s.target.band.cap.sub (s.chamber h.toPaid).profile.F.cap)
    (View.Low.of_sub h.error ((s.bias_move h.toPaid).grow (by price only [s.pos])))

lemma bias_w (h : Paid d v) :
    (V W₇).Low through (-2*d) (bias t j v) :=
  View.Low.of_sub (h.err_w.grow (by price only [s.hi]))
    ((s.bias_move h).restrict (View.of_sub lv76.sub))

open Fourth.Twin (single)

/-- Supported linear solve against the current bias. -/
lemma solve (h : Step d v) :
    ∃ w : ℋ TenF, Supported w ∧
      (V D₇).Band (through+8) (tick d) (-0.90*d) w ∧
      (V D₇).Low through (-2*d) (bias t j v - single (red (t+v)) w) := by
  have hc := s.chamber h.toPaid
  have hp : Ev (Periodic (t+v) Δ) := (s.top.per.and h.per).mono fun p => p.1.add p.2
  have hf := hc.D.firm.F_smooth tubeD hc.D.smooth
  have hs : Ev (COn ⊤ (bias t j v) D₇) := (s.target.smooth.and hf).mono
    fun p x hx => (p.1 x hx).sub (p.2 x hx)
  have hp' : Ev (Periodic (bias t j v) Δ) := (s.target.per.and (F_per hp)).mono
    fun p => p.1.sub p.2
  obtain ⟨w, hs, hp, hb, he⟩ :=
    (hc.solve_red cv_const (.inl ⟨by price only, le_rfl⟩)).solve_periodic
      (red_per hp) hs hp' (s.bias_band h) (s.bias_w h.toPaid)
  refine ⟨w, ⟨hs.smooth, hp, hs.zero⟩, (hb.trade _).grow ?_, he⟩
  rw [show through+8-(through-2) = 10 by price only]
  unfold tick
  price only [s.pos]

/-- Taking the Newton step. -/
lemma advance (h : Step d v) : ∃ u : ℋ TenF, Step (1.5*d) u := by
  obtain ⟨w, hs, hb, he⟩ := s.solve h
  have paid : Paid d (v+w) :=
    { smooth := (h.smooth.and hs.smooth).mono fun p x hx => (p.1 x hx).add (p.2 x hx)
      per := (h.per.and hs.per).mono fun p => p.1.add p.2
      zero := (h.zero.and hs.zero).mono fun p x hx => by rw [Pi.add_apply, p.1 hx, p.2 hx]; simp
      band := h.band.add (hb.grow (by price only [s.lo])) }
  have hm : tick d ≤ tick (1.5*d) :=
    min_le_min le_rfl (by price only [s.pos])
  refine ⟨v+w, ⟨paid.toSupported, paid.band.widen hm⟩, ?_⟩
  apply View.Low.of_sub _ (View.Low.sub_symm ((s.bias_move paid).grow (by price only [s.pos])))
  -- new bias = old bias minus linear response and quadratic remainder
  have hq := (s.chamber h.toPaid).profile.F_quad (hb.low.lower (by price only))
    (by price only [s.pos])
  refine ((he.grow (by price only [s.pos])).sub
    (hq.grow (by price only [s.pos]))).congr (.all ?_)
  intro
  unfold bias
  rw [← add_assoc]
  funext x
  simp only [Pi.sub_apply]
  abel

end Surface

lemma step_initial : Step (0.40*a) 0 where
  smooth := .all fun _ _ => .const _
  per := .all fun _ => rfl
  zero := .all fun _ => rfl
  band := .zero
  error := View.Low.sub_symm <|
    (((rem_band.low.lower (by price only)).grow (by price only)).restrict
      (View.of_sub subD₇)).congr (.all (by simp [aim]))

/-- We reach target accuracy after finitely many steps. -/
theorem corrects : Corrects fixup := by
  apply Classical.epsilon_spec (p := Corrects)
  by_contra fail
  have below {d v} (hv : Step d v) : d ≤ 100*theta := by
    by_contra! h
    exact fail ⟨v, hv.toSupported, hv.band.widen (min_le_left ..),
      View.Low.sub_symm (hv.error.grow (by price only [h]))⟩
  let d₀ := 0.40*a
  have hd₀ : 0 < d₀ := mul_pos (by norm_num) a_pos
  have iter (n : ℕ) : ∃ v : ℋ TenF, Step (1.5^n*d₀) v := by
    induction n with
    | zero => rw [pow_zero, one_mul]; exact ⟨0, step_initial⟩
    | succ n ih =>
      obtain ⟨v, hv⟩ := ih
      have lo := le_mul_of_one_le_left hd₀.le (one_le_pow₀ (show (1 : ℝ) ≤ 1.5 by norm_num)
        (n := n))
      obtain ⟨t, ht, hn⟩ := soften_top (hd₀.trans_le lo)
      obtain ⟨j, hj, _⟩ := soften (hd₀.trans_le lo) aim_band aim_per
      rw [pow_succ', mul_assoc]
      exact (Surface.mk lo (below hv) ht hn hj).advance hv

  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (100*theta/d₀) (show (1 : ℝ) < 1.5 by norm_num)
  obtain ⟨v, hv⟩ := iter n
  exact ((div_lt_iff₀ hd₀).mp hn).not_ge (below hv)

/-! ## Toroidal globalisation

Recall `globalize` (Seed): taper to a wide-cone constant, then
periodize. We do this separately on the two fields (regular
template, actual nominal premetric). It is only locally, on the
working zone, that their agreement will matter.
-/

open scoped Real

omit [Ladder] [Given] in
private lemma sqδ : Ev (0 < rimDelta^2) := .all (sq_pos_of_pos rimDelta_pos)

private lemma fringe_off : Ev (∀ x ∉ D₇, fringe =ᶠ[𝓝 x] 0) := by
  have hpos : 0 < 4 / geomConst := by have := geom_pos; positivity
  have ht : Ev (rimDelta < 4 / geomConst) := rimDeltaJump.cv (gt_mem_nhds hpos)
  evt [sqδ, lv68.props, ht, rimDeltaJump.pos] with hp hw ht hd
  intro x hx
  apply fog_eventually_zero hp
  intro y hy
  by_contra! h
  apply hx
  apply interior_subset
  apply hw.margin 76 (by norm_num [levels]) (by norm_num) y hy
  rw [Metric.mem_closedBall]
  apply h.le.trans
  price only [ht, hd, geom_pos]

variable {g : ℋ TenF}

private lemma taper_off (g : ℋ TenF) :
    Ev (∀ x ∉ D₇, taper g =ᶠ[𝓝 x] (fun _ => wide g)) := by
  evt [fringe_off] with h
  intro x hx
  filter_upwards [h x hx] with y hy
  simp only [taper, hy, Pi.zero_apply, zero_smul, add_zero]

private lemma collar (g : ℋ TenF) :
    Ev (∀ x, ‖X.tail x‖ ∈ Icc (π - 0.1) (π + 0.1) → taper g x = wide g) := by
  evt [taper_off g] with h
  intro x hx
  exact (h x (fun hm => (lt_of_le_of_lt ((norm_le_len _).trans hm.1)
    (by price only [Real.two_le_pi])).not_ge hx.1)).eq_of_nhds

lemma globalize_germ (g : ℋ TenF) :
    Ev (∀ x ∈ work 68, globalize g =ᶠ[𝓝 x] g) := by
  evt [sqδ, collar g] with hp h
  intro x hx
  refine (comp_foldX_near h x).trans ?_
  rw [foldX_of_lt (((norm_le_len _).trans hx.1).trans_lt (by
    price only [Real.two_le_pi]))]
  filter_upwards [fog_eventually_one hp hx (x := x) (by simpa using hp.le)] with y hy
  simp [taper, fringe, hy]

lemma globalize_per (hp : Ev (Periodic g Δ)) : Ev (PerX Δ (globalize g)) := by
  evt [sqδ, lv68.D.echo, hp] with hd he hp
  have hf : Periodic fringe Δ := fog_periodic hd (fun x => Iff.of_eq (he x))
  apply perX_fold
  intro x
  change taper g _ = taper g _
  simp only [taper, hf x, hp x]

omit [Ladder] [Given] in
lemma wide_ok (h : Firm D₇ g) : Wide g (wide g) := by
  obtain ⟨C, hC⟩ := h.uniform
  obtain ⟨C', b, hb, he⟩ := shelf_cushion C
  apply Classical.epsilon_spec (p := Wide g)
  refine ⟨b, C', hb, ?_⟩
  evt [h.temporal, hC] with ht hs
  exact fun x hx => he _ ⟨ht _ hx, hs _ hx⟩

lemma globalize_firm (h : Firm D₇ g) : Firm univ (globalize g) := by
  obtain ⟨C, hb, hc⟩ := wide_ok h
  have hs : Ev (∀ x, taper g x ∈ temporalShelf C) := by
    evt [hc, taper_off g, sqδ] with hc he hd
    intro x
    by_cases hx : x ∈ D₇
    · exact hc x hx (fringe x) ⟨fog_nonneg hd _ _, fog_le_one hd _ _⟩
    · rw [(he x hx).eq_of_nhds]; exact hb
  intro z _
  have hz : Ev (globalize g z ∈ temporalShelf C) := hs.mono fun h => h _
  obtain ⟨t, ht, hcv⟩ := exists_cv_mem (shelf_compact C) hz
  exact ⟨_, ht.1, hcv⟩

lemma globalize_sym {s r : ℋ ℝ} {k : ℕ∞}
    (hs : K.g.Dom (1 : ℋ ℝ) s) (hr : K.g.Dom (1 : ℋ ℝ) r)
    (h : ∀ z : ℋ (X 4), Ev (z ∈ D₇) → K.g.Sym k g z (fun _ => r) s)
    (z : ℋ (X 4)) :
    K.g.Sym k (globalize g) z (fun _ => r) s := by
  let y : ℋ (X 4) := foldX z
  have hb : K.g.Sym k (fun _ => wide g) y (fun _ => r) s :=
    .const (by dominance only [hs])
  have ht : K.g.Sym k (taper g) y (fun _ => r) s := by
    by_cases hy : Ev (y ∈ D₇)
    · have hf : K.g.Sym k fringe y (fun _ => r) 1 :=
        ((fog_sym K.g sqδ (work 68) y).lower le_top).cost fun _ => by
          dominance only [rimDeltaJump.mag, hr]
      exact hb.add (by simpa only [one_mul] using hf.smul ((h y hy).sub hb))
    · exact hb.congr (((taper_off g).and (Ev.not_iff.mpr hy)).mono fun h => h.1 _ h.2)
  constructor
  · intro n hn
    evt [collar g, ht.uc n hn] with hc ht
    exact cat_comp_foldX hc ht
  · intro w hw hm
    exact (ht.bound w hw hm).congr
      ((collar g).mono fun hc => (pds_comp_foldX hc w z).symm)

lemma globalize_band (h : (V D₇).Band n (2*p) c g) (hc : 0 ≤ c) :
    (View.all K _).Band n (2*p) c (globalize g) := fun m =>
  View.low_all.mpr <| globalize_sym (by dominance only [hc]) .refl (View.low_of.mp (h m))

/-! ## Narrowing -/

-- Apply our common final smoothing `narrow` to either of the two fields.

section
variable (h : (View.all K _).Cap (2*p) g)
omit [Ladder] [Given]
include h

lemma cm_narrow (z : ℋ (X 4)) : Ev (CAt ⊤ (narrow g) z) :=
  narrow_smooth fun y _ => (h.uc y trivial).continuous

lemma cap_modt (w : List (Fin 4)) (y : ℋ (X 4)) :
    Ev (CAt (w.length + 1) g y) ∧ ∀ i, K.Modt (pds (i::w) g y) := by
  obtain ⟨b, h⟩ := h
  exact ⟨by simpa using h.uc y trivial (w.length + 1) le_top,
    fun i => ⟨_, (h.jet _).all_val y⟩⟩

lemma narrows : Ev (∀ z, Narrows (tensor g z) (tensor (narrow g) z)) := by
  refine Ev.forall_iff.mpr fun z => (narrow_pos ?_).mono fun h => .of_pd h
  intro y _
  simpa using! cap_modt h [] y

lemma change_narrow : (View.all K _).Null (narrow g - g) := by
  intro n b
  refine .intro ?_ fun w _ => View.bd_all.mpr fun z => ?_
  · intro z _ n _
    exact ((cm_narrow h z).and (h.uc z trivial n le_top)).mono fun p => (p.1.lower le_top).sub p.2
  · apply (narrow_negl (x := z) w (fun y _ => cap_modt h w y) b).congr
    evt [cm_narrow h z, h.uc z trivial w.length le_top] with hn hg
    exact (pds_sub w (hn.lower le_top) hg).symm

lemma narrow_smooth_total (hf : Firm univ g) (hp : Ev (PerX Δ g)) :
    Smooth (narrow g) := by
  have hg : Firm univ (narrow g) :=
    hf.near (((change_narrow h).bd (-1)).restrict View.of_sub_all) (by norm_num)
  obtain ⟨c, hc⟩ := hg.uniform
  refine ⟨Ev.forall_iff.mpr fun z => (cm_narrow h z).mono fun hz _ => hz,
    hp.mono fun h => ⟨?_, narrow_periodic h.time⟩, hg.temporal.mono (fun h x => h x trivial),
    c, hc.mono fun h x => h x trivial⟩
  intro x k
  exact narrow_periodic (fun y => h.space y k) x

end

/-! ## From raw to final

First on D₇ add the correction, giving the adjusted pair `innerT`, `innerG`.
Then globalize as above and narrow to give the final pair `template`, `gStar`.
This gives global regularity, regime and band estimates on each field.
In D₆ we can work with this pair instead of the adjusted pair since they
only differ negligibly.
-/

abbrev D₆ : ℋ Zone := work 60
abbrev W₆ : ℋ Zone := wedge 60
abbrev V₆ := V D₆

omit [Ladder] [Given] in
lemma subD₆ : Ev (D₆ ⊆ D₇) := ev_mono_work (.all (by norm_num))

abbrev adjusted [Cur] (f : TenF) := f + fixup
abbrev innerG : ℋ TenF := adjusted preg
abbrev innerT : ℋ TenF := adjusted pretop

structure Final (f g : ℋ TenF) (n : ℕ) (c : ℝ) : Prop where
  raw_per : Ev (PerX Δ (globalize (adjusted f)))
  smooth : Smooth g
  band : (View.all K _).Band n (2*p) c g
  world : (View.all K _).Null (g - globalize (adjusted f))
  narrows : Ev (∀ z, Narrows (tensor (globalize (adjusted f)) z) (tensor g z))

lemma finalized {f : ℋ TenF} (hc : 0 ≤ c) (hp : Ev (Periodic f Δ))
    (hf : Firm D₇ (adjusted f)) (hb : (V D₇).Band n (2*p) c (adjusted f)) :
    Final f (narrow (globalize (adjusted f))) n c :=
  let hw := globalize_band hb hc
  let he := change_narrow hw.cap
  let hp := globalize_per (hp.and corrects.per |>.mono fun p => p.1.add p.2)
  ⟨hp, narrow_smooth_total hw.cap (globalize_firm hf) hp,
    hw.of_null he.symm, he, narrows hw.cap⟩

lemma adjust_low (f : ℋ TenF) :
    (V D₇).Low (through+8) (-0.32*a) (adjusted f - f) := by
  simpa [adjusted] using corrects.band.low

lemma innerG_close : (V D₇).Bd (-0.32*a) (innerG - statG) :=
  bd_trans (adjust_low _).bd (Env.raw.close.weaken (View.of_sub subD₇) (by price only))

lemma innerG_firm : Firm D₇ innerG :=
  (Aligned.of_bd innerG_close (by price only)).firm tubeD

lemma innerG_band : (V D₇).Band fine (2*p) scuff innerG :=
  (G_band.restrict (View.of_sub subD₇)).add
    (corrects.band.mono (by price only) le_rfl (by price only))

lemma innerT_mild : Mild D₇ innerT :=
  (pretop_mild.mono subD₇).near ((adjust_low _).lower (by price only)) (by price only)

lemma innerT_band : (V D₇).Band (through+8) (2*p) 0 innerT :=
  ((top_profile.band.lower (by price only)).restrict (View.of_sub subD₇)).add
    (corrects.band.grow (by price only))

lemma finalG : Final preg gStar fine scuff :=
  finalized (by price only) Env.raw.per_g innerG_firm innerG_band

lemma finalT : Final pretop template (through+8) 0 :=
  finalized le_rfl Env.raw.per_t (innerT_mild.aligned.firm tubeD) innerT_band

lemma Final.null (h : Final f g n c) : V₆.Null (g - adjusted f) := by
  have sub : Ev (D₆ ⊆ work 68) := ev_mono_work (.all (by norm_num))
  refine (h.world.restrict View.of_sub_all).trans (null_germs fun z hz => ?_)
  evt [sub, hz, globalize_germ (adjusted f)] with hs hz he
  exact he z (hs hz)

lemma top_mild : Mild D₆ template :=
  (innerT_mild.mono subD₆).near (finalT.null _ (-1)) (by norm_num)

lemma star_close : V₆.Bd (-0.31*a) (gStar - statG) :=
  (bd_trans (finalG.null.bd _) (innerG_close.restrict (View.of_sub subD₆))).mono
    (by price only)

lemma star_aligned : Aligned D₆ gStar :=
  .of_bd star_close (by price only)

lemma star_firm : Firm D₆ gStar := star_aligned.firm tubeD

lemma star_profile : Profile D₆ reserve (2*p) scuff gStar where
  zone := lv60.D
  firm := star_firm
  ok := by price only
  band := (finalG.band.restrict View.of_sub_all).lower reserve_lt

lemma top_profile₆ : Profile D₆ through (2*p) 0 template where
  zone := lv60.D
  firm := top_mild.aligned.firm tubeD
  ok := le_rfl
  band := (finalT.band.restrict View.of_sub_all).lower (by price only)

lemma world_null : (View.all K _).Null (gStar - gRaw) := finalG.world

lemma raw_aligned : Aligned D₆ gRaw :=
  .of_bd (bd_trans (world_null.symm.restrict View.of_sub_all |>.bd _) star_close) (by price only)

lemma fringe_w : Ev (W₆ ⊆ wedge 68) := lv60.mono lv68 (.all (by norm_num))

lemma globalize_w (f : ℋ TenF) :
    Ev (EqOn (globalize (adjusted f)) f (wedge 68)) := by
  evt [globalize_germ (adjusted f), lv68.sub, lv68.mono lv76 (.all (by norm_num)),
    corrects.zero] with he hs hm hz
  intro x hx
  rw [(he _ (hs hx)).eq_of_nhds]
  simp [adjusted, hz (hm hx)]

lemma raw_w : Ev (EqOn gRaw preg (wedge 68)) := globalize_w preg

lemma Final.w_narrow (h : Final f g n c) :
    Ev (∀ x ∈ wedge 68, Narrows (tensor f x) (tensor g x)) := by
  evt [h.narrows, globalize_w f] with hn he
  intro x hx
  simpa only [tensor, he hx] using hn x

/-! ## Through each smaller level

All three fields satisfy the same outflow and guards thanks to narrowing.
The template is ready for either type of linear solve.
-/

variable {r : ℋ ℝ}

def Sublevel (r : ℋ ℝ) : Prop := Ev (r ∈ Icc 0.1 60)

omit [Epoch] [Ladder] [Given] in
lemma sub60 : Sublevel 60 := .all (by norm_num)

namespace Sublevel

variable (hr : Sublevel r)
include hr

omit [Epoch] [Ladder] [Given] in
lemma level : Level r := level_of hr (by norm_num)

omit [Epoch] [Ladder] [Given] in
lemma within : Ev (r ∈ Icc 0.1 80) :=
  Ev.mono hr fun h => ⟨h.1, h.2.trans (by norm_num)⟩

omit [Ladder] [Given] in
lemma work_sub : Ev (work r ⊆ D₆) := ev_mono_work (Ev.mono hr fun h => h.2)

lemma wedge_sub : Ev (wedge r ⊆ W₆) :=
  hr.level.mono lv60 (Ev.mono hr fun h => h.2)

private lemma safe_of (ha : Aligned D₆ g)
    (hn : Ev (∀ x ∈ wedge 68, Narrows (tensor f x) (tensor g x)))
    (hg : Ev (Guarded f r)) : Ev (Safe g r) :=
  Aligned.safe (View.Bd.restrict ha (View.of_sub hr.work_sub)) hr.level hg
    (by
      evt [hn, hr.wedge_sub, fringe_w] with hn hs hf
      exact fun _ hx => hn _ (hf (hs hx)))

lemma safe : Ev (Safe gStar r ∧ Safe template r ∧ Safe gRaw r) := by
  have hg := (Env.raw.guard.and hr.within).mono fun p => p.1 _ p.2
  refine (hr.safe_of star_aligned finalG.w_narrow (hg.mono fun h => h.2)).and
    ((hr.safe_of top_mild.aligned finalT.w_narrow (hg.mono fun h => h.1)).and ?_)
  exact hr.safe_of raw_aligned (raw_w.mono fun h x hx => by simp only [tensor, h hx]; exact .refl _)
    (hg.mono fun h => h.2)

lemma chamber (lo : 10 ≤ n) (hi : n ≤ through) :
    Chamber r n (2*p) template := by
  have hm := top_mild.mono hr.work_sub
  obtain ⟨hd, hw⟩ := scenes hr.level hm
    (finalT.smooth.smooth.mono fun h x _ => h x trivial) (hr.safe.mono fun h => h.2.1)
  exact ⟨hr.level, hd, hw, (finalT.band.lower (by price only [hi])).restrict View.of_sub_all,
    lo, hi⟩

end Sublevel

/-! ## Comparison, especially on sub-cavities -/

/-- In such subregions (which need not allow their own interpolation),
both fields agree to all orders in powers. -/
structure Overlap (D : ℋ Zone) : Prop where
  sub : (V D).Sub V₆
  raw : ∀ z : ℋ (X 4), Ev (z ∈ D) → Ev (preg =ᶠ[𝓝 z] pretop)

lemma Sublevel.overlap (hr : Sublevel r) : Overlap (CavityZone r) :=
  ⟨cav_view.trans (View.of_sub hr.work_sub), raw_pair hr.within⟩

namespace Overlap

variable (h : Overlap D)
include h

omit [Ladder] [Given] in
lemma inner (z : ℋ (X 4)) (hz : Ev (z ∈ D)) :
    Ev (innerG =ᶠ[𝓝 z] innerT) :=
  (h.raw z hz).mono fun he => he.add .rfl

lemma agree : (V D).Null (template - gStar) :=
  (finalT.null.restrict h.sub).trans
    (((finalG.null.restrict h.sub).trans (null_germs h.inner)).symm)

lemma expr {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b : Inp ℝ → E} (hb : Pay 0 0 b) :
    (V D).Null ((fun z => b (bg.input gStar z)) - fun z => b (bg.input template z)) := by
  have hs := star_profile.null hb finalG.null.symm (null_refl bg.data)
  have ht := top_profile₆.null hb finalT.null.symm (null_refl bg.data)
  refine (hs.symm.restrict h.sub).trans
    ((null_germs ?_).trans (ht.restrict h.sub))
  intro z hz
  evt [h.inner z hz] with he
  exact (input_germ he .rfl).mono fun _ h => congrArg _ h

end Overlap

lemma inner_close_aux {r : ℋ ℝ} (hr : Ev (r ∈ Icc 0.1 80)) (hr' : Ev (r ≤ 76)) :
    (V (CavityZone r)).Low (root/4) (-0.31*a) (innerG - statG) := by
  have hs : (V (CavityZone r)).Sub (V D₇) := cav_view.trans (View.of_sub (ev_mono_work hr'))
  refine View.Low.sub_trans
    ((adjust_low _).weaken hs (by price only) (by price only))
    (View.Low.sub_trans ((null_germs (raw_pair hr)) _ _) ?_)
  exact (Env.raw.cavity_low r hr).grow (by price only)

lemma Sublevel.cavity_close (hr : Sublevel r) :
    (V (CavityZone r)).Low (root/4) (-0.31*a) (gStar - statG) :=
  View.Low.sub_trans (finalG.null.restrict hr.overlap.sub _ _)
    (inner_close_aux hr.within (Ev.mono hr fun h => h.2.trans (by norm_num)))

lemma innerW : (V W₇).Null (innerG - preg) := by
  simpa only [innerG, adjusted, add_sub_cancel_left] using corrects.w_null

lemma inner_low : (V W₇).Low (root/6) (-300*theta) (innerG - gU) :=
  View.Low.sub_trans (innerW _ _) (G_low.restrict (View.of_sub subW₇))

lemma starW : (V W₆).Null (gStar - preg) :=
  (finalG.null.restrict (View.of_sub lv60.sub)).trans (innerW.restrict (View.of_sub midW))

lemma star_low : (V W₆).Low (root/6) (-300*theta) (gStar - gU) :=
  View.Low.sub_trans (finalG.null.restrict (View.of_sub lv60.sub) _ _)
    (inner_low.restrict (View.of_sub midW))

/-! To see the global stronger low-order bound on the nominal,
work before globalisation, splitting into W₇ and the cavity. -/

omit [Ladder] [Given] in
private lemma light_near (hz : Ev (z ∈ D))
    (hf : K.g.Sym (root/7 : ℕ) f z (fun _ => H.val ^ (4 : ℝ)) 1)
    (hd : (V D).Low (root/7) 0 (g - f)) :
    K.g.Sym (root/7 : ℕ) g z (fun _ => H.val ^ (4 : ℝ)) 1 := by
  have hh : K.g.Sym (root/7 : ℕ) (g-f) z (fun _ => 1) 1 := by
    simpa using View.low_of.mp hd z hz
  simpa using! (hh.cost (by intro; dominance only)).add hf

lemma inner_light (hz : Ev (z ∈ D₇)) :
    K.g.Sym (root/7 : ℕ) innerG z (fun _ => H.val ^ (4 : ℝ)) 1 := by
  by_cases hw : Ev (z ∈ W₇)
  · refine light_near hw ?_ (inner_low.mono (by price only) (by price only))
    simpa using! (Given.book.raw.u.low z).lower (by unfold kHost; exact_mod_cast
      (show root/7 ≤ 30*root/100 by price only))
  · have hz' : Ev (z ∈ CavityZone 76) := hz.and (Ev.not_iff.mpr hw)
    refine light_near hz' ?_ ((inner_close_aux (.all (by norm_num)) (.all le_rfl)).mono
      (by price only) (by price only))
    exact ((stat_sym (hz.mono fun h => h.1)).lower (by exact_mod_cast near_high.2)).of_ordinary.cost
      (by intro; change K.g.Dom (1 : ℋ ℝ) _; dominance only)

lemma star_light (z : ℋ (X 4)) :
    K.g.Sym (root/7 : ℕ) gStar z (fun _ => H.val ^ (4 : ℝ)) 1 :=
  light_near (D := univ) (.all trivial)
    (globalize_sym .refl (by dominance only) (fun _ => inner_light) z)
    (finalG.world.restrict View.of_sub_all _ _)

/-! ## Exact links to clipping and the uncut solution -/

lemma w68 : Ev (EqOn gRaw gClip (wedge 68)) := by
  evt [raw_w, lv68.mono lv80 (.all (by norm_num)), Env.raw.wedge_eq] with he hs hc
  exact he.trans (hc.mono hs)

lemma wedge_clip : Ev (EqOn gRaw gClip W₆) :=
  (w68.and fringe_w).mono fun h _ hx => h.1 (h.2 hx)

lemma punct_clip : Ev (∀ x ∈ Wpunct 60, gRaw =ᶠ[𝓝 x] gClip) := by
  evt [w68, geom, lv60, lv68] with he hg hl hr
  intro x hx
  filter_upwards [mem_interior_iff_mem_nhds.mp (hg.strict hl hr (by norm_num) hx)] with y hy
    using he (Wpunct_subset _ hy)

lemma clips₆ : Ev (W₆ ⊆ W₈) := lv60.mono lv80 (.all (by norm_num))

lemma change : (V W₆).Null (gStar - gClip) :=
  starW.trans (clip_null.restrict (View.of_sub clips₆))

lemma clear_eq (hz : Ev (z ∈ W₆)) (h : Clear z) :
    Ev (gRaw =ᶠ[𝓝 z] gU ∧ gStar =ᶠ[𝓝 z] nice) := by
  change Ev (_ ∧ narrow gRaw =ᶠ[𝓝 z] narrow gU)
  apply h.local_eq hz
  intro y hy hh
  evt [hy, w68, hh.clip] with hy he hc
  exact (he (Wpunct_subset _ hy)).trans hc.eq_of_nhds

lemma uncut_exact :
    Ev (∀ z ∈ uncut, gRaw =ᶠ[𝓝 z] gU ∧ gStar =ᶠ[𝓝 z] nice) :=
  Ev.forall_imp.mpr fun _ hz =>
    clear_eq (hz.mono fun h => h.1) (clear_uncut hz)

lemma patch_exact : Ev (∀ z ∈ readPatch, gStar =ᶠ[𝓝 z] nice) :=
  (uncut_exact.and patch_uncut).mono fun h _ hz => (h.1 _ (h.2 hz)).2

/-- Thus we indeed have exactly the readings used to set the equations. -/
lemma freeze_eq : Ev ((station.law .inner).freeze gStar = active) :=
  (Env.fir.freeze_congr.and patch_exact).mono fun h => h.1 _ _ h.2

/-! ## Nominal equations -/

lemma c_eq : Ev ((station.law .inner).C gStar = bg.C gStar) := by
  evt [freeze_eq] with h
  change ((station.law .inner).freeze gStar).C _ = _
  rw [h]
  rfl

lemma f_null : V₆.Null ((station.law .inner).F gStar - bg.F gStar) := by
  apply (star_profile.F_null (null_refl _) (active_data.restrict (View.of_sub tubeD))).congr
  evt [freeze_eq] with h
  rw [Law.F, h]

/-- Residual after subtracting slots. -/
lemma slot_bg : V₆.Low through (-100*theta) (bg.F gStar - flare) := by
  apply low_split (W := W₆)
  · have h := (star_profile.restrict lv60.W lv60.sub).F_null starW.symm (null_refl bg.data)
    exact View.Low.sub_trans (h.symm _ _)
      (rem_w.weaken (View.of_sub clips₆) (by price only) (by price only))
  · have h := star_profile.F_null finalG.null.symm (null_refl bg.data)
    refine View.Low.sub_trans (h.symm.restrict cav_view _ _) ?_
    refine (corrects.error.restrict (cav_view.trans (View.of_sub subD₆))).germ fun z hz => ?_
    have h := sub60.overlap
    evt [h.raw z hz, h.inner z hz] with he hi
    filter_upwards [F_germ he (.rfl (f := bg.data)), F_germ hi (.rfl (f := bg.data))]
      with x he hi
    change bg.F innerT x - (bg.F pretop x - (bg.F preg x - flare x)) =
      bg.F innerG x - flare x
    rw [he, hi, sub_sub_cancel]

lemma slot_error :
    V₆.Low (root+140) (-100*theta) ((station.law .inner).F gStar - flare) :=
  (View.Low.sub_trans (f_null _ _) slot_bg).lower (by price only)

/-! ## On the uncut zone

The better residual there renews even without budgeting the slot
contribution, since we have exact agreement with the vacuum model.
-/

omit [Epoch] [Ladder] [Given] in
private lemma cf_local {s : Law} {f g : TenF} {x : X 4}
    (e : f =ᶠ[𝓝 x] g) (h : s.freeze f = s.freeze g) :
    s.C f x = s.C g x ∧ s.F f x = s.F g x := by
  change (s.freeze f).C f x = (s.freeze g).C g x ∧ _
  rw [Law.F, Law.F, h, C_as, C_as]
  exact ⟨congrArg _ (input_germ e .rfl).eq_of_nhds, (F_germ e .rfl).eq_of_nhds⟩

lemma vac_clear (hz : Ev (z ∈ W₆)) (h : Clear z) :
    K.Negl ((station.law .inner).C gStar z) ∧
      K.Negl ((station.law .inner).F gStar z) := by
  have hv := Given.book.nice.vacuum (inside₈ ((clips₆.and hz).mono fun p => p.1 p.2))
  have he := ((clear_eq hz h).and freeze_eq).mono fun p =>
    cf_local (s := station.law .inner) p.1.2.symm p.2.symm
  exact ⟨(hv.vec.bound [] (by simp)).congr (he.mono fun h => h.1),
    (hv.acc.bound [] (by simp)).congr (he.mono fun h => h.2)⟩

abbrev charge : ℋ VecF := bg.C gStar

lemma charge_band : V₆.Band reserve (2*p) fee charge :=
  star_profile.expr Budget.C

lemma vac_c : (V uncut).Null ((station.law .inner).C gStar) :=
  uncut_null
    (((charge_band.congr (c_eq.mono Eq.symm)).restrict (View.of_sub lv60.sub)).cap)
    (fun _ hz h => (vac_clear hz h).1)

lemma vac_f : (V uncut).Null ((station.law .inner).F gStar) :=
  uncut_null
    (((star_profile.cap pay_F).of_null f_null.symm).restrict (View.of_sub lv60.sub))
    (fun _ hz h => (vac_clear hz h).2)

lemma vac_local : (V uncut).Null
    ((⟨((station.law .inner).freeze gStar).a, 0, 0⟩ : Frozen).F gStar) := by
  have h : (V uncut).Null (bg.F gStar) := by
    have d := (f_null.symm.restrict (View.of_sub lv60.sub)).restrict (View.of_sub uncut_wedge)
    intro n c
    exact View.Low.of_sub (vac_f n c) (d n c)
  apply h.congr
  evt [freeze_eq] with he
  rw [he]
  rfl

/-! ## Constraint propagation

Order k below is well below both the fine derivative range and
the source normalization order. Thus (i) the total acceleration is
tiny, and (ii) the constraint is tiny on the wedge via comparison
with the uncut field there. Bianchi gives small forcing for
the constraint wave, needed only in the cavity. We can now
propagate at k, using the regular template operator for this last
piece, since it makes only negligible difference there.
-/

section

local notation "k" => (root / 8 + 4)

omit [Given] in
private lemma order_le : k + 2 ≤ reserve := by price only

lemma f_tiny : V₆.Low (k + 1) (-100*theta) (bg.F gStar) :=
  View.Low.of_sub
    (Given.clip.low_flare.weaken View.of_sub_all (by price only) (by price only))
    (slot_bg.lower (by price only))

private lemma nice_C_low : (V W₆).Low (kHost-5) c (bg.C nice) :=
  evap_low fun _ hz =>
    (Given.book.nice.vacuum (inside₈ ((clips₆.and hz).mono fun p => p.1 p.2))).vec

lemma charge_w : (V W₆).Low (k+2) (-90*theta) charge := by
  have hg := (star_profile.restrict lv60.W lv60.sub).lower order_le
  have hd : (V W₆).Low (k+2+2) (-300*theta) (nice - gStar) :=
    View.Low.sub_trans (nice_low.lower (by unfold kHost; price only))
      (View.Low.sub_symm (star_low.lower (by price only)))
  apply View.Low.of_sub (nice_C_low.lower (by unfold kHost; price only))
  exact View.Low.sub_symm ((hg.diff Budget.C hd (by price only)).grow (by price only))

open Fourth.Twin (single)

lemma charge_force :
    (V (CavityZone 60)).Low k (-90*theta) (single (consOp template) charge) := by
  have hb := (star_profile.lower (by price only [order_le])).forcing lv60 f_tiny
  have he : (V (CavityZone 60)).Null (consOp gStar - consOp template) :=
    sub60.overlap.expr pay_cCoeff
  exact View.Low.of_sub (hb.grow (by price only))
    (change_op (v := V (CavityZone 60)) he (charge_band.cap.restrict cav_view) _ _)

lemma charge_low : V₆.Low (root/8+1) (-90*theta) charge := by
  have hc := sub60.chamber (n := k) (by price only)
    (by price only)
  have hs := star_firm.C_smooth tubeD
    (finalG.smooth.smooth.mono fun h x _ => h x trivial)
  have ha := charge_band.low.lower ((Nat.le_add_right k 2).trans order_le)
  exact ((hc.solve_c cv_const le_rfl).propagate hs ha charge_w charge_force).lower
    (by price only)

omit [Epoch] [Ladder] [Given] in
private lemma ein_drop (s : Frozen) (g : TenF) :
    (⟨s.a, 0, 0⟩ : Frozen).ein g = s.ein g := rfl

lemma ein_low :
    V₆.Low (root/8) (-80*theta) (((station.law .inner).freeze gStar).ein gStar) := by
  have hf := f_tiny.mono (show root/8 ≤ k+1 by price only)
    (show -100*theta ≤ -90*theta by price only)
  have h := (star_profile.lower (by price only [order_le])).ein hf charge_low
  apply (h.grow (by price only)).congr
  evt [freeze_eq] with he
  rw [he]
  exact ein_drop _ _

end

/-- Collecting the nominal estimates. -/
theorem estimates : Nominal where
  actual := finalG.smooth
  regular := finalT.smooth
  raw_periodic := finalG.raw_per
  narrow := .all rfl
  change := world_null.symm
  safe := Ev.forall_imp.mpr fun _ hr => Sublevel.safe hr
  template_band := finalT.band.lower (by price only)
  band := finalG.band
  low := star_light
  cavity_null _ hr := (Sublevel.overlap hr).agree
  cavity_close _ hr := Sublevel.cavity_close hr
  close := star_close
  uncut_exact := uncut_exact
  patch_exact := patch_exact
  wedge_low := star_low.mono (by price only) (by price only)
  vacc := vac_c
  vacf := vac_f
  c := (charge_low.mono (by price only) (by price only)).congr (c_eq.mono Eq.symm)
  f := View.Low.of_sub (f_tiny.mono (by price only) (by price only)) (f_null _ _)
  ein := ein_low

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Cavity
