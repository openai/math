module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.Lab.Catch.ThirdLensSight
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzFrames
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Hamilton
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcBootstrap
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Mat.PosDef
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzSlice

/-!
# Capture: from launch to the final short interval

The approximate ray differs at launch (after matching frequency)
by a tiny but not too tiny angle. We split at a time near the bend up
to which the approximate ray and the host solution differ by very
little, without needing detailed localization in U: the first
separation must itself be near the bend.

At this split the *screen component* of their displacement relative
to the planned shot already has size comparable with the incoming
angular deviation. Here we use nonconjugacy, not just Lipschitz
dependence.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.Lab.Catch

set_option autoImplicit false

@[expose] public section
noncomputable section

open Extensions
open scoped Dominance EvRW Price VDom

open scoped Accelerate
open Ep _root_.Filter Ribbon Gauge

-- Work in one fixed configuration for uniformity.

set_option linter.unusedSectionVars false

variable [Epoch] [Ladder] [Lab] [Ready]

/-- Approximate ray including time interval. -/
class Chase where
  start : ℋ ℝ
  finish : ℋ ℝ
  z : ℋ (ℝ → Pose)

export Chase (start finish z)
variable [Chase]

def On (t : ℋ ℝ) := Ev (t ∈ Set.Icc start finish)
def err [Cur] := (z start).2 - design.z.2
def b [Cur] := ‖err‖
def dz [Cur] := deriv z
def hereX [Cur] (t) := Ray.event t (z t)
def dx [Cur] (t) := Ray.event 1 (dz t)
def η [Cur] (t) := hereX t - track t

class Fair : Prop where
  start_err : start - design.start ≲ hue
  place_err : (z start).1 - design.z.1 ≲ hue
  norm : Ev ((z start).2 ⬝ᵥ (z start).2 = design.z.2 ⬝ᵥ design.z.2)
  small : tiny b
  large : ℓ ^ (0.90 : ℝ) ≲ b
  last : Close finish
  le : Ev (start ≤ finish)
  diff {t : ℋ ℝ} : On t → Ev (DifferentiableAt ℝ z t)
  residual {t : ℋ ℝ} : On t → Light realG t (z t) → dz t - Ray.rhs realG 0 t (z t) ≲ ℓ ^ 9

variable [Fair] {s t : ℋ ℝ}

lemma bpos : Ev (0 < b) := by
  have n : Ev (b ≠ 0) := by pay [Fair.large]
  evt [n]; exact (norm_nonneg err).lt_of_ne n.symm

lemma On.deriv (h : On t) : Ev (HasDerivAt z (dz t) t) :=
  (Fair.diff h).mono fun d => d.hasDerivAt

lemma On.event (h : On t) : Ev (HasDerivAt hereX (dx t) t) :=
  h.deriv.mono fun d => (hasDerivAt_id t).xcons d.fst

lemma On.sub (h : On t) (d : Ev (s ∈ Set.uIcc start t)) : On s := by
  unfold On at *
  evt [h, d]; rw [Set.uIcc_of_le h.1] at d
  exact ⟨d.1, d.2.trans h.2⟩

lemma start_gap : z start - design.z ≲ b :=
  (Fair.place_err.trans (by pay [Fair.large])).prodMk
    (show err ≲ b by unfold b; dominance)

lemma start_sound : SoundPose (z start) :=
  pose0_sound.close (by dominance only [start_gap, Fair.small])

lemma total : ordinary.Dom (finish - start) 1 := by
  have f := Fair.last
  unfold Close at f
  refine Dom.via (by dominance only [f]) (span_in.via ?_)
  pay [Fair.start_err.switch]

lemma On.span (h : On t) : ordinary.Dom (t - start) 1 := by
  unfold On at h
  exact total.mono_left (h.mono fun d => by price [d.1, d.2])

section
variable [Cur]
def src (t : ℝ) : Query := (start, t, z start)
def refq (t : ℝ) : Query := (design.start, t, design.z)
def fly (g : Field) (q : Query) := Ray.flow g 0 q.1 q.2.1 q.2.2
/-- Incoming flight in host metric, from the chase's actual start. -/
def free (t) := fly host (src t)
end

lemma src_err : src t - refq t ≲ b :=
  (Fair.start_err.trans (by pay [Fair.large])).prodMk
    ((show t - t ≲ b by simp only [sub_self]; dominance).prodMk start_gap)

lemma On.short (h : On t) : Short (src t) := ⟨h.span, start_sound⟩
lemma On.planned (h : On t) : Short (refq t) :=
  h.short.close (by dominance only [src_err (t := t) |>.switch, Fair.small])
lemma On.free (h : On t) : K.g.Mates b (free t) (line t) :=
  (host_clear.vary h.planned Fair.small src_err).fst

lemma free_solution (t : ℋ ℝ) : Ev (Ray.Flows host 0 start t (z start)) :=
  host_clear.flows _ _ start_sound

lemma ref_shift {r : ℋ ℝ} (d : s - t ≲ r) : refq s - refq t ≲ r := by
  change (design.start - design.start, s - t, design.z - design.z) ≲ _
  simp only [sub_self]
  exact Dom.prodMk .zero (d.prodMk .zero)

/-- Through any time not close to bend time, if z is close to free,
the actual field matches the host near z. -/
lemma On.germ (h : On t) (far : ¬ Close t) (d : tiny (z t - Catch.free t)) :
    Halo (hereX t) ∧ Ev (realG =ᶠ[nhds (hereX t)] host) := by
  have pulse := Fair.last
  have le : Ev (t ≤ design.t) := by
    by_contra g
    have e : t - design.t ≲ finish - design.t := Dom.of_le (by
      unfold On at h; evt [h, Ev.not_iff.mpr g] with h g; price [h.2])
    apply far; unfold Close at *; dominance only [e, pulse]
  let a : ℋ ℝ := max t design.start
  have ae : a - t ≲ hue := by
    refine Fair.start_err.mono_left ?_
    unfold On at h; evt [h]; unfold a; price [h.1]
  have stage : Ev (design.Stage a 0) := by
    evt [le, leg_ok] with le l
    have u : a ≤ design.t := max_le le l.lt₁.le
    exact ⟨⟨le_max_right .., u.trans l.lt₂.le⟩, by simp, fun _ => rfl,
      fun g => (not_lt.mpr u g).elim⟩
  -- Match host to design at clamped input.
  have comp : tiny (z t - fly model (refq a)) := by
    have ca := ref_shift ae
    have sh : Short (refq a) := h.planned.close (by pay [ca])
    have m : K.g.Mates shutter (line t) (fly model (refq a)) :=
      (match_shot sh (ca.switch.trans (by pay []))).fst
    vdom [d, h.free.diff, Fair.small, m.diff, shutter_small]
  have halo : Halo (hereX t) := by
    refine ⟨_, _, stage, ?_⟩
    obtain ⟨_, reg⟩ := Ready.model_regular
    have e : Ev (design.pose model a 0 = fly model (refq a)) := by
      evt [leg_ok, reg] with l g; exact l.live.pose_pre g _
    evrw [e]
    have j : z t - fly model (refq a) ≲ ‖z t - fly model (refq a)‖ + hue := by pay []
    have m := dom_event (ae.switch.trans (by pay [])) j
    unfold hereX
    pay [m, comp]
  refine ⟨halo, ?_⟩
  by_contra ne; exact far (cap_time ((Ready.env halo).same ne).1)

lemma lit {t : ℋ ℝ} (a : Halo (hereX t)) (p : SoundPose (z t)) : Light realG t (z t) :=
  ⟨p, a.adm, by
    evt [(Ready.env a).temporal, p.ne] with f n
    exact Ray.good_null.mpr ⟨f, n⟩⟩

lemma fly_sym {q : ℋ Query} (h : Short q) :
    K.g.Sym 2 (fly host) q (fun _ => 1) 1 :=
  (host_clear.sym h).fst

lemma fly_D : ∀ {g : Field} {s t : ℝ} {z}, Ray.Flows g 0 s t z →
    ∀ ds dt v, fderiv ℝ (fly g) (s, t, z) (ds, dt, v) = dt • Ray.rhs g 0 t (fly g (s, t, z)) +
      fderiv ℝ (Ray.flow g 0 s t) z (v - ds • Ray.rhs g 0 s z) :=
  fun f => f.fderiv_all

/-- Back-and-forth in host geometry: measure separation on the common slice t. -/
lemma rewinding (h : On s) (far : ¬ Close s) (d : tiny (z s - free s)) (g : On t) :
    ∃ v : ℋ Pose, Ev (HasDerivAt (fun u => fly host (u, t, z u)) v s) ∧ v ≲ ℓ ^ 9 := by
  obtain ⟨a, e⟩ := h.germ far d
  have p := (host_clear.sound h.short).close d
  have l := lit a p
  have q : Short (s, t, z s) := ⟨g.span.via h.span.switch, p⟩
  refine ⟨fderiv ℝ (fly host) (s, t, z s) (0, 0, dz s - Ray.rhs realG 0 s (z s)), ?_, ?_⟩
  · evt [host_clear.flows s t p, l.ok, h.deriv, e, (fly_sym q).uc.diff (by decide)]
      with f o k E y
    have eq : Ray.rhs realG 0 s (z s) = Ray.rhs host 0 s (z s) := by
      unfold hereX at E
      rw [o.rhs_eq, f.start.rhs_eq, E.eq_of_nhds, E.fderiv_eq]
    have j := y.along_path ((hasDerivAt_id s).prodMk ((hasDerivAt_const s t).prodMk k)) rfl
    refine j.congr_deriv ?_
    rw [fly_D f, fly_D f, eq]; simp
  · exact (((fly_sym q).D_one 1).val.eval
      (Dom.prodMk .zero (Dom.prodMk .zero (Fair.residual h l)))).trans (by dominance)

lemma first_cut {f g : ℋ (ℝ → ℝ)}
    (le : Ev (s ≤ t)) (p : Ev (f s < g s))
    (ct : ∀ u : ℋ ℝ, Ev (u ∈ Set.Icc s t) →
      Ev (ContinuousAt f u ∧ ContinuousAt g u)) :
    ∃ u : ℋ ℝ, Ev (u ∈ Set.Icc s t) ∧ Ev (∀ w ∈ Set.Icc s u, f w ≤ g w)
      ∧ (Ev (f u < g u) → Ev (u = t)) := by
  have c : Ev (∀ u ∈ Set.Icc s t, ContinuousAt f u ∧ ContinuousAt g u) := Ev.forall_imp.mpr ct
  have d : Ev (∃ u ∈ Set.Icc s t, (∀ w ∈ Set.Icc s u, f w ≤ g w) ∧ (f u < g u → u = t)) := by
    evt [le, p, c]
    rw [← Set.uIcc_of_le le] at c ⊢
    obtain ⟨u, m, h, e⟩ := stop_uIcc (b := t)
      (fun v b => (c v b).1.continuousWithinAt) (fun v b => (c v b).2.continuousWithinAt) p.le
    exact ⟨u, m, fun w r => h w (Set.Icc_subset_uIcc r), e⟩
  simpa only [Ev.exists_and, Ev.and_iff, Ev.imp_iff] using d

lemma split :
    ∃ t : ℋ ℝ, On t ∧ Close t ∧ z t - free t ≲ hue := by
  obtain ⟨t, m, ok, stop⟩ := first_cut (f := fun u => ‖z u - free u‖) (g := fun _ => hue)
    Fair.le (by
      evt []
      simpa [hue, free, fly, src, Ray.flow_self] using (Real.rpow_pos_of_pos ell_pos _))
    (by
      intro u d
      evt [(show On u from d).deriv, free_solution u] with p f
      exact ⟨(p.continuousAt.sub f.hasDerivAt.continuousAt).norm, continuousAt_const⟩)
  have h : On t := m
  have e (u : ℋ ℝ) (d : Ev (u ∈ Set.uIcc start t)) : z u - free u ≲ hue :=
    Dom.of_le (by
      evt [d, m, ok]; rw [Set.uIcc_of_le m.1] at d
      exact (ok u d).trans (le_abs_self _))
  refine ⟨t, h, ?_, e _ (.all Set.right_mem_uIcc)⟩
  refine Classical.byContradiction fun far => ?_
  have g : z t - free t ≲ ℓ ^ 9 := by
    refine ((dom_interval (f := fun u => fly host (u, t, z u)) (r := ℓ ^ 9)
      (s := start) (t := t) ?_).trans (by pay [h.span])).congr ?_
    · intro u du
      refine rewinding (h.sub du) ?_ (by pay [e u du]) h
      intro c
      apply far
      have r : t - design.t ≲ |u - design.t| + |finish - design.t| :=
        Dom.of_le (by
          evt [du, m]; rw [Set.uIcc_of_le m.1] at du; price [du.2, m.2])
      have f := Fair.last; unfold Close at *; dominance only [r, c, f]
    · evt []; rw [fly, Ray.flow_self]; rfl
  have d : Ev (‖z t - free t‖ < hue) := by pay [g]
  have f : Ev (t = finish) := stop d
  apply far; unfold Close; evrw [f]; exact Fair.last

/-! ## The sky response is visible in the screen -/

section
variable [Cur]
def angle := b⁻¹ • err
def response := (fderiv ℝ (Ray.flow model 0 design.start design.t) design.z (0, angle)).1
def image := X.cons 0 response
def coord := design.F.inv.mv image
end

lemma angle_mag : K.Mag 0 angle := by
  have d : Ev (‖angle‖ = 1) := by
    evt [bpos] with p
    rw [angle, norm_smul, Real.norm_of_nonneg (inv_pos.mpr p).le]
    exact inv_mul_cancel₀ p.ne'
  dominance

lemma angle_orth : tiny (design.z.2 ⬝ᵥ angle) := by
  have e : Ev (2 * (design.z.2 ⬝ᵥ angle) = -(err ⬝ᵥ angle)) := by
    evt [Fair.norm] with f
    simp only [angle, err, dotProduct_smul, dotProduct_sub, sub_dotProduct, smul_eq_mul, f]
    rw [dotProduct_comm design.z.2 (z start).2]
    ring
  have p : err ≲ b := by unfold b; dominance
  vdom! [e, p.dot (show angle ≲ 1 by dominance only [angle_mag]), Fair.small]

lemma image_orth : Ev ((model bend).bil image k = 0) := by
  evt [leg_ok] with l
  have c : (model bend).mv k =
      Ray.momentum model 0 design.t (design.before model) := by
    rw [k, l.velocity]; exact l.incoming.good.mv_velocity
  rw [Mat.bil_eq_dot, c, X.dot_tail]
  change 0 * _ + response ⬝ᵥ _ = _
  rw [zero_mul, zero_add, Ray.momentum, Ray.cov]
  simp only [X.tail_cons]
  rw [dotProduct_comm]
  have d := l.incoming.contact (0, angle)
  simp only [Ray.taut, dotProduct_zero] at d
  exact d

lemma image_eq : Ev (design.F.mv coord = image) :=
  leg_ok.mono fun l => Mat.mv_inv_mv l.det_pos.ne' _

lemma coord_last : Ev (coord 3 = 0) := by
  evt [leg_ok, image_eq, image_orth] with l e f
  have d : k = design.F.mv (axis (X 4) 0) := by
    symm; exact funext fun i => Mat.mv_axis_apply ..
  unfold bend at f
  rw [d, ← e, l.nullFrame.bil_mv, nullMink_bil] at f
  simpa using f

/-- The sky response, a purely spatial variation, has squared length for
the model metric equal to the sum of squares of its screen components.
Indeed in frame coordinates its final coordinate vanishes by transversality. -/
lemma response_sq : Ev ((model bend).bil image image = screen image ⬝ᵥ screen image) := by
  evt [leg_ok, image_eq, coord_last] with l e f
  conv_lhs => rw [← e, bend, l.nullFrame.bil_mv, nullMink_bil, f, mul_zero, zero_mul,
    zero_add, add_zero]
  rw [dotProduct, Fin.sum_univ_two]
  rfl

/-- Thus the screen detects the angular variation:
response nondegenerate by nonconjugacy; use slice coercivity. -/
lemma image_seen [Armed] : K.Lo 0 (screen image) := by
  have g : Gauge.Adm K.g (model bend) := model_like.snd.adm
  have v : Ev (‖response‖ ^ 2 ≤
      ‖(model bend).slice.inv‖ * (screen image ⬝ᵥ screen image)) := by
    evt [g.temporal, response_sq] with h e
    rw [← e, image, Mat.bil_slice]
    exact h.slice_posDef.norm_sq_le response
  have r : screen image ≲ ‖screen image‖ := by dominance
  have l : K.Lo 0 response := Armed.sky angle_mag angle_orth
  dominance +defeq only [l, v, r.dot r, g.slice_inv]

/-! ## Arrange final interval and zoom -/

class Split [Zoom] where
  cut : ℋ ℝ
  on : On cut
  gap : z cut - free cut ≲ hue
  near : cut - design.t ≲ δ ^ 8
  last : finish - design.t ≲ δ ^ 8
  small : b ≲ δ ^ 8

export Split (cut)

lemma arrange : ∃ _ : Zoom, Nonempty Split := by
  obtain ⟨t, d, c, e⟩ := split
  let p : ℋ ℝ := shutter + |t - design.t| + |finish - design.t| + |b|
  have f := Fair.last; unfold Close at c f
  let : Zoom := {
    δ := p ^ (0.125 : ℝ)
    pos := by unfold p; pay []
    slow := by unfold p; pay []
    small := by unfold p; pay [c, f, Fair.small]
  }
  refine ⟨inferInstance, ⟨t, d, e, ?_, ?_, ?_⟩⟩
  all_goals
    change _ ≲ (p ^ (0.125 : ℝ)) ^ 8
    unfold p
    pay []

variable [Zoom] [Split]

lemma hue_b : hue ≲ δ ^ 8 * b := by zoom [Fair.large]

lemma deviation : z cut - line cut ≲ b :=
  (Split.gap.trans (by pay [Fair.large])).via Split.on.free.diff

def scanner [Cur] := fderiv ℝ (shoot model) (refq design.t)
def impulse [Cur] : Query := (0, 0, 0, angle)

lemma decode_image : Ev ((scanner impulse).1.1 = response) := by
  evt [(model_clear.sym first_short).uc.diff (by decide), leg_ok] with d l
  have e : (scanner impulse).1 = fderiv ℝ (fly model) (refq design.t) impulse := by
    change _ = fderiv ℝ (fun q => (shoot model q).1)
      (design.start, design.t, design.z) _
    rw [fderiv.fst d]; rfl
  rw [e, refq, impulse, fly_D l.incoming]
  simp [response]

lemma impulse_err : src cut - refq cut - b • impulse ≲ hue := by
  have h : (start - design.start, (0 : ℝ), (z start).1 - design.z.1, (0 : X 3)) ≲ hue :=
    Fair.start_err.prodMk (Dom.prodMk .zero (Fair.place_err.prodMk .zero))
  apply h.congr
  evt [bpos] with p
  simp [src, refq, impulse, angle, smul_smul, mul_inv_cancel₀ p.ne', err, Prod.ext_iff]

/-- Free-ray displacement at cut matches design response.
Compare derivatives and integrate across the two launches. -/
lemma launch_probe :
    (free cut).1 - (line cut).1 - b • response ≲ δ ^ 8 * b := by
  have raw : shoot host (src cut) - shoot host (refq cut) -
      scanner (src cut - refq cut) ≲ δ ^ 8 * b := by
    refine dom_sub_linear src_err _ fun v d => ?_
    have ds := (d.trans Split.small).via (ref_shift Split.near)
    have short := first_short.close (show tiny (v - refq design.t) by zoom [ds])
    exact ⟨(host_clear.sym short).uc.diff (by decide),
      (host_clear.varyD first_short (by zoom []) ds).diff.via
        ((match_shotD first_short (by simp only [sub_self]; dominance)).diff.trans Zoom.slow)⟩
  have bound : scanner ≲ 1 := ((model_clear.sym first_short).D_one 1).val
  refine ((raw.add ((bound.eval impulse_err).trans (by zoom [hue_b]))).fst.fst).congr ?_
  evt [decode_image] with e
  rw [map_sub scanner (_ - _), map_smul, sub_add_sub_cancel]
  rw [← e]; rfl

lemma launch_image : η cut - b • image ≲ δ ^ 8 * b := by
  refine ((show (0 : ℋ ℝ) ≲ δ ^ 8 * b from Dom.zero).cons
    (launch_probe.add (Split.gap.trans hue_b).fst)).congr ?_
  evt []
  funext i; cases i using Fin.cases <;>
    simp [η, hereX, track, image, Ray.event]
  abel

lemma launch [Armed] : b ≲ ‖screen (η cut)‖ := by
  have d : screen (η cut) - b • screen image ≲ δ ^ 8 * b :=
    ((screen_bd.eval launch_image).trans (by dominance)).congr (by
      evt []; rw [map_sub, map_smul])
  zoom [d, image_seen]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.Lab.Catch
