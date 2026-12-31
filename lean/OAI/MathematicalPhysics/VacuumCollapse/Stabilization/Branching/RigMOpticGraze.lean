module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.RigMOpticStrong
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipalCalc
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching

open scoped Names

open_stabilization_methods

/-!
# Grazing: shallow points and enhancement

In an ordinary box, a direction is shallow if it almost
glances with each nearby optical label. At nominal points this
yields the extra conditions for the enhancement. We also
give the integrated estimate: along a suitable ray, if
the cost is negligible at shallow nominal points then it
has negligible total. We use a simple arctan charge along
each label, paying for any rapid label changes.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace Rig.Optic.Strong
open scoped Extensions.Matrix SmoothBranching.FilterAll SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Rig SmoothBranching.Rig.Optic

open SmoothBranching.Bichar Branching.Billing SmoothBranching.Billing SmoothBranching.Rig.Zoom Branching.Ultra SmoothBranching.Ultra Filter Set SmoothBranching.Cyl SmoothBranching.EAlg Topology
open scoped Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ultra.Budget.StrictBound.vclose
    {E : Type*} [NormedAddCommGroup E] {β : Budget} {A : Hy ℝ} {x y : Hy E}
    (i : ‖x-y‖ ≺[β] A) (j : ‖y‖ ≺[β] A) : ‖x‖ ≺[β] A := by
  have e : Ev (‖x‖ ≤ ‖x-y‖ + ‖y‖) := .of_forall (norm_le_norm_sub_add ..)
  ugrow [i,j,e]

/-! ## Detection by charges -/

section
variable {a b t d A B δ : Hy ℝ} {β : Budget} {f g : Hy (ℝ → ℝ)}

structure Dust (β : Budget) (A a b : Hy ℝ) (f : Hy (ℝ → ℝ)) : Prop where
  rate : Ev (Rate a b f)
  bound : charge a b f ≺[β] A

namespace Dust

lemma zero (ha : Ev (0 < A)) : Dust β A a b (fun _ => 0) :=
  ⟨.of_forall (.const _ _ le_rfl), by simp only [charge_const,mul_zero]; ugrow [ha]⟩

lemma nn (hf : Dust β A a b f) (ht : Stop a b t) : Ev (0 ≤ f t) :=
  filter_all _ => (¡(hf.rate)).nn _ ¡ht

lemma add (hf : Dust β A a b f) (hg : Dust β A a b g) : Dust β A a b (fun t => f t + g t) := by
  have e : Ev (charge a b (fun t => f t + g t) = charge a b f + charge a b g) :=
    filter_all _ => charge_add (¡(hf.rate)).cont (¡(hg.rate)).cont
  refine ⟨?_, by ugrow [e,hf.bound,hg.bound]⟩
  exact filter_all _ => (¡(hf.rate)).add ¡(hg.rate)

lemma scale (hf : Dust β A a b f) (hp : Ev (0 < B)) :
    Dust β (B*A) a b (fun t => B * f t) :=
  ⟨filter_all _ => (Rate.const _ _ (¡hp).le).mul ¡(hf.rate),
    by simp only [charge_mul]; ugrow [hp,hf.bound]⟩

lemma sum {ι : Type} [Nonempty ι] {I : Hy (Finset ι)} {p : Hy (ι → ℝ → ℝ)}
    (ha : Ev (0 < A)) (hc : Nat.cast I.card ≲[β] 1)
    (h : ∀ i : Hy ι, Ev (i ∈ I) → Dust β A a b (p i)) :
    Dust β A a b (fun t => ∑ i ∈ I, p i t) := by
  refine ⟨sum_rate fun i hi => (h i hi).rate,?_⟩
  rcases sum_total fun i hi => (h i hi).rate with e|⟨i,hi,e⟩
  · ugrow [ha,e]
  · ugrow [e,hc,(h i hi).bound]

lemma amplify (hf : Dust β A a b f) :
    ∃ M : Hy ℝ, Ev (0 < M) ∧ 1 ≺[β] M ∧ Bill β A a b (fun t => M * f t) := by
  obtain ⟨ε,i,p⟩ := β.exists_eps
  refine ⟨(ε + |charge a b f/A|)⁻¹,by ugrow [p], by ugrow [p,i,hf.bound],⟨?_,?_⟩⟩
  · exact filter_all _ => (Rate.const _ _ (by have := ¡p; positivity)).mul ¡(hf.rate)
  · simp only [charge_mul]
    ugrow [p,i,hf.bound]

lemma dominated (hg : Bill β A a b g) (ha : Ev (0 < A))
    (hf : Ev (Rate a b f))
    (h : ∀ t : Hy ℝ, Stop a b t → f t ≺₀[β] g t) :
    Dust β A a b f := by
  obtain ⟨C,i,p,hC⟩ := β.uniform_little (fun t => t ∈ uIcc a b) f g h
  have w : Bill β (C*A) a b f := by
    refine (hg.mul (by ugrow [p])).of_bound hf (fun t ht => ?_)
    have e : Ev (|f t| ≤ C * |g t|) := filter_all _ => (¡hC) t ¡ht
    ugrow [e]
  exact ⟨hf, by ugrow [ha,i,w.bound]⟩

lemma paid (hg : Dust β d a b g)
    (hl : b-a ≲[β] d) (hd : Ev (0 < d)) (ha : Ev (0 < A))
    (hf : Ev (Rate a b f))
    (h : ∀ t : Hy ℝ, Stop a b t → f t ≲[β] A * g t ∨ f t ≺[β] A) :
    Dust β (A*d) a b f := by
  obtain ⟨_,p,i,w⟩ := hg.amplify
  have z : Bill β d a b (fun _ => 1) := .const (.of_forall zero_le_one) (by ugrow [hl])
  refine dominated ((w.add z).mul (by ugrow [ha])) (by ugrow [ha,hd]) hf (fun t ht => ?_)
  rcases h t ht with v|v <;> ugrow [p,i,v,ha,hg.nn ht]

end Dust

structure Picket (β : Budget) (a b : Hy ℝ) (f : Hy (ℝ → ℝ)) : Prop where
  cd {t : Hy ℝ} : Stop a b t → Ev (ContDiffAt ℝ 1 f t)
  direction {t : Hy ℝ} : Stop a b t → Ev (0 ≤ deriv f t) ∨ deriv f t ≺[β] 1

def ping (δ : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ := deriv f t / (1 + (f t / δ)^2)

private lemma charge_ping {δ a b : ℝ} {f : ℝ → ℝ} (hp : 0 < δ)
    (hf : ∀ t ∈ uIcc a b, ContDiffAt ℝ 1 f t) :
    ContinuousOn (ping δ f) (uIcc a b) ∧ |charge a b (ping δ f)| ≤ δ*Real.pi := by
  have hc : ContinuousOn (ping δ f) (uIcc a b) := by
    intro t ht
    have h := hf t ht
    exact (((h.derivWithin (m := 0) (by simp)).continuousAt).div
      (continuousAt_const.add ((h.continuousAt.div_const δ).pow 2))
      (show 1 + (f t / δ)^2 ≠ 0 by positivity)).continuousWithinAt
  refine ⟨hc,?_⟩
  let F := fun t => δ * Real.arctan (f t / δ)
  have d (t : ℝ) (ht : t ∈ uIcc a b) : HasDerivAt F (ping δ f t) t := by
    convert! (((hf t ht).differentiableAt (by simp)).hasDerivAt.div_const δ).arctan.const_mul δ
      using 1
    unfold ping
    field_simp
  rw [charge_sign right_mem_uIcc,intervalIntegral.integral_eq_sub_of_hasDerivAt d
    hc.intervalIntegrable, abs_mul]
  unfold F
  rw [show |Billing.sign a b| = 1 by unfold Billing.sign; split <;> simp,one_mul,
    ← mul_sub, abs_mul, abs_of_pos hp]
  refine mul_le_mul_of_nonneg_left (abs_le.mpr ⟨?_,?_⟩) hp.le
  · linarith [Real.neg_pi_div_two_lt_arctan (f b/δ), Real.arctan_lt_pi_div_two (f a/δ)]
  · linarith [Real.neg_pi_div_two_lt_arctan (f a/δ), Real.arctan_lt_pi_div_two (f b/δ)]

lemma Picket.tiny (h : Picket β a b f)
    (hp : Ev (0 < δ)) (hδ : δ ≺[β] d) (hd : Ev (0 < d)) (hl : b-a ≲[β] d) :
    Dust β d a b (fun t => |ping δ f t|) := by
  have cd := around (fun _ ht => h.cd ht)
  have i : Ev (ContinuousOn (ping δ f) (uIcc a b) ∧
      |charge a b (ping δ f)| ≤ δ*Real.pi) :=
    filter_all _ => charge_ping ¡hp ¡cd
  let g : Hy (ℝ → ℝ) := fun t => |ping δ f t| - ping δ f t
  have z : Dust β d a b g := by
    refine Dust.dominated (Bill.const (.of_forall zero_le_one) (by ugrow [hl])) hd
      (i.mono fun m => ⟨m.1.abs.sub m.1, fun _ _ => sub_nonneg.mpr (le_abs_self _)⟩)
      (fun t ht => ?_)
    unfold g ping
    rcases h.direction ht with m|m <;> ugrow [m]
  have eq : Ev (charge a b (fun t => |ping δ f t|) =
        charge a b g + charge a b (ping δ f)) := by
    filter_upwards [i.left,z.rate] with i c k
    rw [← charge_add k.cont c]
    simp [g]
  refine ⟨i.left.mono (fun c => ⟨c.abs,fun _ _ => abs_nonneg _⟩),?_⟩
  ugrow [eq,z.bound,i.right,hδ]

/-- Detection. A rate is negligible in total if pointwise it is
paid by the given external tax or bounded at ordinary points,
negligible where no nearby label has significant change rate. -/
lemma detect {ι : Type} [Nonempty ι] {I : Hy (Finset ι)} {L : Hy (ι → ℝ → ℝ)}
    (hp : Ev (0 < δ)) (hδ : δ ≺[β] d) (hd : Ev (0 < d)) (hl : b-a ≲[β] d)
    (hc : Nat.cast I.card ≲[β] 1)
    (hL : ∀ i : Hy ι, Ev (i ∈ I) → Picket β a b (L i))
    (hg : Dust β d a b g) (ha : Ev (0 < A))
    (hf : Ev (Rate a b f))
    (h : ∀ t : Hy ℝ, Stop a b t → f t ≲[β] A * g t ∨
      f t ≲[β] A ∧
      ((∀ i : Hy ι, Ev (i ∈ I) → δ ≺[β] L i t ∨ deriv (L i) t ≺[β] 1) → f t ≺[β] A)) :
    Dust β (A*d) a b f := by
  have w := fun i hi => (hL i hi).tiny hp hδ hd hl
  have v := Dust.sum (p := fun i t => |ping δ (L i) t|) hd hc w
  refine (hg.add v).paid hl hd ha hf (fun t ht => ?_)
  rcases h t ht with p|⟨p,q⟩
  · left; ugrow [p,hg.nn ht,v.nn ht]
  refine or_iff_not_imp_left.mpr fun low => q (fun i hi => ?_)
  have l := sum_single (f := fun i t => |ping δ (L i) t|) (fun i hi => (w i hi).rate) ht hi
  have u : ping δ (L i) t ≺[β] 1 := by ugrow [p,low,l,hg.nn ht,v.nn ht]
  unfold ping at u
  exact or_iff_not_imp_left.mpr fun k => by ugrow [u,k,hp]

end

/-! ## Light cones in sound metrics -/

section
variable {G H : Hy (Mat 4 4)} {p q : Hy (V 3)}

lemma tang_size (h : Sound G) (hp : Solid p) :
    ‖tang G p‖ ≲[mac] 1 := by
  exact ((h.halo.prod hp.halo).allJetAt (fun (_,_) i => cd_tang i.1 i.2)).val

variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
 {x y : Hy E} {v w : Hy F}
private lemma pair_diff {β : Budget} (i : ‖x-y‖ ≺[β] 1) (j : ‖v-w‖ ≺[β] 1) :
    ‖(x,v)-(y,w)‖ ≺[β] 1 := .vpair i j

open scoped ContDiff in
lemma halo_nudge [NormedSpace ℝ E] [NormedSpace ℝ F] [CompleteSpace F]
    {S : Set E} {β : Budget} {f : E → F}
    (hb : mac ≤ β) (h : Halo 2 S y) (i : ‖x-y‖ ≺[β] 1)
    (hc : ∀ x ∈ S, ContDiffAt ℝ ∞ f x) :
    ‖f x - f y‖ ≺[β] 1 := by
  have j : ‖f x - f y‖ ≲[mac] 1 * ‖x-y‖ :=
    lip_bridge fun _ e =>
      (h.perturb_norm (on_segment e (by ugrow [i,hb]))).allJetAt hc
  ugrow [i,j,hb]

lemma tang_nudge {β : Budget} (hb : mac ≤ β) (h : Sound G) (hp : Solid p)
    (d : ‖H-G‖ ≺[β] 1) (u : ‖q-p‖ ≺[β] 1) :
    ‖tang H q - tang G p‖ ≺[β] 1 := by
  exact halo_nudge (x := (H,q)) (y := (G,p)) (f := fun z => tang z.1 z.2) hb (h.halo.prod hp.halo)
    (pair_diff d u) (fun (_,_) m => cd_tang m.1 m.2)

structure Lamp (G : Hy (Mat 4 4)) (v : Hy (V 4)) : Prop where
  size : ‖v‖ ≲[mac] 1
  light {H : Hy (Mat 4 4)} {w : Hy (V 4)} : ‖H-G‖ ≺[mac] 1 → ‖w-v‖ ≺[mac] 1 →
    Ev ((Cone.ofSlice H).time w)

lemma lantern (h : Sound G) : ∃ v, Lamp G v := by
  classical
  let R := fun M : Mat 4 4 => Classical.epsilon (Cone.ofSlice M).time
  obtain ⟨M,he,i⟩ := h.halo.extract_st
  let F := {w : Mat 4 4 × V 4 | (Cone.ofSlice w.1).time w.2}
  have op : IsOpen F := by
    simp only [F,Cone.ofSlice_time]
    rw [ofPred_and]
    exact (isOpen_lt (by unfold bil; fun_prop) continuous_const).inter
      (isOpen_lt continuous_const (by fun_prop))
  have hr := NearStd.refl (he.std.map R)
  have j : Halo 2 F (G, R M) := by
    apply (he.prod hr).halo_st
    exact i.mono fun m =>
      let ⟨v,a,_⟩ := Sliced.good m |>.exists_time_unit
      Classical.epsilon_spec ⟨v,a⟩
  refine ⟨R M,hr.bound_norm,fun d u => ?_⟩
  exact (j.perturb_norm (pair_diff d u)).mem op

end

variable [Zoom] [Depth] [Early] [Slow] [Deep]

-- Fixed throughout.

set_option linter.unusedSectionVars false

lemma Lamp.sees {G H : Hy (Mat 4 4)} {v k : Hy (V 4)}
    (l : Lamp G v) (d : ‖H-G‖ ≺[mac] 1) (s : Sound H)
    (i : ‖k‖ ≐[poly] 1) (w : Ev (Wav H k)) :
    Ev (0 ≤ k ⬝ᵥ v) ∧ 1 ≲[poly] k ⬝ᵥ v := by
  have a : Ev (‖k‖ ≤ rad k) := .of_forall (norm_le_rad k)
  have j := l.light d (w := v - (b / ‖k‖) • k) (by
    simp only [sub_sub_cancel_left,norm_neg,norm_smul,Real.norm_eq_abs]
    tune [i])
  have e : Ev ((b / ‖k‖) * rad k ^ 2 ≤ k ⬝ᵥ v) := by
    filter_upwards [j,s.sliced,w] with i j s w
    simpa only [dotProduct_sub,dotProduct_smul,←rad_sq,smul_eq_mul,sub_nonneg] using
      w.mono s _ (s.good.causal_of_time j)
  tune [i,a,e]

/-! ## Ordinary label patches -/

abbrev Nearby (x y : Hy (V 4)) := ‖x-y‖ ≺[poly] 1
abbrev TestsFn := Lift → V 4 → ℝ

structure Patch (n : ℕ) (s : Hy Stock) (P : Hy Show)
    (I : Hy (Finset Lift)) (f : Hy TestsFn) (x : Hy (V 4)) : Prop where
  live : Live n s P
  plain : Plain s P x
  count : Nat.cast I.card ≲[poly] 1
  labels : (∀ y : Hy (V 4), Nearby y x → Marked s.d s.shell I f y) ∨
    ((¬Awake s P x) ∧ Ev (I = ∅))

variable {n : ℕ} {s : Hy Stock} {P : Hy Show} {I : Hy (Finset Lift)} {f : Hy TestsFn}
  {i : Hy Lift} {x y z : Hy (V 4)} {p : Hy (V 3)}

lemma near_refl : Nearby x x := by unfold Nearby; simp; tune []

lemma Live.patch (h : Live n s P) (hx : Plain s P x) : ∃ I f, Patch n s P I f x := by
  by_cases aw : Awake s P x
  · obtain ⟨I,f,c,m⟩ := h.graze x hx.stage.solid.radius (hx.rel aw)
    exact ⟨I,f,h,hx,c,.inl m⟩
  · exact ⟨∅,0,h,hx,by simp; tune [],.inr ⟨aw,.of_forall rfl⟩⟩

namespace Patch

variable (h : Patch n s P I f x)
include h

lemma move (dy : Nearby y x) : Patch n s P I f y :=
  let ⟨hy,_,e⟩ := h.live.plain_move h.plain dy
  ⟨h.live,hy,h.count,h.labels.imp (fun m _ dz => m _ (dz.vtrans dy))
    (fun a => ⟨mt e.mpr a.1,a.2⟩)⟩

lemma mark (aw : Awake s P x) : Marked s.d s.shell I f x :=
  h.labels.elim (fun m => m _ near_refl) (fun a => (a.1 aw).elim)

lemma label (hi : Ev (i ∈ I)) :
    AllJetAt poly 1 (f i) x ∧ ‖grad (f i) x‖ ≐[poly] 1 ∧
      Ev (Wav (s.model x) (grad (f i) x)) := by
  rcases h.labels with m|⟨-,e⟩
  · exact (m _ near_refl).label _ hi
  · have k := (hi.and e).exists
    obtain ⟨_,m,r⟩ := k
    simp [r] at m

lemma sound : Sound (s.model x) := (h.live.station.arena h.plain.stage).sound

lemma bg : Sound (P.bg x) := (h.live.bg.arena h.plain.stage).sound

lemma bg_low : ‖P.bg x-s.model x‖ ≺[poly] 1 := by
  have i : ‖P.bg x-s.model x‖ ≲[poly] r := (h.live.low h.plain.stage.solid).val
  tune [i]

lemma light (hi : Ev (i ∈ I)) (hp : Solid p) :
    Ev (0 ≤ fderiv ℝ (f i) x (tang (s.model x) p)) := by
  filter_upwards [(h.label hi).2.2,h.sound.sliced,hp.nz] with i w s p
  rw [←grad_dot]
  exact w.mono s _ (tang_causal s p)

lemma cd (hi : Ev (i ∈ I)) : Ev (ContDiffAt ℝ 1 (f i) x) := ((h.label hi).1 1).cd

lemma slope (hi : Ev (i ∈ I)) : ‖fderiv ℝ (f i) x‖ ≲[poly] 1 :=
  (h.label hi).1.fderiv.val

lemma chord (dy : Nearby y x) (hz : Ev (z ∈ segment ℝ y x)) :
    Patch n s P I f z :=
  h.move (by
    have m := segment_bound hz (β := poly) .rfl
    unfold Nearby at *
    ugrow [m,dy])

lemma bg_agree (dy : Nearby y x) :
    ‖s.model y-P.bg x‖ ≺[poly] 1 := by
  have l : ‖s.model y - s.model x‖ ≲[mac] 1*‖y-x‖ :=
    lip_bridge fun _ hz => h.live.station.jet (h.chord dy hz).plain.stage
  refine .vtrans ?_ h.bg_low.vsymm
  unfold Nearby at dy; tune [dy,l]

lemma align (dy : Nearby y x) (hp : Solid p) :
    ‖tang (s.model y) p - tang (P.bg x) p‖ ≺[poly] 1 :=
  tang_nudge (mac_subp.trans subp_poly) h.bg hp (h.bg_agree dy) (by simp; tune [])

lemma lip (hi : Ev (i ∈ I)) (dy : Nearby y x) : f i y - f i x ≲[poly] ‖y-x‖ := by
  have l : ‖f i y - f i x‖ ≲[poly] 1*‖y-x‖ :=
    lip_bridge fun _ hz => ((h.chord dy hz).label hi).1
  tune [l]

lemma lip' (hi : Ev (i ∈ I)) (dy : Nearby y x) :
    ‖fderiv ℝ (f i) y - fderiv ℝ (f i) x‖ ≺[poly] 1 := by
  have l : ‖fderiv ℝ (f i) y - fderiv ℝ (f i) x‖ ≲[poly] 1*‖y-x‖ :=
    lip_bridge fun _ hz => ((h.chord dy hz).label hi).1.fderiv
  unfold Nearby at dy; tune [dy,l]

lemma slope_compare {v w : Hy (V 4)} (hi : Ev (i ∈ I)) (dy : Nearby y x)
    (hv : ‖v‖ ≲[poly] 1) (vw : ‖w-v‖ ≺[poly] 1) :
    fderiv ℝ (f i) y w - fderiv ℝ (f i) x v ≺[poly] 1 := by
  have a : ‖(fderiv ℝ (f i) y - fderiv ℝ (f i) x) v‖ ≺[poly] 1 := by
    vgrow [h.lip' hi dy,hv]
  have b : ‖fderiv ℝ (f i) y (w-v)‖ ≺[poly] 1 := by vgrow [(h.move dy).slope hi,vw]
  simp only [map_sub,sub_apply] at a b
  ugrow [b.vtrans a]

end Patch

abbrev Zone (x y : Hy (V 4)) := ‖y-x‖ ≲[poly] r^(0.07:ℝ)

lemma Zone.near (h : Zone x y) : Nearby y x := by
  unfold Zone at h; unfold Nearby; tune [h]

lemma Zone.shift (h : Zone x y) (d : ‖z-y‖ ≲[poly] r) : Zone x z :=
  .vtrans (by tune [d]) h

def Off (I : Hy (Finset Lift)) (f : Hy TestsFn) (x : Hy (V 4)) :=
  ∀ i : Hy Lift, Ev (i ∈ I) → r ≺[poly] f i x

namespace Patch

variable (h : Patch n s P I f x)
include h

lemma off_move (o : Off I f x) (d : ‖y-x‖ ≲[poly] r) : Off I f y := by
  have a : Nearby y x := by unfold Nearby; tune [d]
  intro i hi
  tune [h.lip hi a,o i hi,d]

lemma dK_off (m : Nominal s P x) (aw : Awake s P x) (o : Off I f x) :
    ‖fderiv ℝ s.K x‖ ≺[poly] 1 := by
  have i := (h.mark aw).off o
  exact (h.live.edge h.plain m).vclose i

lemma footprint (i : Footprint (P.D x) (P.e x) x y) : Zone x y := by
  have a := h.live.size h.plain.stage.solid
  unfold Zone
  unfold Footprint at i
  tune [a.tick,h.plain.d,i]

lemma band (d : Zone x y) : BandCost s P y (P.D x) (P.e x) :=
  h.live.bandNear (h.live.center h.plain.stage) (by unfold Zone at d; tune [d,h.plain.d])

lemma shift (m : Nominal s P x) (d : Zone x y) : Nominal s P y :=
  h.live.nominal_move h.plain m d

lemma awake (d : Nearby y x) (aw : Awake s P x) : Awake s P y :=
  (h.live.plain_move h.plain d).2.2.mp aw

lemma signal (m : Nominal s P x) (d : Zone x y) :
    BJet poly 1 r (P.signal (P.D x)) y :=
  (h.live.day (h.move d.near).plain (h.band d) (h.shift m d)).2

lemma silence (m : Nominal s P x) (d : Zone x y) (o : Off I f y) :
    ‖P.signal (P.D x) y‖ ≺[poly] 1 := by
  have j := h.move d.near
  by_cases aw : Awake s P y
  · refine (h.live.garden j.plain (h.band d) (h.shift m d) aw).off (fun z hz => ?_)
    have i : Nearby z y := by unfold Nearby; tune [hz]
    exact (j.move i).dK_off (h.shift m (d.shift hz)) (j.awake i aw) (j.off_move o hz)
  · tune [(h.live.quiet (h.band d) aw).2.value]

end Patch

/-! ## Averaging on short timelike chords -/

namespace Chord

def point (y v : V 4) (l t : ℝ) := y + (t*l) • v

def scan (y v : V 4) (l : ℝ) (f : TestsFn) (i : Lift) (t : ℝ) :=
  f i (point y v l t) / l

lemma scan_step {y v : V 4} {l t : ℝ} {f : TestsFn} {i : Lift}
    (hp : 0 < l) (hc : ContDiffAt ℝ 1 (f i) (point y v l t)) :
    ContDiffAt ℝ 1 (scan y v l f i) t ∧
      deriv (scan y v l f i) t = fderiv ℝ (f i) (point y v l t) v := by
  refine ⟨(hc.comp t (by unfold point; fun_prop)).div_const _,?_⟩
  have d : HasDerivAt (point y v l) (l • v) t := by
    simpa only [one_mul] using!
      ((((hasDerivAt_id' t).mul_const l).smul_const v).const_add y)
  simpa only [map_smul,smul_eq_mul,mul_div_cancel_left₀ _ hp.ne'] using!
      ((((hc.differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt t d).div_const l).deriv

lemma average {v : Hy (V 4)} {l : Hy ℝ} (h : Patch n s P I f x)
    (m : Nominal s P x) (lamp : Lamp (P.bg x) v)
    (hp : Ev (0 < l)) (hl : r ≺[poly] l) (short : l ≲[poly] r^(0.99:ℝ))
    (d : Zone x y) :
    ‖Geometry.Kernel.average (P.signal (P.D x)) y v l‖ ≺[poly] 1 := by
  let z : Hy (ℝ → V 4) := point y v l
  have near {t : Hy ℝ} (ht : Stop 0 1 t) : Zone x (z t) := by
    refine .vtrans ?_ d
    simp only [z,point,add_sub_cancel_left,norm_smul,Real.norm_eq_abs]
    tune [lamp.size,stop_bound ht,short]
  have test {i : Hy Lift} (hi : Ev (i ∈ I)) {t : Hy ℝ} (ht : Stop 0 1 t) :
      Ev (ContDiffAt ℝ 1 (scan y v l f i) t) ∧
      Ev (0 ≤ deriv (scan y v l f i) t) ∧
      1 ≲[poly] deriv (scan y v l f i) t := by
    have d := (near ht).near
    have j := h.move d
    have ⟨_,g,w⟩ := j.label hi
    have eq : Ev (ContDiffAt ℝ 1 (scan y v l f i) t ∧
        deriv (scan y v l f i) t = grad (f i) (z t) ⬝ᵥ v) := by
      simp only [grad_dot]
      exact filter_all _ => scan_step ¡hp ¡(j.cd hi)
    have p := lamp.sees (by tune [h.bg_agree d]) j.sound g w
    refine ⟨eq.left,?_,?_⟩ <;> ugrow [p,eq.right]
  let F : Hy (ℝ → Mat 4 4) := fun t => P.signal (P.D x) (z t)
  have c : Ev (ContinuousOn F (uIcc 0 1)) := on_route fun _ ht =>
    ((h.signal m (near ht)).regular (by tune []) 0).mono fun k =>
      k.continuousAt.comp (by unfold z point; fun_prop)
  have b : Dust poly (1*1) 0 1 (fun t => ‖F t‖) := by
    refine detect (δ := r/l) (L := scan y v l f) (by tune [hp]) (by tune [hp,hl])
      (.of_forall one_pos) (by ugrow []) h.count (fun i hi =>
        ⟨fun ht => (test hi ht).1,fun ht => .inl (test hi ht).2.1⟩)
      (.zero (.of_forall one_pos)) (.of_forall one_pos) (c.mono Rate.norm)
      (fun t ht => .inr ⟨(h.signal m (near ht)).value,
        fun a => h.silence m (near ht) (fun i hi => ?_)⟩)
    have k : r/l ≺[poly] f i (z t) / l := (a i hi).resolve_right
      (by ugrow [(test hi ht).2.2])
    ugrow [k,hp]
  have e : Ev (‖Geometry.Kernel.average (P.signal (P.D x)) y v l‖ ≤
      charge 0 1 (fun t => ‖F t‖)) :=
    .of_forall (norm_integral_le_charge 0 1 F)
  ugrow [e,b.bound]

end Chord

section
variable {M N : Hy (Mat 4 4)} {v w : Hy (V 4)}

def mv : Mat 4 4 →L[ℝ] V 4 →L[ℝ] V 4 :=
  (LinearMap.toContinuousLinearMap.toLinearMap.comp (Matrix.mulVecBilin ℝ ℝ)).toContinuousLinearMap

lemma mv_cost (M : Hy (Mat 4 4)) (v : Hy (V 4)) :
    ‖M *ᵥ v‖ ≲ ‖M‖ * ‖v‖ := by
  change ‖mv M v‖ ≲ _
  vgrow []

lemma mv_slot (d : ‖M-N‖ ≺[poly] 1) (a : ‖v‖ ≲[poly] 1)
    (j : ‖N *ᵥ v‖ ≺[poly] 1) : ‖M *ᵥ v‖ ≺[poly] 1 := by
  refine Budget.StrictBound.vclose ?_ j
  simp only [←Matrix.sub_mulVec]
  ugrow [mv_cost (M-N) v,d,a]

lemma mv_shift (d : ‖v-w‖ ≺[poly] 1) (a : ‖M‖ ≲[poly] 1)
    (j : ‖M *ᵥ w‖ ≺[poly] 1) : ‖M *ᵥ v‖ ≺[poly] 1 := by
  refine Budget.StrictBound.vclose ?_ j
  simp only [←Matrix.mulVec_sub]
  ugrow [mv_cost M (v-w),d,a]

lemma bil_cost (M : Hy (Mat 4 4)) (v w : Hy (V 4)) :
    ‖bil M v w‖ ≲ ‖M‖ * ‖v‖ * ‖w‖ := by
  change ‖dotProductB v (mv M w)‖ ≲ _
  vgrow []

lemma bil_zero {z : Hy (V 4)}
    (d : ‖M-N‖ ≺[poly] 1) (a : ‖v‖ ≲[poly] 1) (e : ‖v-w‖ ≺[poly] 1)
    (g : ‖N‖ ≲[poly] 1) (hz : ‖z‖ ≲[poly] 1)
    (h : Ev (bil N w z = 0)) :
    bil M v z ≺[poly] 1 := by
  have i : Ev (bil M v z = bil (M-N) v z + bil N (v-w) z) := h.mono fun p => by
    rw [bil_sub_left,p]
    simp [bil,Matrix.sub_mulVec]
  ugrow [i,bil_cost (M-N) v z,bil_cost N (v-w) z,d,a,e,g,hz]

end

/-! ## Pointwise enhancement -/

/-- Glancing against all labels which could be relevant
within the device footprint. -/
structure Shallow (n : ℕ) (s : Hy Stock) (P : Hy Show)
    (I : Hy (Finset Lift)) (f : Hy TestsFn) (x : Hy (V 4)) (p : Hy (V 3)) : Prop
    extends Patch n s P I f x where
  nominal : Nominal s P x
  solid : Solid p
  glance : ∀ i : Hy Lift, Ev (i ∈ I) →
    r^(0.04:ℝ) ≺[poly] f i x ∨ fderiv ℝ (f i) x (tang (P.bg x) p) ≺[poly] 1

namespace Shallow

variable (h : Shallow n s P I f x p)
include h

lemma size : ‖tang (P.bg x) p‖ ≲[poly] 1 :=
  (tang_size h.bg h.solid).mono (mac_subp.trans subp_poly)

lemma glancing (d : Zone x y) (i : Hy Lift) (hi : Ev (i ∈ I)) :
    r ≺[poly] f i y ∨ fderiv ℝ (f i) y (tang (s.model y) p) ≺[poly] 1 := by
  rcases h.glance i hi with k|k
  · have l := h.lip hi d.near
    left; unfold Zone at d; tune [d,l,k]
  · right; tune [h.slope_compare hi d.near h.size (h.align d.near h.solid),k]

variable {v : Hy (V 4)} (hv : ‖v‖ ≲[poly] 1)
include hv

lemma K_graze (d : Zone x y) (aw : Awake s P y) :
    ‖fderiv ℝ s.K y v *ᵥ tang (P.bg x) p‖ ≺[poly] 1 ∧
    (Ev (bil (P.bg x) (tang (P.bg x) p) v = 0) → ‖fderiv ℝ s.K y v‖ ≺[poly] 1) := by
  have j := h.move d.near
  have m := h.shift h.nominal d
  have e := h.align d.near h.solid
  have u := mac_subp.trans subp_poly
  have a := (tang_size j.sound h.solid).mono u
  have k : ‖fderiv ℝ s.K y v - fderiv ℝ (met s.shell) y v‖ ≺[poly] 1 := by
    simp only [←sub_apply]
    vgrow [h.live.edge j.plain m,hv]
  obtain ⟨w,g⟩ := (j.mark aw).graze _
    (filter_all _ => ⟨rfl,tang_null ¡(j.sound.sliced) ¡(h.solid.nz)⟩)
    (h.glancing d) _ hv
  constructor
  · exact mv_shift e.vsymm (by vgrow [h.live.dK j.plain m aw,hv]) (mv_slot k a w)
  · exact fun b => k.vclose (g (bil_zero (h.bg_agree d.near) a e (h.bg.bound.mono u) hv b))

omit hv in
lemma χ (d : Zone x y) : ‖P.χ y‖ ≲[poly] 1 :=
  ((h.live.cut_r (h.move d.near).plain.stage.solid).value).mono subp_poly

lemma hush (d : Zone x y) (aw : ¬Awake s P y) :
    ‖fderiv ℝ P.diff y v‖ ≺[poly] 1 ∧
    r * ‖fderiv ℝ (P.signal (P.D x)) y v‖ ≺[poly] 1 := by
  obtain ⟨k,m⟩ := h.live.quiet (h.band d) aw
  have q : Ev (r ≠ 0) := by tune []
  vgrow [(k.fder q).value,(m.fder q).value,hv,mac_subp,subp_poly,r_small,poly_far,r_pos]

lemma transverse (b : Ev (bil (P.bg x) (tang (P.bg x) p) v = 0)) (d : Zone x y) :
    ‖fderiv ℝ P.diff y v‖ ≺[poly] 1 ∧
    r * ‖fderiv ℝ (P.signal (P.D x)) y v‖ ≺[poly] 1 := by
  by_cases aw : Awake s P y
  swap
  · exact h.hush hv d aw
  have j := h.move d.near
  have m := h.shift h.nominal d
  constructor
  · exact (h.live.masked j.plain m aw hv).vclose
      (by vgrow [(h.K_graze hv d aw).2 b,h.χ d])
  · refine (h.live.garden j.plain (h.band d) m aw).transverse hv (fun z dz => ?_)
    exact (h.K_graze hv (d.shift dz) (j.awake (by unfold Nearby; tune [dz]) aw)).2 b

lemma slot (d : Zone x y) :
    ‖fderiv ℝ P.diff y v *ᵥ tang (P.bg x) p‖ ≺[poly] 1 := by
  by_cases aw : Awake s P y
  · have j := h.move d.near
    have m := h.shift h.nominal d
    refine mv_slot (h.live.masked j.plain m aw hv) h.size ?_
    simp only [Matrix.smul_mulVec]
    vgrow [(h.K_graze hv d aw).1,h.χ d]
  · ugrow [mv_cost (fderiv ℝ P.diff y v) (tang (P.bg x) p),(h.hush hv d aw).1,h.size]

omit hv in
lemma skim : Skim poly r P.toCarton x p := by
  refine ⟨fun hv b d => h.transverse hv b (h.footprint d),
    fun hv d => h.slot hv (h.footprint d),?_⟩
  obtain ⟨v,l⟩ := lantern h.bg
  exact ⟨v,l.size.mono (mac_subp.trans subp_poly), fun _ hp hl short _ d =>
    Chord.average h.toPatch h.nominal l hp hl short (h.footprint d)⟩

end Shallow

/-! ## Integrated grazing estimate -/

/-- Path traversing ordinary boxes with near-characteristic
velocity. -/
structure Spray (n : ℕ) (s : Hy Stock) (P : Hy Show)
    (a b : Hy ℝ) (X : Hy (ℝ → V 4)) (q : Hy (ℝ → V 3)) : Prop
    extends Voyage a b X where
  live : Live n s P
  plain {t : Hy ℝ} : Stop a b t → Plain s P (X t)
  mom {t : Hy ℝ} : Stop a b t → Solid (q t)
  cd {t : Hy ℝ} : Stop a b t → Ev (ContDiffAt ℝ 1 X t)
  speed {t : Hy ℝ} : Stop a b t →
    ‖deriv X t - tang (P.bg (X t)) (q t)‖ ≺[poly] 1

/-- Bounds on a cost relative to a target, including a gain
whenever we can use the enhancement. -/
structure Responsive (s : Hy Stock) (P : Hy Show) (x : Hy (V 4)) (p : Hy (V 3))
    (A cost : Hy ℝ) : Prop where
  nominal : Nominal s P x → cost ≲[poly] A
  rare : ¬Nominal s P x → cost ≲[far] r ^ (-0.005:ℝ) * A
  skim : Nominal s P x → Skim poly r P.toCarton x p → cost ≺[poly] A

namespace Spray

variable {a b t u A : Hy ℝ} {X : Hy (ℝ → V 4)} {q : Hy (ℝ → V 3)} {p₀ : Hy (ℝ → ℝ)}
    (h : Spray n s P a b X q)
include h

lemma part (ht : Stop a b t) (hu : Stop a b u) : Spray n s P t u X q :=
  ⟨h.toVoyage.part ht hu,h.live,fun i => h.plain (stop_part ht hu i),
    fun i => h.mom (stop_part ht hu i),fun i => h.cd (stop_part ht hu i),
    fun i => h.speed (stop_part ht hu i)⟩

lemma track (ht : Stop a b t) (m : Patch n s P I f (X t)) (hi : Ev (i ∈ I))
    {v : Hy (V 4)} (hv : ‖v‖ ≲[mac] 1)
    (d : ‖deriv X t - v‖ ≺[poly] 1) :
    deriv (f i ∘ X) t - fderiv ℝ (f i) (X t) v ≺[poly] 1 := by
  have e : Ev (deriv (f i ∘ X) t = fderiv ℝ (f i) (X t) (deriv X t)) := by
    filter_upwards [m.cd hi,h.cd ht] with i c k using
      ((c.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
        (k.differentiableAt (by simp)).hasDerivAt).deriv
  have w := m.slope_compare hi near_refl (hv.mono (mac_subp.trans subp_poly)) d
  have j : Ev (deriv (f i ∘ X) t - fderiv ℝ (f i) (X t) v =
      fderiv ℝ (f i) (X t) (deriv X t) - fderiv ℝ (f i) (X t) v) :=
    e.mono fun i => by rw [i]
  ugrow [j,w]

lemma pickets (m : ∀ t : Hy ℝ, Stop a b t → Patch n s P I f (X t)) (hi : Ev (i ∈ I)) :
    Picket poly a b (f i ∘ X) := by
  refine ⟨?_,fun ht => ?_⟩
  · intro t ht
    exact filter_all _ => (¡((m t ht).cd hi)).comp _ ¡(h.cd ht)
  · have j := m _ ht
    have q := h.mom ht
    have w := h.track ht j hi (tang_size j.sound q)
      ((h.speed ht).vtrans (j.align near_refl q).vsymm)
    exact or_iff_not_imp_left.mpr fun low => by ugrow [low,j.light hi q,w]

lemma hit (ht : Stop a b t) (m : Patch n s P I f (X t)) (nom : Nominal s P (X t))
    (g : ∀ i : Hy Lift, Ev (i ∈ I) →
      r^(0.04:ℝ) ≺[poly] (f i ∘ X) t ∨ deriv (f i ∘ X) t ≺[poly] 1) :
    Skim poly r P.toCarton (X t) (q t) :=
  Shallow.skim ⟨m,nom,h.mom ht,fun i hi => (g i hi).imp_right fun k => by
    ugrow [k,h.track ht m hi (tang_size m.bg (h.mom ht)) (h.speed ht)]⟩

lemma short (hl : b-a ≲[poly] r^(0.01:ℝ))
    (ha : Ev (0 < A)) (hc : Ev (Rate a b p₀))
    (hp : ∀ t : Hy ℝ, Stop a b t → Responsive s P (X t) (q t) A (p₀ t)) :
    Dust poly (A*r^(0.01:ℝ)) a b p₀ := by
  obtain ⟨I,f,j⟩ := h.live.patch (h.plain stop_left)
  have m (t : Hy ℝ) (ht : Stop a b t) : Patch n s P I f (X t) :=
    j.move (by unfold Nearby; tune [h.lip stop_left ht,stop_bound ht,hl])
  obtain ⟨g,tax,low⟩ := h.live.heavy.tax h.toVoyage (by tune [hl])
  refine detect (L := fun i => f i ∘ X) (δ := r^(0.04:ℝ))
    (by tune []) (by tune []) (by tune []) hl j.count (fun _ hi => h.pickets m hi)
    ⟨tax.rate,by tune [tax.bound]⟩ ha hc (fun t ht => ?_)
  have p := hp t ht
  by_cases nom : Nominal s P (X t)
  · exact .inr ⟨p.nominal nom,fun u => p.skim nom (h.hit ht (m t ht) nom u)⟩
  · left
    tune [p.rare nom,low t ht (Live.rare nom).1]

lemma negligible (ha : Ev (0 < A)) (hc : Ev (Rate a b p₀))
    (hp : ∀ t : Hy ℝ, Stop a b t → Responsive s P (X t) (q t) A (p₀ t)) :
    Dust poly A a b p₀ := by
  obtain ⟨_,_,i,j,l,k⟩ := Billing.localize (d := r^(0.01:ℝ)) hc h.length (by tune []) (by tune [])
  have w := (h.part i j).short (by ugrow [l]) ha (rate_sub hc i j)
    (fun t ht => hp t (stop_part i j ht))
  exact ⟨hc,by tune [w.bound,k]⟩

end Spray
end Rig.Optic.Strong

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching
