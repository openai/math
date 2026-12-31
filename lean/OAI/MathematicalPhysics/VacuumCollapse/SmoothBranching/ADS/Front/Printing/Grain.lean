module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Printing.Velocity
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.CapsRaysZ
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.Rays.CapsRaysGeometry

/-!
# Preserving grain

Full bandwidth measures simultaneous control of ordinary derivatives
and derivatives along the transported cone. We show that compression
of the phase between conic cutoffs preserves it. After the outer
Sobolev estimates at the input and output, it suffices to work
at the natural wavelength of each phase tile. Then the scalar
lettering has sufficiently slow variation, for ordinary derivatives
by the wavelength separation and for angular derivatives because of
placement at the marks. For sliding (implemented as an ordinary
translation with frame flips as necessary), we use the same
separation interval: the spatial displacement is at the wavelength
up to a small cost.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Printing

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open scoped Extensions.Matrix Ultra.Auction
open Ultra hiding CIdx
open RM Years Micro
open MeasureTheory
open scoped ContDiff Real Matrix Matrix.Norms.Elementwise ComplexConjugate
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

open Leak

section

variable [Request] [Design] [Scene]

/-! ## Alphabet -/

abbrev Key := ZIdx ⊕ Fin 4

def bit (l p : ℝ) : Key → ESU → V 4
  | .inl k => l⁻¹ • Z k
  | .inr j => p⁻¹ • frameV j

def sorter [UIdx] (l p : ℝ) (k : Key) : InkC := momOp (bit l p k)

variable {l p A B : Hy ℝ} {x : Hy Wave} {v : Hy PartVeil}

theorem sorting [RoughAPI] [UIdx] (l p : ℝ) (k) :
    sorter l p k = mixFamily .F l p k := by
  cases k <;>
    rw [sorter,bit,momOp_smul, ← IsScalarTower.algebraMap_smul ℂ, map_inv₀]
  · rfl
  · rename_i i
    have e : frameV i = regV .F i := by funext x j; simp [frameV,regV,Pi.single_apply]
    rw [e]; rfl

/-- Wave with controlled amplitude. -/
structure Grain (l p A : Hy ℝ) (x : Hy Wave) : Prop where
  level : A ≐[coarse] 1
  band : FullBw l p x
  ball : OBall faint 1 x A

theorem grain (h : FullBw l p x) : ∃ A : Hy ℝ, Grain l p A x := by
  obtain ⟨A,e,a⟩ := h.oball
  let B : Hy ℝ := |A| + 1
  have b : OBall faint 1 x A := ⟨_,e,.rfl⟩
  exact ⟨B, ⟨by unfold B; aprice [a],by unfold B; aprice []⟩,h,b.trans (by unfold B; aprice [])⟩

theorem Grain.sort [RoughAPI] [BandAPI] (h : Grain l p A x) :
    Width faint A (sorter l p) x :=
  (h.band.mix h.ball h.level.2).congr_family fun _ => .of_forall (sorting ..).symm

theorem bw_mix (axes : Axes l p) (dom : Full x) (h : Width faint A (mixFamily .F l p) x)
    (a : A ≲[coarse] 1) : FullBw l p x :=
  ⟨axes,dom,_,a,h.reindex Sum.inl,h.reindex Sum.inr⟩

section
variable [ZAPI] [RoughAPI]

theorem bit_coeff (h : Axes l p) (k) : Coeff faint 1 (bit l p k) := by
  cases k
  · exact ((ZAPI.coeff _).rsmul l⁻¹).mono (by aprice [h.l_lo])
  · exact ((coeff_frameV _).rsmul p⁻¹).mono (by aprice [h.p_lo])

theorem sorter_ready (h : Axes l p) (k) : Ready Full Full (sorter l p k) :=
  (bit_coeff h k).smooth_momOp.ready

theorem Grain.next [BandAPI] (h : Grain l p A x) (k) : Grain l p A (sorter l p k x) :=
  ⟨h.level,h.band.mom (bit_coeff h.band.axes k) (by simp),
    by simpa using h.sort [k]⟩

/-- Width criterion. The family is amplitude-controlled at order zero;
each generator maps it to a sum of two family members. -/
theorem bw_tower (D : Hy Wave → Prop) (axes : Axes l p) (ha : A ≲[coarse] 1)
    (dom : ∀ x : Hy Wave, D x → Full x) (price : ∀ x : Hy Wave, D x → OBall faint 1 x A)
    (step : ∀ x : Hy Wave, D x → ∀ k, ∃ y z : Hy Wave, D y ∧ D z ∧
       Ev (sorter l p k x = y+z))
    (hx : D x) : FullBw l p x := by
  suffices w : Width faint A (sorter l p) x from
    bw_mix axes (dom _ hx) (w.congr_family fun _ => .of_forall (sorting ..)) ha
  intro ks
  induction ks using List.reverseRecOn generalizing x with
  | nil => simpa using price x hx
  | append_singleton ks k ih =>
    obtain ⟨y,z,u,v,e⟩ := step x hx k
    have a := wordsOp_append_ap Full.testDom (sorter_ready axes) ks [k] (dom _ hx)
    simp only [List.map_cons,List.map_nil,wordsOp_cons,wordsOp_nil,MatOp.mul_one] at a
    apply ((ih u).add (ih v)).congr
    filter_upwards [a,e] with _ a e
    rw [a,e,map_add]

end

/-! ## Retaining bandwidth under lettering -/

omit [Request] [Design] [Scene] in
theorem bit_cm [ZAPI] (l p k) : Cm ESU ∞ (bit l p k) := by
  cases k
  · rename_i k
    change Cm ESU ∞ (fun x => l⁻¹ • Z k x)
    exact cm_const.smul (ZAPI.cm _)
  · rename_i k
    change Cm ESU ∞ (fun _ => p⁻¹ • frameV k (0,1))
    exact cm_const

theorem level_price : N^(0.0001:ℝ) ≐[coarse] 1 := by constructor <;> aprice [big,moderate]

theorem tint_medium (h : PartVeil.Scale v) : tintScale v.R ≲[coarse] 1 := by
  aprice [tint_rate h,moderate,big,inverse_R h]

structure Stroke (v : Hy PartVeil) (o : Hy Bool) (f : Hy (ESU → ℂ)) : Prop where
  coeff : Coeff coarse 1 f
  price (x : Hy ESU) : Dew x (tintScale v.R) (N^(0.0001:ℝ)) f
  faded (x : Hy ESU) (hx : ¬ Ev (Nearby v (side o x))) (B : Hy ℝ) (hB : 1 ≲[coarse] B) :
    Dew x (tintScale v.R) B f

theorem stroke_tint [BaseAPI] [LocalGeoAPI] [KernelAPI] [GlideAPI] [RoughAPI] [TimeAPI]
    (h : PartVeil.Basic v) (i : Pieces) :
    Stroke v i.o (tint v.R i v.sym) := by
  have c := tint_price h.bound i
  constructor
  · refine ⟨.of_forall (low_tint ..).per,fun k => ?_, fun w x => ?_⟩
    · exact (c (0,1)).cm.mono fun f => f.of_le (WithTop.coe_le_coe.mpr le_top)
    · refine (((c x).bound w).mono fine).trans ?_
      aprice [level_price.1,(tint_medium h.toScale).pow w.length]
  · exact c
  · intro x hx B hb
    have a := tint_faded h i x (ev_not.mpr hx)
    refine ⟨(a 0).cm,fun w => ?_⟩
    have q : Ev (0 < tintScale v.R ^ w.length) :=
      .of_forall (pow_pos (zero_lt_one.trans_le (tintScale_one _)) _)
    have t : ‖Ederivs w (tint v.R i v.sym) x‖ / tintScale v.R ^ w.length ≺[coarse] 1 :=
      tiny fun k => by aprice [q,(a k).bound w]
    aprice [t,hb,q,fine]

theorem Dew.finite {x : Hy ESU} {q : Hy ℝ} {α : Type} (s : Finset α)
    (f : Hy (α → ESU → ℂ)) (h : ∀ i, Dew x q A (f i)) :
    Dew x q A (fun y => ∑ i ∈ s, f i y) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact .constant (by simp only [norm_zero]; exact .zero)
  | insert i _ e ih =>
    simp only [Finset.sum_insert e]
    exact (h i).add ih

def markBy (g : ESU → V 4) (f : ESU → ℂ) : ESU → ℂ :=
  (-Complex.I) • vfDer g f

theorem mark_dew [RoughAPI] {g : Hy (ESU → V 4)} (hc : Coeff faint 1 g)
    (hs : Ev (Cm ESU ∞ g)) {x : Hy ESU} {f : Hy (ESU → ℂ)}
    {C q : Hy ℝ} (hq : Ev (1 ≤ q))
    (hf : Dew x q A f) (hg : ‖g x‖ ≲[faint] B) (hi : 1 ≲[faint] B*q)
    (h : B*(A*q) ≲[faint] C) : Dew x q C (markBy g f) := by
  have gv (i) : Dew x q B (fun y => (g y i : ℂ)) := by
    refine ⟨hs.mono (fun a => (cm_pi.mp a i).postcomp Complex.ofRealCLM.contDiff),?_⟩
    rintro (_ | ⟨j,w⟩)
    · simp only [List.length_nil,pow_zero,mul_one,Ederivs,frDs_nil,Complex.norm_real]
      exact Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _))
        (.of_forall (norm_le_pi_norm ..))) hg
    · have e : Ev (1 ≤ q ^ w.length) := hq.mono fun l => one_le_pow₀ l
      simp only [List.length_cons,pow_succ]
      exact ((hc.apply i).ofReal.bound _ _).trans (by aprice [hi,e])
  have u : Dew x q C (vfDer g f) := by
    apply Dew.finite
    intro i
    exact (((gv i).mul (hf.deriv i)).mono h).congr (.of_forall
      (funext fun y => (Complex.real_smul ..).symm))
  have negI : Dew x q 1 (fun _ => -Complex.I) := .constant (.const _)
  exact (negI.mul u).mono (by aprice [])

section
variable [Pace] [Span]

structure Setting (l : Hy ℝ) (v : Hy PartVeil) : Prop where
  axes : Axes l v.p
  large : N ≲[faint] l
  scale : PartVeil.Scale v
  place : PartVeil.Placed v

section
variable [RoughAPI] [ZAPI] {o : Hy Bool} {f : Hy (ESU → ℂ)}

omit [Pace] [Span] [ZAPI] in
theorem Stroke.ready (h : Stroke v o f) :
    Ready Full Full (scalarOp (I := WaveIx) f) := h.coeff.smooth_scalarOp.ready

omit [Pace] [Span] [ZAPI] in
theorem Stroke.cost [BaseAPI] (h : Stroke v o f) :
    OMB faint 1 1 (scalarOp (I := WaveIx) f) (N^(0.0001:ℝ)) :=
  price_scalar (h.coeff.cont.mono fun a => a.measurable) (fun x => (h.price x).head)

variable [Rays.Stripe]

omit [ZAPI] in
theorem bit_close (s : Setting l v) (k) (x : Hy ESU)
    (e : Ev (Nearby v (side o x))) :
    ‖bit l v.p k x‖ ≲[faint] (tintScale v.R)⁻¹ := by
  cases k
  · rename_i k
    have b := near_beacon s.scale s.place e
    simp only [beacon_side] at b
    have z : ‖Z k x‖ ≲[faint] 10 * beacon x :=
      .of_le (.of_forall (norm_nonneg _)) (.of_forall (Rays.Stripe.Z_width ..))
    simp only [bit,Pi.smul_apply,norm_smul,Real.norm_eq_abs]
    aprice [b,z,s.large,tint_rate s.scale,big,s.scale.R_pos]
  · rename_i j
    exact (((coeff_frameV j).rsmul v.p⁻¹).val x).trans
      (by aprice [tint_rate s.scale,s.scale.high,big,s.scale.p_pos,s.scale.R_pos])

theorem Stroke.next (h : Stroke v o f) (s : Setting l v) (k) :
    Stroke v o (markBy (bit l v.p k) f) := by
  have g := bit_coeff s.axes k
  have q : Ev (1 ≤ tintScale v.R) := .of_forall (tintScale_one _)
  have far (x : Hy ESU) (hx : ¬ Ev (Nearby v (side o x))) (C : Hy ℝ)
      (hc : 1 ≲[coarse] C) : Dew x (tintScale v.R) C (markBy (bit l v.p k) f) :=
    mark_dew g (.of_forall (bit_cm _ _ _)) q
      (h.faded x hx (C/tintScale v.R) (by aprice [q,tint_medium s.scale,hc]))
      (g.val x) (by aprice [q]) (by aprice [q])
  refine ⟨?_,fun x => ?_,far⟩
  · exact ((Coeff.const_std (-Complex.I)).mul
      ((g.mono_budget fine).der h.coeff)).mono (by aprice [])
  · by_cases e : Ev (Nearby v (side o x))
    · exact mark_dew g (.of_forall (bit_cm _ _ _)) q (h.price x)
        (bit_close s k x e) (by aprice [q]) (by aprice [q])
    · exact far x e _ level_price.2

theorem Stroke.band [BaseAPI] [BandAPI] (h : Stroke v o f) (s : Setting l v)
    (hx : FullBw l v.p x) : FullBw l v.p (scalarOp f x) := by
  obtain ⟨a,hx⟩ := grain hx
  let D (y : Hy Wave) := ∃ (r : Hy (ESU → ℂ)) (z : Hy Wave),
    Stroke v o r ∧ Grain l v.p a z ∧ Ev (scalarOp r z = y)
  refine bw_tower D s.axes (level_price.1.mul_left hx.level.1) ?_ ?_ ?_
    ⟨_,_,h,hx,.of_forall rfl⟩
  · rintro y ⟨r,z,g,hz,e⟩; exact (g.ready.ap hz.band.full).congr e
  · rintro y ⟨r,z,g,hz,e⟩; exact (g.cost.ap hz.ball).congr e
  · rintro y ⟨r,z,g,hz,e⟩ k
    refine ⟨_,_,⟨_,_,g,hz.next k,.of_forall rfl⟩,⟨_,_,g.next s k,hz,.of_forall rfl⟩,?_⟩
    have t := sorter_ready s.axes k
    have b := bit_coeff s.axes k
    filter_upwards [e,t.mul_ap g.ready hz.band.full,g.ready.mul_ap t hz.band.full,
      b.per,b.cm 1,g.coeff.per,g.coeff.cm 1] with _ e i j p c q d
    rw [← e, ← i, ← j, sorter,markBy,map_smul,
      ← momOp_comm_scalarOp p c q d,MatOp.sub_ap, add_sub_cancel]

end

end
end

/-! ## Right translation -/

def veer (g : S3) : ESU → ESU := drift .cyl true g

theorem veer_inv (g) (x) : veer g⁻¹ (veer g x) = x := drift_ret ..

theorem veer_sur (g) (x) : veer g (veer g⁻¹ x) = x := by simpa using veer_inv g⁻¹ x

theorem veer_near [Period] (g : S3) (x : ESU) : cdist (veer g⁻¹ x) x ≤ 2 * dist g 1 := by
  change max (arc x.1 x.1) (dist (x.2 * _) x.2) ≤ _
  rw [arc_self]
  exact max_le (by positivity) (by simpa using left_lip g 1 x.2)

theorem cd_veer (g : S3) {k : ℕ∞ω} : Cd ESU ESU k (veer g) :=
  (cd_fst reg_line).prodMk ((cd_snd S3.reg).mulS3 cd_const)

theorem per_veer [Period] {E} {f : ESU → E} (h : Per f) (g) : Per (f ∘ veer g) :=
  fun x => h (veer g x)

theorem jac_veer (g : S3) (x) :
    jac ESU ESU (veer g) x * ESU.frame x = ESU.frame (veer g x) := by
  have h : jac ESU ESU (veer g) x * ESU.frame x = ESU.frame (veer g x) * ESU.spatialBlock 1 :=
    ESU.jac_spatial (S3.cd_mul_const g⁻¹ x.2) ((S3.jac_mul_const x.2 g⁻¹).trans (Matrix.mul_one _).symm)
  rw [h, ESU.spatialBlock_one, Matrix.mul_one]

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem jets_veer (f : ESU → E) (g) (w : List (Fin 4)) :
    Ederivs w (f ∘ veer g) = Ederivs w f ∘ veer g :=
  frDs_comp_equiv f (cd_veer g) (cd_veer g⁻¹) (veer_inv g) (veer_sur g) (jac_veer g) w

theorem deriv_veer (f : ESU → E) (g) (i) :
    Ederiv i (f ∘ veer g) = Ederiv i f ∘ veer g := jets_veer _ _ [i]

theorem vf_veer [NormedSpace ℂ E] (v : ESU → V 4) (f : ESU → E) (g) :
    vfMom v (f ∘ veer g) = (vfMom (v ∘ veer g⁻¹) f) ∘ veer g := by
  funext x
  have e : vfDiv (v ∘ veer g⁻¹) (veer g x) = vfDiv v x := by
    apply Finset.sum_congr rfl
    intro i _
    exact (congrFun (deriv_veer (fun y => v y i) g⁻¹ i) (veer g x)).trans (by
      rw [Function.comp_apply,veer_inv])
  have d : vfDer v (f ∘ veer g) x = vfDer (v ∘ veer g⁻¹) f (veer g x) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [deriv_veer,Function.comp_apply,Function.comp_apply,veer_inv]
  rw [Function.comp_apply,vfMom,vfMom,d,e]; rfl

variable [Request] [Design] [Scene]

theorem veer_error [BaseAPI] [LocalGeoAPI] [RoughAPI] {f : Hy (ESU → E)} {A : Hy ℝ}
    (h : Coeff faint A f) (g : Hy S3) : Coeff faint (A*dist g 1) ((f ∘ veer g⁻¹)-f) where
  per := h.per.mono fun p => (per_veer p _).sub p
  cm k := (h.cm k).mono fun c => (c.comp (cd_veer _)).sub c
  bound w x := by
    have e : Ev (Ederivs w ((f ∘ veer g⁻¹)-f) x =
        Ederivs w f (veer g⁻¹ x) - Ederivs w f x) := by
      filter_upwards [h.cm w.length] with _ c
      refine (ESU.isDFrame.frDs_sub w (c.comp (cd_veer _) x) (c x)).trans ?_
      rw [← Ederivs, jets_veer]; rfl
    have k := h.ederivs w
    refine Dew.nsame e ((e_frame_cost k.per (k.cm 1) (fun a _ => k.bound a) _ _).trans ?_)
    have u : cdist (veer g⁻¹ x) x ≲[faint] 2 * dist g 1 :=
      .of_le (.of_forall (d_good (d := .cyl) ..)) (.of_forall (veer_near ..))
    aprice [u]

end

theorem vf_cont {v : ESU → V 4} {f : ESU → Arr WaveIx}
    (h : Cm ESU 1 v) (k : Cm ESU 1 f) : Continuous (vfMom v f) := by
  have a := cm_pi.mp h
  have m : (0:ℕ∞ω)+1 ≤ 1 := by simp
  have b : Continuous (vfDiv v) :=
    continuous_finsetSum _ fun i _ => ((a i).frD ESU.isDFrame i m).continuous
  have d : Continuous (vfDer v f) :=
    continuous_finsetSum _ fun i _ => (a i).continuous.smul (k.frD ESU.isDFrame i m).continuous
  unfold vfMom
  exact (continuous_const (y := -Complex.I)).smul (d.add ((b.div_const 2).smul k.continuous))

section
variable [BaseAPI] [TimeAPI] [TranslateAPI]

theorem motor_cf [Period] (g) {f} (h : Continuous f) :
    motorC true g (coeff f) = coeff (f ∘ veer g) := wheel_pull (d := .cyl) _ _ h

variable [Request] [Design] [Scene] [RoughAPI] {x : Hy Wave} {g : Hy S3}

theorem full_motor (hx : Full x) (g : Hy S3) : Full (motorC true g x) := by
  have h : Full (coeff (toFn x ∘ veer g)) :=
    .of_coeff (.of_forall (per_veer (toFn_per _) _))
      (fun k => (hx.cm k).mono fun a => a.comp (cd_veer _))
  refine h.congr ?_
  filter_upwards [hx.cm 0,hx.l2] with _ a b
  rw [← motor_cf _ a.continuous,coeff_toFn b]

theorem motor_sort {A : Hy ℝ} {z : Hy (ESU → V 4)} (h : Coeff faint A z)
    (hx : Full x) (g : Hy S3) :
    Ev (momOp z (motorC true g x) = motorC true g (momOp (z ∘ veer g⁻¹) x)) := by
  filter_upwards [h.cm 1,h.per,hx.cm 1,hx.l2] with _ c p f e
  have v : Cm ESU 1 (z ∘ veer g⁻¹) := c.comp (cd_veer _)
  rw [← coeff_toFn e,motor_cf _ f.continuous,
    momOp_coeff p c (per_veer (toFn_per _) _) (f.comp (cd_veer _)),
    momOp_coeff (per_veer p _) v (toFn_per _) f,
    motor_cf _ (vf_cont v f),vf_veer]

end

theorem mom_diff [Period] (v w) : momOp (I := WaveIx) (v-w) = momOp v - momOp w := by
  have d : RM.diffOp (I := WaveIx) (v-w) = RM.diffOp v - RM.diffOp w := by
    rw [RM.diffOp,RM.diffOp,RM.diffOp, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [show (fun p => ((v-w) p i : ℂ)) =
      (fun p => (v p i : ℂ)) - (fun p => (w p i : ℂ)) from
      funext (fun p => Complex.ofReal_sub ..), map_sub, MatOp.sub_mul]
  rw [momOp,momOp,momOp,d,MatOp.dag_sub, ← smul_sub]
  congr 1; abel

variable [Request] [Design] [Scene] {l p A : Hy ℝ} {v : Hy PartVeil} {x : Hy Wave}

section
variable [RoughAPI]

theorem Grain.momentum [BandAPI] (h : Grain l p A x) {z : Hy (ESU → V 4)}
    (hz : Coeff faint p⁻¹ z) : Grain l p A (momOp z x) := by
  refine ⟨h.level,h.band.mom (hz.mono (by aprice [h.band.axes.p_lo])) (by simp), ?_⟩
  have t : OBall faint (full 1) x (p*A) := by simpa using h.band.full_ball h.ball h.level.2 1
  have k : OMB faint (full 1) 1 (momOp (I := WaveIx) z) p⁻¹ := by
    simpa using (hz.smooth_momOp (I := WaveIx)).shift.bound 0
  exact (k.ap t).trans (by aprice [h.band.axes.p_ne])

variable [Pace] [Span] [ZAPI]

theorem bit_level (s : Setting l v) (k) : Coeff faint (N^(-0.8:ℝ)) (bit l v.p k) := by
  cases k
  · exact ((ZAPI.coeff _).rsmul l⁻¹).mono (by aprice [s.large,big])
  · exact ((coeff_frameV _).rsmul v.p⁻¹).mono
      (by aprice [big,s.scale.high,s.scale.R_pos,s.scale.R_le,s.scale.p_pos])

variable [BaseAPI] [LocalGeoAPI] [TimeAPI] [TranslateAPI] [BandAPI]

theorem right_band (s : Setting l v) (i : Pieces) (h : FullBw l v.p x) :
    FullBw l v.p (motorC true (knob v.p i) x) := by
  obtain ⟨a,hx⟩ := grain h
  let g : Hy S3 := knob v.p i
  let D (y : Hy Wave) := ∃ z : Hy Wave, Grain l v.p a z ∧ Ev (motorC true g z = y)
  refine bw_tower D s.axes hx.level.1 ?_ ?_ ?_ ⟨_,hx,.of_forall rfl⟩
  · rintro y ⟨z,t,e⟩; exact (full_motor t.band.full g).congr e
  · rintro y ⟨z,t,e⟩
    have k : OMB faint 1 1 (motorC true g) 1 := .of_mbd (.of_forall (wheel_mbd .cyl ..))
    simpa only [one_mul] using (k.ap t.ball).congr e
  · rintro y ⟨z,t,e⟩ k
    have u := bit_level s k
    have w := t.momentum ((veer_error u g).mono
      (by unfold g; aprice [big,knob_price v.p i]))
    refine ⟨_,_,⟨_,t.next k,.of_forall rfl⟩,⟨_,w,.of_forall rfl⟩,?_⟩
    filter_upwards [e,motor_sort u t.band.full g] with _ e he
    rw [← e,sorter,he, mom_diff,MatOp.sub_ap,map_sub,add_sub_cancel]

end

section
variable [BaseAPI] [TimeAPI]

section
variable [JointAPI]

theorem flip_matrix [UIdx] :
    cFlip true ⊚ mirrorOp = matrixOp (fun x => viaWave x.2) := by
  rw [matrixOp_instant (F := fun x => viaWave x.2) (memLp_one_iff_integrable.mp
      (memLp_cylVol (via_cont.comp continuous_snd))), ((instant_flip true).mul localTime_mirrorOp).eq]
  congr 1; funext
  rw [flip_eq, colFin_smirrorOp.mul_assoc,smirrorOp_mul_self,MatOp.mul_one]

theorem flip_band_true [RoughAPI] [BandAPI] (h : FullBw l p x) :
    FullBw l p (cFlip true x) := by
  refine (h.mirror.rough₁ ((Coeff.of_spatial via_cm).smooth_matrixOp.rough)).congr (.of_forall ?_)
  intro
  rw [← flip_matrix, (row_cFlip true).mul_ap, ← rowFin_mirrorOp.mul_ap,
      mirrorOp_mul_self,MatOp.one_ap]

theorem flip_band [RoughAPI] [BandAPI] (o : Hy Bool) (h : FullBw l p x) :
    FullBw l p (cFlip o x) := by
  rcases ev_or.mp (show Ev (o = true ∨ o = false) from
    .of_forall (by intro; cases o <;> simp)) with e | e
  · exact (flip_band_true h).congr (e.mono fun a => by rw [a])
  · exact h.congr (e.mono fun a => by simp [a,cFlip])

end

variable [TranslateAPI]

omit [BaseAPI] in
theorem drag_motor [UIdx] (g) :
    mirrorOp ⊚ drag g = motorC true g ⊚ mirrorOp :=
  ((localTime_mirrorOp.mul (instant_drag _)).iff_eq
    ((instant_motor ..).mul localTime_mirrorOp)).mpr fun _ => smirrorOp_leftShift _

theorem drag_swap [UIdx] (g) (y) :
    mirrorOp (motorC true g (mirrorOp y)) = drag g y := by
  rw [← (instant_motor ..).rowFin.mul_ap, ← drag_motor,rowFin_mirrorOp.mul_ap,
    ← rowFin_mirrorOp.mul_ap _ (drag _ _),mirrorOp_mul_self,MatOp.one_ap]

variable [RoughAPI] [ZAPI] [BandAPI] [LocalGeoAPI]
variable [Pace] [Span]

theorem drag_band (s : Setting l v) (i : Pieces) (h : FullBw l v.p x) :
    FullBw l v.p (drag (knob v.p i) x) :=
  (right_band s i h.mirror).mirror.congr (.of_forall (drag_swap ..))

variable [KernelAPI] [GlideAPI] [JointAPI] [Rays.Stripe]

theorem punch_band (s : Setting l v) (hv : PartVeil.Basic v) (i : Pieces)
    (h : FullBw l v.p x) : FullBw l v.p (punch v i x) := by
  refine (flip_band i.o (drag_band s i ((stroke_tint hv i).band s
    (drag_band s i (flip_band i.o h))))).congr (.of_forall ?_)
  intro
  have d := row_drag (knob v.p i)
  have f := row_cFlip i.o
  have t := ((low_tint v.R i v.sym).instant (I := WaveIx)).rowFin
  rw [punch_eq,cMove,sandwich,sandwich,f.mul_ap,
      (d.mul (t.mul d)).mul_ap,d.mul_ap,t.mul_ap]

end

/-! ## Full bandwidth for the compressed phase -/

variable [BandAPI]

theorem band_sum {α : Hy Type} [∀ [UIdx], Nonempty α] {s : [UIdx] → Finset α}
    {f : [UIdx] → α → Wave} (axes : Axes l p) (card : Nat.cast s.card ≲[coarse] 1)
    (h : ∀ j : [UIdx] → α, Ev (j ∈ s) → FullBw l p (f j)) :
    FullBw l p (∑ j ∈ s, f j) := by
  -- Quantitative simultaneous amplitude given by the norm plus one.
  let c : [UIdx] → α → ℝ := fun j => |wnorm 1 (f j)| + 1
  refine bw_mix (A := ∑ j ∈ s, |c j|) axes (fun k => ?_) (fun w => ?_) ?_
  · have a : Ev (∀ j ∈ s, Fits (full k) (f j)) :=
      ev_forall'.mpr fun j => ev_imp.mpr fun e => (h j e).full k
    exact a.mono (fun t => Fits.sum t)
  · simp only [map_sum]
    refine RBall.hsum fun j e => (h j e).mix ?_ ?_ w
    · exact ⟨_,(h j e).fits.mono Fits.self, by aprice []⟩
    · aprice []
  · exact GRel.hsum_card card fun j e => by unfold c; aprice [(h j e).oball.norm]

omit [BandAPI] in
theorem two_width {q : Hy ℝ} (h : FullBw l p x) (k : FullBw q q x) : FullBw l q x :=
  .of_width ⟨h.axes.l_lo,h.axes.l_hi,k.axes.p_lo,k.axes.p_hi⟩ k.full h.z_width k.reg_width

section
variable [RoughAPI] [GlideAPI] [JointAPI]

theorem bw_bed_old (h : FullBw l p x) (hv : PartVeil.Scale v) (i : Pieces) :
    FullBw l p (corePad.bed v.p i x) :=
  h.rough ((corePad.focus (base_p hv) i).zoom 0).smooth.rough (by simp; exact .rfl)

omit [BandAPI] in
theorem bed_gain (hv : PartVeil.Scale v) (i : Pieces) (n : ℕ) :
    OMB faint 1 (full n) (corePad.bed v.p i) (v.p ^ n) := by
  have a := ((corePad.focus (base_p hv) i).zoom (-n)).smooth.shift.bound n
  simpa [Real.rpow_neg_eq_inv_rpow] using a

theorem bw_bed (h : FullBw l p x) (hv : PartVeil.Scale v) (i : Pieces) :
    FullBw l v.p (corePad.bed v.p i x) := by
  obtain ⟨_,k⟩ := grain h
  have L : 1 ≲[faint] v.p := by aprice [base_p hv]
  exact two_width (bw_bed_old h hv i) (.of_sob ⟨L,hv.p_poly,L,hv.p_poly⟩
    (fun n => (bed_gain hv i n).ap k.ball) k.level.1)

variable [BaseAPI] [LocalGeoAPI] [TimeAPI] [TranslateAPI] [KernelAPI]

omit [BandAPI] in
theorem cast_sob (hv : PartVeil.Basic v) (i : Pieces) (n : ℕ) :
    OMB faint (full n) (full n) (castTile v i) (N^(0.0001:ℝ)) := by
  have a : OMB faint (full n) 1 (corePad.bed v.p i) (1/v.p^n) := by
    simpa using ((corePad.focus (base_p hv.toScale) i).zoom n).smooth.shift.bound 0
  exact ((bed_gain hv.toScale i n).mul ((price_punch hv i).mul a)).trans (by aprice [])

variable [ZAPI] [Rays.Stripe]
attribute [local instance] pressData

section
variable [Pace] [Span]

theorem bw_cast (hv : PartVeil.Basic v) (hp : PartVeil.Placed v)
    (hl : N ≲[faint] l) (h : FullBw l p x) (i : Pieces) :
    FullBw l p (castTile v i x) := by
  have g := bw_bed h hv.toScale i
  have j := punch_band ⟨g.axes,hl,hv.toScale,hp⟩ hv i g
  have k : FullBw l v.p (castTile v i x) := by
    refine (bw_bed_old j hv.toScale i).congr (.of_forall ?_)
    intro
    rw [castTile,sandwich,(corePad.row_bed _ _).mul_ap,(instant_punch ..).rowFin.mul_ap]
  obtain ⟨_,a⟩ := grain h
  refine two_width k (.of_sob ⟨h.axes.p_lo,h.axes.p_hi,h.axes.p_lo,h.axes.p_hi⟩ (fun n => ?_)
    (level_price.1.mul_left a.level.1))
  exact ((cast_sob hv i n).ap (h.full_ball a.ball a.level.2 n)).trans (by aprice [])

theorem bw_piece (hv : PartVeil.Basic v) (hp : PartVeil.Placed v)
    (hl : N ≲[faint] l) (h : FullBw l p x) : FullBw l p (compress v.op x) := by
  have : Nonempty Sense := ⟨.pos⟩
  simp only [compress_piece,MatOp.smul_ap,MatOp.sum_ap]
  exact (band_sum h.axes (by simpa using tile_card_cost) (fun i _ => bw_cast hv hp hl h i)).smul
    (ratio_small hv.toScale)

theorem bw_veil {w : Hy Veil} (hv : Veil.Basic w) (hp : Veil.Placed w)
    (hl : N ≲[faint] l) (h : FullBw l p x) : FullBw l p (compress w.op x) := by
  simp only [compress_sum,MatOp.sum_ap]
  apply band_sum h.axes ((span_card hv).mono fine)
  intro i hi
  have a := hi.mono entry_mem
  exact bw_piece (hv.pieces _ a) (hp _ a) hl h

end

theorem provideComm [SnapAPI] [SpectralAPI] [SymbolAPI] [Action.Kit] [EnergyAPI] :
    PressComm where
  compress_eq := compression
  comm_G := by intro _ hv _ _ hg hs _ _ hx hy; exact scrape_order hv hg hs hx hy
  comm_mom := by intro _ _ _ hv hp _ hz hz' _ _ hx hy; exact scrape_mom hv hp hz hz' hx hy
  fullBw := by intro _ _ _ hv hp _ _ hl _ hx; exact bw_veil hv hp hl hx

end

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Front.Printing.provideComm

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Printing
