module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Device
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Tent
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Lam
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.MaskAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Frequency

/-!
# Sensor replacement estimates
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
open MeasureTheory Filter Flat
open scoped NNReal

variable {K Λ : Type} [Field K] [Finite Λ]

lemma Factor.Allow.shared {P : Type} {p : TF P K} (C : Factor P K Λ)
    {ι : Type*} {A B : ι → Factor P K Λ} {c : ι → ℝ} {s : Finset ι}
    (h : ∀ i ∈ s, Allow p (C*A i) (C*B i) (c i)) :
    Allow p (C * ∏ i ∈ s, A i) (C * ∏ i ∈ s, B i) (∑ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Factor.Allow.refl p C
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi,
      ← mul_assoc]
    apply ((h i (by simp)).right _).trans
    rw [mul_assoc, mul_left_comm C, mul_left_comm C]
    exact (ih fun i hi => h i (by simp [hi])).left _

namespace Band

variable {p : TF Point K} (hp : p.Realizes)
    (e : Axis) (t : Temp) {z : Λ → K} (hz : ∀ l, p.logVal (z l) ≤ 0)

include hp

lemma allow_insert (b : Band) (z : Λ → K) (u : Pose) :
    Factor.Allow p 1 (b.factor e z u t) 0 := by
  intro C
  rw [mul_one, EReal.coe_zero, add_zero, factor_eq_lineMask]
  exact Mask.le_price_fac hp (by positivity) (e.track_isometry _) (b.lineMask_proper _) C z

omit hp [Finite Λ] in
private lemma viaHold (x : Point) (d : ℝ)
    (hz : ∀ l, p.logVal (z l) ≤ 0)
    {C : Factor Point K Λ} (hC : C.Holds (e.track x d) z) :
    Mask.Avail p t (e.track x) C z (fun r => d*r) := by
  have hφ : (fun r => d*r) = Pair.eval (d,0) := by ext; simp [Pair.eval, mul_comm]
  rw [hφ]
  exact .held _ hC (fun _ => by simpa using hz _)

include hz

lemma allow_add (b : Band) (u : Pose)
    {C : Factor Point K Λ} (hC : C.Holds u.center z) :
    Factor.Allow p (C * b.factor e z u t) C (u.size * (b.mass * b.b)) := by
  intro D
  rw [← mul_assoc, factor_eq_lineMask]
  let g : ℝ → ℝ := (Set.Ioc b.a b.b).indicator (fun _ => u.size * b.b)
  have hnn (r : ℝ) : 0 ≤ g r := Set.indicator_nonneg
    (fun _ _ => mul_nonneg u.size.coe_nonneg b.pos_b.le) _
  have hi : Integrable g Lam :=
    (integrable_indicator_iff measurableSet_Ioc).mpr (b.lam_int continuous_const)
  apply (Mask.price_fac_le hp (by positivity) (e.track_isometry _) (b.lineMask_proper _)
    (integrable_nu t hi) [fun r => 0*r] ?_ ?_).trans
  · apply add_le_add le_rfl
    rw [EReal.coe_le_coe_iff]
    refine (integral_mono_measure (nu_real_le _) (Eventually.of_forall hnn) hi).trans_eq ?_
    dsimp only [g]
    rw [integral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul, lam_mass]
    ring
  · simp only [List.mem_singleton]
    rintro _ rfl
    apply viaHold e t _ 0 hz
    rw [e.track_zero]
    exact hC.dvd (dvd_mul_left ..)
  · filter_upwards with r
    refine ⟨hnn _, _, List.mem_singleton.mpr rfl, ?_⟩
    rw [zero_mul, sub_nonpos, lineMask_profile]
    by_cases h : 0 < b.tent r
    · have hr := (tent_pos ..).mp h
      rw [show g r = _ from Set.indicator_of_mem (Set.Ioo_subset_Ioc_self hr) _]
      apply mul_le_mul_of_nonneg_left _ u.size.coe_nonneg
      exact (min_le_left ..).trans ((sub_le_self r b.pos.le).trans hr.2.le)
    · exact (mul_nonpos_of_nonneg_of_nonpos u.size.coe_nonneg (not_lt.mp h)).trans (hnn _)

private lemma change (a b : Band) (x : Point) (s : ℝ≥0) (d : ℝ)
    {C : Factor Point K Λ} (hC : C.Holds (e.track x d) z)
    {g : ℝ → ℝ} (hi : Integrable g (nu t)) (hn : ∀ r, 0 ≤ g r)
    (hg : ∀ r, 0 < a.tent r → d*r + s*(a.tent r - b.tent r) ≤ g r) :
    Factor.Allow p (C * a.factor e z ⟨e.track x d, s⟩ t) (C * b.factor e z ⟨x,s⟩ t)
      (∫ r, g r ∂nu t) := by
  intro D
  rw [← mul_assoc, ← mul_assoc D]
  have ha := allow_insert hp e t b z ⟨x,s⟩ (D*C * a.factor e z ⟨e.track x d, s⟩ t)
  rw [mul_one, EReal.coe_zero, add_zero, mul_right_comm (D*C)] at ha
  apply ha.trans
  rw [factor_eq_lineMask, factor_eq_lineMask]
  have et : e.track (e.track x d) = (fun r => e.track x (r+d)) :=
    funext fun r => by rw [add_comm, e.track_add]
  dsimp only
  rw [et, ← Mask.fac_shift]
  apply Mask.price_fac_le (M:= (a.lineMask s).shift d) hp (by positivity) (e.track_isometry x)
    ((a.lineMask_proper s).mapX _) hi
    [fun r => d*r, (b.lineMask s).profile]
  · simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro _ (rfl|rfl)
    · apply viaHold e t x d hz
      exact hC.dvd (dvd_mul_of_dvd_left (dvd_mul_left ..) _)
    · exact .mask (b.lineMask_proper _) (dvd_mul_left ..)
  · filter_upwards with r
    refine ⟨hn _,?_⟩
    rw [Mask.profile_shift, lineMask_profile, Real.inner_apply]
    by_cases h : 0 < a.tent r
    · refine ⟨(b.lineMask s).profile,by simp,?_⟩
      rw [lineMask_profile]
      linarith only [hg _ h]
    · refine ⟨fun r => d*r,List.mem_cons_self,?_⟩
      linarith only [mul_nonpos_of_nonneg_of_nonpos s.coe_nonneg (not_lt.mp h),hn r]

lemma allow_shift (b : Band) (x : Point) (s : ℝ≥0)
    {C : Factor Point K Λ} (hC : C.Holds (e.track x 1) z)
    (hs : 0 < s) {w : ℝ} (hw : 0 ≤ w) (h : -w/(s:ℝ) ∈ b.interval) :
    Factor.Allow p
      (C * (b.grow (-w/(s:ℝ))).factor e z ⟨e.track x 1, s⟩ t)
      (C * b.factor e z ⟨x,s⟩ t) (b.spread w) := by
  let g : ℝ → ℝ := (Set.Ioc b.a b.b).indicator (fun r => max (r-w) 0)
  have hi : Integrable g Lam :=
    (integrable_indicator_iff measurableSet_Ioc).mpr (b.lam_int (by fun_prop))
  have hn r : 0 ≤ g r := Set.indicator_nonneg (fun _ _ => le_max_right ..) _
  apply (change hp e t hz _ _ _ _ _ hC (integrable_nu t hi) hn ?_).mono
  · exact (integral_mono_measure (nu_real_le _) (Eventually.of_forall hn) hi).trans_eq
      (integral_indicator measurableSet_Ioc)
  · intro r
    rw [tent_grow b h]
    intro hr
    have h0 : 0 < b.tent r := hr.trans_le (add_le_of_nonpos_right
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hw) s.coe_nonneg))
    have hc : (s:ℝ) ≠ 0 := by positivity
    dsimp only [g]
    rw [add_sub_cancel_left, mul_div_cancel₀ _ hc, Set.indicator_of_mem
      (Set.Ioo_subset_Ioc_self ((tent_pos ..).mp h0)), one_mul]
    rw [← sub_eq_add_neg]
    exact le_max_left ..

private lemma change_here (a b : Band) (u : Pose)
    {C : Factor Point K Λ} (hC : C.Holds u.center z)
    {g : ℝ → ℝ} (hi : Integrable g (nu t)) (hn : ∀ r, 0 ≤ g r)
    (hg : ∀ r, 0 < a.tent r → a.tent r - b.tent r ≤ g r)
    {w} (hw : (∫ r, g r ∂nu t) ≤ w) :
    Factor.Allow p (C * a.factor e z u t) (C * b.factor e z u t) (u.size * w) := by
  have h := change hp e t hz a b u.center u.size 0 (C:=C) (by simpa)
    (hi.const_mul u.size) (fun _ => mul_nonneg u.size.coe_nonneg (hn _)) (fun r hr => by
      rw [zero_mul,zero_add]
      exact mul_le_mul_of_nonneg_left (hg _ hr) u.size.coe_nonneg)
  rw [e.track_zero, integral_const_mul] at h
  exact h.mono (mul_le_mul_of_nonneg_left hw u.size.coe_nonneg)

lemma allow_tent (a b : Band) (u : Pose)
    {C : Factor Point K Λ} (hC : C.Holds u.center z)
    {w : ℝ} (hw : 0 ≤ w) (h : ∀ r, a.tent r - b.tent r ≤ w) :
    Factor.Allow p (C * a.factor e z u t) (C * b.factor e z u t) (u.size * (w*a.mass)) := by
  let g : ℝ → ℝ := (Set.Ioc a.a a.b).indicator (fun _ => w)
  have hi : Integrable g Lam :=
    (integrable_indicator_iff measurableSet_Ioc).mpr (a.lam_int continuous_const)
  have hn r : 0 ≤ g r := Set.indicator_nonneg (fun _ _ => hw) _
  apply change_here hp e t hz _ _ _ hC (integrable_nu t hi) hn
  · intro r hr
    dsimp only [g]
    rw [Set.indicator_of_mem (Set.Ioo_subset_Ioc_self ((tent_pos ..).mp hr))]
    exact h r
  · apply (integral_mono_measure (nu_real_le _) (Eventually.of_forall hn) hi).trans_eq
    dsimp only [g]
    rw [integral_indicator measurableSet_Ioc, setIntegral_const, lam_mass, smul_eq_mul, mul_comm]

lemma allow_tap (a b : Band) (u : Pose)
    {C : Factor Point K Λ} (hC : C.Holds u.center z)
    {w : ℝ} (hw : 0 ≤ w) (ha : a.a = b.a - w) (hb : a.b = b.b) :
    Factor.Allow p (C * a.factor e z u t) (C * b.factor e z u t)
      (u.size * (w/a.a - a.base t + b.base t)) := by
  let B (a : Band) r := max (2*r-(a.a+a.b)) 0
  have ib (a : Band) : Integrable (B a) (nu t) := by
    simpa [show (a.lineMask 1).beta = _ from funext (a.lineMask_beta 1)] using
      (a.lineMask_proper 1).integrable_beta (by positivity : 0 < (t:ℝ))
  let c : ℝ → ℝ := (Set.Ioi a.a).indicator (fun _ => w)
  have ic : Integrable c Lam :=
    (integrable_indicator_iff measurableSet_Ioi).mpr (integrableOn_const (Lam_Ioi_finite a.pos).ne)
  apply change_here hp e t hz a b u hC (((integrable_nu t ic).sub (ib a)).add (ib b))
  · intro r
    change 0 ≤ c r - B a r + B b r
    rw [sub_add_eq_add_sub, sub_nonneg]
    apply max_le
    · by_cases h : r ∈ Set.Ioi a.a
      · rw [show c r = w from Set.indicator_of_mem h _]
        linarith only [ha,hb,show _ ≤ B b r from le_max_left ..]
      · rw [show c r = 0 from Set.indicator_of_notMem h _]
        linarith only [show 0 ≤ B b r from le_max_right .., show r ≤ a.a from not_lt.mp h,a.lt]
    · exact add_nonneg (Set.indicator_nonneg (fun _ _ => hw) _) (le_max_right ..)
  · intro r hr
    have et (a : Band) : a.tent r = r-a.a-B a r := by
      dsimp only [tent,B]
      rw [min_def, max_def]; split_ifs <;> linarith
    change _ ≤ c r - B a r + B b r
    rw [show c r = w from Set.indicator_of_mem (show r ∈ Set.Ioi a.a from
      ((tent_pos ..).mp hr).1) _, et, et]
    linarith only [ha]
  · rw [integral_add' ((integrable_nu t ic).sub (ib a)) (ib b),
      integral_sub' (integrable_nu t ic) (ib a)]
    refine add_le_add (sub_le_sub ?_ le_rfl) le_rfl
    apply (integral_mono_measure (nu_real_le _) (Eventually.of_forall
      (Set.indicator_nonneg (fun _ _ => hw))) ic).trans_eq
    rw [integral_indicator measurableSet_Ioi, setIntegral_const, LamReal_Ioi a.pos, smul_eq_mul]
    ring

end Band

namespace Sensor

variable {F : Type} [Field F] [NumberField F] [Places F] {t : Temp} {p : TF Point K}
    {ι : F →+* K} (hr : Reader t p ι) {A : Type} (s : Sensor F A) (f : Λ → A) (u : Pose)

def loaded (ι : F →+* K) (t : Temp) :=
  Factor.mapCoeff ι (s.factor f u t)

omit [Finite Λ] in
lemma loaded_eq :
    s.loaded f u ι t = Factor.record u.center f *
      ∏ i, (s.band i).factor s.axis (ι ∘ (s.z i ∘ f)) u t := by
  simp [loaded, factor, Band.mapCoeff_factor]

omit [Finite Λ] [NumberField F] [Places F] in
private lemma held (g : A → F) (x : Point) :
    (Factor.record x f : Factor Point K Λ).Holds x (ι ∘ (g ∘ f)) :=
  fun _ _ b => congrArg (fun a => ι (g a)) (Factor.holds_record x f b)

omit [Finite Λ] in
private lemma zpos (hr : Reader t p ι) (i : s.I) (l : Λ) :
    p.logVal ((ι ∘ (s.z i ∘ f)) l) ≤ 0 :=
  hr.integral (s.integral i _)

include hr

lemma allow_record :
    Factor.Allow p (Factor.record u.center f) (s.loaded f u ι t) 0 := by
  rw [loaded_eq]
  simpa using (Factor.Allow.prod (s:=Finset.univ)
    (fun i _ => (s.band i).allow_insert hr.realizes s.axis t (ι ∘ (s.z i ∘ f)) u)
    ).left (Factor.record u.center f)

lemma allow_self :
    Factor.Allow p (s.loaded f u ι t) (Factor.record u.center f)
      (u.size * (Scheme.ink s).rate) := by
  rw [loaded_eq, Scheme.rate, Finset.mul_sum]
  simpa using Factor.Allow.shared (Factor.record u.center f) (s:=Finset.univ)
    (fun i _ => by simpa using
      (s.band i).allow_add hr.realizes s.axis t (s.zpos f hr i) u (held ..))
    (A:=fun i => (s.band i).factor s.axis (ι ∘ (s.z i ∘ f)) u t)
    (B:=fun _ => 1)
    (c:=fun i => u.size * ((s.band i).mass * (s.band i).b))

lemma allow_move (w : s.I → ℝ) (r : ℝ≥0) (hr' : 0 < r) (hz : ∀ i, 0 ≤ w i)
    (hx : ∀ i, -(w i) / (r : ℝ) ∈ (s.band i).interval) :
    let y := Base.place s.axis.val
    let s' := {s with band := fun i => (s.band i).grow (-(w i) / r)}
    Factor.Allow p (s'.loaded f ⟨y,r⟩ ι t)
      (Factor.record y f * s.loaded f ⟨0,r⟩ ι t) (∑ i, (s.band i).spread (w i)) := by
  dsimp only
  have e : Base.place s.axis.val = s.axis.track 0 1 := by
    rw [Axis.track]
    exact Space.ext (by simp) rfl
  rw [e, loaded_eq, loaded_eq, mul_left_comm _ (Factor.record 0 f)]
  intro C
  rw [mul_comm (Factor.record 0 f), ← mul_assoc C _ (Factor.record 0 f)]
  refine le_trans ?_ (add_le_add (Factor.le_price_record ..) le_rfl)
  exact Factor.Allow.shared _ (fun i _ => (s.band i).allow_shift hr.realizes s.axis t
    (s.zpos f hr i) 0 r (held ..) hr' (hz i) (hx i)) C

omit hr

open Classical in
abbrev patch (i : s.I) (a : Band) : Sensor F A :=
  {s with band := Function.update s.band i a}

lemma patch_self (i : s.I) : s.patch i (s.band i) = s := by simp [patch]

lemma allow_patch (i : s.I) (a b : Band) (c : ℝ)
    (h : Factor.Allow p
      (Factor.record u.center f * a.factor s.axis (ι ∘ (s.z i ∘ f)) u t)
      (Factor.record u.center f * b.factor s.axis (ι ∘ (s.z i ∘ f)) u t) c) :
    Factor.Allow p ((s.patch i a).loaded f u ι t) ((s.patch i b).loaded f u ι t) c := by
  classical
  have e (a : Band) :
      (s.patch i a).loaded f u ι t =
        (Factor.record u.center f * a.factor s.axis (ι ∘ (s.z i ∘ f)) u t) *
        ∏ j ∈ Finset.univ.erase i, (s.band j).factor s.axis (ι ∘ (s.z j ∘ f)) u t := by
    rw [loaded_eq]
    dsimp [patch]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self, mul_assoc]
    congr 2
    exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  rw [e,e]
  exact h.right _

include hr

lemma allow_tap (i : s.I) (a : Band)
    {w : ℝ} (hw : 0 ≤ w) (ha : a.a = (s.band i).a - w) (hb : a.b = (s.band i).b) :
    Factor.Allow p ((s.patch i a).loaded f u ι t) (s.loaded f u ι t)
      (u.size * (w/a.a - a.base t + (s.band i).base t)) := by
  simpa [patch_self] using s.allow_patch f u i a (s.band i) _
    (a.allow_tap hr.realizes s.axis t (s.zpos f hr i) (s.band i) u (held ..) hw ha hb)

lemma allow_grow (i : s.I) {x y δ}
    (hx : x ∈ (s.band i).interval) (hy : y ∈ (s.band i).interval)
    (hn : 0 ≤ δ) (hd : y - x ≤ δ) :
    Factor.Allow p ((s.grow i y).loaded f u ι t) ((s.grow i x).loaded f u ι t)
      (u.size * (δ * ((s.band i).grow y).mass)) := by
  exact s.allow_patch f u i _ _ _ (Band.allow_tent hr.realizes s.axis t (s.zpos f hr i)
    _ _ u (held ..) hn (fun r => by rw [Band.tent_grow _ hx, Band.tent_grow _ hy]; linarith only [hd]))

omit hr

end Sensor

omit [Finite Λ]

section Interp

variable {r : ℝ} {u v w : Pose}

lemma Band.interp (e : Axis) (z : Λ → K) (t : Temp)
    (hr : r ∈ Set.Icc (0:ℝ) 1) (hw : Pose.Interp r u v w)
    (a b c : Band)
    (ha : (w.size:ℝ)*c.a = (1-r)*(u.size*a.a) + r*(v.size*b.a))
    (hb : (w.size:ℝ)*c.b = (1-r)*(u.size*a.b) + r*(v.size*b.b))
    (hac : a.base t = c.base t) (hbc : b.base t = c.base t) :
    Factor.Interp r (a.factor e z u t) (b.factor e z v t) (c.factor e z w t) := by
  refine Factor.Interp.mul (.of ?_ _) (.cash ?_)
  · refine Layout.Interp.prod (.leg (hw.atBase hr _) (fun i => ?_)) (.leg (hw.atBase hr _) (fun i => ?_))
    · rw [neg_mul, ha]; ring
    · rw [neg_mul, hb]; ring
  · rw [hac, hbc, hw.2]; ring

lemma Band.interp_self (a : Band) (e : Axis) (z : Λ → K) (t : Temp)
    (hr : r ∈ Set.Icc (0:ℝ) 1) (hw : Pose.Interp r u v w) :
    Factor.Interp r (a.factor e z u t) (a.factor e z v t) (a.factor e z w t) :=
  a.interp e z t hr hw _ _ (by rw [hw.2]; ring) (by rw [hw.2]; ring) rfl rfl

lemma Band.base_grow (a : Band) (t : Temp) {x} (hx : x ∈ a.interval) :
    (a.grow x).base t = a.base t := by
  unfold base
  rw [a.grow_a hx, a.grow_b hx, show a.a - x + (a.b + x) = a.a + a.b by ring]

private lemma interp_prod {ι : Type*} {A B C : ι → Factor Point K Λ}
    (s : Finset ι) (h : ∀ i, Factor.Interp r (A i) (B i) (C i)) :
    Factor.Interp r (∏ i ∈ s, A i) (∏ i ∈ s, B i) (∏ i ∈ s, C i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Factor.Interp.refl r (1 : Factor Point K Λ)
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.prod_insert hi]
    exact (h i).mul ih

variable {F : Type} [Field F] [NumberField F] [Places F]
    {A : Type} (s : Sensor F A) (f : Λ → A) (t : Temp)

lemma Sensor.interp (hr : r ∈ Set.Icc (0:ℝ) 1) (hw : Pose.Interp r u v w) :
    Factor.Interp r (s.factor f u t) (s.factor f v t) (s.factor f w t) :=
  (.mul (.record (hw.center hr) _) (interp_prod _ (fun _ => Band.interp_self _ _ _ _ hr hw)))

lemma Sensor.interp_grow (hr : r ∈ Set.Icc (0:ℝ) 1) (i : s.I)
    {x y z : ℝ} (hx : x ∈ (s.band i).interval) (hy : y ∈ (s.band i).interval)
    (e : z = (1-r)*x + r*y) (u : Pose) :
    Factor.Interp r ((s.grow i x).factor f u t) ((s.grow i y).factor f u t)
      ((s.grow i z).factor f u t) := by
  classical
  have hz : z ∈ (s.band i).interval :=
    e.symm ▸ convex_Ioo _ _ hx hy (sub_nonneg.mpr hr.2) hr.1 (sub_add_cancel ..)
  have hw : Pose.Interp r u u u := Pose.interpSize u.center (by ring)
  change Factor.Interp r ((s.patch i ((s.band i).grow x)).factor f u t)
    ((s.patch i ((s.band i).grow y)).factor f u t) ((s.patch i ((s.band i).grow z)).factor f u t)
  dsimp only [patch, factor]
  refine .mul (.refl ..) (interp_prod _ ?_)
  intro j
  by_cases h : j = i
  · subst j
    simp only [Function.update_self]
    apply Band.interp _ _ _ hr hw
    · rw [Band.grow_a _ hx, Band.grow_a _ hy, Band.grow_a _ hz, e]; ring
    · rw [Band.grow_b _ hx, Band.grow_b _ hy, Band.grow_b _ hz, e]; ring
    · rw [Band.base_grow _ _ hx, Band.base_grow _ _ hz]
    · rw [Band.base_grow _ _ hy, Band.base_grow _ _ hz]
  · simp only [Function.update_of_ne h]
    exact .refl ..

end Interp
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
