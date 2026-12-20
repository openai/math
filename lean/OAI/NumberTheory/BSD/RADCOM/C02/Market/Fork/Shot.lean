module

public import OAI.NumberTheory.BSD.RADCOM.C02.Market.Fork.Arsenal
public import OAI.NumberTheory.RankCircuits.DeskTheory.Clock
public import OAI.NumberTheory.RankCircuits.DeskTheory.Push

@[expose] public section
noncomputable section

/-! ## Source: RC DeskTheory.Push -/

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof

open XCfg Filter
open scoped Topology NumberField

variable {S : Scene} {K α β : Type} [Field K]
variable {x y z : XCfg S K α} {s t : ℝ}

lemma mix_shift_sameX (x : XCfg S K α) (t a b : ℝ) :
    Mix t (shift a x) (shift b x) (shift ((1-t)*a+t*b) x) := by
  induction x using XCfg.induction_on with
  | zero => simpa only [map_zero] using Mix.refl _
  | add _ _ ih ih' => simpa only [map_add] using ih.add ih'
  | record p f =>
    simp only [shift_record]
    exact .record _ (mix_site_shift (.refl ..) a b)
  | mask =>
    simp only [shift_mask]
    convert Mix.mask using 2 <;> ring
  | play =>
    simp only [shift_play]
    convert Mix.play using 2 <;> ring

lemma mix_shiftX (h : Mix t x y z) (a b : ℝ) :
    Mix t (shift a x) (shift b y) (shift ((1-t)*a+t*b) z) := by
  induction h with
  | refl x => exact mix_shift_sameX ..
  | add _ _ ih ih' => simpa only [map_add] using ih.add ih'
  | record _ h =>
    simp only [shift_record]
    exact .record _ (mix_site_shift h a b)
  | mask =>
    simp only [shift_mask]
    convert Mix.mask using 2
    ring
  | play =>
    simp only [shift_play]
    convert Mix.play using 2
    ring

lemma mix_scaleX (x : XCfg S K α) (ht : t ∈ Set.Icc 0 1) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Mix t (scale a x) (scale b x) (scale ((1-t)*a+t*b) x) := by
  induction x using XCfg.induction_on with
  | zero => simpa only [map_zero] using Mix.refl _
  | add _ _ ih ih' => simpa only [map_add] using ih.add ih'
  | record p f =>
    simp only [scale_record]
    apply Mix.record
    obtain ⟨A,q,rfl⟩ := Scene.exists_site p
    rw [← A.site_smul ha, ← A.site_smul hb,
      ← A.site_smul (add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) ha) (mul_nonneg ht.1 hb)),
      add_smul, mul_smul, mul_smul]
    exact .apt ..
  | mask =>
    simp only [scale_mask]
    convert Mix.mask using 2 <;> ring
  | play =>
    simp only [scale_play]
    convert Mix.play using 2 <;> ring

/-- Compatibility of `x` with a recession direction `y` and endpoint `z`.
Typically these are matching lists of records and sensors, with sites of
corresponding records in `x` and `y` adding in some apartment to give
the site in `z`. -/
def XPush (x y z : XCfg S K α) : Prop :=
  ∀ t ∈ Set.Ioo (0:ℝ) 1, Mix t (scale (1-t)⁻¹ x) (scale t⁻¹ y) z

namespace XPush

lemma mix (ht : t ∈ Set.Ioo 0 1) (h : XPush (scale (1-t) x) (scale t y) z) :
    Mix t x y z := by
  have hp := ht.1
  have hq := sub_pos.mpr ht.2
  have m := h t ht
  simpa only [scale_scale (inv_pos.mpr hp).le hp.le,
    scale_scale (inv_pos.mpr hq).le hq.le, inv_mul_cancel₀ hp.ne', inv_mul_cancel₀ hq.ne',
    scale_one] using m

lemma add (h : XPush x y z) {x' y' z' : XCfg S K α} (g : XPush x' y' z') :
    XPush (x+x') (y+y') (z+z') :=
  fun t ht => by simpa only [map_add] using (h t ht).add (g t ht)

private lemma mean {t : ℝ} (ht : t ∈ Set.Ioo 0 1) (u v : ℝ) :
    (1-t) * ((1-t)⁻¹ * u) + t * (t⁻¹ * v) = u + v := by
  rw [mul_inv_cancel_left₀ (sub_pos.mpr ht.2).ne', mul_inv_cancel_left₀ ht.1.ne']

lemma along (x : XCfg S K α) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    XPush (scale s x) (scale t x) (scale (s+t) x) := by
  intro r hr
  have hp := (inv_pos.mpr hr.1).le
  have hq := (inv_pos.mpr (sub_pos.mpr hr.2)).le
  rw [scale_scale hq hs, scale_scale hp ht, ← mean hr s t]
  exact mix_scaleX _ ⟨hr.1.le,hr.2.le⟩ (mul_nonneg hq hs) (mul_nonneg hp ht)

lemma stationary (x : XCfg S K α) : XPush x (scale 0 x) x := by
  simpa using along x zero_le_one le_rfl

lemma zero : XPush (0 : XCfg S K α) 0 0 := by
  simpa using stationary (0 : XCfg S K α)

lemma pull (h : XPush x y z) (f : β → α) : XPush (pull f x) (pull f y) (pull f z) :=
  fun r hr => by simpa only [pull_scale] using (h r hr).pull f

lemma prod (h : XPush x y z) {x' y' z' : XCfg S K β} (g : XPush x' y' z') :
    XPush (x.prod x') (y.prod y') (z.prod z') :=
  (h.pull _).add (g.pull _)

lemma shift (h : XPush x y z) (s t : ℝ) :
    XPush (shift s x) (shift t y) (shift (s+t) z) := by
  intro r hr
  rw [scale_shift, scale_shift, ← mean hr s t]
  exact mix_shiftX (h r hr) ..

lemma shift_left (h : XPush x y z) (s : ℝ) : XPush (XCfg.shift s x) y (XCfg.shift s z) := by
  simpa using h.shift s 0

lemma core (f : α → β) (s t : ℝ) :
    XPush (record (K := K) (S.core s) f) (record (S.core t) f) (record (S.core (s+t)) f) := by
  intro r hr
  rw [scale_record, scale_record, Scene.smul_core (inv_pos.mpr (sub_pos.mpr hr.2)).le,
    Scene.smul_core (inv_pos.mpr hr.1).le, ← mean hr s t]
  exact .record _ (.core ..)

lemma mask (b : Band) (f : α → 𝓞 K) (s t u v : ℝ) :
    XPush (mask (S := S) b f s t) (mask b f u v) (mask b f (s+u) (t+v)) := by
  intro r hr
  rw [scale_mask, scale_mask, ← mean hr s u, ← mean hr t v]
  exact .mask

end XPush

variable [Finite α] [Nonempty α]

lemma fees_addX (f : Fees K) (x y : XCfg S K α) : f.total (x+y) = f.total x + f.total y := by
  simp [Fees.total]
  exact add_add_add_comm ..

lemma fees_scaleX (f : Fees K) (x : XCfg S K α) (t : ℝ) : f.total (scale t x) = f.total x := by
  simp [Fees.total,XCfg.scale]

lemma fees_nonnegX (f : Fees K) (x : XCfg S K α) : 0 ≤ f.total x := by
  unfold Fees.total
  apply add_nonneg <;> apply Multiset.sum_nonneg <;> intro r hr
  all_goals obtain ⟨_,_,rfl⟩ := Multiset.mem_map.mp hr
  · exact f.nonneg ..
  · exact f.showFee_nonneg ..

lemma mix_feesX (f : Fees K) (h : Mix t x y z) :
    f.total x = f.total y ∧ f.total x = f.total z := by
  induction h with
  | refl => exact ⟨rfl,rfl⟩
  | add _ _ a b =>
    simp only [fees_addX]
    exact ⟨congrArg₂ _ a.1 b.1,congrArg₂ _ a.2 b.2⟩
  | record => exact ⟨rfl,rfl⟩
  | mask => simp [Fees.total,mask]
  | play => simp [Fees.total]

lemma XPush.fees (h : XPush x y z) (f : Fees K) :
    f.total x = f.total y ∧ f.total x = f.total z := by
  simpa only [fees_scaleX] using mix_feesX f (h (1/2) ⟨by norm_num, by norm_num⟩)

variable [NumberField K] (C : Costs S K)

lemma cost_upperX (v : Flavor K) (hx : x.Valid) :
    C.cost v x ≤ C.cost .cold x + C.fees.total x := by
  have h := le_add_of_nonneg_right (a := C.cost .cold x) (fees_nonnegX C.fees x)
  cases v with
  | cold => exact h
  | fin v => exact (C.fin_le hx v).trans h
  | arch σ => exact C.arch_le hx σ

lemma cost_lowerX (v : Flavor K) (hx : x.Valid) :
    C.cost .cold x ≤ C.cost v x + Fintype.card (Arch K) * C.fees.total x := by
  let f (σ : Arch K) := C.cost (.arch σ) x - C.cost .cold x
  have nn := fees_nonnegX C.fees x
  have h (σ) : f σ ≤ C.fees.total x := sub_le_iff_le_add'.mpr (C.arch_le hx σ)
  cases v with
  | cold => exact le_add_of_nonneg_right (by positivity)
  | fin v =>
    have p : C.cost .cold x - C.cost (.fin v) x ≤ ∑ σ, f σ := by simpa [f] using C.pf hx {v}
    refine sub_le_iff_le_add'.mp (p.trans ?_)
    simpa using (Finset.sum_le_sum (s := Finset.univ) (fun σ _ => h σ))
  | arch σ =>
    have p : 0 ≤ ∑ i, f i := by simpa [f] using C.pf hx ∅
    have e := Finset.single_le_sum (f := fun i => C.fees.total x - f i)
      (fun i _ => sub_nonneg.mpr (h i)) (Finset.mem_univ σ)
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at e
    unfold f at e p
    linarith only [p,e,nn]

private lemma cost_ramp (v : Flavor K) (hx : x.Valid)
    (ht : 0 < t) (hh : t < 1/2) :
    (1-t) * C.cost v (scale (1-t)⁻¹ x) ≤
      (1-2*t) * C.cost v x + t * C.cost v (scale 2 x) := by
  have hp : 0 < 1-t := by linarith only [hh]
  have hq : t/(1-t) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨(div_pos ht hp).le, (div_le_one hp).mpr (by linarith only [hh])⟩
  have two : (0:ℝ) ≤ 2 := by norm_num
  have m := mix_scaleX x hq zero_le_one two
  rw [scale_one,
    show (1 - t/(1-t))*1+t/(1-t)*2 = (1-t)⁻¹ by field_simp; ring] at m
  refine (mul_le_mul_of_nonneg_left (C.convex v hx (hx.scale two) hq m) hp.le).trans_eq ?_
  field_simp
  ring

lemma cost_pushX (v : Flavor K) (hx : x.Valid) (hy : y.Valid)
    (h : XPush x y z) :
    C.cost v z ≤ C.cost v x + C.cost .cold y := by
  let f (t : ℝ) :=
    ((1-2*t) * C.cost v x + t * C.cost v (scale 2 x)) +
    (C.cost .cold y + t * C.fees.total y)
  have cont : Continuous f := by unfold f; fun_prop
  have tends : Tendsto f (𝓝[>] 0) (𝓝 (C.cost v x + C.cost .cold y)) := by
    rw [← show f 0 = C.cost v x + C.cost .cold y by simp [f]]
    exact (cont.tendsto 0).mono_left nhdsWithin_le_nhds
  apply ge_of_tendsto tends
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1/2 by norm_num)] with t ht
  have hp : t < 1 := ht.2.trans (by norm_num)
  have hq := (inv_pos.mpr ht.1).le
  have xi := hx.scale (inv_pos.mpr (sub_pos.mpr hp)).le
  have yi := hy.scale hq
  refine (C.convex v xi yi ⟨ht.1.le,hp.le⟩ (h t ⟨ht.1,hp⟩)).trans ?_
  refine add_le_add (cost_ramp C v hx ht.1 ht.2) ?_
  refine (mul_le_mul_of_nonneg_left (cost_upperX C v yi) ht.1.le).trans_eq ?_
  rw [C.scale hy hq, fees_scaleX, mul_add, mul_inv_cancel_left₀ ht.1.ne']

omit [Finite α] [Nonempty α] [NumberField K] in
lemma good_collapseX (T : XCfg S K α) : (scale 0 T).Good := by
  induction T using XCfg.induction_on <;> simp [*]

lemma cost_collapseX (hx : x.Valid) {f : α → β} (hh : x.Holds 0 f)
    (T : XCfg S K β) :
    C.cost .cold (x + pull f (scale 0 T)) = C.cost .cold x := by
  induction T using XCfg.induction_on generalizing x with
  | zero => simp
  | add u g ih ik =>
    rw [map_add, map_add, ← add_assoc]
    exact (ik (hx.add ((good_pull _).mpr (good_collapseX u))) hh.add).trans (ih hx hh)
  | record p g =>
    rw [scale_record, Scene.zero_smul_site, pull_record]
    exact C.free _ hx (hh.comp g)
  | mask b g =>
    rw [scale_mask, zero_mul, zero_mul, pull_mask, C.mask_zero .cold hx]
    exact C.free _ hx (hh.comp g)
  | play b g =>
    rw [scale_play, zero_mul, zero_mul, pull_play]
    exact C.play_zero .cold hx b (hh.comp g)

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof

/-! ## Source: RC DeskTheory.Shot -/

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof

open XCfg Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {Ω Ω' α β : Type}

/-- Configuration with a charge to be deducted. -/
@[ext]
structure XShot (C : Costs S K) (Ω : Type) where
  cfg : XCfg S K Ω
  q : ℝ

namespace XShot

variable {x y z : XShot C Ω} {s t : ℝ}

instance : Zero (XShot C Ω) := ⟨⟨0,0⟩⟩
instance : Add (XShot C Ω) := ⟨fun x y => ⟨x.cfg+y.cfg,x.q+y.q⟩⟩

@[simp] lemma cfg_zero : (0 : XShot C Ω).cfg = 0 := rfl
@[simp] lemma q_zero : (0 : XShot C Ω).q = 0 := rfl
@[simp] lemma cfg_add : (x+y).cfg = x.cfg + y.cfg := rfl
@[simp] lemma q_add : (x+y).q = x.q + y.q := rfl

instance : AddCommMonoid (XShot C Ω) where
  add_assoc _ _ _ := by ext1 <;> simp [add_assoc]
  zero_add _ := by ext1 <;> simp
  add_zero _ := by ext1 <;> simp
  add_comm _ _ := by ext1 <;> simp [add_comm]
  nsmul := nsmulRec

def pull (f : Ω' → Ω) : XShot C Ω →+ XShot C Ω' where
  toFun x := ⟨XCfg.pull f x.cfg,x.q⟩
  map_zero' := rfl
  map_add' _ _ := by ext1 <;> simp

def prod (x : XShot C Ω) (y : XShot C Ω') : XShot C (Ω × Ω') :=
  pull Prod.fst x + pull Prod.snd y

def shift (s : ℝ) : XShot C Ω →+ XShot C Ω where
  toFun x := ⟨XCfg.shift s x.cfg,x.q⟩
  map_zero' := rfl
  map_add' _ _ := by ext1 <;> simp

def scale (s : ℝ) : XShot C Ω →+ XShot C Ω where
  toFun x := ⟨XCfg.scale s x.cfg,s*x.q⟩
  map_zero' := by ext1 <;> simp
  map_add' _ _ := by ext1 <;> simp [mul_add]

variable {f : Ω' → Ω}

@[simp] lemma cfg_pull : (pull f x).cfg = XCfg.pull f x.cfg := rfl
@[simp] lemma q_pull : (pull f x).q = x.q := rfl

@[simp] lemma cfg_shift : (shift s x).cfg = XCfg.shift s x.cfg := rfl
@[simp] lemma q_shift : (shift s x).q = x.q := rfl

@[simp] lemma cfg_scale : (scale s x).cfg = XCfg.scale s x.cfg := rfl
@[simp] lemma q_scale : (scale s x).q = s * x.q := rfl

@[simp] lemma cfg_prod {y : XShot C Ω'} : (x.prod y).cfg = x.cfg.prod y.cfg := rfl
@[simp] lemma q_prod {y : XShot C Ω'} : (x.prod y).q = x.q + y.q := rfl

@[simp] lemma pull_id : pull id x = x := by ext1 <;> simp
@[simp] lemma shift_zero : shift 0 x = x := by ext1 <;> simp
@[simp] lemma scale_one : scale 1 x = x := by ext1 <;> simp

lemma pull_pull {g : β → Ω'} : pull g (pull f x) = pull (f ∘ g) x := by
  ext1 <;> simp [XCfg.pull_pull]

lemma pull_shift : pull f (shift s x) = shift s (pull f x) := by
  ext1 <;> simp [XCfg.pull_shift]

lemma pull_scale : pull f (scale s x) = scale s (pull f x) := by
  ext1 <;> simp [XCfg.pull_scale]

lemma scale_shift : scale s (shift t x) = shift (s*t) (scale s x) := by
  ext1 <;> simp [XCfg.scale_shift]

lemma shift_shift : shift t (shift s x) = shift (s+t) x := by
  ext1 <;> simp [XCfg.shift_shift]

lemma scale_scale (hs : 0 ≤ s) (ht : 0 ≤ t) : scale s (scale t x) = scale (s*t) x := by
  ext1 <;> simp [XCfg.scale_scale hs ht, mul_assoc]

lemma scale_prod {y : XShot C Ω'} : scale s (x.prod y) = (scale s x).prod (scale s y) := by
  simp [prod,pull_scale]

lemma shift_prod {y : XShot C Ω'} : shift s (x.prod y) = (shift s x).prod (shift s y) := by
  simp [prod,pull_shift]

/-- Lift push to charged configurations. -/
structure Adv (x y z : XShot C Ω) : Prop where
  push : XPush x.cfg y.cfg z.cfg
  q : z.q = x.q + y.q

namespace Adv

lemma add (h : Adv x y z) {a b c : XShot C Ω} (h' : Adv a b c) :
    Adv (x+a) (y+b) (z+c) :=
  ⟨h.push.add h'.push, by simp only [q_add, h.q, h'.q]; abel⟩

lemma along (x : XShot C Ω) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    Adv (scale s x) (scale t x) (scale (s+t) x) :=
  ⟨XPush.along _ hs ht,add_mul ..⟩

lemma stationary (x : XShot C Ω) : Adv x (scale 0 x) x := by
  simpa using along x zero_le_one le_rfl

lemma zero : Adv (0 : XShot C Ω) 0 0 := ⟨XPush.zero, (add_zero _).symm⟩

lemma shift (h : Adv x y z) (s t : ℝ) : Adv (shift s x) (shift t y) (shift (s+t) z) :=
  ⟨h.push.shift s t,h.q⟩

lemma shift_left (h : Adv x y z) (s : ℝ) : Adv (XShot.shift s x) y (XShot.shift s z) :=
  ⟨h.push.shift_left _,h.q⟩

lemma pull (h : Adv x y z) (f : Ω' → Ω) : Adv (pull f x) (pull f y) (pull f z) :=
  ⟨h.push.pull _,h.q⟩

lemma prod (h : Adv x y z) {a b c : XShot C Ω'} (h' : Adv a b c) :
    Adv (x.prod a) (y.prod b) (z.prod c) :=
  (h.pull _).add (h'.pull _)

end Adv

variable [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω']

def bill (x : XShot C Ω) (v : Flavor K) : ℝ :=
  C.cost v x.cfg - x.q

variable (v : Flavor K)

lemma pull_bill (hx : x.cfg.Valid) (e : Ω' ≃ Ω) :
    (pull e x).bill v = x.bill v := by
  simp [bill, C.pull _ hx]

lemma shift_bill (hx : x.cfg.Valid) (s : ℝ) :
    (shift s x).bill v = x.bill v := by
  simp [bill, C.shift _ hx]

lemma scale_bill (hx : x.cfg.Valid) (hs : 0 ≤ s) :
    (scale s x).bill .cold = s * x.bill .cold := by
  simp [bill, C.scale hx hs, mul_sub]

lemma prod_bill (hx : x.cfg.Valid) {y : XShot C Ω'} (hy : y.cfg.Valid) :
    (x.prod y).bill v = x.bill v + y.bill v := by
  simp [bill, C.prod _ hx hy]
  abel

lemma Adv.bill (h : Adv x y z) (hx : x.cfg.Valid) (hy : y.cfg.Valid) :
    z.bill v ≤ x.bill v + y.bill .cold := by
  rw [XShot.bill, XShot.bill, XShot.bill, h.q, sub_add_sub_comm]
  exact sub_le_sub_right (cost_pushX C v hx hy h.push) _

lemma upper (hx : x.cfg.Valid) :
    x.bill v ≤ x.bill .cold + C.fees.total x.cfg := by
  rw [bill,bill, sub_add_eq_add_sub]
  exact sub_le_sub_right (cost_upperX C v hx) _

lemma lower (hx : x.cfg.Valid) :
    x.bill .cold ≤ x.bill v + Fintype.card (Arch K) * C.fees.total x.cfg := by
  rw [bill,bill, sub_add_eq_add_sub]
  exact sub_le_sub_right (cost_lowerX C v hx) _

end XShot

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
