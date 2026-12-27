module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.VectorCost
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.Rank
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.VolScalar
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Precision.Rate
import Mathlib.Analysis.Subadditive


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Germ.Impl

open _root_.CategoryTheory CategoryTheory Filter Real
open Vol Vol.Ban Probe
open scoped ENNReal Topology

variable {S : Probe} {X Y : Ban ℂ S}

def raise (T : X ⟶ X) : ℕ → (X ⟶ X)
  | 0 => 𝟙 _
  | n+1 => raise T n ≫ T

lemma raise_add (T : X ⟶ X) (m n : ℕ) :
    raise T (m+n) = raise T m ≫ raise T n := by
  induction n with
  | zero => simp [raise]
  | succ n ih => rw [← Nat.add_assoc,raise,ih,Category.assoc,← raise]

lemma raise_smul (T : X ⟶ X) (a : ℝ) (n : ℕ) :
    raise (a • T) n = a^n • raise T n := by
  induction n with
  | zero => simp [raise]
  | succ n ih => rw [raise,ih,Linear.smul_comp,Linear.comp_smul,pow_succ,mul_smul,← raise]

variable [S.Saturated]
lemma raise_cost (T : X ⟶ X) (n : ℕ) (L : ℝ) :
    ocost (raise T n) (n*L) ≤ n * ocost T L := by
  induction n with
  | zero => simp [raise,ocost_id]
  | succ n ih =>
    rw [raise,Nat.cast_succ,Nat.cast_succ,add_mul,add_mul,one_mul,one_mul]
    exact (ocost_comp ..).trans (add_le_add ih le_rfl)

abbrev Asym (a : ℕ → ℝ≥0∞) (x : ℝ≥0∞) := Tendsto (fun n => a n / n) atTop (𝓝 x)

lemma Asym.add {a b : ℕ → ℝ≥0∞} {x y} (ha : Asym a x) (hb : Asym b y) :
    Asym (fun n => a n + b n) (x+y) := by
  simpa only [Asym,ENNReal.add_div] using Tendsto.add ha hb

lemma asym_le {a b : ℕ → ℝ≥0∞} {x y} (ha : Asym a x) (hb : Asym b y)
    (h : ∀ n, a n ≤ b n) : x ≤ y :=
  le_of_tendsto_of_tendsto' ha hb (fun n => ENNReal.div_le_div_right (h n) _)

lemma asym_const {c : ℝ≥0∞} (hc : c ≠ ∞) : Asym (fun _ => c) 0 :=
  Precision.Negl.const hc

lemma asym_mul (c : ℝ≥0∞) : Asym (fun n => n*c) c := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [mul_comm, mul_div_assoc, ENNReal.div_self (by positivity) (by simp), mul_one]

def rate (T : X ⟶ X) : ℝ :=
  liminf (fun n => (ocost (raise T n) 0).toReal / n) atTop

lemma rate_spec (hX : X.Finite) (T : X ⟶ X) :
    Tendsto (fun n => (ocost (raise T n) 0).toReal / n) atTop (𝓝 (rate T)) := by
  have h : Subadditive (fun n => (ocost (raise T n) 0).toReal) := by
    intro n m
    dsimp only
    rw [raise_add,← ENNReal.toReal_add (ocost_ne_top hX _ _) (ocost_ne_top hX _ _)]
    refine ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
      ⟨ocost_ne_top hX _ _,ocost_ne_top hX _ _⟩) ?_
    simpa using ocost_comp (raise T n) (raise T m) 0 0
  have t := h.tendsto_lim ⟨0,by rintro _ ⟨_,rfl⟩; positivity⟩
  rwa [rate,t.liminf_eq]

lemma rate_nonneg (hX : X.Finite) (T : X ⟶ X) : 0 ≤ rate T :=
  ge_of_tendsto' (rate_spec hX T) (fun _ => by positivity)

lemma rate_asym (hX : X.Finite) (T : X ⟶ X) (t : ℝ) :
    Asym (fun n => ocost (raise T n) t) (ENNReal.ofReal (rate T)) := by
  have h : Asym (fun n => ocost (raise T n) 0) (ENNReal.ofReal (rate T)) := by
    refine (ENNReal.tendsto_ofReal (rate_spec hX T)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [ENNReal.ofReal_div_of_pos (by positivity),ENNReal.ofReal_natCast,
      ENNReal.ofReal_toReal (ocost_ne_top hX _ _)]
  refine tendsto_of_le_liminf_of_limsup_le ?_ ?_
  · have g := asym_const (ocost_ne_top hX (𝟙 X) (-t))
    rw [← add_zero (liminf _ _)]
    obtain ⟨f,a,b⟩ := exists_seq_tendsto_liminf (f := atTop)
      (u := fun n => ocost (raise T n) t / n)
    refine le_of_tendsto_of_tendsto' (Tendsto.comp h b)
      (a.add (Tendsto.comp g b)) (fun n => ?_)
    simp only [Function.comp_apply,← ENNReal.add_div]
    exact ENNReal.div_le_div_right
      (by simpa using ocost_comp (raise T (f n)) (𝟙 X) t (-t)) _
  · have g := h.add (asym_const (ocost_ne_top hX (𝟙 X) t))
    rw [add_zero] at g
    rw [← Tendsto.limsup_eq g]
    exact limsup_le_limsup (.of_forall fun n => ENNReal.div_le_div_right
      (by simpa using ocost_comp (raise T n) (𝟙 X) 0 t) _)

lemma scale_cost (f : X ⟶ Y) {a : ℝ} (ha : 0 < a) (t : ℝ) :
    ocost (a • f) t = ocost f (t - log a) := by
  apply le_antisymm
  · exact ocost_smul _ _ (by rw [exp_sub,exp_log ha,Real.norm_of_nonneg ha.le,
      mul_div_cancel₀ _ ha.ne'])
  · simpa [ha.ne'] using ocost_smul a⁻¹ (a • f) (s := t) (t := t - log a)
      (by rw [exp_sub,exp_log ha,norm_inv,Real.norm_of_nonneg ha.le,div_eq_inv_mul])

lemma rate_scale (hX : X.Finite) (T : X ⟶ X) {a : ℝ} (ha : 0 < a) (t : ℝ) :
    Asym (fun n => ocost (raise T n) (t - n * log a)) (ENNReal.ofReal (rate (a • T))) := by
  simpa only [raise_smul,scale_cost _ (pow_pos ha _),log_pow]
    using rate_asym hX (a • T) t

lemma asym_dense (f : Y ⟶ X) (hd : range f = ⊤)
    {L : ℝ} (hL : 0 < L) (t : ℝ) :
    Asym (fun n => ocost f (-(n * L+t))) (X.rank * ENNReal.ofReal L) := by
  have hd : X.gauge.cl ((⊤ : Y.obj.Part).image f.hom) = ⊤ := by
    rw [← part_range,hd]; simp
  let r (n : ℕ) := (n : ℝ) * L + t
  have hr : Tendsto (fun n => r n / n) atTop (𝓝 L) := by
    rw [← add_zero L]
    refine (tendsto_const_nhds.add ((tendsto_const_nhds (x := t)).div_atTop
      tendsto_natCast_atTop_atTop)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    unfold r
    rw [add_div,mul_div_cancel_left₀ _ (by positivity)]
  have hrt : Tendsto r atTop atTop := by
    refine (hr.pos_mul_atTop hL tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [div_mul_cancel₀ _ (by positivity)]
  refine (ENNReal.Tendsto.mul ((ocost_limit_dense f hd).comp hrt)
    (.inr ENNReal.ofReal_ne_top) (ENNReal.tendsto_ofReal hr) (.inl (by positivity))).congr' ?_
  filter_upwards [hrt.eventually (eventually_gt_atTop 0), eventually_gt_atTop 0] with n hrn hn
  rw [Function.comp_apply, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast,
      ← mul_div_assoc, ENNReal.div_mul_cancel (by positivity) ENNReal.ofReal_ne_top]

lemma rate_lip (hX : X.Finite) (T : X ⟶ X) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    rate (a • T) ≤ rate (b • T) ∧
    rate (b • T) ≤ rate (a • T) + X.dim * (log b-log a) := by
  rcases hab.eq_or_lt with rfl|hab
  · simp
  have hl := sub_pos.mpr (Real.log_lt_log ha hab)
  have p := rate_scale hX T ha 0
  have q := rate_scale hX T (ha.trans hab) 0
  constructor
  · exact (ENNReal.ofReal_le_ofReal_iff (rate_nonneg hX _)).mp
      (asym_le p q fun n => ocost_mono _ (by gcongr))
  · have r := asym_dense (𝟙 X) (by simp) hl 0
    rw [← ENNReal.ofReal_le_ofReal_iff (add_nonneg (rate_nonneg hX (a • T))
      (mul_nonneg (dim_nonneg X.obj) hl.le)),
      ENNReal.ofReal_add (rate_nonneg hX _) (mul_nonneg (dim_nonneg X.obj) hl.le),
      ENNReal.ofReal_mul (dim_nonneg X.obj), hX.ofReal_dim]
    refine asym_le q (p.add r) fun n => ?_
    convert ocost_comp (raise T n) (𝟙 X) (0-n*log a) (-(n*(log b-log a)+0)) using 2
    · simp
    · ring

/-!
## Dense intertwiners

To transfer a power estimate along a contraction `f`, first impose
that an input is in the ball of radius exp(−t) minus the image of
the unit ball. By shear the cost of this *plus* shrinking cost on f
is bounded by shrinking cost on the target ball of radius two.
-/
private lemma pass (f : X ⟶ Y) (hf : ocost f 0 = 0)
    (T : X ⟶ X) (U : Y ⟶ Y) (eq : T ≫ f = f ≫ U) (t : ℝ) :
    ocost U (log 2) + ocost f (-t) ≤
      ocost (𝟙 Y) (-(t+log 2)) + (ocost T 0 + ocost U t) := by
  let A := Y.ball 1
  let B := (X.ball 1).image f.hom
  let C := Y.ball (exp (-t))
  have sh : h A (C-B) + ocost f (-t) ≤ ocost (𝟙 Y) (-(t+log 2)) := by
    rw [ocost_eq,ocost_scaled _ _ (by norm_num : (0 : ℝ) < 2)]
    have e : exp (-(t+log 2)) * 2 = exp (-t) := by
      rw [neg_add',exp_sub,exp_log (by norm_num)]; ring
    rw [e]
    refine (h_shear A B C).trans (h_mono_left ?_ C)
    simp only [id_hom,RAb.Part.image_id]
    rw [le_iff_emem]
    intro x hx
    obtain ⟨a,ha,b,hb,rfl⟩ := E.mem_add.mp hx
    obtain ⟨b,hb',rfl⟩ := E.mem_image.mp hb
    exact (((ha.bd zero_le_one).add ((hb'.bd zero_le_one).contract hf)).mono (by norm_num)).mem

  refine le_trans ?_ (add_le_add sh le_rfl)
  rw [add_right_comm (h _ _)]
  refine add_le_add (ocost_le_iff_pay.mpr ?_) le_rfl
  intro y hy
  refine (hy.mem.pay (C-B)).bind fun p hp => ?_
  obtain ⟨z,hz,w,hw,e⟩ := E.mem_sub.mp hp
  obtain ⟨x,hx,rfl⟩ := E.mem_image.mp hw
  refine ((hx.bd zero_le_one).pay_one T 0).bind fun q hq => ?_
  refine (((hz.bd (exp_pos _).le).op q).pay U t).map fun r hr => ?_
  rw [mul_smul,mul_smul,← e,smul_sub,smul_sub,map_sub,op_act,op_act,
    ← comp_act,← eq,comp_act]
  have b := hq.op r
  rw [op_act] at b
  exact (hr.sub (b.contract hf)).mono (by rw [← exp_add,exp_log (by norm_num)]; norm_num)

lemma rate_pass (hX : X.Finite) (hY : Y.Finite) (f : X ⟶ Y)
    (hf : ocost f 0 = 0) (hd : range f = ⊤)
    (T : X ⟶ X) (U : Y ⟶ Y) (eq : T ≫ f = f ≫ U) :
    rate U ≤ rate T := by
  have pow (n : ℕ) : raise T n ≫ f = f ≫ raise U n := by
    induction n with
    | zero => simp [raise]
    | succ n ih => rw [raise,Category.assoc,eq,← Category.assoc,ih,Category.assoc,← raise]
  rw [← ENNReal.ofReal_le_ofReal_iff (rate_nonneg hX T),← add_zero (ENNReal.ofReal (rate T))]
  refine ge_of_tendsto ((ocost_tendsto U).const_add _) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  let d := Y.rank * ENNReal.ofReal L
  have nd : d ≠ ∞ := ENNReal.mul_ne_top hY.rank_ne_top ENNReal.ofReal_ne_top
  rw [← ENNReal.add_le_add_iff_left nd,add_comm d (ENNReal.ofReal (rate U))]
  refine asym_le ((rate_asym hY U (log 2)).add (asym_dense f hd hL 0))
    ((asym_dense (𝟙 Y) (by simp) hL (log 2)).add ((rate_asym hX T 0).add (asym_mul _)))
    (fun n => ?_)
  rw [add_zero]
  exact (pass f hf _ _ (pow n) _).trans
    (add_le_add le_rfl (add_le_add le_rfl (raise_cost U n L)))

/-! ## Volume calculation -/

open RAb

structure Expansive (T : X ⟶ X) : Prop where
  iso : IsIso T.hom
  global : X.ball 1 ≤ (X.ball 1).image T.hom

lemma expansive (T U : X ⟶ X) (a : U ≫ T = 𝟙 _) (b : T ≫ U = 𝟙 _)
    (c : ocost U 0 = 0) : Expansive T := by
  refine ⟨⟨U.hom,by rw [← comp_hom,b]; rfl,by rw [← comp_hom,a]; rfl⟩,?_⟩
  rw [le_iff_emem]
  intro x hx
  refine E.mem_image.mpr ⟨_,((hx.bd zero_le_one).contract c).mem,?_⟩
  rw [← comp_act,a,id_act]

lemma expansive_pow (hX : X.Finite) {T : X ⟶ X} (hT : Expansive T) (n : ℕ) :
    Expansive (raise T n) ∧ logDet (raise T n).hom = n*logDet T.hom := by
  have := hT.iso
  induction n with
  | zero =>
    rw [raise]
    exact ⟨⟨by rw [id_hom]; infer_instance, by simp⟩,by simp [hX.lc.logDet_id]⟩
  | succ n ih =>
    have := ih.1.iso
    rw [raise]
    refine ⟨⟨by rw [comp_hom]; infer_instance,?_⟩,?_⟩
    · rw [comp_hom,Part.image_comp]
      exact hT.global.trans (Part.image_mono _ ih.1.global)
    rw [comp_hom,hX.lc.logDet_comp,ih.2,Nat.cast_succ,add_mul,one_mul]

private lemma pin (hX : X.Finite) {T : X ⟶ X} (hT : Expansive T) {t : ℝ} (ht : t ≤ 0) :
    logDet T.hom - X.dim*t ≤ (ocost T t).toReal ∧
      (ocost T t).toReal ≤ logDet T.hom - X.dim*t + X.dim * log 2 := by
  have := hT.iso
  let A := (X.ball 1).image T.hom
  let B := X.ball (exp t)
  have c : (h A B : EReal) = ↑(ocost T t).toReal := by
    rw [EReal.coe_ennreal_toReal (ocost_ne_top hX _ _),ocost_eq]
  have v : volAt X.ballOrigin B = ↑(X.dim*t) := by
    rw [hX.volAt_ball (exp_pos t),log_exp]
  constructor
  · have p := volAt_le (A := A) (S := B) X.ballOrigin
      (.inl (hX.finiteVol (exp_pos t)).ne_bot)
    rw [c,v,hX.lc.volAt_image _ X.ballOrigin,hX.ball_norm,zero_add,
      add_sub_cancel_right,← EReal.coe_add,EReal.coe_le_coe_iff] at p
    linarith
  · have e : A - B ≤ (X.ball 2).image T.hom := by
      refine (Part.sub_mono le_rfl
        ((X.gauge.ball_mono (exp_le_one_iff.mpr ht)).trans hT.global)).trans ?_
      rw [← Part.image_sub]
      apply Part.image_mono
      rw [sub_eq_add_neg]
      simpa [ball,one_add_one_eq_two] using X.gauge.add_ball zero_le_one zero_le_one
    have p := (hX.lc.pad_sub_volAt _ A B).trans (volAt_mono X.ballOrigin e)
    rw [c,v,hX.lc.volAt_image _ X.ballOrigin,hX.volAt_ball,add_sub_cancel_right] at p
    · rw [← EReal.coe_add,← EReal.coe_add,EReal.coe_le_coe_iff] at p
      linarith
    · norm_num

lemma rate_expansive_smul (hX : X.Finite) {T : X ⟶ X} (hT : Expansive T)
    {a : ℝ} (ha : 1 ≤ a) :
    rate (a • T) = logDet T.hom + X.dim * log a := by
  let d := logDet T.hom + X.dim * log a
  let c := X.dim * log 2
  have e (n : ℕ) :
      n*d ≤ (ocost (raise (a • T) n) 0).toReal ∧
      (ocost (raise (a • T) n) 0).toReal ≤ n*d + c := by
    obtain ⟨h,r⟩ := expansive_pow hX hT n
    have p := pin hX h (neg_nonpos.mpr
      (mul_nonneg (Nat.cast_nonneg n) (log_nonneg ha)))
    rw [r,show n*logDet T.hom - X.dim*-(n*log a) = n*d by unfold d; ring] at p
    rwa [raise_smul,scale_cost _ (pow_pos (by linarith) _),log_pow,zero_sub]
  have s : Tendsto (fun n : ℕ => d+c/n) atTop (𝓝 d) := by
    simpa using Tendsto.const_add d ((tendsto_const_nhds (x := c)).div_atTop
      tendsto_natCast_atTop_atTop)
  refine tendsto_nhds_unique (rate_spec hX _)
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds s ?_ ?_) <;>
    filter_upwards [eventually_gt_atTop 0] with n hn
  · rw [le_div_iff₀ (by positivity),mul_comm]; exact (e n).1
  · rw [div_le_iff₀ (by positivity),add_mul,div_mul_cancel₀ _ (by positivity),mul_comm]
    exact (e n).2

lemma rate_expansive (hX : X.Finite) {T : X ⟶ X} (hT : Expansive T) :
    rate T = logDet T.hom := by
  simpa using rate_expansive_smul hX hT le_rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Germ.Impl
