module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.ScalarKAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Carillon.ScalarWire
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyKmanBridge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyPeterKAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationRender

/-!
# Transfer of the scalar kernel across the zoom dictionary

The input and output fields live on the doubled hemisphere. We use
smooth representatives through the wall, but there is no requirement
that a mirror constraint, differential constraint, etc., must lift.
Instead we transfer the scalar wire, a linear relation, by taking its
image in the zoom calculus. Crucially it retains the weak integral
identity (with zero wall source), hence detection.

Representative independence on closed halves follows from uniqueness
by smooth tests. Thus we can realize smooth input jointly and obtain
joint liftability of all outputs.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Carillon

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false
@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open Ultra ZoomCalc MeasureTheory Set
open scoped ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

variable [Zoom]

abbrev KScore := Bool → KESU → KC
abbrev KTest := KS3 → KC
abbrev KWall := KCyl → KC

def KModels (b : KScore) (B : Hy Score) :=
  ∀ i, ModelsOn (b i) (B i) KESU.half

def KRel (τ : Tap) (b v : KScore) (w : KWall) :=
  ∃ B V : Hy Score, ∃ W : Hy Wall,
    KModels b B ∧ KModels v V ∧ ModelsOn w W univ ∧
      ∀ [UIdx], Rel τ B V W

variable {τ : Tap} {b v : KScore} {w : KWall}

lemma KRel.zero (τ) : KRel τ 0 0 0 :=
  ⟨0, 0, 0, fun _ _ _ _ _ => .zero, fun _ _ _ _ _ => .zero, fun _ _ _ _ => .zero,
    fun [_] => Rel.zero _⟩

lemma KRel.add {a u z} (h : KRel τ a u z) (g : KRel τ b v w) :
    KRel τ (a+b) (u+v) (z+w) :=
  let ⟨A,U,Z,ha,hu,hz,h⟩ := h
  let ⟨B,V,W,hb,hv,hw,g⟩ := g
  ⟨A+B, U+V, Z+W, fun i _ hx _ hp => (ha i hx hp).add (hb i hx hp),
    fun i _ hx _ hp => (hu i hx hp).add (hv i hx hp),
    fun _ hx _ hp => (hz hx hp).add (hw hx hp), fun [_] => h.add g⟩

lemma KRel.smul (h : KRel τ b v w) (c : KC) : KRel τ (c • b) (c • v) (c • w) := by
  obtain ⟨B,V,W,hb,hv,hw,h⟩ := h
  have hc := Reads.rep c
  exact ⟨rep c • B, rep c • V, rep c • W, fun i _ hx _ hp => hc.mul (hb i hx hp),
    fun i _ hx _ hp => hc.mul (hv i hx hp),
    fun _ hx _ hp => hc.mul (hw hx hp), fun [_] => h.smul (rep c)⟩

def khear (b : KScore) := probe (b false) (b true)

def Tap.len : Tap → K
  | .short => K.pi
  | .long => 2*K.pi

lemma Tap.reads (τ : Tap) : Reads τ.len τ.L := by
  cases τ
  · exact .pi_const
  · exact (Reads.ofNat 2).mul .pi_const

def kEcho (b : KScore) (t : K) (φ : KTest) (s : K) :=
  KC.phase (-2*s) * khear b (t-s) (KS3.sine s φ)

structure KWeak (τ : Tap) (b v : KScore) : Prop where
  lifts (i) : LiftsOn (v i) KESU.half
  agrees (t φ) : SmoothZ φ univ →
    khear v t φ = (2*K.pi)⁻¹ • ∫ᶻ s in 0..τ.len, kEcho b t φ s

/-! ## Uniqueness -/

variable [KBridgeTheory]

lemma KWeak.unique {u} (h : KWeak τ b v) (g : KWeak τ b u) (i) :
    EqOn (v i) (u i) KESU.half := by
  rintro ⟨t,q⟩ hq
  let f i p := v i (t,p) - u i (t,p)
  have hf i : LiftsOn (f i) KS3.half :=
    ((h.lifts i).sub (g.lifts i)).comp (.pair (.const t) .id) (fun _ h => h)
  suffices f false q = 0 ∧ f true q = 0 from
    sub_eq_zero.mp (by cases i; exact this.1; exact this.2)
  refine kHalf3_detect (hf false) (hf true) ?_ q hq
  intro φ hφ
  have e := (h.agrees t _ hφ.ofK).trans (g.agrees t _ hφ.ofK).symm
  rw [← integralZ_add, ← sub_eq_zero.mpr e]
  unfold khear probe
  rw [← integralZ_sub]
  refine congrArg (integralZ kHalf3) (funext fun p => ?_)
  simp only [f, Algebra.smul_def, KC.algebraMap_apply]
  ring

section

variable {B : Hy Score} {t : K} {T : Hy ℝ} {φ : KTest} {Φ : Hy Test}

lemma KModels.hear (h : KModels b B) (hc : ∀ [UIdx], Audible B)
    (ht : Reads t T) (hp : ModelsOn φ Φ univ) (hp' : ∀ [UIdx], Continuous Φ) :
    Reads (khear b t φ) (hear B T Φ) := by
  refine reads_kHalf3 (g := duet B T Φ) (f := fun q =>
    b false (t,q) * φ q + b true (t,q) * φ (-q)) ?_ ?_
  · intro q x hx he
    have hq : (t,q) ∈ KESU.half := hx.ks3_z.nonneg he
    exact ((h false hq (ht.pair hx)).mul (hp trivial hx)).add
      ((h true hq (ht.pair hx)).mul (hp trivial hx.ksph_neg))
  · exact .of_forall fun [_] => S3.ci (hc.duet_cont hp' T)

lemma rim_reads_zero {W : Hy Wall}
    (h : ModelsOn (0 : KWall) W univ) (hc : ∀ [UIdx], Continuous W)
    (ht : Reads t T) (hp : ModelsOn φ Φ univ) (hp' : ∀ [UIdx], Continuous Φ) :
    Reads (0 : KC) (rim W T Φ) := by
  rw [← integralZ_zero kArea2]
  refine reads_kArea (g := fun u => W (T,u) * Φ (S3.equator u)) ?_ ?_
  · intro u _ x hx
    have hr : Reads (0 : KC) (W (T,x)) := h trivial (ht.pair hx)
    simpa only [zero_mul] using hr.mul (hp trivial hx.equator)
  · exact .of_forall fun [_] => S3.ci ((hc.comp (continuous_const.prodMk continuous_id)).mul
      (hp'.comp (S3.cd_equator (k := 0)).continuous))

lemma kEcho_models [KS3.SineTheory] {W : Hy Wall}
    (h : KModels b B) (hc : ∀ [UIdx], Audible B)
    (hw : ModelsOn (0 : KWall) W univ) (hw' : ∀ [UIdx], Continuous W)
    (ht : Reads t T) (hp : ModelsOn φ Φ univ) (hp' : ∀ [UIdx], Cm S3 ∞ Φ) :
    ModelsOn (kEcho b t φ) (echo B W T Φ) univ := by
  intro s _ S hs
  have hr : Reads (KC.phase (-2*s)) (phase S) :=
    ((Reads.ofNat 2).neg.mul hs).phase.congr (.of_forall (by
      intro
      unfold phase
      congr 1
      push_cast
      ring))
  have hm := KS3.SineTheory.models hp (.of_forall fun [_] => hp'.continuous)
  have ha : ModelsOn (KS3.sine s φ) (S3.sine S Φ) univ :=
    fun _ _ _ hx => hm trivial (hs.pair hx)
  have hc' [UIdx] : Continuous (S3.sine S Φ) := (S3.cm_sine_fixed le_rfl hp' S).continuous
  have he := (h.hear hc (ht.sub hs) ha hc').sub (rim_reads_zero hw hw' (ht.sub hs) ha hc')
  rw [sub_zero] at he
  exact hr.mul he

end

omit [KBridgeTheory] in
lemma reads_weight {z : KC} {Z : Hy ℂ} (h : Reads z Z) :
    Reads ((2*K.pi)⁻¹ • z) (weight * Z) :=
  (((Reads.ofNat 2).mul .pi_const).inv
    (mul_ne_zero two_ne_zero K.pi_pos.ne')).smul h |>.congr
      (.of_forall (by intro; rw [weight, Complex.real_smul]; push_cast; rfl))

section
variable [KS3.SineTheory] [RenderIntegrationTheory]

lemma KRel.weak (h : KRel τ b v 0) : KWeak τ b v := by
  obtain ⟨B,V,W,hb,hv,hw,h⟩ := h
  refine ⟨fun i => ⟨_,hv i⟩, fun t φ hφ => ?_⟩
  obtain ⟨_,hr⟩ := hφ
  obtain ⟨Φ,hp,_,hp'⟩ := qBridge.exists_smooth hr.liftsOn
    (fun _ _ => ⟨subset_univ _, hr.hol _ trivial⟩)
  have ht := Reads.rep t
  have hm := kEcho_models hb (fun [_] => h.src) hw (fun [_] => h.wall) ht hp hp'
  exact (hv.hear (fun [_] => h.recv) ht hp (fun [_] => hp'.continuous)).eq
    (reads_weight (reads_boxZ_k .zero τ.reads (hm.mono (subset_univ _))
      (.of_forall fun [_] => (cont_echo h.src h.wall hp' _).intervalIntegrable ..)))
    (.of_forall fun [_] => h.weak _ _ hp')

def kWire (τ : Tap) : Wire KC KESU KCyl where
  side := KESU.half
  rel := KRel τ
  zero := KRel.zero τ
  add := KRel.add
  smul := KRel.smul
  detect := by
    rintro b v w h h0 rfl
    have e : KRel τ 0 v 0 :=
      let ⟨B,V,W,hb,hv,hw,h⟩ := h
      ⟨B,V,W,fun i => (hb i).congr (h0 i),hv,hw,h⟩
    exact e.weak.unique (KRel.zero τ).weak

end

/-! ## Rendered scores -/

structure Rendered (r : ℝ) (b : KScore) (B : Hy Score) : Prop where
  nonneg : 0 ≤ r
  regular i : RegularZ r (b i) KESU.half
  models i : ModelsOn (b i) (B i) (kThick r KESU.half)
  tame i : TameE (B i) (kThick r KESU.half)
  tone : ∀ [UIdx], Tone B

lemma exists_render {r} (hr : 0 ≤ r) (hb : ∀ i, RegularZ r (b i) KESU.half) :
    ∃ B, Rendered r b B := by
  have h i := eBridge.exists_model (hb i)
  choose f hf ht hc using h
  exact ⟨fun i => f i, hr, hb, hf, ht, fun [_] i => hc i⟩

lemma exists_render_param [GenericTheory] [KmanTheory]
    {X R : Type} [Reps X R] {s : Set X} {b : X → KScore} {r}
    (hr : 0 ≤ r) (hb : ∀ x ∈ s, ∀ i, RegularZ r (b x i) KESU.half)
    (hl : ∀ i, LiftsOn (fun z => b z.1 i z.2) (s ×ˢ KESU.half)) :
    ∃ F : Hy (R → Score), ∀ x ∈ s, ∀ y : Hy R, Reads x y → Rendered r (b x) (F y) := by
  choose f hf using fun i => (throughSet_kesu hr).liftsOn_param_of (hl i)
    (fun x hx => (hb x hx i).hol)
  let p := max r 0 + 1
  let F : Hy (R → Score) := fun y i =>
    eBridge.realize (stepR p) (fun z => f i (y,z))
  refine ⟨F, fun x hx y hy => ?_⟩
  have h i : ModelsOn (b x i) (F y i) (kThick r KESU.half) ∧
      TameE (F y i) (kThick r KESU.half) := by
    refine eBridge.realizedOn (g := fun z => f i (y,z))
      (fun _ hz _ he => hf i ⟨hx,hz⟩ (hy.pair he)) ?_
      (lt_add_one (max r 0)) (.of_forall (stepR_pos p)) ⟨.rfl,.rfl⟩
    intro z hz
    refine ⟨?_, (hb x hx i).thick.hol _ hz⟩
    obtain ⟨_,hw,hz⟩ := hz
    exact fun _ h => ⟨_,hw,kBall_trans h hz⟩
  exact ⟨hr, hb x hx, fun i => (h i).1, fun i => (h i).2,
    fun [_] _ => eBridge.cm_realize _ _⟩

variable {r : ℝ} {B : Hy Score}

section
variable [GenericTheory]

/-- Local bound on all input jets, uniform through a time halo
containing the finite propagation region. -/
lemma Rendered.local_rate (h : Rendered r b B) (t : K) :
    ∃ p, ∀ i, RateE (B i) ({x | Price 0 (x.1-t)} ∩ KESU.half) p (r+1) := by
  obtain ⟨w,c,hw⟩ := KModel.price_crop (A := K) 0
  let u : Set KESU := ((· + t) '' w) ×ˢ KS3.half
  have cu : CompactZ u :=
    (c.image (LiftsOn.id.add (.const t))).prod compactZ_ks3_half
  obtain ⟨v,cv,hv,hv'⟩ := KModel.sandwich cu (lt_add_one r)
  have mv : v ⊆ kThick r KESU.half := hv'.trans (kThick_mono (fun _ h => h.2))
  choose p hp using fun i => (cv.image ((h.regular i).lifts.mono mv)).exists_price
  let q := min (p false) (p true)
  refine ⟨q, fun i x hx y hy => ?_⟩
  have hx' : x ∈ u := ⟨⟨_,hw _ hx.1,sub_add_cancel ..⟩, hx.2⟩
  have sub : kBall (r+1) x ⊆ v := (kBall_subset_kThick hx').trans hv
  have e := sub.trans mv
  have qp : q ≤ p i := by cases i; exact min_le_left ..; exact min_le_right ..
  exact ((h.tame i).mono e).rate ((h.models i).mono e) (by linarith [h.nonneg])
    (((h.regular i).weaken (lt_add_one r).le).hol _ hx.2)
    (fun _ hz => (hp i _ ⟨_, sub hz, rfl⟩).mono qp) mem_kBall hy

omit [GenericTheory] [KBridgeTheory] in
private lemma local_rep {x : KESU} {y z : Hy ESU} {t : K} {C : ℝ}
    (hy : Reads x y) (hp : Price 0 (x.1-t))
    (hz : ∀ [UIdx], z ∈ ESU.half) (hc : ∀ [UIdx], |z.1-y.1| ≤ C) :
    ∃ q ∈ ({x | Price 0 (x.1-t)} ∩ KESU.half), Reads q z := by
  let d := K.of (z.1-y.1)
  have hd : Reads d (z.1-y.1) := ((Moderate.const C).of_bound
    (.of_abs_le (.of_forall fun [_] => hc.trans (le_abs_self _)))).reads
  have pd : Price 0 d := (Price.real C).of_abs_le
    ((hd.abs.le (.real C) (.of_forall hc)).trans (le_abs_self _))
  refine ⟨(d+x.1,KSph.of z.2), ⟨?_,?_⟩,?_⟩
  · change Price 0 (d+x.1-t)
    rw [add_sub_assoc]; exact pd.add hp
  · exact (KSph.reads_of z.2).ks3_z.nonneg (.of_forall hz)
  · have hr : Reads (d+x.1) z.1 := (hd.add hy.fst).congr (.of_forall (sub_add_cancel ..))
    exact hr.pair (KSph.reads_of z.2)

variable [Gate] [HalfTheory]

lemma Rendered.out_rate (h : Rendered r b B) (τ i a) :
    ∃ p, RateE (ringOut τ B i) (kBall (3*(r+1)) a) p (3*(r+1)) := by
  obtain ⟨p,hp⟩ := h.local_rate a.1
  refine ⟨p - 5*(r+1), fun x hx y hy n => ⟨.of_forall ?_, ?_⟩⟩
  · intro
    exact (tone_ring h.tone τ i).of_le (WithTop.coe_le_coe.mpr le_top) _
  obtain ⟨C,hC⟩ := estimate τ i n
  let z : Hy ESU := (hC _ h.tone y).choose
  have hw : High _ (x.1-a.1) := (mem_kBall_prod.mp hx).1
  obtain ⟨q,hq,hz⟩ := local_rep (z := z) hy (hw.price.mono (by linarith [h.nonneg]))
    (fun [_] => (hC _ h.tone y).choose_spec.1)
    (C := C) (fun [_] => (hC _ h.tone y).choose_spec.2.1)
  have bd j := (hp j hq hz (3*n+5)).2
  have last := (Budget.Bound.const C).mul ((bd false).add (bd true))
  rw [show p-5*(r+1)-n*(3*(r+1)) = p-(↑(3*n+5 : ℕ))*(r+1) by push_cast; ring]
  simp only [one_mul] at last
  exact Budget.Bound.trans (.of_le (.of_forall frNorm_nonneg)
    (.of_forall fun [_] => (hC _ h.tone y).choose_spec.2.2)) last

lemma Rendered.out (h : Rendered r b B) (τ) :
    ∃ v, Rendered (3*(r+1)) v (ringOut τ B) := by
  have hr : 0 ≤ 3*(r+1) := by linarith [h.nonneg]
  have ht i : TameE (ringOut τ B i) (kThick (3*(r+1)) KESU.half) := by
    intro x _
    obtain ⟨_,e⟩ := h.out_rate τ i x
    exact e.tame mem_kBall
  refine ⟨fun i => shadowZ KESU KC (ringOut τ B i), hr,
    fun i => ⟨(ht i).lifts_shadowZ, ?_⟩, fun i => (ht i).models_shadowZ, ht,
    fun [_] => tone_ring h.tone τ⟩
  intro x _
  obtain ⟨_,e⟩ := h.out_rate τ i x
  exact e.hol_shadowZ hr

end

def KTone (b : KScore) := ∀ i, SmoothZ (b i) KESU.half

omit [KBridgeTheory] in
lemma KTone.regular (h : KTone b) (p : ℝ) :
    ∃ r, p ≤ r ∧ ∀ i, RegularZ r (b i) KESU.half := by
  obtain ⟨r,hr,rf⟩ := (h false).exists_regularZ_ge p
  obtain ⟨s,hs,rt⟩ := (h true).exists_regularZ_ge r
  exact ⟨s,hr.trans hs, fun i => by cases i; exact rf.weaken hs; exact rt⟩

omit [KBridgeTheory] in
lemma Rendered.congr [KmanTheory] (h : Rendered r b B) (hv : KTone v)
    (he : ∀ i, EqOn (b i) (v i) KESU.half) : ∃ p, Rendered p v B := by
  obtain ⟨p,hp,hv⟩ := hv.regular r
  have ho := h.nonneg.trans hp
  refine ⟨p,ho,hv, fun i => ((h.models i).mono (kThick_anti hp)).congr ?_,
    fun i => (h.tame i).mono (kThick_anti hp), h.tone⟩
  rintro _ ⟨x,hx,hy⟩
  exact ((throughSet_kesu ho).through x hx).unique
    (((h.regular i).weaken hp).hol x hx) ((hv i).hol x hx) (fun _ h => he i h.2) hy

omit [KBridgeTheory] in
lemma Rendered.kModels (h : Rendered r b B) : KModels b B :=
  fun i => (h.models i).mono subset_kThick

omit [KBridgeTheory] in
lemma Rendered.kTone (h : Rendered r b B) : KTone b :=
  fun i => (h.regular i).smoothZ

def kD (μ : Fin 4) (b : KScore) : KScore := fun i => kEderiv μ (b i)

lemma Rendered.word (h : Rendered r b B) (i is) :
    ModelsOn (kEderivs is (b i)) (Ederivs is (B i)) KESU.half :=
  fun _ hx _ he => (h.tame i).reads (h.models i) (kBall_subset_kThick hx) he is

lemma Rendered.D_models (h : Rendered r b B) (μ) :
    KModels (kD μ b) (D μ B) :=
  fun i => h.word i [μ]

lemma Rendered.wave (h : Rendered r b B) (i) :
    ModelsOn (ChimeK.wave (b i)) (box B i) KESU.half := by
  intro x hx y hy
  have hw μ ν : Reads (kEderiv μ (kEderiv ν (b i)) x)
      (Ederiv μ (Ederiv ν (B i)) y) := h.word i [μ,ν] hx hy
  suffices hr : Reads (ChimeK.wave (b i) x) (square (B i) y) from
    hr.congr (.of_forall fun [_] => square_box h.tone ..)
  have ht : Reads (kEderiv 0 (b i) x) (Ederiv 0 (B i) y) := h.word i [0] hx hy
  have hg := (hw 0 0).add (((Reads.ofNat 4).mul Reads.I).mul ht)
  have hs := Reads.sum
    (g := fun j : Fin 3 => Ederiv j.succ (Ederiv j.succ (B i)) y)
    (s := Finset.univ) (f := fun j : Fin 3 => kEderiv j.succ (kEderiv j.succ (b i)) x)
    (fun j _ => hw ..)
  exact (hg.sub ((Reads.ofNat 3).mul (h.kModels i hx hy))).sub hs

section
omit [KBridgeTheory]

def kEmbed (p : KCyl) : KESU := (p.1,KS3.equator p.2)

lemma kEmbed_surj {x} (h : KESU.z x = 0) : ∃ p, kEmbed p = x := by
  change reQ x.2.1 = 0 at h
  have e := packQ_imQ_reQ x.2.1
  rw [h] at e
  have n := x.2.2
  rw [← e, dot_packQ, zero_mul, add_zero] at n
  exact ⟨(x.1, ⟨_,n⟩), Prod.ext rfl (Subtype.ext e)⟩

lemma kZ_opp (x) : KESU.z (KESU.opposite x) = -KESU.z x := rfl
lemma kZ_embed (p) : KESU.z (kEmbed p) = 0 := rfl

lemma half_mem {x} (h : KESU.z x = 0) : x ∈ KESU.half := h.ge

lemma half_mem_opp {x} (h : KESU.z x = 0) : KESU.opposite x ∈ KESU.half :=
  half_mem (by rw [kZ_opp,h,neg_zero])

lemma reads_embed {p} {P : Hy BCyl} (h : Reads p P) :
    Reads (kEmbed p) (BCyl.embed P) := h.fst.pair h.snd.equator

lemma wall_rep {x} (h : KESU.z x = 0) : ∃ y : Hy ESU, Reads x y ∧ Ev (ESU.z y = 0) := by
  obtain ⟨p,rfl⟩ := kEmbed_surj h
  exact ⟨_,reads_embed (.rep p), .of_forall fun [_] => rfl⟩

lemma half_rep {x} (hx : x ∈ KESU.half) : ∃ y : Hy ESU, Reads x y ∧ Ev (y ∈ ESU.half) := by
  rcases (show 0 ≤ KESU.z x from hx).eq_or_lt with h | h
  · obtain ⟨y,hy,e⟩ := wall_rep h.symm
    exact ⟨y,hy,e.mono fun h => h.ge⟩
  · have hy := Reads.rep x
    exact ⟨_,hy, (Reads.zero.ev_lt hy.snd.ks3_z h).mono fun h => h.le⟩

abbrev KChoir (M : Type) := Bool → KESU → M

variable {M : Type} [AddCommGroup M] [Module K M]

def kJump (b : KChoir M) (μ : Fin 4) (p : KCyl) : M :=
  vecT 0 p.2.val μ • (b false (kEmbed p) - b true (KESU.opposite (kEmbed p)))

def kDelta (τ : Tap) (b : KChoir M) (i : Bool) (x : KESU) : M :=
  (2*K.pi)⁻¹ • (b i x - match τ with
    | .short => -b (!i) (KESU.shift (-τ.len) x)
    | .long => b i (KESU.shift (-τ.len) x))

lemma KModels.kDelta (h : KModels b B) (τ) : KModels (kDelta τ b) (delta τ B) := by
  intro i x hx y hy
  have hr j := h j (show KESU.shift (-τ.len) x ∈ KESU.half from hx) (τ.reads.neg.kesu_shift hy)
  cases τ
  · exact reads_weight ((h i hx hy).sub (hr (!i)).neg)
  · exact reads_weight ((h i hx hy).sub (hr i))

lemma KModels.kJump (h : KModels b B) (μ) :
    ModelsOn (kJump b μ) (jump B μ) univ := by
  intro p _ P hp
  have hv : Reads (vecT 0 p.2.val μ) (vecT 0 P.2.val μ) := by
    refine Fin.cases ?_ (fun i => ?_) μ
    · exact .zero
    · simp only [vecT_succ]
      exact hp.snd.ksph_val.apply i
  have he := reads_embed hp
  exact hv.smul ((h false (half_mem (kZ_embed p)) he).sub
    (h true (half_mem_opp (kZ_embed p)) he.kesu_opposite))

def KMatch (b : KScore) :=
  ∀ x, KESU.z x = 0 → b false x = b true (KESU.opposite x)

lemma KModels.kMatch (h : KModels b B) (hm : ∀ [UIdx], Match B) :
    KMatch b := by
  intro x hx
  obtain ⟨y,hy,hw⟩ := wall_rep hx
  exact (h false (half_mem hx) hy).eq (h true (half_mem_opp hx) hy.kesu_opposite)
    (hw.mono fun h => hm _ h)

lemma KRel.congr {a u} (h : KRel τ b v w)
    (e : ∀ i, EqOn (b i) (a i) KESU.half)
    (e' : ∀ i, EqOn (v i) (u i) KESU.half) :
    KRel τ a u w :=
  let ⟨B,V,W,hb,hv,hw,h⟩ := h
  ⟨B,V,W, fun i => (hb i).congr (e i), fun i => (hv i).congr (e' i), hw, h⟩

end

/-! ## Sharp output theorem -/

structure KReply (τ : Tap) (b v : KScore) : Prop where
  rel : KRel τ b v 0
  jet (μ) : KRel τ (kD μ b) (kD μ v) (kJump b μ)
  seam : KMatch v
  seam_jet (μ) : KMatch (kD μ v)
  equation (i) : EqOn (ChimeK.wave (v i)) (kDelta τ b i) KESU.half

variable [GenericTheory] [Gate] [HalfTheory]

omit [GenericTheory] in
lemma reply {s} (hb : Rendered r b B) (hv : Rendered s v (ringOut τ B)) :
    KReply τ b v where
  rel := ⟨_,_,0,hb.kModels,hv.kModels,fun _ _ _ _ => .zero, fun [_] => weak_ring hb.tone τ⟩
  jet μ := ⟨_,_,_,hb.D_models μ,hv.D_models μ,hb.kModels.kJump μ,
    fun [_] => jet_ring hb.tone τ μ⟩
  seam := hv.kModels.kMatch (fun [_] => (sewing_ring hb.tone τ).val)
  seam_jet μ := (hv.D_models μ).kMatch (fun [_] => (sewing_ring hb.tone τ).der μ)
  equation i _ hx := by
    obtain ⟨_,hy,h⟩ := half_rep hx
    exact (hv.wave i hx hy).eq (hb.kModels.kDelta τ i hx hy)
      (h.mono fun hy => equation_ring hb.tone τ i hy)

lemma exists_reply (τ) (hb : KTone b) : ∃ v, KTone v ∧ KReply τ b v := by
  obtain ⟨_,hr,hb⟩ := hb.regular 0
  obtain ⟨_,hb⟩ := exists_render hr hb
  obtain ⟨v,hv⟩ := hb.out τ
  exact ⟨v,hv.kTone,reply hb hv⟩

variable [KmanTheory] [KS3.SineTheory] [RenderIntegrationTheory]

lemma Rendered.reply (hb : Rendered r b B) (h : KWeak τ b v) (hv : KTone v) :
    ∃ s, Rendered s v (ringOut τ B) := by
  obtain ⟨u,hu⟩ := hb.out τ
  exact hu.congr hv ((Carillon.reply hb hu).rel.weak.unique h)

lemma KWeak.reply (h : KWeak τ b v) (hb : KTone b) (hv : KTone v) :
    KReply τ b v := by
  obtain ⟨_,hr,hb⟩ := hb.regular 0
  obtain ⟨_,hb⟩ := exists_render hr hb
  obtain ⟨_,hv⟩ := hb.reply h hv
  exact Carillon.reply hb hv

lemma liftsOn_reply {X R : Type} [Reps X R] {s : Set X} {b v : X → KScore}
    (hb : ∀ x ∈ s, ∀ i, RegularZ r (b x i) KESU.half)
    (hl : ∀ i, LiftsOn (fun z => b z.1 i z.2) (s ×ˢ KESU.half))
    (hv : ∀ x ∈ s, KTone (v x))
    (he : ∀ x ∈ s, KWeak τ (b x) (v x)) (i) :
    LiftsOn (fun z => v z.1 i z.2) (s ×ˢ KESU.half) := by
  obtain ⟨F,hF⟩ := exists_render_param (le_max_right r 0)
    (fun x hx i => (hb x hx i).weaken (le_max_left _ _)) hl
  refine ⟨fun z => ringOut τ (F z.1) i z.2, fun x hx y hy => ?_⟩
  obtain ⟨_,h⟩ := (hF _ hx.1 y.1 hy.fst).reply (he _ hx.1) (hv _ hx.1)
  exact h.kModels i hx.2 hy.snd

/-! ## Long echo -/

def kDuo {X : Type} (p m : X) : Bool → X
  | false => p
  | true => m

section
omit [KBridgeTheory] [KmanTheory] [KS3.SineTheory] [RenderIntegrationTheory]
  [GenericTheory] [Gate] [HalfTheory]

lemma kTone_kDuo {p m} (hp : SmoothZ p KESU.half) (hm : SmoothZ m KESU.half) :
    KTone (kDuo p m) :=
  fun i => by cases i; exact hp; exact hm

lemma of_sound (h : Sound (b false) (b true) (v false) (v true)) :
    KTone b ∧ KTone v ∧ KWeak .long b v := by
  have hb : KTone b := fun i => by cases i; exact h.plus; exact h.minus
  have hv : KTone v := fun i => by cases i; exact h.vplus; exact h.vminus
  exact ⟨hb, hv, fun i => (hv i).liftsOn, h.weak⟩

end

lemma reply_of_sound (h : Sound (b false) (b true) (v false) (v true)) :
    KReply .long b v :=
  let ⟨hb,hv,h⟩ := of_sound h
  h.reply hb hv

omit [KmanTheory] in
lemma exists_sound {p m} (hp : SmoothZ p KESU.half) (hm : SmoothZ m KESU.half) :
    ∃ u v, Sound p m u v := by
  obtain ⟨v,hv,h⟩ := exists_reply .long (kTone_kDuo hp hm)
  exact ⟨v false,v true,hp,hm,hv false,hv true, fun t q => h.seam (t,q), h.rel.weak.agrees⟩

lemma equation_sound {p m u v} (h : Sound p m u v) :
    EqOn (ChimeK.wave u) (ChimeK.difference p) KESU.half ∧
    EqOn (ChimeK.wave v) (ChimeK.difference m) KESU.half :=
  let e := (reply_of_sound (b := kDuo p m) (v := kDuo u v) h).equation
  ⟨e false,e true⟩

lemma lifts_sound {X R : Type} [Reps X R] {s : Set X} {p m u v : X → ChimeK.Voice}
    (h : ∀ x ∈ s, Sound (p x) (m x) (u x) (v x))
    (hp : ∀ x ∈ s, RegularZ r (p x) KESU.half)
    (hm : ∀ x ∈ s, RegularZ r (m x) KESU.half)
    (lp : LiftsOn (Function.uncurry p) (s ×ˢ KESU.half))
    (lm : LiftsOn (Function.uncurry m) (s ×ˢ KESU.half)) :
    LiftsOn (Function.uncurry u) (s ×ˢ KESU.half) ∧
    LiftsOn (Function.uncurry v) (s ×ˢ KESU.half) := by
  have hr x hx := (of_sound (b := kDuo (p x) (m x)) (v := kDuo (u x) (v x)) (h x hx)).2
  have hl := liftsOn_reply (s := s) (r := r) (b := fun x => kDuo (p x) (m x))
    (v := fun x => kDuo (u x) (v x))
    (fun x hx i => by cases i; exact hp x hx; exact hm x hx)
    (fun i => by cases i; exact lp; exact lm)
    (fun x hx => (hr x hx).1) (fun x hx => (hr x hx).2)
  exact ⟨hl false,hl true⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Carillon
