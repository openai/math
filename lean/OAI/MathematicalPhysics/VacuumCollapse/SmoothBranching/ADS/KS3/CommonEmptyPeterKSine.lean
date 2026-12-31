module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyPeterKAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyKmanBridge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKPolar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationRender
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.S3.CommonEmptyPeterSine
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Sine in the zoom field

We use the same integral formula as on the real sphere. This commutes
with continuous representatives. When `t` is fixed we can transfer
commutation with frame derivatives using the bridge dictionary. To
differentiate twice in `t` itself, transfer the real ODE in primitive
form.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KS3

set_option autoImplicit false

public section
noncomputable section

open Ultra ZoomCalc MeasureTheory Set
open scoped ContDiff
open scoped FastInstances

variable [Zoom]

variable {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]

lemma sine_zero (f : KS3 → B) : sine 0 f = 0 := by
  ext; rw [sine, K.sin_zero, zero_smul]; rfl

lemma sine_pi (f : KS3 → B) (t : K) (q : KS3) :
    sine (t+K.pi) f q = -sine t f (-q) := by
  have h (u : KS2) : polar (-t) u * -q = polar (-(t+K.pi)) u * q :=
    let hu := Reads.rep u
    let hq := Reads.rep q
    let ht := Reads.rep t
    ((ht.neg.polar hu).mul hq.ksph_neg).eq (((ht.add .pi_const).neg.polar hu).mul hq)
      (.of_forall (by
        intro
        rw [show -rep t = -(rep t + Real.pi) + Real.pi by ring,
          S3.polar_opposite, S3.antipode_mul, S3.mul_antipode]
        exact Subtype.ext (neg_neg (Subtype.val _))))
  simp only [sine, h, K.sin_add, K.cos_pi, K.sin_pi, mul_neg_one, mul_zero, add_zero, neg_smul]

lemma sine_periodic (f : KS3 → B) {n} (hn : IntK n) (t) : sine (t+2*K.pi*n) f = sine t f := by
  have h : KC.phase (t+2*K.pi*n) = KC.phase t := by
    rw [KC.phase_add, ← KC.wave, hn.wave_eq_one, mul_one]
  have hs := congrArg KC.im h; simp only [KC.phase_im] at hs
  have hc := congrArg KC.re h; simp only [KC.phase_re] at hc
  ext
  have hp (u : KS2) : polar (-(t+2*K.pi*n)) u = polar (-t) u := by
    apply Subtype.ext; simp only [val_polar, K.sin_neg, K.cos_neg, hs, hc]
  simp only [sine, hs, hp]

/-! ## Continuous transfer -/

variable [KBridgeTheory]
variable {S : Type} [Reps B S] [NormedAddCommGroup S] [NormedSpace ℝ S] [RepsCart B S]
variable {f : KS3 → B} {g : Hy (S3 → S)}

attribute [local instance] S3.topGroup

lemma reads_mean (hf : ModelsOn f g univ) (hc : Ev (Continuous g))
    {u : KS2 → KS3} {v : Hy (S2 → S3)} (hu : ModelsOn u v univ)
    (hv : Ev (Continuous v)) :
    Reads (∫ᶻ n, f (u n) ∂kProb2) (∫ n, g (v n) ∂prob2) :=
  reads_kProb (g := fun n => g (v n)) (fun _ _ _ h => hf trivial (hu trivial h))
    ((hc.and hv).mono fun ⟨h,k⟩ => (h.comp k).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))

lemma reads_sine (hf : ModelsOn f g univ) (hc : Ev (Continuous g))
    {t : K} {q : KS3} {s : Hy ℝ} {p : Hy S3} (ht : Reads t s) (hq : Reads q p) :
    Reads (sine t f q) (S3.sine s g p) :=
  ht.sin.smul (reads_mean hf hc (u := fun n => polar (-t) n * q)
    (v := fun n => S3.polar (-s) n * p)
    (fun _ _ _ h => (ht.neg.polar h).mul hq)
    (.of_forall ((S3.continuous_polar_of continuous_const continuous_id).mul continuous_const)))

lemma sine_left (hf : Lifts f) (t q) :
    sine t f q = t.sin • ∫ᶻ n, f (polar t n * q) ∂kProb2 := by
  have ht := Reads.rep t
  have hq := Reads.rep q
  obtain ⟨g,hf,hc⟩ := continuous_model_ksph hf
  exact (reads_sine hf hc ht hq).eq (ht.sin.smul (reads_mean hf hc
    (u := fun n => polar t n * q) (v := fun n => S3.polar (rep t) n * rep q)
    (fun _ _ _ h => (ht.polar h).mul hq)
    (.of_forall ((S3.continuous_polar_of continuous_const continuous_id).mul continuous_const))))
    (.of_forall (S3.sine_left ..))

lemma sine_right (hf : Lifts f) (t q) :
    sine t f q = t.sin • ∫ᶻ n, f (q * polar t n) ∂kProb2 := by
  have ht := Reads.rep t
  have hq := Reads.rep q
  obtain ⟨g,hf,hc⟩ := continuous_model_ksph hf
  exact (reads_sine hf hc ht hq).eq (ht.sin.smul (reads_mean hf hc
    (u := fun n => q * polar t n) (v := fun n => rep q * S3.polar (rep t) n)
    (fun _ _ _ h => hq.mul (ht.polar h))
    (.of_forall (continuous_const.mul (S3.continuous_polar_of continuous_const continuous_id)))))
    (.of_forall (S3.sine_right ..))

lemma lifts_sine (hf : Lifts f) : Lifts (fun x : KESU => sine x.1 f x.2) := by
  obtain ⟨g,hf,hc⟩ := continuous_model_ksph hf
  exact ⟨fun x => S3.sine x.1 g x.2, fun _ _ _ h => reads_sine hf hc h.fst h.snd⟩

lemma sine_adjoint {f g : KS3 → KC} (hf : Lifts f) (hg : Lifts g) (t) :
    ∫ᶻ p, sine t f p * g p ∂kArea3 = ∫ᶻ p, f p * sine t g p ∂kArea3 := by
  obtain ⟨u,hf,hu⟩ := continuous_model_ksph hf
  obtain ⟨v,hg,hv⟩ := continuous_model_ksph hg
  have ht := Reads.rep t
  exact (reads_kArea
    (f := fun p => sine t f p * g p) (g := fun p => S3.sine (rep t) u p * v p)
    (fun _ _ _ h => (reads_sine hf hu ht h).mul (hg trivial h))
    ((hu.and hv).mono fun ⟨a,b⟩ =>
      S3.ci ((S3.cm_sine_fixed (by simp) (cm_zero.mpr a) _).continuous.mul b))).eq
    (reads_kArea (f := fun p => f p * sine t g p) (g := fun p => u p * S3.sine (rep t) v p)
      (fun _ _ _ h => (hf trivial h).mul (reads_sine hg hv ht h))
      ((hu.and hv).mono fun ⟨a,b⟩ =>
        S3.ci (a.mul (S3.cm_sine_fixed (by simp) (cm_zero.mpr b) _).continuous)))
    ((hu.and hv).mono fun ⟨a,b⟩ => S3.sine_adjoint a b _)

/-! ## Smooth transfer -/

section
variable {n m : ℕ} {A : Type} {M : Mfd n} [Arcs A] [KClose A] [Reps A M]
    (F : FrameBridge A M m) [F.Law] {u : A → B} {v : Hy (M → S)}

omit [KBridgeTheory] in
lemma smooth_model (h : SmoothZ u univ) :
    ∃ v : Hy (M → S), ModelsOn u v univ ∧ F.Tame v univ ∧ ∀ [UIdx], Cm M ∞ v :=
  let ⟨_, h⟩ := h
  F.exists_smooth h.liftsOn fun _ _ => ⟨subset_univ _, h.hol _ trivial⟩

omit [KBridgeTheory] in
lemma transfer_commutator
    (L : (A → B) → A → B) (D : Hy ((M → S) → M → S))
    (hcomm : ∀ [UIdx] (w : M → S), Cm M ∞ w →
      Cm M ∞ (D w) ∧ ∀ i, frD M F.fr i (D w) = D (frD M F.fr i w))
    (hmodels : ∀ (a : A → B) (b : Hy (M → S)), ModelsOn a b univ →
      (∀ [UIdx], Cm M ∞ b) → ModelsOn (L a) (D b) univ)
    (hu : ModelsOn u v univ) (ht : F.Tame v univ) (hc : ∀ [UIdx], Cm M ∞ v) :
    (∀ is, ModelsOn (F.kDs is (L u)) (frDs M F.fr is (D v)) univ) ∧
    (∀ i, F.kD i (L u) = L (F.kD i u)) := by
  have hc' [UIdx] (is) : Cm M ∞ (frDs M F.fr is v) := hc.frDs F.frame is (WithTop.coe_le_coe.mpr le_top)
  have e [UIdx] (is) : frDs M F.fr is (D v) = D (frDs M F.fr is v) := by
    induction is with
    | nil => rfl
    | cons i is ih =>
      change frD M F.fr i (frDs M F.fr is (D v)) = _
      rw [ih, (hcomm _ (hc' is)).2]
      rfl
  have hw (is) : ModelsOn (L (F.kDs is u)) (frDs M F.fr is (D v)) univ := by
    simp only [e]
    exact hmodels _ _ (ht.models hu (fun _ _ => ⟨0, subset_univ _⟩) is)
      (fun [_] => hc' is)
  have ht' : F.Tame (D v) univ := by
    refine .of_word fun a _ x hx => ⟨fun k => ?_, fun is => (hw is trivial hx).moderate_norm⟩
    exact .of_forall (fun [_] => (hcomm _ hc).1.of_le (WithTop.coe_le_coe.mpr le_top) _)
  have hd := ht'.models (hmodels u v hu hc) (fun _ _ => ⟨0, subset_univ _⟩)
  exact ⟨hd, fun i => funext fun a =>
    (hd [i] trivial (.rep a)).uniq (hw [i] trivial (.rep a))⟩

end

lemma sine_commutator
    (hf : ModelsOn f g univ) (ht : TameQ g univ) (hc : ∀ [UIdx], Cm S3 ∞ g)
    {t : K} {s : Hy ℝ} (hs : Reads t s) :
    (∀ is, ModelsOn (kQderivs is (sine t f)) (Qderivs is (S3.sine s g)) univ) ∧
    (∀ i, kQderiv i (sine t f) = sine t (kQderiv i f)) :=
  transfer_commutator qBridge (sine t) (S3.sine s)
    (fun _ h => ⟨S3.cm_sine_fixed le_rfl h _, fun i =>
      S3.Qderiv_sine (h.of_le (by decide)) i s⟩)
    (fun _ _ h hc _ _ _ => reads_sine h (.of_forall (fun [_] => hc.continuous)) hs)
    hf ht hc

lemma kQderiv_sine (hf : SmoothZ f univ) (i t) :
    kQderiv i (sine t f) = sine t (kQderiv i f) :=
  let ⟨_,hf,ht,hc⟩ := smooth_model qBridge hf
  (sine_commutator hf ht hc (.rep t)).2 i

lemma kEderiv_sine {u : KESU → B} (hu : SmoothZ u univ) (i s t p) :
    kEderiv i (fun x => sine s (fun q => u (x.1,q)) x.2) (t,p) =
      sine s (fun q => kEderiv i u (t,q)) p := by
  obtain ⟨_,hu,ht,hc⟩ := smooth_model eBridge hu
  refine congrFun ((transfer_commutator eBridge
    (fun f x => sine s (fun q => f (x.1,q)) x.2)
    (fun g x => S3.sine (rep s) (fun q => g (x.1,q)) x.2) ?_ ?_ hu ht hc).2 i) (t,p)
  · intro _ _ h
    exact ⟨S3.cm_sine_eval le_rfl ESU.reg
      (h.comp ((cd_fst ESU.reg).fst.prodMk (cd_snd S3.reg))) cm_const (cd_snd S3.reg),
        fun j => funext fun _ => S3.Ederiv_sine (h.of_le (by decide)) j (rep s) _ _⟩
  · intro f g h hc x _ y hx
    exact reads_sine (f := fun q => f (x.1,q)) (g := fun q => g (y.1,q))
      (fun _ _ _ hp => h trivial (hx.fst.pair hp))
      (.of_forall fun [_] => hc.continuous.comp (continuous_const.prodMk continuous_id))
      (.rep s) hx.snd

section
variable [IntegrationTheory] [RenderIntegrationTheory]

omit [KBridgeTheory] in
lemma transfer_primitive {w : K → B} {v v' : Hy (ℝ → S)} {b : B}
    (hw : ModelsOn w v' univ) (hb : Reads b (v 0))
    (hd : ∀ [UIdx] (x), HasDerivAt v (v' x) x) (hc : ∀ [UIdx], Continuous v') :
    ∃ u, ModelsOn u v univ ∧ ∀ t, HasDifZ u t 1 (w t) := by
  have : FiniteDimensional ℝ S := RepsCart.finiteDimensional (A := B)
  refine ⟨fun t => (∫ᶻ r in 0..t, w r) + b, ?_, ?_⟩
  · intro t _ x hx
    refine ((reads_boxZ_k .zero hx (hw.mono (subset_univ _))
      (.of_forall fun [_] => hc.intervalIntegrable ..)).add hb).congr (.of_forall ?_)
    intro
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      (hc.intervalIntegrable ..), sub_add_cancel]
  · intro t
    have h := hasDifZ_primitive (a := 0) (b := t) (show Lifts w from ⟨_,hw⟩)
      (subset_univ _) .univ
    simpa only [add_zero] using h.add (HasDifZ.const b)

lemma wave_ivp (hf : SmoothZ f univ) (q) :
    slopeSine 0 f q = f q ∧
    ∀ t, HasDifZ (fun s => slopeSine s f q) t 1 (lap (sine t f) q - sine t f q) := by
  have : FiniteDimensional ℝ S := RepsCart.finiteDimensional (A := B)
  obtain ⟨g,hf,ht,hc⟩ := smooth_model qBridge hf
  have hq := Reads.rep q
  have he [UIdx] : Cm S3 2 g := hc.of_le (by decide)
  have hw : ModelsOn (fun t => lap (sine t f) q - sine t f q)
      (fun t => S3.lap (S3.sine t g) (rep q) - S3.sine t g (rep q)) univ := by
    intro t _ x hx
    have h := (sine_commutator hf ht hc hx).1
    refine Reads.sub ?_ (reads_sine hf (.of_forall fun [_] => hc.continuous) hx hq)
    simp only [lap, S3.lap, Finset.sum_apply]
    exact Reads.sum (g := fun i => Qderivs [i,i] (S3.sine x g) (rep q))
      (fun i _ => h [i,i] trivial hq)
  have hz : Reads (f q) (S3.slopeSine 0 g (rep q)) :=
    (hf trivial hq).congr (.of_forall fun [_] => by rw [S3.slopeSine_zero hc.continuous])
  obtain ⟨v,hv,hv'⟩ := transfer_primitive (v := fun t => S3.slopeSine t g (rep q))
    hw hz (fun t => S3.wave he _ _) (by
      intro
      have h := S3.cm_slopeSine (r := 1) (by decide) le_rfl he
      have h' := h.frD ESU.isDFrame 0 (r := 0) (by decide)
      exact (h'.continuous.comp (continuous_id.prodMk continuous_const)).congr
        (fun x => (hasDerivAt_Ederiv (h (x,rep q))).unique (S3.wave he x _)))
  obtain ⟨u,hu,hu'⟩ := transfer_primitive (v := fun t => S3.sine t g (rep q))
    hv (reads_sine hf (.of_forall fun [_] => hc.continuous) .zero hq)
    (fun t => S3.hasDerivAt_sine (he.of_le (by decide)) _ _)
    (fun [_] => continuous_iff_continuousAt.mpr fun t => (S3.wave he t _).continuousAt)
  have eu : u = fun t => sine t f q := funext fun t =>
    (hu trivial (.rep t)).uniq (reads_sine hf (.of_forall fun [_] => hc.continuous) (.rep t) hq)
  rw [eu] at hu'
  have ev : (fun t => slopeSine t f q) = v := funext fun t => (hu' t).difZ
  exact ⟨(congrFun ev 0).trans ((hv trivial .zero).uniq hz), ev.symm ▸ hv'⟩

end

/-! ## Sharp width -/

omit [KBridgeTheory] in
lemma hol_polar_neg [KmanTheory] [KPolarAPI] (u : KS2) {r} (hr : 0 ≤ r) (t) :
    Hol (fun s => polar (-s) u) (kBall r t) ∧
    MapsTo (fun s => polar (-s) u) (kBall r t) (kBall r (polar (-t) u)) := by
  simp only [polar_exp]
  have h : MapsTo (fun s : K => -s • u.1) (kBall r t) (kBall r (-t • u.1)) := by
    rintro s ⟨p,hp,h⟩
    change Price p (s-t) at h
    refine ⟨p,hp,?_⟩
    change Price p (-s • u.1 - -t • u.1)
    rw [← sub_smul, neg_sub_neg, ← neg_sub]
    simpa only [add_zero] using h.neg.smul (exactPrice_ksph_val u).price
  exact ⟨((regularZ_exp.weaken hr).hol _ trivial).comp
    (Hol.id.neg.smul (.const _)) h,
    fun _ hs => (tightZ_exp (-t • u.1)).mapsTo hr _ (by
      simp only [mem_ofPred_eq]
      rw [sub_self]
      exact .zero) (h hs)⟩

variable [IntegrationTheory] [GenericTheory] [KmanTheory] [KPolarAPI] [ElemTheory]

lemma regular_sine_param {α β : Type} [Arcs α] [KClose α] [Reps α β]
    {f : α × KS3 → B} {s : Set α} {r} (hr : 0 ≤ r)
    (hf : RegularZ r f (s ×ˢ univ)) :
    RegularZ r (fun x : α × KESU => sine x.2.1 (fun p => f (x.1,p)) x.2.2)
      (s ×ˢ univ) := by
  let g (x : α × KESU) (u : KS2) := f (x.1, polar (-x.2.1) u * x.2.2)
  have hl : LiftsOn (Function.uncurry g) (kThick r (s ×ˢ univ) ×ˢ kProb2.set) := by
    refine hf.lifts.comp
      (f := fun z : (α × KESU) × KS2 =>
        (z.1.1, polar (-z.1.2.1) z.2 * z.1.2.2)) ?_ ?_
    · exact ⟨fun z => (z.1.1, S3.polar (-z.1.2.1) z.2 * z.1.2.2), fun _ _ _ h =>
        h.fst.fst.pair ((h.fst.snd.fst.neg.polar h.snd).mul h.fst.snd.snd)⟩
    · rintro _ ⟨⟨x,hx,h⟩,_⟩
      exact ⟨(x.1,_), ⟨hx.1,trivial⟩, mem_kBall_prod.mpr ⟨(mem_kBall_prod.mp h).1, mem_kBall⟩⟩
  have hs := regularZ_sin.weaken hr
  constructor
  · exact (hs.liftsOn.comp LiftsOn.id.snd.fst (mapsTo_univ _ _)).smul
      (hl.integralZ_finite (f := g))
  intro x hx
  have hm : MapsTo (fun y : α × KESU => y.2.1) (kBall r x) (kBall r x.2.1) :=
    fun _ h => (mem_kBall_prod.mp (mem_kBall_prod.mp h).2).1
  refine ((hs.hol _ trivial).comp Hol.id.snd.fst hm).smul
    (hol_integralZ (f := g) (μ := kProb2) ?_ ?_)
  · intro u _
    obtain ⟨hp,hb⟩ := hol_polar_neg u hr x.2.1
    have j : Hol (fun y : α × KESU => (polar (-y.2.1) u, y.2.2)) (kBall r x) :=
      (hp.comp Hol.id.snd.fst hm).pair Hol.id.snd.snd
    have k := tightZ_ks3_mul.hol.comp j (fun _ _ => subset_kThick trivial)
    refine (hf.hol (x.1, polar (-x.2.1) u * x.2.2) ⟨hx.1,trivial⟩).comp
      (Hol.id.fst.pair k) ?_
    intro y hy
    have h : (polar (-y.2.1) u, y.2.2) ∈ kBall r (polar (-x.2.1) u, x.2.2) :=
      mem_kBall_prod.mpr ⟨hb (hm hy), (mem_kBall_prod.mp (mem_kBall_prod.mp hy).2).2⟩
    have e := tightZ_ks3_mul.mapsTo hr _ trivial h
    exact mem_kBall_prod.mpr ⟨(mem_kBall_prod.mp hy).1,e⟩
  · intro y hy
    exact (hl.comp (LiftsOn.pair (.const y) .id) (fun _ h => ⟨⟨x,hx,hy⟩,h⟩)).integrableZ

variable [RenderIntegrationTheory]

lemma providesSineOn : SineOn B where
  sine_right := sine_right
  sine_left := sine_left
  sine_zero := sine_zero
  slopeSine_zero h := funext fun q => (wave_ivp h q).1
  sine_pi := sine_pi
  periodic := sine_periodic
  lifts_sine := lifts_sine
  regular_sine hr h :=
    (regular_sine_param (s := (univ : Set K)) hr
      (h.pre_snd (mapsTo_univ _ _))).right (a := 0) (fun _ _ => ⟨trivial,trivial⟩)
  regular_sine_param := regular_sine_param
  wave h t q := ((wave_ivp h q).2 t).difZ
  kQderiv_sine := kQderiv_sine
  kEderiv_sine := kEderiv_sine

omit [Zoom] in
lemma providesSineTheory : SineTheory where
  forTarget A _ _ _ _ _ R _ _ _ _ := by
    let := Fintype.ofFinite (Cart.Index A)
    let e := RepsCart.coord (A := A) (R := R)
    let : NormedAddCommGroup R := .induced R _ e e.injective
    let : NormedSpace ℝ R := .induced ℝ R _ e
    exact providesSineOn
  sine_adjoint := sine_adjoint
  models hm hc _ _ _ h := reads_sine hm hc h.fst h.snd

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.KS3.providesSineTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KS3
