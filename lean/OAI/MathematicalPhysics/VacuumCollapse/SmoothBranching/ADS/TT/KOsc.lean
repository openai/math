module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.TT.KWall
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.KCoreFock

/-!
# Oscillator graviton in zoom calculus

Bridge the real correspondence to soft packets. The zoom graviton
is defined by reading on all representatives. The real estimates
show this is possible, and give bandwidth bounds for the resulting
fields. Point evaluations on any one band also admit soft testers.
We compute the coherent states. Finally the lower energy estimate
and wall trace injectivity give injectivity from oscillator data,
even reading just real wall values.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.TT.KOsc

set_option autoImplicit false
@[expose] public section
noncomputable section

section
open scoped Extensions.Matrix

open Ultra ZoomCalc Pack Matrix Set WCart
open scoped ContDiff Real Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

variable [Zoom]
variable {a b : WallOsc} {g h : Hy GravOsc}

/-! ## Reading on Schwartz lifts -/

section

variable [Theory]

lemma tame_field (hg : TameRap g) : TameE (graviton g) univ := by
  intro x _ y _ k
  obtain ⟨C,_,h⟩ := Theory.graviton_est k
  have hk : (k : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  exact ⟨hg.rapid.mono (fun ha => (Theory.free_graviton ha).smooth.of_le hk y),
    ((Moderate.const C).mul (hg.mod _)).of_bound (.of_le (.of_forall frNorm_nonneg)
      (hg.rapid.mono fun ha => h _ ha y))⟩

lemma tame_eval (y : Hy ESU) (i j) : TameObs (fun g => graviton g y i j) := by
  obtain ⟨C,_,h⟩ := Theory.graviton_est 0
  refine ⟨.of_forall (Theory.rapObs_graviton y i j),1000,_,.const C,.of_forall ?_⟩
  exact fun g hg => (norm_entry_le_entrywise_sup_norm _).trans
    ((norm_le_frNorm ..).trans (h _ hg y))

variable [BridgeTheory] [KBridgeTheory]

lemma field_models (hg : RapLift a g) :
    ModelsOn (kGraviton a) (graviton g) univ := by
  unfold kGraviton
  let spec (f : KESU → M3 KC) :=
    ∀ h : Hy GravOsc, Ev (Rapid h) → (∀ n, Moderate (spn n h)) →
      ModelsOn a h univ → ModelsOn f (graviton h) univ
  suffices hex : ∃ f, spec f from Classical.epsilon_spec hex g hg.rapid hg.mod hg.models
  refine ⟨shadowZ KESU (M3 KC) (graviton g), ?_⟩
  intro h hr hm hd x hx y hy i j
  have hh : RapLift a h := ⟨⟨hr,hm⟩,hd⟩
  have he := tame_eval y i j
  have hu := ((tame_field hg.toTameRap).models_shadowZ (B := M3 KC) hx hy).entry i j
  rw [hu.uniq (he.reads hg)]
  exact he.reads hh

lemma field_reads (hg : RapLift a g) {x} {y : Hy ESU} (hx : Reads x y) :
    Reads (kGraviton a x) (graviton g y) := field_models hg trivial hx

lemma field_jet (hg : RapLift a g) {x} {y : Hy ESU} (hx : Reads x y) :
    Reads (kJet (kGraviton a) x) (jet (graviton g) y) :=
  fun i => (tame_field hg.toTameRap).reads (field_models hg)
    (subset_univ (kBall 0 x)) hx [i]

lemma field_zero : kGraviton 0 = 0 :=
  funext fun x => (field_reads RapLift.zero (.rep x)).eq .zero
    (.of_forall (congrFun Theory.graviton_zero _))

lemma field_add (ha : SoftZ a) (hb : SoftZ b) :
    kGraviton (a+b) = kGraviton a + kGraviton b := by
  funext x
  have hx := Reads.rep x
  replace ha := ha.rapLift
  replace hb := hb.rapLift
  exact (field_reads (ha.add hb) hx).eq ((field_reads ha hx).add (field_reads hb hx))
    ((ha.rapid.and hb.rapid).mono fun h => congrFun (Theory.graviton_add h.1 h.2) _)

lemma field_smul (z : KC) (ha : SoftZ a) :
    kGraviton (z • a) = z • kGraviton a := by
  funext x
  have hx := Reads.rep x
  have hz := Reads.rep z
  replace ha := ha.rapLift
  exact (field_reads (ha.smul hz) hx).eq (hz.smul (field_reads ha hx))
    (ha.rapid.mono fun h => congrFun (Theory.graviton_smul _ h) _)

lemma field_energy [RawTheory] (ha : SoftZ a) :
    kGraviton (wEnergy a) = KC.I • kEderiv 0 (kGraviton a) := by
  funext x
  have hx := Reads.rep x
  replace ha := ha.rapLift
  exact (field_reads ha.wEnergy hx).eq (Reads.I.smul ((field_jet ha hx).apply 0))
    (ha.rapid.mono fun h => congrFun (Theory.graviton_energy h) _)

lemma field_lifts {α β : Type} [Reps α β] {s : Set α} {a : α → WallOsc} {p}
    (hb : ∀ t ∈ s, Band p (a t)) (ha : LiftsOn (Function.uncurry a) (s ×ˢ univ)) :
    LiftsOn (fun x : α × KESU => kGraviton (a x.1) x.2) (s ×ˢ univ) :=
  let ⟨g,hg⟩ := exists_jointRapLift hb ha
  ⟨fun y => graviton (g y.1) y.2, fun _ hx _ hy => field_reads (hg hx.1 hy.fst) hy.snd⟩

variable [TesterTheory]

lemma field_tester (p x i j) :
    ∃ y : WallOsc, SoftZ y ∧ ∀ a, Band p a → kGraviton a x i j = kip2 y a := by
  obtain ⟨y,hy,h⟩ := (tame_eval (rep x) i j).tester (.of_forall (by
    intro _ a ha
    rw [Theory.graviton_smul _ ha]
    rfl)) p
  refine ⟨y,hy,fun a ha => ?_⟩
  have hr := (show SoftZ a from ⟨_,ha⟩).rapLift
  exact ((field_reads hr (.rep x)).entry i j).uniq (h ha hr)

lemma field_arc [IntegrationTheory] [KIPTheory] {a : K → WallOsc} {p} (ha : Arc a)
    (hb : ∀ t ∈ delta, Band p (a t)) :
    Arc (fun t => kGraviton (a t)) := by
  intro x i j
  obtain ⟨y,hy,h⟩ := field_tester p x i j
  exact (arc_kip2 (.const y) ha (fun _ _ => hy.integrableZ)
    (fun _ ht => SoftZ.integrableZ ⟨_,hb _ ht⟩)).congr (fun _ ht => (h _ (hb _ ht)).symm)

end

section
variable [Theory] [BridgeTheory] {p q : ℝ}

lemma field_rate (hg : RapLift a g) (hp : 0 ≤ p) (ha : Band p a) (hq : Price q a) :
    RateE (graviton g) univ (q-2000*p) (20*p) := by
  intro x hx y hy k
  refine ⟨(tame_field hg.toTameRap hx hy k).1, ?_⟩
  rw [show q - 2000*p - k*(20*p) = q - ↑(10 * (k+100)) * (p+p) by push_cast; ring]
  obtain ⟨C,_,h⟩ := Theory.graviton_est k
  refine Budget.Bound.trans ?_ (hg.spn_of_band ha hp hp hq _)
  exact thin.of_at (thin.const C) (hg.rapid.mono fun hu => by
    rw [abs_of_nonneg frNorm_nonneg,abs_of_nonneg (spn_nonneg ..)]
    exact h _ hu y)

variable [KBridgeTheory]

lemma field_regular (hp : 0 ≤ p) (ha : Band p a) :
    RegularZ (20*p) (kGraviton a) univ :=
  let hg := (show SoftZ a from ⟨_,ha⟩).rapLift
  let hm := field_models hg
  let ⟨_,hq⟩ := hg.exists_price
  ⟨⟨_,hm.mono (subset_univ _)⟩, fun _ _ =>
    ((field_rate hg hp ha hq).mono (subset_univ _)).hol (hm.mono (subset_univ _))
      (by positivity)⟩

lemma field_price (hp : 0 ≤ p) (ha : Band p a) (hq : Price q a) :
    Price (q-2000*p) (kGraviton a) :=
  let hg := (show SoftZ a from ⟨_,ha⟩).rapLift
  fun _ => (field_rate hg hp ha hq).price (field_models hg) trivial

end

/-! ## Chiral equations -/

section
variable {C : M3 KC} {C' : Hy (M3 ℂ)}

lemma read_trace (h : Reads C C') : Reads C.trace C'.trace :=
  Reads.sum fun i _ => h.entry i i

lemma stf_shadow (h : Reads C C') (hs : Ev (Stf C')) : IsSTF C :=
  ⟨(read_t h).eq h (hs.mono fun u => u.1),
    (read_trace h).eq .zero (hs.mono fun u => u.2)⟩

lemma read_dirac (h : Reads C C') {d} {d' : Hy (Fin 4 → M3 ℂ)} (hd : Reads d d') :
    Reads (dirac KC.I C d) (dirac Complex.I C' d') := by
  have hr : Reads (symcurl C (d ∘ Fin.succ)) (symcurl C' (d' ∘ Fin.succ)) := by
    intro i j
    have g i j := ((hd.apply (fstC i).succ).entry (sndC i) j).sub
      ((hd.apply (sndC i).succ).entry (fstC i) j)
    exact (((g i j).add (g j i)).div (.ofNat 2) (by norm_num)).add
      ((Reads.ofNat 3).mul (h.entry i j))
  unfold dirac
  refine ((hd.apply 0).add (Reads.I.smul hr)).pair ?_
  exact fun j => Reads.sum fun i _ => (hd.apply i.succ).entry i j

variable [Theory] [BridgeTheory] [KBridgeTheory]

lemma free_field (ha : SoftZ a) : KFree (kGraviton a) := by
  have hg := ha.rapLift
  obtain ⟨p,hp⟩ := ha
  have hp' : Band (max p 0) a := PhaseBand.mono hp (le_max_left ..) (le_max_left ..)
  refine ⟨(field_regular (le_max_right ..) hp').smoothZ, fun x => ?_, ?_⟩
  · exact stf_shadow (field_reads hg (.rep x)) (hg.rapid.mono fun h =>
      (Theory.free_graviton h).stf _)
  funext x
  have hx := Reads.rep x
  exact (read_dirac (field_reads hg hx) (field_jet hg hx)).eq .zero
    (hg.rapid.mono fun h => congrFun (Theory.free_graviton h).dirac _)

end

def barK : M3 KC →ₗ[K] M3 KC where
  toFun A := A.map (starRingEnd KC)
  map_add' _ _ := Matrix.ext fun _ _ => by simp
  map_smul' _ _ := Matrix.ext fun _ _ => by simp [KC.smul_def]

lemma dirac_bar (C d) (h : dirac (-KC.I) C d = 0) :
    dirac KC.I (barK C) (barK ∘ d) = 0 := by
  refine Prod.ext (Matrix.ext fun i j => ?_) (funext fun j => ?_)
  · simpa [dirac,symcurl,barK] using congrArg (fun z => star (z.1 i j)) h
  · simpa [dirac,WCart.div,barK] using congrArg (fun z => star (z.2 j)) h

section
variable [KmanTheory] [ArcTheory] {p m : KESU → M3 KC}

lemma free_add (hp : KFree p) (hm : KFree m) : KFree (p+m) where
  smooth := hp.smooth.add hm.smooth
  stf x := (hp.stf x).add (hm.stf x)
  dirac := by
    funext x
    have e := kD_sub (hp.smooth.add hm.smooth) hm.smooth (mem_univ x) KC.I
    change kD KC.I ((p+m)-m) x = _ at e
    rw [add_sub_cancel_right,hp.dirac,hm.dirac,Pi.zero_apply,sub_zero] at e
    exact e.symm

variable [DiracTheory] [KBridgeTheory]

lemma free_negative (hp : KFree p) : KFree (kBar (kFlip p)) := by
  have hs : SmoothZ (kFlip p) univ := smooth_kFlip hp.smooth
  refine ⟨hs.linear barK, fun x => ?_, ?_⟩
  · have ht : IsSTF (kFlip p x) := pullC_stf (kO_orth _) (hp.stf _)
    exact ht.map (starRingEnd KC)
  funext x
  have e : kJet (kBar (kFlip p)) x = barK ∘ kJet (kFlip p) x :=
    funext fun i => Echo.Carillon.kD_linearK hs barK i trivial
  rw [kD,e]
  exact dirac_bar _ _ (kD_flip_zero (hp.smooth.mono (subset_univ _)) (hp.stf _)
    (by rw [neg_neg,hp.dirac]; rfl))

variable [Theory] [BridgeTheory]

lemma free_polar (ha : SoftZ a) (hb : SoftZ b) : KFree (Grav.kPolar a b) :=
  free_add (free_field ha) (free_negative (free_field hb))

end

/-! ## Reading and bounding the trace -/

lemma reads_atf {n : KS2} {v : Hy S2} (hn : Reads n v) {A : M3 KC} {C : Hy (M3 ℂ)}
    (ha : Reads A C) :
    Reads ((2/3 : KC) • atf n.val A) ((2/3 : ℂ) • atf v.val C) := by
  have hp : Reads (ATF.tang (KC.ofK ∘ n.val))
      (ATF.tang (Complex.ofReal ∘ v.val)) := by
    unfold ATF.tang
    refine Reads.one.sub ?_
    exact fun i j => (hn.ksph_val.apply i).ofK.mul (hn.ksph_val.apply j).ofK
  have hb := (hp.mul (((Reads.ofNat 2 (A := KC)).inv (by norm_num)).smul
    (ha.add (read_t ha)))).mul hp
  exact ((Reads.ofNat 2).div (.ofNat 3) (by norm_num)).smul
    (hb.sub (((read_trace hb).div (.ofNat 2) (by norm_num)).smul hp))

lemma price_atf {A : M3 KC} {p} (ha : Price p A) (n : KS2) :
    Price p ((2/3 : KC) • atf n.val A) := by
  let u := KC.ofK ∘ n.val
  have hn (i) : Price 0 (u i) := ((KSph.price_zero n).apply i).ofK
  let P := ATF.tang u
  have hp : Price 0 P := by
    unfold P ATF.tang
    refine Price.one.sub ?_
    intro i j
    exact zero_add (0:ℝ) ▸ (hn i).mul (hn j)
  have c : Price 0 ((2 : KC)⁻¹) := by simpa [map_ofNat] using Price.complex 2⁻¹
  have d : Price 0 (2/3 : KC) := by simpa [map_ofNat] using Price.complex (2/3)
  let B := P * (2⁻¹ : KC) • (A + Aᵀ) * P
  have ht : Price p Aᵀ := fun i j => ha.entry j i
  have hb : Price p B := by
    simpa only [zero_add,add_zero] using (hp.mul (c.smul (ha.add ht))).mul hp
  have he : Price p B.trace := .sum fun i _ => hb.entry i i
  have he' : Price p ((B.trace / 2) • P) := by
    simpa only [add_zero,div_eq_mul_inv] using (he.mul c).smul hp
  exact zero_add p ▸ d.smul (hb.sub he')

lemma regular_trace [KmanTheory] {p : KESU → M3 KC} {r : ℝ}
    (hr : 0 ≤ r) (hp : RegularZ r p univ) : RegularZ r (kTrace p) univ := by
  let A (x : KCyl) := p (x.1,KS3.equator x.2)
  have ha : RegularZ r A univ := hp.pre
    (.pair TightZ.id.fst (tightZ_equator.comp TightZ.id.snd (mapsTo_univ ..))) hr (mapsTo_univ ..)
  let u (x : KCyl) := KC.ofK ∘ x.2.val
  let P x := ATF.tang (u x)
  have hu i : RegularZ r (fun x => u x i) univ :=
    ((((tightZ_ksph_val 2).regularZ hr).apply i).ofK).pre_snd (mapsTo_univ ..)
  have h : RegularZ r P univ := by
    unfold P ATF.tang
    exact (RegularZ.const 1).sub (.matrix fun i j => (hu i).mul (hu j))
  have smul {z : KCyl → KC} {M : KCyl → M3 KC}
      (hz : RegularZ r z univ) (hm : RegularZ r M univ) :
      RegularZ r (fun x => z x • M x) univ :=
    .matrix fun i j => hz.mul (hm.entry i j)
  have ht : RegularZ r (fun x => (A x)ᵀ) univ := .matrix fun i j => ha.entry j i
  let B x := P x * (2⁻¹ : KC) • (A x + (A x)ᵀ) * P x
  have hb : RegularZ r B univ := (h.mul (smul (.const _) (ha.add ht))).mul h
  have he : RegularZ r (fun x => (B x).trace / 2) univ := by
    simp only [div_eq_mul_inv, Matrix.trace]
    exact RegularZ.mul (.sum fun i _ => hb.entry i i) (.const _)
  exact smul (.const (2/3)) (hb.sub (smul he h))

lemma trace_polar (a b) :
    kTrace (Grav.kPolar a b) = Grav.kWall a + kBar (Grav.kWall b) := by
  let p := kGraviton a
  let m := kGraviton b
  have e : kTrace (Grav.kPolar a b) = kTrace p + kTrace (kBar (kFlip m)) :=
    map_add kTraceL p (kBar (kFlip m))
  rw [e,kTrace_bar,kTrace_flip]; rfl

lemma trace_diagonal (a x) :
    kTrace (Grav.kPolar a a) x = (Grav.kWallReal a x).map KC.ofK := by
  rw [trace_polar]
  ext i j <;> simp [kBar,Grav.kWallReal,two_mul]

section
variable [Theory] [BridgeTheory] [KBridgeTheory]

lemma models_wall (hg : RapLift a g) : ModelsOn (Grav.kWall a) (Grav.wall g) univ :=
  fun _ _ _ hx => reads_atf hx.snd (field_reads hg (hx.fst.pair hx.snd.equator))

lemma models_wallReal (hg : RapLift a g) : ModelsOn (Grav.kWallReal a) (Grav.wallReal g) univ := by
  intro x _ y hy
  unfold Grav.kWallReal Grav.wallReal
  exact (Reads.ofNat 2).smul (fun i j => ((models_wall hg trivial hy).entry i j).re)

lemma models_polar (hg : RapLift a g) (hh : RapLift b h) :
    ModelsOn (Grav.kPolar a b) (Grav.polar g h) univ := by
  intro x _ y hy
  have hr := read_C (reads_flipO hy.snd) (field_reads hh hy.kesu_mirror)
  unfold Grav.kPolar Grav.polar
  refine (field_reads hg hy).add ?_
  exact fun i j => (hr.entry i j).conj

end

section

variable [OscAPI] [SchAPI] [FockTheory] [BridgeTheory]

lemma state_lift (ha : Pos a) : ∃ g : Hy GravOsc, RapLift a g ∧ Ev (Grav.State g) :=
  ⟨_,rapLift_proj ha ha.1.rapLift,ha.1.rapLift.rapid.mono fun h => by
    rw [← GMode.synth_coeff_proj h]
    exact GMode.state_synth (GMode.rapid_coeff h)⟩

variable [Theory] [KBridgeTheory] [IntegrationTheory] [KIPTheory]

lemma polar_kernel (ha : Pos a) (hz : Grav.kPolar a a = 0) : a = 0 := by
  obtain ⟨g,hg,hs⟩ := state_lift ha
  let f : Hy (S3 → CM 3) := slice 0 (Grav.polar g g)
  have hr : Reads (0 : KC) (sliceIP f f) := by
    have hm : ModelsOn (fun _ : KS3 => (0 : KC)) (fun y => ((f y)ᴴ * f y).trace) univ := by
      intro x _ y hy
      have ht : Reads (0 : M3 KC) (f y) := by
        have h := models_polar hg hg trivial (Reads.zero.pair hy)
        rw [hz] at h
        exact h
      have hu : Reads (0 : M3 KC)ᴴ (f y)ᴴ := fun i j => (ht.entry j i).conj
      simpa using read_trace (hu.mul ht)
    rw [← integralZ_zero (B := KC) kArea3]
    exact reads_kArea hm (hg.rapid.mono fun h => by
      have hu := (Theory.free_graviton h).smooth
      have hv : Cm ESU ∞ (flip (graviton g)) := fun _ => Theory.cmAt_flip (hu _)
      have hc : Cm ESU ∞ (Grav.polar g g) := hu.add (hv.postcomp barL.contDiff)
      have hf : Continuous f := hc.continuous.comp (continuous_const.prodMk continuous_id')
      exact (hf.matrix_conjTranspose.mul hf).matrix_trace.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace ..))
  have hi := hg.reads_kip2 hg ha.1 ha.1
  have hl := (hi.add hi).re.le hr.re (hs.mono fun h => Theory.IP_polar_lower h h 0)
  have ht := ha.1.integrableZ
  rw [ht.kip2_self, KC.add_re, KC.ofK_re, KC.zero_re] at hl
  apply ht.knorm2_eq_zero.mp
  nlinarith

end

section

variable [Theory] [BridgeTheory] [KBridgeTheory]

lemma diagonal_add (ha : SoftZ a) (hb : SoftZ b) :
    Grav.kPolar (a+b) (a+b) = Grav.kPolar a a + Grav.kPolar b b := by
  funext x
  simp only [Pi.add_apply,Grav.kPolar,field_add ha hb,kFlip_eq]
  let L := Echo.Carillon.pullCL (kFlipO x.2)
  change _ + barK (L (_ + _)) = (_ + barK (L _)) + (_ + barK (L _))
  rw [map_add,map_add]
  exact add_add_add_comm ..

end

lemma pos_sub (ha : Pos a) (hb : Pos b) : Pos (a-b) :=
  ⟨ha.1.sub hb.1, fun θ z => by rw [Pi.sub_apply,ha.2,hb.2,Pi.sub_apply,mul_sub]⟩

section

open Echo.Carillon

variable [KmanTheory] [IntegrationTheory] [DiracTheory] [KBridgeTheory]
variable [RenderIntegrationTheory] [KS3.SineTheory] [GenericTheory] [Gate] [HalfTheory] [ArcTheory]
variable [Theory] [OscAPI] [SchAPI] [BridgeTheory] [FockTheory] [KIPTheory]

lemma wallReal_inj (ha : Pos a) (hb : Pos b) (h : Grav.kWallReal a = Grav.kWallReal b) :
    a = b := by
  have he := (free_polar ha.1 ha.1).trace_inj (free_polar hb.1 hb.1)
    (funext fun x => by rw [trace_diagonal,trace_diagonal,h])
  have hd := pos_sub ha hb
  apply sub_eq_zero.mp
  apply polar_kernel hd
  have hb := diagonal_add hd.1 hb.1
  rw [sub_add_cancel, he] at hb
  exact (add_eq_right.mp hb.symm)

end

/-! ## Coherent field -/

section
omit [Zoom]

local notation "Z0" => V 4 × V 4

def bp (t : ℝ) : ℂ := Complex.exp (t * Complex.I)
def bv (Z : Z0) := Grav.wallQuarter *ᵥ Grav.labelV Z
def bw (Z : Z0) := Grav.wallQuarterᴴ *ᵥ Grav.labelW Z
def bz (Z : Z0) (x : ESU) :=
  bp (-x.1) * (star (bw Z) ⬝ᵥ (Spin.qmat x.2.val)ᴴ *ᵥ bv Z) - ↑(pairing Z Z / 4)

def renderBeam (Z : Z0) (x : ESU) :=
  (8 * π * bp (-3*x.1) * Complex.exp (bz Z x)) • Spin.pol (bv Z)

lemma renderBeam_eq [Theory] [OscAPI] [SchAPI] (Z : Z0) (x : ESU) :
    renderBeam Z x = graviton (disp Z oscVac) x := by
  obtain ⟨v,w⟩ := Z
  rw [← Grav.coherent_eq,Grav.coherent_label,Theory.graviton_smul _ (Grav.rapid_beam ..),
    Pi.smul_apply,Theory.graviton_beam]
  simp only [renderBeam,bz,bv,bw,bp,Grav.beamField,smul_smul]
  apply congrArg (· • _)
  push_cast
  simp only [show -3 * Complex.I * x.1 = -3 * x.1 * Complex.I by ring,
    show -Complex.I * x.1 = -(x.1:ℂ) * Complex.I by ring,sub_eq_add_neg, Complex.exp_add,
    neg_div]
  have h : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp

lemma b_unitary (U : CM 2) (h : Uᴴ * U = 1) (v) :
    star (U *ᵥ v) ⬝ᵥ (U *ᵥ v) = star v ⬝ᵥ v := by
  rw [star_mulVec,← dotProduct_mulVec,mulVec_mulVec,h,one_mulVec]

lemma bp_unitary (t : ℝ) (v : CV 2) :
    star (bp t • v) ⬝ᵥ (bp t • v) = star v ⬝ᵥ v := by
  rw [star_smul,smul_dotProduct,dotProduct_smul,smul_smul]
  simp [bp, ← Complex.exp_conj, ← Complex.exp_add]

open scoped ComplexOrder in
lemma b_pos (v w : CV 2) :
    2 * (star w ⬝ᵥ v).re ≤ ((star v ⬝ᵥ v) + (star w ⬝ᵥ w)).re := by
  have e := (Complex.nonneg_iff.mp (dotProduct_star_self_nonneg (v-w))).1
  rw [star_sub,sub_dotProduct,dotProduct_sub,dotProduct_sub,
    Matrix.star_dotProduct v w,Complex.sub_re, Complex.sub_re, Complex.sub_re,
    Complex.star_def, Complex.conj_re] at e
  rw [Complex.add_re]
  linarith only [e]

lemma bz_nonpos [OscAPI] (Z : Z0) (x : ESU) : (bz Z x).re ≤ 0 := by
  have h := b_pos (bp (-x.1) • ((Spin.qmat x.2.val)ᴴ *ᵥ bv Z)) (bw Z)
  rw [bp_unitary,b_unitary _ (by rw [conjTranspose_conjTranspose,Spin.qmat_unitary']),
    dotProduct_smul,smul_eq_mul] at h
  have he : star (bv Z) ⬝ᵥ bv Z + star (bw Z) ⬝ᵥ bw Z = ↑(pairing Z Z / 2) := by
    unfold bv bw
    rw [b_unitary Grav.wallQuarter (Spin.qmat_unitary wallTurn), b_unitary _
      (by rw [conjTranspose_conjTranspose]; exact Spin.qmat_unitary' wallTurn),
      Grav.ip_label,dispPair_self]
    simp
  rw [he,Complex.ofReal_re] at h
  rw [bz,Complex.sub_re,Complex.ofReal_re]
  linarith only [h]

end

section
open KSpin
variable {z : Zond} {Z : Hy (V 4 × V 4)}

lemma reads_energy (hz : Reads z Z) :
    Reads (twEnergy z) (pairing Z Z / 4) := by
  simp only [pairing_prod,pairing_pi,add_div]
  exact ((hz.fst.kdot hz.fst).div (.ofNat 4) (by norm_num)).add
    ((hz.snd.kdot hz.snd).div (.ofNat 4) (by norm_num))

lemma reads_adj {U} {V : Hy (CM 2)} (h : Reads (U : CMat 2) V) : Reads Uᴴ Vᴴ :=
  fun i j => (h.entry j i).conj

variable [OscAPI]

lemma reads_beam (hz : Reads z Z) {x} {y : Hy ESU} (hx : Reads x y) :
    Reads (coherentField z x) (renderBeam Z y) := by
  have hq : Reads kWallQuarter Grav.wallQuarter :=
    (((Reads.ofNat 2).sqrt.inv (K.sqrt_pos.mpr (by norm_num)).ne').smul
      (.arr4 .zero .zero Reads.one.neg .one)).qmat
  have c := (Reads.ofNat (A := KC) 2).inv (by norm_num)
  have hv : Reads (beamV z) (bv Z) :=
    hq.mulVec (c.smul (hz.fst.asSpin.add (Reads.I.smul hz.snd.asSpin)))
  have hw : Reads (beamW z) (bw Z) :=
    (reads_adj hq).mulVec (c.smul (hz.fst.asSpin.sub (Reads.I.smul hz.snd.asSpin)))
  have hu := (reads_adj hx.snd.ksph_val.qmat).mulVec hv
  let e := KC.phase (-x.1) * (star (beamW z) ⬝ᵥ (qmat x.2.val)ᴴ *ᵥ beamV z) - twEnergy z
  have he : Reads e (bz Z y) :=
    (hx.fst.neg.phase.mul (.sum fun i _ => (hw.apply i).conj.mul (hu.apply i))).sub
      (reads_energy hz).ofK
  have hn : e.re ≤ 0 := he.re.le .zero (.of_forall (bz_nonpos ..))
  exact ((((Reads.ofNat 8).mul (Reads.real π).ofK).mul
    (((Reads.ofNat 3).neg.mul hx.fst).phase)).mul (he.cexp (.of_nonpos hn))).smul hv.pol

variable [Theory] [SchAPI] [RawTheory] [BridgeTheory] [KBridgeTheory]

lemma beam (z) : kGraviton (coherent z) = coherentField z := by
  have hg : RapLift (coherent z) (disp (rep z) oscVac) := by
    rw [coherent_eq]
    exact rapLift_kVac.weylShift (.rep z)
  exact funext fun x => (field_reads hg (.rep x)).eq (reads_beam (.rep z) (.rep x))
    (.of_forall (renderBeam_eq ..).symm)

end

open Echo.Carillon
variable [KmanTheory] [IntegrationTheory] [DiracTheory] [KBridgeTheory]
variable [RenderIntegrationTheory] [KS3.SineTheory] [GenericTheory] [Gate] [HalfTheory] [ArcTheory]
variable [Theory] [OscAPI] [SchAPI] [BridgeTheory] [FockTheory] [KIPTheory]
variable [RawTheory] [TesterTheory]

omit [Zoom] in
lemma providesK : KTheory where
  flip_flip := kFlip_flip
  flipO_equator := kO_equator
  trace_flip := kTrace_flip
  trace_bar := kTrace_bar
  regular_flip hp hf := regular_kFlip hp hf
  smooth_flip := smooth_kFlip
  jet_flip := kJet_flip
  jet_flipB := kJet_flipB
  d_flip := kD_flip
  q_flip := kQ_flip
  weak_pack := KFree.pack
  weak_chiral := KWeakFree.half
  periodic_half := KHalfFree.periodic
  projective_half h x hx := ⟨(h.echo x hx).1,(h.echo' x hx).1⟩
  trace_projective := KHalfFree.trace_projective
  trace_inj_half := KHalfFree.trace_inj
  periodic_weak := KWeakFree.periodic
  trace_inj_weak := KWeakFree.trace_inj
  half := KFree.half
  periodic := KFree.periodic
  projective := KFree.projective
  trace_inj := KFree.trace_inj
  models := field_models
  models_wall := models_wall
  models_wallReal := models_wallReal
  graviton_zero := field_zero
  graviton_add := field_add
  graviton_smul z _ ha := field_smul z ha
  graviton_coherent := beam
  graviton_energy := field_energy
  free_graviton := free_field
  free_polar := free_polar
  regular := field_regular
  price := field_price
  liftsOn := field_lifts
  tester := field_tester
  arc := field_arc
  wall_zero := (congrArg kTraceL field_zero).trans (map_zero kTraceL)
  wall_add ha hb := (congrArg kTraceL (field_add ha hb)).trans (map_add kTraceL _ _)
  wall_smul z _ ha := (congrArg kTraceL (field_smul z ha)).trans (map_smul kTraceL _ _)
  regular_wall hp ha := regular_trace (by positivity) (field_regular hp ha)
  price_wall hp ha hq x := price_atf (field_price hp ha hq (x.1, KS3.equator x.2)) x.2
  periodic_wall ha j hj x :=
    congrArg (kScaled x.2.val) ((free_field ha).periodic j hj (x.1,KS3.equator x.2))
  projective_wall ha := (free_field ha).half.trace_projective
  trace_polar := trace_polar
  trace_polar_diagonal := trace_diagonal
  wallReal_inj := wallReal_inj
  wall_inj ha hb h := wallReal_inj ha hb (funext fun _ => by
    rw [Grav.kWallReal,Grav.kWallReal,h])

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.TT.KOsc.providesK

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.TT.KOsc
