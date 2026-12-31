module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Force.Program
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Force.Double
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.PastActionAPIConeAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIKitBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.BaseTimeAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonRMicroCapsCbar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastRootRunAPI

/-!
# Frequency splitting

For ADS Y setup split off from the wave force:

* Its low frequencies (for the soft estimate).
* Medium and hard frequencies (for the leading waves).

In medium/hard keep just the singular part, with an extra time taper.
Here we take bands directly in temporal frequency (using cone support).
This file sets the program (`program`) and proves:

* Continuity and quiet initial state (provider of `Ready`).
* Structural facts, spectral windows and symmetries (`drive_source`).
* Estimates for the low field (`leaves`).
* Elliptic tail (`char`).
* Negligible remainder in the wave forcing split before time taper
  (`char_split`).

The fine estimates on *each drive* (localization, microlocal estimates,
and justifying the time taper in the last result) will then be given
using the associated dyadic decomposition `pre_sum`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Force

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra Micro RM Years Action MeasureTheory Set Filter Action.Strip Soft
open scoped Real ContDiff Topology Years.TimePrice FastInstances FastInstances.Normed

variable {I J : Type}

def gauze (s : ℝ) : ℝ := Real.smoothTransition (2 - s ^ 2)

def gauzeBand (s : ℝ) : ℝ := gauze (s / 2) - gauze s

lemma gauze_small {p t : ℝ} (hp : 0 < p) (h : |t| ≤ p) :
    gauze (t/p) = 1 := by
  apply Real.smoothTransition.one_of_one_le
  have a : |t/p| ≤ 1 := by rwa [abs_div,abs_of_pos hp,div_le_one hp]
  nlinarith [sq_abs (t/p),abs_nonneg (t/p)]

lemma gauze_high {p t : ℝ} (hp : 0 < p) (h : 1.42 * p ≤ |t|) :
    gauze (t/p) = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have a : 1.42 ≤ |t/p| := by rwa [abs_div,abs_of_pos hp,le_div_iff₀ hp]
  nlinarith [sq_abs (t/p)]

def tk [Period] (f : ℝ → ℝ) : COp I I :=
  MatOp.diag fun i => f (tau i.1.1)

def lo [Period] (p : ℝ) : COp I I :=
  tk (fun t => gauze (t/p))

def rung [Period] (p : ℝ) : COp I I :=
  lo (2*p) - lo p

def dial (n : ℕ) : ℝ := 2 ^ n

def peg (r : ℝ) : ℕ := Nat.find (pow_unbounded_of_one_lt r (show (1:ℝ) < 2 by norm_num))

lemma dial_pos (n : ℕ) : 0 < dial n := pow_pos (by norm_num) _

lemma dial_mono : StrictMono dial := pow_right_strictMono₀ (by norm_num)

lemma peg_bounds {r : ℝ} (h : 1 ≤ r) :
    dial (peg r) ∈ Icc r (2*r) := by
  refine ⟨le_of_lt (Nat.find_spec (pow_unbounded_of_one_lt r (show (1:ℝ) < 2 by norm_num))), ?_⟩
  cases e : peg r
  · rw [dial,pow_zero]; linarith
  case succ n =>
    have f : n < peg r := e.symm ▸ Nat.lt_succ_self n
    rw [dial,pow_succ']
    exact mul_le_mul_of_nonneg_left (not_lt.mp (Nat.find_min _ f)) (by norm_num)

variable [Request] [Design]

section

variable [Moment]

def bottom (b : Bool) := peg (1.2 * Optic.weLow b)

def ceiling (b : Bool) :=
  if b then peg (0.3 * Optic.weHigh true) else bottom true

def bank (b : Bool) := Finset.Ico (bottom b) (ceiling b)

def trim [Period] (b : Bool) : COp I I :=
  lo (dial (ceiling b)) - lo (dial (bottom b))

end

variable [Scene]

lemma we_wide (hot : Bool) : Ev (100 * Optic.weLow hot ≤ Optic.weHigh hot) := by
  cases hot <;> simp only [Optic.weLow,Optic.weHigh,Bool.false_eq_true,↓reduceIte] <;> price []

lemma we_high (hot : Bool) : Ev (10000 ≤ Optic.weLow hot) := by
  cases hot <;> simp only [Optic.weLow,Bool.false_eq_true,↓reduceIte] <;> price []

lemma bottom_bounds (hot : Bool) :
    Ev (1.2 * Optic.weLow hot ≤ dial (bottom hot) ∧
      dial (bottom hot) ≤ 2.4 * Optic.weLow hot) := by
  filter_upwards [we_high hot] with _ s
  obtain ⟨l,r⟩ := peg_bounds (show 1 ≤ 1.2 * Optic.weLow hot by linarith)
  exact ⟨l,r.trans (by linarith)⟩

lemma ceiling_bounds (hot : Bool) :
    Ev (0.3 * Optic.weHigh hot ≤ dial (ceiling hot) ∧
      dial (ceiling hot) ≤ 0.6 * Optic.weHigh hot) := by
  cases hot
  · filter_upwards [bottom_bounds true] with _ s
    simp only [ceiling,Bool.false_eq_true,↓reduceIte,Optic.weLow,Optic.weHigh] at *
    constructor <;> linarith [s.1,s.2]
  · filter_upwards [we_high true,we_wide true] with _ s r
    obtain ⟨l,r⟩ := peg_bounds (show 1 ≤ 0.3 * Optic.weHigh true by linarith)
    exact ⟨l,r.trans (by linarith)⟩

section

variable [Dial] [Years.Fleet] [Seed] [Stage] [RawKit] [Kit]

def pre [UIdx] (b : Bool) (x : CField Ix.State) : Wave :=
  m⁻¹ • trim b (injectU† x)

@[instance_reducible] def program : Program where
  softAt w := lo (dial (bottom false)) (injectU† (incomingAt w))
  driveAt w b t := veilLine t • atTime (pre b (hotAt w)) t

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Front.Force.program
attribute [local instance] program

section
omit [Request] [Design] [Scene]

variable [Period]

lemma lo_apply (p : ℝ) (x : CField I) (i) :
    lo p x i = gauze (tau i.1.1 / p) • x i := by
  rw [lo,tk,MatOp.diag_ap]
  exact (Complex.real_smul ..).symm

lemma at_enum [TimeAPI] {s : Finset ℤ} {x : CField I} (i : S3.Freq × I)
    (h : ∀ k ∉ s, x ((k,i.1),i.2) = 0) (t : ℝ) :
    atTime x t i = ∑ k ∈ s, x ((k,i.1),i.2) * tmode k t := by
  have e : (fun k => fiber k x i) = ∑ k ∈ s, x ((k,i.1),i.2) • unit k := by
    ext k : 1
    rw [Finset.sum_apply,fiber_apply]
    by_cases hk : k ∈ s <;> simp [unit,hk,h,Pi.single_apply,mul_ite]
  rw [atTime_apply,e,map_sum,Finset.sum_apply]
  simp [ttoFn_unit]

lemma lo_cont [TimeAPI] [BaseAPI] {α : Type} [TopologicalSpace α]
    {s : Set α} {x : α → CField I} (h : ∀ i, ContinuousOn (fun a => x a i) s)
    {t : α → ℝ} (ht : ContinuousOn t s) (i)
    {p : ℝ} (hp : 0 < p) :
    ContinuousOn (fun a => atTime (lo p (x a)) (t a) i) s := by
  let u := (finite_tau (1.42*p)).toFinset
  have off (a k) (hk : k ∉ u) : lo p (x a) ((k,i.1),i.2) = 0 := by
    simp [u] at hk
    rw [lo_apply,gauze_high hp hk.le,zero_smul]
  simp_rw [fun a => at_enum i (off a) (t a), lo_apply]
  exact continuousOn_finsetSum _ fun _ _ => (continuousOn_const.smul (h _)).mul
    ((contDiff_tmode _).continuous.comp_continuousOn ht)

end

lemma veil_cont [UIdx] : Continuous veilLine := by
  have c := Real.smoothTransition.continuous
  unfold veilLine shutter plateau clock
  apply (c.comp' ?_).mul (c.comp' ?_) <;> fun_prop

lemma drive_eq [Dial] [Years.Fleet] [Seed] [Stage] [RawKit] [Kit] [Voyage] [UIdx] :
    driveAt = fun w b t => veilLine t • atTime (pre b (hotAt w)) t := rfl

theorem ready [Dial] [Years.Fleet] [Seed] [Stage] [RawKit] [Kit] [Sparse]
    [Ribbon] [ClipAPI] [ErrorAPI] [ReflectionAPI] [ExtractionCost] [BaseAPI]
    [RoughAPI] [SpectralAPI] [Leak.BandAPI] [Leak.ZAPI] [ConAPI] [Primitive]
    [Basic] [TimeAPI] [KitCost] : Ready where
  cont := by
    intro _
    have e := KitCost.u.dag.shift.omb (t := 0) (s := 1) (by norm_num)
    filter_upwards [hot_cont,e.maps] with _ h f b i
    let s := controlSet ×ˢ (univ : Set ℝ)
    have y (j) : ContinuousOn (fun p => injectU† (hotAt p.1) j) s :=
      ((h.map f).coord j).comp continuousOn_fst (fun _ p => p.1)
    rw [drive_eq]
    simp only [pre,trim,MatOp.sub_ap,LinearMap.map_smul_of_tower,map_sub,Pi.sub_apply,Pi.smul_apply]
    exact (veil_cont.comp_continuousOn continuousOn_snd).smul (continuousOn_const.smul
      ((lo_cont y continuousOn_snd i (dial_pos _)).sub
        (lo_cont y continuousOn_snd i (dial_pos _))))
  zero := by
    intro _
    filter_upwards [Basic.valid] with _ h w hw l
    funext b t
    change veilLine t • atTime (pre b (hotAt w)) t = 0
    simp [hot_zero ((h _ hw).quiet l),pre]

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Front.Force.ready
/-! ## Symmetries -/

section
omit [Request] [Design] [Scene]
variable [Period]

structure Insert (w : ℝ) (U : COp WaveIx Ix.State) : Prop where
  cone : U ⊚ coneCut w = U
  tt : U ⊚ projectTT = U
  real : cbarMat U = U
  mirror (r) : U ⊚ reflectWave r = reflectState r ⊚ U
  maps : MMaps (temp 0.5) 1 U†

namespace Insert

variable {w : ℝ} {U : COp WaveIx Ix.State}

lemma reflection [MirrorOK] (h : Insert w U)
    {x} (f : Fits (temp 0.5) x) (r) :
    reflectWave r (U† x) = U† (reflectState r x) := by
  rw [← (MirrorOK.wave.rowFin r).mul_ap, ← MirrorOK.wave.dag r, ← MatOp.dag_mul,
    h.mirror, MatOp.dag_mul, MirrorOK.state.dag]
  exact h.maps.mul_ap (MirrorOK.state.mbd_temp r _).maps f

lemma musical [JointAPI] [BaseAPI] [MirrorOK] (h : Insert w U)
    {x} (f : Fits (temp 0.5) x) (hx : cbar x = x) (mx : reflectState .wall x = x) :
    Musical w (U† x) where
  cone := by
    rw [InCone, ← (rowFin_coneCut _).mul_ap, ← dag_coneCut, ← MatOp.dag_mul,h.cone]
  tt := by
    rw [IsTT, ← rowFin_projectTT.mul_ap, ← dag_projectTT, ← MatOp.dag_mul,h.tt]
  mirror := by rw [h.reflection f,mx]
  real := by rw [← cbarMat_ap_cbar (.of_mmaps h.maps f),hx,← dag_cbarMat,h.real]

end Insert
end

lemma insert [Kit] [KitBasic] [KitCost] [RoughAPI] : Ev (Insert 0.01 injectU) := by
  filter_upwards [KitBasic.u_cone,KitBasic.u_tt,KitBasic.u_bar,
    eventually_all.mpr KitBasic.u_reflect, KitCost.u.dag.shift.omb_one.maps]
      with _ a b c d e
  exact ⟨a,b,c,d,e⟩

section
omit [Request] [Design] [Scene]
variable [Period]

lemma tk_go {X : COp I J} (fin : X.RowFin)
    (supp : ∀ i j, X.get i j ≠ 0 → i.1.1 = j.1.1)
    (f : ℝ → ℝ) (x : CField I) :
    X (tk f x) = tk f (X x) := by
  rw [tk,tk, ← fin.mul_ap, ← MatOp.diag_mul_ap]
  congr 2
  ext i j : 2
  rw [MatOp.mul_diag_get, MatOp.diag_mul_get]
  by_cases z : X.get i j = 0
  · rw [z,zero_mul,mul_zero]
  · rw [supp _ _ z, mul_comm]

lemma cone_lo [JointAPI] {x} {r} (h : InCone r x) (p : ℝ) : InCone r (lo p x) := by
  rw [InCone, lo, tk_go (rowFin_coneCut _), h.fixed]
  rw [coneCut,spectralCut,csp_eq]
  exact fun _ _ k => (cjoint_support _ k).1

lemma musical_lo [JointAPI] [MirrorOK]
    {x} {r} (h : Musical r x) (p : ℝ) : Musical r (lo p x) where
  cone := cone_lo h.cone p
  tt := by
    rw [IsTT, lo, tk_go rowFin_projectTT, h.tt.fixed]
    rw [projectTT_eq]
    exact fun _ _ k => (cjoint_support _ k).1
  mirror := by
    rw [lo, tk_go (MirrorOK.wave.rowFin _), h.mirror]
    exact fun _ _ k => (MirrorOK.wave.support _ k).1
  real := by
    ext i : 1
    have u := congrFun h.real i
    rw [cbar_apply,barOp_apply] at u
    rw [lo_apply, ← u,cbar_apply,barOp_apply,lo_apply]
    simp [gauze,tau_neg,neg_div, Complex.real_smul]
    ring

lemma musical_sub {x y} {r} (h : Musical r x) (k : Musical r y) :
    Musical r (x-y) :=
  ⟨h.cone.sub k.cone,h.tt.sub k.tt,by rw [map_sub,h.mirror,k.mirror],
    by rw [map_sub,h.real,k.real]⟩

lemma musical_smul {x} {r} (h : Musical r x) (p : ℝ) :
    Musical r (p • x) :=
  ⟨h.cone.rsmul _,h.tt.rsmul _,by rw [LinearMap.map_smul_of_tower,h.mirror],
    by rw [← Complex.coe_smul, LinearMap.map_smulₛₗ, Complex.conj_ofReal,h.real]⟩

end
section
omit [Request] [Design] [Scene]

lemma ap_entry {T : MatOp I J} {x : Arr I} {i} (h : T x i ≠ 0) :
    ∃ j, T.get i j ≠ 0 := by
  by_contra! k
  have e : (T†).col i = 0 := by ext; simp [MatOp.col_apply, MatOp.dag_get,k]
  apply h
  rw [MatOp.ap_eq,e]
  simp

variable [Period] [JointAPI]

lemma cone_support {x : Wave} (hx : InCone 0.01 x) {i} (hi : x i ≠ 0) :
    i.2.1.val * tau i.1.1 = |tau i.1.1| ∧
    0.98 * |tau i.1.1| - 2 ≤ slam i.1.2 ∧ slam i.1.2 ≤ 1.02 * |tau i.1.1| + 2 := by
  rw [← hx.fixed] at hi
  obtain ⟨j,k⟩ := ap_entry hi
  rw [coneCut,spectralCut,csp_eq] at k
  obtain ⟨a,b,c,n,d,m⟩ := cjoint_support _ k
  split at m
  case isFalse => contradiction
  rename_i h
  rw [slam,a,b,c]
  obtain ⟨l,r⟩ := abs_le.mp h
  have g := waveFreq_pos (S3.deg j.1.2) n
  have e : |tau j.1.1| = j.2.1.val * tau j.1.1 := by
    rw [← abs_of_nonneg (show 0 ≤ j.2.1.val * tau j.1.1 by linarith)]
    rw [abs_mul, Sense.abs_val,one_mul]
  rw [e]
  obtain ⟨l',r'⟩ := (degreeOK_waveFreq d).2
  rify at l' r'
  refine ⟨rfl,?_,?_⟩ <;> linarith

lemma cone_low {x : Wave} (hx : InCone 0.01 x) {p} (hp : 1 ≤ p)
    {i} (hi : lo p x i ≠ 0) : lam i.1 < 6*p := by
  rw [lo_apply] at hi
  have l : |tau i.1.1| < 1.42*p := by
    by_contra! h
    exact hi (by rw [gauze_high (by linarith) h,zero_smul])
  obtain ⟨_,_,r⟩ := cone_support hx (right_ne_zero_of_smul hi)
  have : lam i.1 ≤ |tau i.1.1| + slam i.1.2 := by
    apply le_of_sq_le_sq _ (add_nonneg (abs_nonneg _) (slam_pos _).le)
    rw [lam_sq,add_sq,sq_abs]
    nlinarith [abs_nonneg (tau i.1.1), slam_pos i.1.2]
  linarith

end

structure Levels [Moment] (hot : Bool) : Prop where
  high : 10000 ≤ Optic.weLow hot
  wide : 100 * Optic.weLow hot ≤ Optic.weHigh hot
  low : 1.2 * Optic.weLow hot ≤ dial (bottom hot)
  upper : dial (ceiling hot) ≤ 0.6 * Optic.weHigh hot
  order : bottom hot < ceiling hot

lemma levels (hot : Bool) : Ev (Levels hot) := by
  filter_upwards [we_high hot,we_wide hot,bottom_bounds hot,ceiling_bounds hot]
    with _ a b x y
  exact ⟨a,b,x.1,y.2,dial_mono.lt_iff_lt.mp (by linarith only [a,b,x.2,y.1])⟩

section
omit [Scene]
variable [Period]

omit [Request] [Design] in
lemma interval_support {p q : ℝ} (hp : 0 < p) (h : p ≤ q)
    {x : Wave} {i} (hi : (lo q - lo p : COp WaveIx WaveIx) x i ≠ 0) :
    x i ≠ 0 ∧ p ≤ |tau i.1.1| ∧ |tau i.1.1| ≤ 1.42*q := by
  rw [MatOp.sub_ap,Pi.sub_apply,lo_apply,lo_apply,← sub_smul] at hi
  refine ⟨right_ne_zero_of_smul hi, ?_, ?_⟩
  · by_contra! l
    exact hi (by rw [gauze_small (hp.trans_le h) (l.le.trans h),gauze_small hp l.le,
      sub_self,zero_smul])
  · by_contra! l
    exact hi (by rw [gauze_high (hp.trans_le h) l.le,gauze_high hp (by linarith),
      sub_self,zero_smul])

variable [Moment]

structure Window (hot : Bool) (x : Wave) : Prop where
  cone : InCone 0.01 x
  range (i) (hi : x i ≠ 0) :
    1.2 * Optic.weLow hot ≤ |tau i.1.1| ∧ |tau i.1.1| ≤ 0.852 * Optic.weHigh hot

variable [JointAPI] {hot : Bool} {x : Wave}

lemma Window.space (h : Window hot x) (l : Levels hot) {i} (hi : x i ≠ 0) :
    slam i.1.2 ∈ Icc (Optic.weLow hot) (Optic.weHigh hot) := by
  obtain ⟨_,a,b⟩ := cone_support h.cone hi
  obtain ⟨c,d⟩ := h.range _ hi
  constructor <;> linarith only [a,b,c,d,l.high]

lemma Window.fin [BaseAPI] (h : Window hot x) (l : Levels hot) :
    FinSupp x := by
  apply ((finite_lam_le (2 * Optic.weHigh hot)).prod (finite_univ (α := WaveIx))).subset
  intro i hi
  refine ⟨?_,trivial⟩
  change lam i.1 ≤ _
  apply le_of_sq_le_sq _ (by have := Optic.weHigh_pos hot; positivity)
  rw [lam_sq, ← sq_abs (tau _)]
  have a := (h.space l hi).2
  have c := (h.range _ hi).2
  nlinarith [slam_pos i.1.2,abs_nonneg (tau i.1.1)]

omit [Request] [Design] [Moment]
omit [JointAPI] in
lemma time_ne {t i} (hi : atTime x t i ≠ 0) : ∃ k, x ((k,i.1),i.2) ≠ 0 := by
  by_contra! h
  have e : (fun k => fiber k x i) = 0 := funext h
  exact hi (by rw [atTime_apply,e,map_zero];rfl)

lemma fixed_slice [TimeAPI] {x : Wave} (h : Musical 0.01 x) (fin : Fits 1 x) (t : ℝ) :
    sprojectTT (atTime x t) = atTime x t ∧
    sreflectWave .wall (atTime x t) = atTime x t ∧
    ∀ i, sbarOp (atTime x t) (i.1, Swap.rev i.2) = atTime x t i := by
  have a : sprojectTT.RowFin := by
    joint_norm; exact rowFin_jointDegree _
  refine ⟨?_,?_,fun i => ?_⟩
  · rw [← atTime_rowFin a,← projectTT,h.tt.fixed]
  · rw [← atTime_rowFin (rowFin_sreflectWave _), ← reflectWave, h.mirror]
  rw [← atTime_barOp (sliceable_of_one fin), atTime_apply, atTime_apply]
  apply congrArg (fun z => ttoFn z t)
  funext k
  simpa only [fiber_apply,cbar_apply] using congrFun h.real ((k,i.1),i.2)

end
def draw [UIdx] (x : Wave) (t : ℝ) := veilLine t • atTime x t

lemma source [JointAPI] [BaseAPI] [TimeAPI] {hot : Bool} {x : Hy Wave}
    (mu : Ev (Musical 0.01 x)) (w : Ev (Window hot x)) :
    Ev (Lamp.Source hot (draw x)) := by
  have b : Ev (N ^ (-Optic.tau) ≤ time (-11)) := by
    have a : Ev (2 * N ^ (-Optic.tau) ≤ r0) := by unfold Optic.tau r0; price []
    have b : Ev (22*r2 ≤ r0) := by unfold r0 r2; price []
    filter_upwards [a,b] with _ x y; unfold time; linarith
  have e : Ev (time 0.5 ≤ 0.08) := by unfold time; unfold r0 r2; price []
  filter_upwards [mu,w,b,e,levels hot] with _ z y b e l
  have f := y.fin l
  have k (t : ℝ) := fixed_slice (musical_smul z (veilLine t)) ((f.fits _).rsmul _) t
  simp only [LinearMap.map_smul_of_tower atTime,Pi.smul_apply] at k
  refine ⟨fun i => ?_,fun t h => ?_,fun t i hi => ?_,
    fun t => (k t).1,fun t => (k t).2.1,fun t => (k t).2.2⟩
  · exact veil_cont.smul ((continuous_apply i).comp (continuous_atTime_one (f.fits _)))
  · apply Icc_subset_Icc b e
    by_contra g
    exact h (by rw [draw,veilLine_supp g,zero_smul])
  · rw [draw,Pi.smul_apply] at hi
    obtain ⟨_,h⟩ := time_ne (right_ne_zero_of_smul hi)
    exact y.space l h

section

variable [Dial] [Years.Fleet] [Seed] [Stage] [Voyage] [RawKit] [Kit]

lemma spell [Sparse] [Ribbon] [ClipAPI] [BaseAPI] [SpectralAPI] [KitCost] [KitBasic]
    [MirrorOK] [JointAPI] [ErrorAPI] [ExtractionCost] [ReflectionAPI] [RoughAPI]
    {w : Hy Control} (hw : Ev (w ∈ controlSet)) :
    Ev (Musical 0.01 (injectU† (hotAt w))) := by
  filter_upwards [((hot_ember hw).energy le_rfl).fits,insert,tail hw,clear_ev,
    (tile22 false).smooth] with _ f k t c s
  have g : wet (heart w) :=
    (cyl_mem ((warm_heart t s).clean c).cm.continuous).restrict _
  exact k.musical (f.wmono (temp_le_full (by norm_num))) (ClipAPI.bar g) (ClipAPI.wall g)

lemma drive_source [Sparse] [Ribbon] [ClipAPI] [BaseAPI] [SpectralAPI] [KitCost] [KitBasic]
    [MirrorOK] [JointAPI] [ErrorAPI] [ExtractionCost] [ReflectionAPI] [RoughAPI] [TimeAPI]
    {w : Hy Control} (hw : Ev (w ∈ controlSet)) (hot : Bool) :
    Ev (Lamp.Source hot (driveAt w hot)) := by
  have e [UIdx] : driveAt w hot = draw (pre hot (hotAt w)) := by rw [drive_eq]; rfl
  have g : Ev (Musical 0.01 (pre hot (hotAt w))) := by
    filter_upwards [spell hw] with _ h
    rw [pre,trim,MatOp.sub_ap]
    exact musical_smul (musical_sub (musical_lo h _) (musical_lo h _)) _
  simp only [e]
  apply source g
  filter_upwards [g,levels hot] with _ h l
  refine ⟨h.cone, fun i hi => ?_⟩
  rw [pre,Pi.smul_apply, trim] at hi
  obtain ⟨_,a,b⟩ := interval_support (dial_pos _) (dial_mono l.order).le
    (right_ne_zero_of_smul hi)
  exact ⟨l.low.trans a, b.trans (by linarith only [l.upper])⟩

end
/-! ## Low field -/

lemma lo_bound {p : Hy ℝ} {w : [UIdx] → Wt (CIdx × I)} {c : Budget} :
    OMB c w w (lo p) 1 := by
  refine ⟨1,.of_forall ?_,.rfl⟩
  intro
  have g : MBd w w (lo p) 1 := by
    unfold lo tk
    apply MBd.diag zero_le_one
    intro i
    change _ * ‖(gauze _ : ℂ)‖ ≤ _
    rw [one_mul,Complex.norm_real,gauze,Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
    exact mul_le_of_le_one_right (w.pos _).le (Real.smoothTransition.le_one _)
  exact g.bd

lemma lo_deep [FlashGate] [Fintype I] {p : Hy ℝ} (hp : Ev (1 ≤ p)) :
    Deep (lo (I := I) p) := by
  have f : p⁻¹ ≲ 1 := by price [hp]
  simpa [lo,tk,gauze,div_eq_inv_mul] using
    deep_transition_ball (I := I) (fun _ => p⁻¹) (fun _ => 0) (fun _ => 0) (fun _ => f)

section
variable [Dial] [Years.Fleet] [Seed] [Stage] [Voyage] [RawKit]
  [Sparse] [Ribbon] [ClipAPI] [BaseAPI] [SpectralAPI] [ConAPI]
  [ErrorAPI] [ExtractionCost] [ReflectionAPI] [RoughAPI]
  {w : Hy Control}

lemma pulse_price (hw : Ev (w ∈ controlSet)) :
    OBall puff (temp 0.5) (hotAt w + ashAt w) m :=
  (((hot_ember hw).energy le_rfl).wmono_ev
    (.of_forall (by intro; exact temp_le_full (by norm_num)))).add ((ash_soot hw).temp _)

lemma wet_price (hw : Ev (w ∈ controlSet)) :
    OBall mist (temp 0.5) (incomingAt w) m := by
  simp only [share]
  exact ((pulse_price hw).mono Force.Cost.tone_haze).add ((calm_soot hw).temp _)

end

structure MusicalDust (x : Hy (CField Ix.State)) : Prop where
  real : Ev (cbar x = x)
  wall : Ev (reflectState .wall x = x)
  near : RM.Near x 0
  bounds (k : ℕ) : OBall coarse (temp k) x 1

structure Melody (r : ℝ) (u : Hy Wave) : Prop where
  musical : Ev (Musical r u)
  near : RM.Near u 0
  bounds (s : ℝ) : OBall coarse (full s) u 1

lemma Melody.score [JointAPI] {r} {u : Hy Wave} (h : Melody r u) {s} (l : r ≤ s) :
    Score s u :=
  ⟨h.musical.mono (fun a => ⟨a.cone.mono l,a.tt,a.mirror,a.real⟩),
    fun _ => (h.bounds _).fits, h.bounds _⟩

lemma MusicalDust.melody [MirrorOK] [JointAPI] [BaseAPI] [RoughAPI]
    [GalaxyAPI] [BrightSky] {x : Hy (CField Ix.State)}
    {U : Hy (COp WaveIx Ix.State)} {r : ℝ} (h : MusicalDust x)
    (i : Ev (Insert r U)) (s : Rough .base 1 0.5 .F .T U) (d : Deep U) :
    Melody r (U† x) where
  musical := by
    filter_upwards [i,h.real,h.wall,(h.bounds 1).fits] with _ v a b f
    exact v.musical (f.wmono (temp.mono (by norm_num))) a b
  near := h.near.op_high (d.dag ((s.shift.omb (t := 0) (s := 1) (by norm_num)).maps))
    (s.dag.shift.omb_one.mono coarse.base_le) (h.bounds 1) (by norm_num) (by norm_num)
  bounds t := by
    obtain ⟨n,l⟩ := exists_nat_gt (t + 0.5)
    exact (((s.dag.shift.omb l.le).mono coarse.base_le).ap (h.bounds n)).trans (by price [])
lemma Melody.lo [MirrorOK] [JointAPI] [GalaxyAPI] [BrightSky] [FlashGate]
    {r} {u : Hy Wave} (h : Melody r u) {p : Hy ℝ} (hp : Ev (1 ≤ p)) :
    Melody r (lo p u) where
  musical := h.musical.mono fun g => musical_lo g _
  near := h.near.op (lo_deep hp) lo_bound (by simpa using h.bounds 0)
  bounds _ := (lo_bound.ap (h.bounds _)).trans (by price [])

section

variable [Pace] [Dial] [Years.Fleet] [Seed] [Stage] [Voyage] [Shot] [RawKit] [Kit]

structure Leaves : Prop where
  score : Score 0.02 kindling
  near : RM.Near kindling 0
  freq : Ev (∀ i, N ^ (zed / 40) ≤ lam i.1 → kindling i = 0)
  cost : OBall mist 1 kindling m

lemma leaves [Span] [GoodSpan] [GoodShot] [Sparse] [Ribbon]
    [ClipAPI] [BaseAPI] [SpectralAPI] [ConAPI] [ErrorAPI] [ExtractionCost]
    [ReflectionAPI] [RoughAPI] [KitCost] [KitBasic] [Lit]
    [MirrorOK] [JointAPI] [GalaxyAPI] [BrightSky] [FlashGate] : Leaves := by
  have hw : Ev (control ∈ controlSet) := GoodShot.course.mono And.left
  have g := Lit.holds
  have a : MusicalDust incoming := ⟨g.real,g.mirror,g.near,fun k => (g.bw.motif k).temp⟩
  let p : Hy ℝ := dial (bottom false)
  have hp : Ev (1 ≤ p) := .of_forall (by intro; exact one_le_pow₀ (by norm_num))
  have hp' : Ev (6*p ≤ N ^ (zed / 40)) := by
    have h := (bottom_bounds false).mono And.right
    change Ev (p ≤ 2.4 * N ^ (zed / 100)) at h
    price [h]
  have f := a.melody insert KitCost.u KitCost.u_deep
  have k : Melody 0.01 kindling := f.lo hp
  refine ⟨k.score (by norm_num),k.near,?_,?_⟩
  · filter_upwards [f.musical,hp,hp'] with _ v l p i hi
    exact not_ne_iff.mp (fun h => (cone_low v.cone l h).not_ge (p.trans hi))
  · exact (lo_bound.ap ((KitCost.u.dag.shift.omb_one.mono mist.base_le).ap
      (wet_price hw))).trans (by price [])

end
/-! ## Elliptic output -/

lemma half_split {c : Budget} {a q : Hy ℝ} {x : Hy (CField I)}
    (h : OBall c (full 0.5) x a) (hq : Ev (1 ≤ q)) :
    ∃ y : Hy (CField I), OBall c (full 1) y (q*a) ∧ OBall c 1 (x - y) (a/√q) := by
  let p : Hy (CIdx × I → ℂ) := fun i => if lam i.1 ≤ q then 1 else 0
  have low : OMB c 1 (full 1) (MatOp.diag p) q := by
    refine ⟨q,?_,.rfl⟩
    filter_upwards [hq] with _ g
    refine (MBd.diag (zero_le_one.trans g) (fun i => ?_)).bd
    rw [full_apply,Real.rpow_one]
    simp only [p,Wt.one_apply,mul_one]
    split
    · simpa
    · simpa using zero_le_one.trans g
  have high : OMB c (full 0.5) 1 (MatOp.diag (1-p)) (√q)⁻¹ := by
    refine ⟨(√q)⁻¹,?_,.rfl⟩
    filter_upwards [hq] with _ g
    refine (MBd.diag (by positivity) (fun i => ?_)).bd
    rw [full_apply, show (0.5 : ℝ) = 1/2 by norm_num, ← Real.sqrt_eq_rpow]
    simp only [p,Wt.one_apply,Pi.sub_apply,Pi.one_apply,one_mul]
    rw [← div_eq_inv_mul,le_div_iff₀ (Real.sqrt_pos.mpr (zero_lt_one.trans_le g))]
    split
    · simp
    · rename_i u
      simpa using Real.sqrt_le_sqrt (le_of_not_ge u)
  refine ⟨_,low.ap (h.wmono_ev (.of_forall (by intro; exact full.one_le (by norm_num)))),
    ((high.ap h).congr (.of_forall ?_)).trans (by price [])⟩
  intro; funext i
  rw [MatOp.diag_ap]
  simp [sub_mul, MatOp.diag_ap]
lemma high_cut {c : Budget} {p : Hy ℝ} (hp : Ev (0 < p)) :
    OMB c (full 1) 1 (hicut (I := I) p) p⁻¹ := by
  refine ⟨p⁻¹,?_,.rfl⟩
  filter_upwards [hp] with _ g
  unfold hicut
  refine (MBd.diag (inv_nonneg.mpr g.le) (fun i => ?_)).bd
  rw [full_apply, Real.rpow_one, Wt.one_apply, one_mul,Complex.norm_real]
  rw [Real.norm_of_nonneg (Real.smoothTransition.nonneg _), ← div_eq_inv_mul]
  by_cases z : lam i.1 / p ≤ 1
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
    exact div_nonneg (lam_pos _).le g.le
  exact (Real.smoothTransition.le_one _).trans (le_of_not_ge z)

lemma char [Dial] [Years.Fleet] [Seed] [Stage] [Voyage] [RawKit]
    [Sparse] [Ribbon] [ClipAPI] [BaseAPI] [SpectralAPI]
    [ErrorAPI] [ExtractionCost] [ReflectionAPI] [RoughAPI]
    [Kit] [RunAPI]
    {w : Hy Control} (hw : Ev (w ∈ controlSet)) :
    OBall faint 1 (hicut (N ^ (zed / 40)) (ellLift† (incomingAt w)))
      (m * N ^ (-10 * Years.eps)) := by
  let p : Hy ℝ := N ^ (zed / 40)
  let q : Hy ℝ := N ^ (zed / 1000)
  have p0 : Ev (0 < p) := by unfold p; price []
  have q0 : Ev (1 ≤ q) := by unfold q; price []
  obtain ⟨y,hy,iy⟩ := (share2 hw).split q0
  obtain ⟨z,hz,iz⟩ := half_split (((hot_ember hw).energy le_rfl).mono Force.Cost.tone_faint) q0
  have a := (high_cut p0).ap ((ellLift_dag_one.mono faint.base_le).ap (hy.add hz))
  have g : OMB faint 1 1 (hicut (I := EllIx) p) 1 :=
    ⟨1,.of_forall (by intro; exact (mbd_hicut ..).bd),.rfl⟩
  have b := g.ap ((rough_ellLift.dag.shift.l2.mono faint.base_le).ap (iy.add iz))
  refine ((a.trans ?_).add (b.trans ?_)).congr (.of_forall ?_)
  · unfold p q; price []
  · unfold q; price []
  · intro
    rw [← map_add, ← map_add, show y+z+(incomingAt w - hotAt w - y + (hotAt w - z)) =
      incomingAt w by abel]

/-! ## Outer frequency remainders -/

lemma vanish {p : Hy ℝ} (hp : Ev (0 < p)) (g : 1 ≺[faint] p)
    {x : Hy ℝ} (h : ∀ n : ℕ, x ≲[faint] (p ^ n)⁻¹) :
    x ≺[coarse] 1 := by
  have b : Huge 0 p := by
    intro y hy
    obtain ⟨d,l⟩ := std_zero_iff.mp hy
    price [g,hp,l]
  have u : x ≺[Budget.poly 0 p] 1 := by
    rw [b.strict_poly_iff]
    intro y hy
    obtain ⟨d,l⟩ := std_zero_iff.mp hy
    obtain ⟨n,hn⟩ := exists_nat_gt (d+1)
    have e : Ev (p ^ y * p ≤ p ^ n) := by
      filter_upwards [l, show Ev (1 ≤ p) by price [hp,g]] with _ k a
      rw [k, ← Real.rpow_add_one (by linarith), ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le a hn.le
    price [hp,g,e,h n]
  exact fun k => u (k.mono ((Cost.huge_m.poly_le_iff_lt b).mpr g))

lemma extinguish {p : Hy ℝ} (hp : Ev (0 < p)) (g : 1 ≺[faint] p)
    {x : Hy (CField I)} (h : ∀ n : ℕ, OBall faint 1 x (p ^ n)⁻¹) :
    Moot x :=
  ⟨wnorm 1 x, (h 0).fits.mono (fun f => f.self), Or.inr (vanish hp g fun n => (h n).norm)⟩
lemma lo_high {q : Hy ℝ} (hq : Ev (1 ≤ q)) (n : ℕ) {c : Budget} :
    OMB c (full n) 1 (1 - lo (I := I) q) (q ^ n)⁻¹ := by
  refine ⟨(q ^ n)⁻¹,?_,.rfl⟩
  filter_upwards [hq] with _ g
  rw [lo, tk, ← MatOp.diag_one, ← map_sub]
  refine (MBd.diag (by positivity) (fun i => ?_)).bd
  rw [Wt.one_apply, full_apply, one_mul, Real.rpow_natCast]
  rw [Pi.sub_apply,Pi.one_apply, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real]
  by_cases z : |tau i.1.1| ≤ q
  · rw [gauze_small (by linarith) z,sub_self,norm_zero]
    have := lam_pos i.1
    positivity
  apply le_trans (b := 1)
  · rw [Real.norm_eq_abs, gauze]
    exact abs_sub_le_of_nonneg_of_le zero_le_one le_rfl (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)
  rw [← div_eq_inv_mul, one_le_div (by positivity)]
  exact pow_le_pow_left₀ (by linarith) ((le_of_not_ge z).trans
    ((abs_tau_le _).trans (tlam_le_lam _))) _

lemma soft_eq [Dial] [Years.Fleet] [Seed] [Stage] [Voyage] [RawKit] [Kit] [UIdx] :
    softAt = fun w => lo (dial (bottom false)) (injectU† (incomingAt w)) := rfl

section
variable [Kit] [KitCost] [RoughAPI]

lemma lo_moot {p q : Hy ℝ} (hp : Ev (0 < p)) (hq : Ev (1 ≤ q)) (small : p * m ≲[faint] 1)
    (fee : 1 ≺[faint] q/p)
    {x : Hy (CField Ix.State)}
    (h : ∀ n : ℕ, OBall faint (temp n) x (p^n * m)) :
    Moot (injectU† x - lo q (injectU† x)) := by
  apply extinguish (p := q / p) (by price [hp,hq]) fee
  intro n
  have s : OMB faint (temp (n+1 : ℕ)) (full n) (injectU†) 1 :=
    (KitCost.u.dag.shift.omb (by push_cast;linarith)).mono faint.base_le
  refine (((lo_high hq n).ap (s.ap (h (n+1)))).congr (.of_forall ?_)).trans ?_
  · intro;rw [MatOp.sub_ap,MatOp.one_ap]
  · simp only [pow_succ,div_pow]
    price [small]

variable [Dial] [Years.Fleet] [Seed] [Stage] [Voyage] [RawKit]
    [Sparse] [Ribbon] [ClipAPI] [BaseAPI] [SpectralAPI] [ConAPI]
    [ErrorAPI] [ExtractionCost] [ReflectionAPI] [Leak.BandAPI] [Leak.ZAPI]

lemma char_split {w : Hy Control} (hw : Ev (w ∈ controlSet)) :
    Moot (injectU† (incomingAt w) - softAt w -
      m • (pre false (hotAt w) + pre true (hotAt w))) := by
  have lb : Ev (1.2 * N ^ (zed / 100) ≤ dial (bottom false)) :=
    (bottom_bounds false).mono And.left
  have lc : Ev (0.3 * (m⁻¹ * N ^ (b / 10)) ≤ dial (ceiling true)) :=
    (ceiling_bounds true).mono And.left
  have i := lo_moot (x := incomingAt w - hotAt w) (p := 1) (q := dial (bottom false))
    (by price []) (by price [lb,Cost.faint_small]) (by price []) (by price [lb,Cost.faint_small])
    (fun n => by simpa using (share2 hw).temp n)
  have e : OBall faint 1 (hotAt w) m :=
    (((hot_ember hw).energy le_rfl).mono Force.Cost.tone_faint).wmono_ev
      (.of_forall (by intro; exact full.one_le (by norm_num)))
  have j := lo_moot (p := m⁻¹) (q := dial (ceiling true))
    (by price []) (by price [lc,Cost.faint_small]) (by price []) (by price [lc,Cost.faint_small])
    ((hot_band hw).temp_ball e (by price [Cost.huge_m.same_poly.1]))
  refine (i.add j).congr (.of_forall (by
    intro
    rw [soft_eq,pre,pre,← smul_add, smul_smul,mul_inv_cancel₀ m_pos.ne',one_smul,
      trim, trim, MatOp.sub_ap, MatOp.sub_ap, map_sub, map_sub,
      show ceiling false = bottom true by rfl]
    abel))

end
/-! ## Dyadic decomposition for the finer estimates -/

section

lemma few_rungs (hot : Bool) : Nat.cast (bank hot).card ≲[faint] 1 := by
  have u : Ev (dial (ceiling hot) ≤ m⁻¹ ^ 2) := by
    have a := (ceiling_bounds hot).mono And.right
    cases hot <;> simp only [Optic.weHigh,Bool.false_eq_true,↓reduceIte] at a <;> price [a]
  have h : Ev (((bank hot).card : ℝ) * Real.log 2 ≤ 2 * Real.log m⁻¹) := by
    filter_upwards [u] with _ g
    have k := Real.log_le_log (dial_pos _) g
    rw [dial,Real.log_pow,Real.log_pow,Nat.cast_ofNat] at k
    refine (mul_le_mul_of_nonneg_right ?_ (Real.log_nonneg (by norm_num))).trans k
    exact_mod_cast (show (bank hot).card ≤ ceiling hot by simp [bank])
  price [h, Cost.huge_m.log_subpow, Real.log_pos (show (1:ℝ) < 2 by norm_num)]

variable [Kit] [UIdx]

def step (p : ℝ) (x : CField Ix.State) : Wave :=
  m⁻¹ • rung p (injectU† x)

lemma pre_sum {hot : Bool} (l : Levels hot) (x : CField Ix.State) :
    pre hot x = ∑ i ∈ bank hot, step (dial i) x := by
  let f (i : ℕ) := m⁻¹ • lo (dial i) (injectU† x)
  rw [pre,trim,MatOp.sub_ap,smul_sub]
  refine (Finset.sum_Ico_sub f l.order.le).symm.trans ?_
  apply Finset.sum_congr rfl
  intro i _
  rw [step,rung, MatOp.sub_ap, smul_sub, ← show dial (i+1) = 2 * dial i from pow_succ' ..]
structure Stair (hot : Bool) (p : ℝ) : Prop where
  levels : Levels hot
  lo : 1.2 * Optic.weLow hot ≤ p
  hi : p ≤ 0.3 * Optic.weHigh hot

variable {p : ℝ} {hot : Bool}

section
omit [Kit]

lemma Stair.of_rung (l : Levels hot) {i} (h : i ∈ bank hot) : Stair hot (dial i) := by
  obtain ⟨a,b⟩ := Finset.mem_Ico.mp h
  refine ⟨l,l.low.trans (dial_mono.monotone a),?_⟩
  have e := dial_mono.monotone b
  rw [show dial (i+1) = 2 * dial i from pow_succ' ..] at e
  linarith [l.upper]

lemma Stair.one (t : Stair hot p) : 1 ≤ p := by
  linarith [t.lo,t.levels.high]

structure Chime (hot : Bool) (p : ℝ) (x : Wave) : Prop where
  stair : Stair hot p
  cone : InCone 0.01 x
  band (i) (hi : x i ≠ 0) :
    p ≤ |tau i.1.1| ∧ |tau i.1.1| ≤ 2.84 * p

lemma Chime.window {x} (h : Chime hot p x) : Window hot x :=
  ⟨h.cone,fun i hi => ⟨h.stair.lo.trans (h.band i hi).1,
    (h.band i hi).2.trans (by linarith only [h.stair.hi])⟩⟩
end

lemma rung_chime [JointAPI] (u : Insert 0.01 injectU) (t : Stair hot p)
    (x : CField Ix.State) : Chime hot p (step p x) := by
  have v : InCone 0.01 (injectU† x) := by
    rw [InCone, ← (rowFin_coneCut _).mul_ap, ← dag_coneCut, ← MatOp.dag_mul,u.cone]
  refine ⟨t,?_,fun i hi => ?_⟩
  · rw [step,rung,MatOp.sub_ap]
    exact ((cone_lo v _).sub (cone_lo v _)).rsmul _
  · rw [step,rung,Pi.smul_apply] at hi
    have a := t.one
    obtain ⟨_,l,r⟩ := interval_support (by linarith) (by linarith)
      (right_ne_zero_of_smul hi)
    exact ⟨l,r.trans (by linarith)⟩

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Force
