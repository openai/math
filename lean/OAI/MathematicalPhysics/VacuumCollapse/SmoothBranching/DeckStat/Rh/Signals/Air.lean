module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Rh.Signals.Screen
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.PairSmoothAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.PDOOp
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.PDOExact
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Order-zero principal symbols and spectra

This file builds the **linear** part of our statistical preparation
calculus. `Reads` means, up to blur, left quantization of the principal
symbol applied to the play of the tape. We prove linear and symbolic
closure rules using Playback: machines (operators with controlled Sobolev
order respecting reality) send displayed stocks to displayed stocks,
preserving blur, and if order ≤-1 fade the whole stock into blur.

We define a link (cross-spectrum) of two stocks. Given two reads, even
vector-valued, they are displayed by linked stocks, with spectrum
given by symbolic calculus. Thus vector reads are jointly prepared.
Finally for two scalar reads we compute the three diagonal means needed
for nonlinear playback. This completes the codec by Screen.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Rh.Signals

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open scoped Extensions.Matrix FilterAll Ultra.Auction

open scoped FastInstances Matrix ComplexConjugate
open scoped Matrix.Norms.Elementwise FastInstances.Elementwise
sb_fix_matrix
open Ultra Micro Stat Stat.Rf Filter

local notation "N" => Freq.N

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

abbrev Map (I J : Type) := Hy (MSym 3 I J)

def Daylight (a : Map I J) := ∀ j i, Valid (fun z => a z j i)

def RealSymbol (a : Map I J) :=
  Ev (∀ j i x ξ, a (x,-ξ) j i = conj (a (x,ξ) j i))

namespace Daylight
variable {a c : Map I J} {d : Map J K}

lemma symbol (h : Daylight a) : Symb sharp 1 0 0 a := .matrix fun j i => (h j i).order

lemma real (h : Daylight a) : RealSymbol a :=
  eventually_all.mpr fun j => eventually_all.mpr fun i => (h j i).reality

lemma make (h : Symb sharp 1 0 0 a) (r : RealSymbol a) : Daylight a :=
  fun j i => ⟨h.entry j i, r.mono (fun h => h j i)⟩

lemma congr (h : Daylight a) (e : Ev (a = c)) : Daylight c :=
  make (h.symbol.congr e) ((h.real.and e).mono (by rintro _ ⟨h,e⟩; beta_reduce; rw [← e]; exact h))

lemma add (h : Daylight a) (g : Daylight c) : Daylight (a+c) :=
  make (h.symbol.add g.symbol) <| by
    unfold RealSymbol
    filter_upwards [h.real,g.real] with i p q
    simp [p,q]

lemma comp (g : Daylight d) (h : Daylight a) : Daylight (fun z => d z * a z) :=
  make ((g.symbol.mat_mul h.symbol).cong_order (zero_add _)) <| by
    unfold RealSymbol
    filter_upwards [h.real,g.real] with i p q
    simp [Matrix.mul_apply,p,q]

lemma leading (h : Daylight a) : Leading sharp 0 (qt 0 a) a :=
  ⟨h.symbol,fun r => ⟨0,.zero, by simp only [sub_self, map_zero]; exact .zero⟩⟩

lemma good : QTGood 1 0 := by constructor <;> norm_num

lemma machine [QTAPI] (h : Daylight a) : Machine 0 (qt 0 a) where
  bd := (h.symbol.qt_order good 0).bd
  real := by
    filter_upwards [h.real] with i e
    intro u hu
    have ee : (fun z : PS 3 => (a (z.1,-z.2)).map conj) = a := by
      ext; simp [e]
    rw [vflipConj_qt, ee,hu]

end Daylight

def asMap (m : Row I) : MSym 3 I Unit := fun z => Matrix.of (fun _ => m z)

omit [Fintype I] in
lemma daylight {m : Hy (Row I)} (h : ValidRow m) : Daylight (asMap m) :=
  fun _ => h

variable [Freq] {S : Session} {T : Tape I}

/-- The read relation is "output of the principal symbol plus a veil". -/
structure Broadcast (S : Session) (T : Tape I) (y : Shot (J → ℝ)) (a : Map I J) : Prop where
  day : Daylight a
  shade : Veil S (y - send (qt 0 a) (play T.run))

abbrev Reads (S : Session) (T : Tape I) (y : Shot ℝ) (m : Hy (Row I)) :=
  Broadcast S T (up y) (asMap m)

def emit (a : Hy Out) (y : Shot ℝ) :=
  down (send (qt 0 (boxC a)) (up y))

namespace Broadcast
variable {y z : Shot (J → ℝ)} {a c : Map I J}

lemma congr (h : Broadcast S T y a) (e : ∀ᶠ ω in S.hp, Ev (y ω = z ω)) (e' : Ev (a = c)) :
    Broadcast S T z c where
  day := h.day.congr e'
  shade := h.shade.congr (by
    filter_upwards [e] with ω he
    filter_upwards [he,e'] with i f g
    change y ω - action (qt 0 a) (play T.run ω) = z ω - action (qt 0 c) (play T.run ω)
    rw [f,g])

lemma add [MaskTheory] (h : Broadcast S T y a) (g : Broadcast S T z c) :
    Broadcast S T (y+z) (a+c) where
  day := h.day.add g.day
  shade := by
    have e (f : Shot (I → ℝ)) :
        send (qt 0 (a+c)) f = send (qt 0 a) f + send (qt 0 c) f := by
      funext ω i
      change playReel (qt 0 (a+c) _) = _
      rw [map_add, LinearMap.add_apply, map_add]
      rfl
    rw [e,add_sub_add_comm]
    exact h.shade.add g.shade

lemma zero : Broadcast S T y 0 ↔ Veil S y := by
  have e : send (qt 0 (0 : MSym 3 I J)) (play T.run) = 0 := by
    funext ω i
    change playReel (qt 0 (0 : MSym 3 I J) _) = 0
    rw [map_zero, LinearMap.zero_apply, map_zero]
  exact ⟨fun h => by simpa only [e,sub_zero] using h.shade,
    fun h => ⟨.make .zero (.of_forall (by simp)), by simpa only [e,sub_zero]⟩⟩

variable [WickTheory] [TorBoxAPI] [Harmony] [MaskTheory] [Later] [QTAPI]

lemma shown (ok : Sound S T) (h : Broadcast S T y a) :
    ∃ u, Quiet u ∧ Display S (relay (clipped (qt 0 a)) T.run + u) y := by
  obtain ⟨u,q,d⟩ := h.shade
  exact ⟨u,q, by simpa only [add_sub_cancel] using
    (((proper_sound ok).display.send h.day.machine).add d)⟩

lemma onward (ok : Sound S T) (h : Broadcast S T y a)
    {b : Map J K} (g : Daylight b) {M : Hy (FOp 3 J K)}
    (hm : Ev (Mirror M)) (d : OrdOp sharp (-1) (M - qt 0 b)) :
    Broadcast S T (send M y) (fun z => b z * a z) := by
  let c : Map I K := fun z => b z * a z
  let D : Hy (FOp 3 I K) := M.comp (qt 0 a) - qt 0 c
  have hc : Daylight c := g.comp h.day
  have m : Machine 0 M := ⟨(show OrdOp sharp 0 M by
    simpa using (d.mono_order (by norm_num)).add (g.symbol.qt_order Daylight.good 0)).bd, hm⟩
  have dro : OrdOp sharp (-1) D :=
    .sub_trans (by
      simpa only [LinearMap.sub_comp,add_zero] using d.comp (h.day.symbol.qt_order Daylight.good 0))
      ((g.symbol.qt_comp1 h.day.symbol Daylight.good 0 0 0).cong_order (by ring))
  have dr : Machine (-1) D :=
    ⟨dro.bd, by
      filter_upwards [hm,h.day.machine.real,hc.machine.real] with i p q r
      intro u hu
      dsimp [D]
      rw [map_sub,p _ (q _ hu),r _ hu]⟩
  have pk := (proper_sound ok).toPack
  refine ⟨hc, ?_⟩
  refine ((h.shade.send m).add (pk.fade dr)).congr ?_
  rw [map_sub]
  filter_upwards [pk.display.wide] with ω hw
  filter_upwards [h.day.machine.replay hw.1.active.smooth] with i he
  let f := play T.run ω
  change send M y ω - playReel (M (reel (action (qt 0 a) f))) + playReel (D (reel f)) =
    send M y ω - playReel (qt 0 c (reel f))
  rw [he]
  dsimp [D]
  rw [map_sub]
  abel

end Broadcast

namespace Reads
variable {y y' : Shot ℝ} {m m' : Hy (Row I)}

lemma valid (h : Reads S T y m) : ValidRow m := h.day ()

lemma congr (h : Reads S T y m) (e : ∀ᶠ ω in S.hp, Ev (y ω = y' ω))
    (e' : Ev (m = m')) : Reads S T y' m' :=
  Broadcast.congr h (e.mono fun _ he => he.mono (fun h => congrArg enter h))
    (e'.mono fun h => congrArg asMap h)

lemma blur : Reads S T y 0 ↔ Blur S y := Broadcast.zero

variable [WickTheory] [TorBoxAPI] [Harmony] [MaskTheory] [Later]

lemma stack {z : Shot (J → ℝ)} {a : Map I J}
    (h : ∀ j, Reads S T (fun ω => fun x => z ω x j) (fun g => a g j)) :
    Broadcast S T z a := by
  refine ⟨fun j => (h j).day (), veil_pi (fun j => Veil.congr (h j).shade ?_)⟩
  refine .of_forall fun ω => .of_forall ?_
  intro i
  have e (f : FSeq 3 I) :
      pr () (qt 0 (asMap (fun g => a g j)) f) = pr j (qt 0 a f) := by
    rw [pr_eq_sum_entry,pr_eq_sum_entry]
    simp only [entry_qt]; rfl
  funext x u
  exact congrArg (fun w => z ω x j - (synth w x).re) (e (reel (play T.run ω)))

omit [WickTheory] [TorBoxAPI] [Later] in
lemma begin (ok : Sound S T) (i : I) : Reads S T (T.read i) (coord i) := by
  classical
  let m : MSym 3 I Unit := asMap (coord i)
  have e : qt 0 m = mmulOp (fun _ => m 0) := qt_freq 0 (fun _ => m 0)
  have p (f : FSeq 3 I) : pr () (qt 0 m f) = pr i f := by
    funext k
    change vecAt k (qt 0 m f) () = vecAt k f i
    rw [e, vecAt_mmulOp]
    simp [m,Matrix.mulVec,dotProduct,asMap,coord]
  refine ⟨Daylight.make (SymOn.const (m 0)) (.of_forall (by simp [asMap,coord])),
    Veil.zero.congr ?_⟩
  filter_upwards [(proper_sound ok).quick] with ω hw
  filter_upwards [hw.replay] with _ he
  refine (sub_eq_zero.mpr ?_).symm
  change enter (T.read i ω) = playReel (qt 0 m (reel (playReel (lead T.run ω))))
  rw [he]
  funext x u
  exact congrArg (fun w => (synth w x).re) (p _).symm

variable [QTAPI]

lemma bounds (ok : Sound S T) (h : Reads S T y m) :
    ∀ᶠ ω in S.hp, Wide (y ω) 1 ∧ Wide (lighter (y ω)) N⁻¹ := by
  obtain ⟨_,_,d⟩ := h.shown ok
  exact Cast.bounds d

lemma smooth (ok : Sound S T) (h : Reads S T y m) : ∀ᶠ ω in S.hp, Smooth (y ω) :=
  (h.bounds ok).mono fun _ hw => hw.1.active.smooth

set_option backward.isDefEq.respectTransparency.types false in
lemma onward (ok : Sound S T) (h : Reads S T y m)
    {a : Hy Out} (g : Valid a) {M : Hy (FOp 3 Unit Unit)}
    (hm : Ev (Mirror M)) (d : OrdOp sharp (-1) (M - qt 0 (boxC a))) :
    Reads S T (down (send M (up y))) (scale a m) :=
  (Broadcast.onward ok h (fun _ _ => g : Daylight (boxC a)) hm d).congr
    (.of_forall fun _ => .of_forall rfl) (.of_forall (by
      intro; ext; simp [Matrix.mul_apply,asMap,scale]))

lemma play (ok : Sound S T) (h : Reads S T y m) {a : Hy Out} (g : Valid a) :
    Reads S T (emit a y) (scale a m) :=
  h.onward ok g ((show Daylight (boxC a) from fun _ _ => g).machine.real)
    (by simp only [sub_self]; exact .zero)

end Reads

omit [Freq] in
lemma valid_macro [TorBoxAPI] [Harmony] {c : Stage ℝ} (h : Macro c 1) :
    Valid (fun z => c z.1) where
  order :=
    (SymOn.position le_rfl (fun _ => h.smooth.per) (fun x j _ => h.jet x j)).map
      Complex.ofRealCLM
  reality := .of_forall (by simp)

omit [Freq] in
lemma action_mul [TorBoxAPI] [Harmony] {f g : Stage ℝ} (hf : Smooth f) (hg : Smooth g) :
    Ev (singLine (qt 0 (boxC fun z => f z.1) (strip g)) = f*g) := by
  have t : Smooth (g*f) := {
    per := (hg.per.and hf.per).mono (fun h x k => congrArg₂ (· * ·) (h.1 x k) (h.2 x k))
    cd k := ((hg.cd k).and (hf.cd k)).mono (fun h => h.1.mul h.2)
  }
  filter_upwards [sing_strip t, strip_mul hg hf] with _ p q
  rw [mul_comm,← p,q]
  apply congrArg singLine
  have e := qt_position 0 (fun x => Matrix.of fun (_ _ : Unit) => (f x : ℂ))
  apply pr_ext
  rw [show qt 0 (boxC fun z => f z.1) = _ from e,pr_eq_sum_entry,
    Fintype.sum_unique,entry_vmulOp,join_pr]
  rfl

/-! ## The Riesz symbol -/

namespace Riesz
omit [Freq]
open Set Topology

def foot (b : ℝ) := Real.sqrt (1-b^2)
def slope (b : ℝ) :=
  (if 0 < b then Real.smoothTransition (foot b / b - 1) else 1) / foot b

lemma foot_cont : Continuous foot := by unfold foot; fun_prop

lemma cd (b : ℝ) (hb : b ∈ Icc 0 1) : ContDiffAt ℝ (↑(⊤ : ℕ∞)) slope b := by
  rcases hb with ⟨l,r⟩
  rcases r.eq_or_lt with rfl|r
  · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [eventually_gt_nhds zero_lt_one,
      (isOpen_lt foot_cont continuous_id).mem_nhds (show foot 1 < id 1 by simp [foot])]
      with x hx ex
    have e : foot x / x < 1 := (div_lt_one hx).mpr ex
    rw [slope,ite_eq_left hx,Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr e.le), zero_div]
  have t : 0 < 1-b^2 := by nlinarith
  have p : 0 < foot b := Real.sqrt_pos.2 t
  have c : ContDiffAt ℝ (↑(⊤ : ℕ∞)) foot b := by
    unfold foot
    exact ContDiffAt.sqrt (by fun_prop) t.ne'
  apply ContDiffAt.div ?_ c p.ne'
  rcases l.eq_or_lt with rfl|l
  · apply (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq
    filter_upwards [(isOpen_lt (continuous_id'.const_mul 2) foot_cont).mem_nhds
      (show 2*0 < foot 0 by simp [foot])] with x hx
    split
    · rename_i e
      exact Real.smoothTransition.one_of_one_le (by
        rw [le_sub_iff_add_le, le_div_iff₀ e, one_add_one_eq_two]
        exact (show 2*x < foot x from hx).le)
    · rfl
  · apply (Real.smoothTransition.contDiff.contDiffAt.comp b
      ((c.div contDiffAt_id l.ne').sub (contDiffAt_const (c := (1:ℝ))))).congr_of_eventuallyEq
    filter_upwards [eventually_gt_nhds l] with x hx using ite_eq_left hx

def radial (ξ : V 3) := brk ξ ^ (-1:ℝ)
def ray (i : Fin 3) (ξ : V 3) := ξ i * radial ξ

lemma spec (ξ : V 3) : radial ξ ∈ Icc 0 1 := by
  simp only [radial, Real.rpow_neg_one]
  exact ⟨inv_nonneg.mpr (brk_pos ξ).le, inv_le_one_of_one_le₀ (one_le_brk ξ)⟩

lemma foot_radial (ξ : V 3) : foot (radial ξ) = eucl ξ / brk ξ := by
  have p := brk_pos ξ
  have e : 1-(radial ξ)^2 = (eucl ξ / brk ξ)^2 := by
    rw [radial,Real.rpow_neg_one]
    field_simp
    rw [brk_sq,eucl_sq]
    ring
  rw [foot,e,Real.sqrt_sq (div_nonneg (eucl_nonneg _) p.le)]

lemma formula (i : Fin 3) (x ξ : V 3) :
    rSymbol i (x,ξ) = Complex.I * (ray i ξ * slope (radial ξ) : ℝ) := by
  have p := brk_pos ξ
  have r : 0 < radial ξ := Real.rpow_pos_of_pos p _
  rw [rSymbol,ray,slope,ite_eq_left r,foot_radial,radial,Real.rpow_neg_one]
  rw [div_inv_eq_mul,div_mul_cancel₀ _ p.ne',div_div_eq_mul_div]
  congr 2
  field_simp

lemma radial_symbol : Symb sharp 1 0 (-1) (fun z : PS 3 => radial z.2) :=
  .brk_power le_rfl _

lemma ray_symbol (i) : Symb sharp 1 0 0 (fun z : PS 3 => ray i z.2) :=
  (((SymOn.frequency le_rfl).apply i).mul radial_symbol).cong_order (add_neg_cancel _)

lemma valid (i) : Valid (rSymbol i) where
  order := by
    have s : Symb sharp 1 0 0 (fun z : PS 3 => slope (radial z.2)) :=
      (radial_symbol.mono_order (by norm_num)).post_compact isCompact_Icc cd
        (fun _ _ => .of_forall (spec _))
    exact (((((ray_symbol i).mul s).map Complex.ofRealCLM).const_smul Complex.I).cong_order
      (zero_add _)).congr (.of_forall (funext fun _ => (formula _ _ _).symm))
  reality := .of_forall (by simp [formula,ray,radial,brk_neg])

lemma tail (ξ : Hy (V 3)) :
    |1 - slope (radial ξ)| ≲[sharp] brk ξ ^ (-1:ℝ) := by
  obtain ⟨K,h⟩ := (show ContDiffOn ℝ (↑(⊤ : ℕ∞)) slope (Icc 0 1) from
    fun x hx => (cd x hx).contDiffWithinAt).exists_lipschitzOnWith (by simp)
      (convex_Icc ..) isCompact_Icc
  refine .trans (.of_le (.of_forall (abs_nonneg _)) (y := ↑K * radial ξ) (.of_forall ?_)) ?_
  · intro
    have z : slope 0 = 1 := by simp [slope,foot]
    simpa [Real.dist_eq,z,abs_of_nonneg (spec ξ).1] using
      h.dist_le_mul 0 (by simp) _ (spec ξ)
  · unfold radial
    fgrow []

def diff (i : Fin 3) (k : Idx Unit) : ℂ :=
  Complex.I * (ray i (freq k.1) * (1 - slope (radial (freq k.1))) : ℝ)

lemma diff_order (i) : OrdOp sharp (-1) (diagOp (diff i)) := by
  refine .diag (fun k => ?_)
  have h := (ray_symbol i).val (0,freq k.1)
  simp only [Real.rpow_zero,Real.norm_eq_abs] at h
  simpa only [diff,norm_mul,Complex.norm_I,one_mul, Complex.norm_real, Real.norm_eq_abs,abs_mul]
    using! h.mul (tail (freq k.1))

lemma err (i) : OrdOp sharp (-1) ((vdiffOp i).comp (rise (-1)) - qt 0 (boxC (rSymbol i))) :=
  (diff_order i).congr (.of_forall (by
    intro
    have e : boxC (rSymbol i) = fun z => rSymbol i (0,z.2) • 1 := by
      ext z _ _
      simp [boxC,rSymbol]
    rw [e, qt_diag 0 (fun ξ => rSymbol i (0,ξ))]
    apply LinearMap.ext; intro u; funext k
    simp only [LinearMap.sub_apply, LinearMap.comp_apply,Pi.sub_apply,
      diagOp_apply,vdiffOp_apply,rise_apply,diff,height,formula,ray,radial]
    push_cast
    ring))

end Riesz

omit [Freq] [Fintype I] in
lemma rise_mirror (d) : Mirror (I := I) (rise d) := by
  intro u hu
  funext k
  rw [vflipConj_apply]
  have e := congrFun hu k
  rw [vflipConj_apply] at e
  simp [rise_apply,height,freq_neg,brk_neg,e]

namespace Reads
variable {y : Shot ℝ} {m : Hy (Row I)}
variable [WickTheory] [TorBoxAPI] [Harmony] [MaskTheory] [Later] [QTAPI]

lemma mul (ok : Sound S T) (h : Reads S T y m) {c : Stage ℝ} (g : Macro c 1) :
    Reads S T (fun ω => c * y ω) (scale (fun z => c z.1) m) :=
  (h.play ok (valid_macro g)).congr ((h.smooth ok).mono fun _ p => action_mul g.smooth p)
    (.of_forall rfl)

lemma grad (ok : Sound S T) (h : Reads S T y m) (i) :
    Reads S T (fun ω => pd i (lighter (y ω))) (scale (rSymbol i) m) := by
  refine (h.onward ok (Riesz.valid i) (.of_forall ?_) (Riesz.err i)).congr ?_ (.of_forall rfl)
  · intro _ u hu
    rw [LinearMap.comp_apply,vflipConj_vdiffOp,rise_mirror _ _ hu]
  · filter_upwards [h.smooth ok] with ω hy
    have g := hy.wind (-1)
    filter_upwards [strip_wind hy (-1), sing_strip (g.pd i), g.channel_pd i] with _ p q r
    change singLine (vdiffOp i (rise (-1) (strip (y ω)))) = pd i (wind (-1) (y ω))
    rw [← p,← q]
    apply congrArg
    funext k
    exact congrFun (r (ContinuousLinearMap.id ℝ ℝ)).symm k.1

lemma light (ok : Sound S T) (h : Reads S T y m) :
    Blur S (fun ω => lighter (y ω)) := by
  have v : Valid 0 := ⟨.zero, .of_forall (by simp)⟩
  refine (blur (T:=T)).mp ((h.onward ok v (.of_forall (rise_mirror (-1))) ?_).congr ?_ ?_)
  · simp only [show boxC 0 = (0 : MSym 3 Unit Unit) from rfl,map_zero,sub_zero]
    exact .weight
  · filter_upwards [h.smooth ok] with ω hy
    filter_upwards [strip_wind hy (-1), sing_strip (hy.wind (-1))] with _ p q
    rw [p] at q
    exact q
  · exact .of_forall (by intro; funext z; simp [scale])

end Reads

/-! ## Link and propagation of covariance -/

abbrev Debt (p : Hy (FPair I J)) := PairCost sharp p N⁻¹

structure Dim (p : Hy (FPair I J)) : Prop where
  little : PairLittle p
  debt : Debt p

namespace Dim
variable {p r : Hy (FPair I J)}

section
omit [Fintype I] [Fintype J] [Fintype K]

lemma congr (h : Dim p) (e : Ev (p = r)) : Dim r :=
  ⟨h.little.congr e,h.debt.congr e⟩

lemma add (h : Dim p) (g : Dim r) : Dim (p+r) := ⟨h.little.add g.little,h.debt.add g.debt⟩

lemma swap [PairBoundsAPI] (h : Dim p) : Dim (swapPair p) :=
  ⟨h.little.swapOp,h.debt.swapHS⟩

lemma left_debt [PairBoundsAPI] {M : Hy (FOp 3 I K)} (h : Debt p) (g : Machine 0 M) :
    Debt (onFst _ M p) := by simpa using h.leftHS g.bd

variable [Later]

lemma left [PairBoundsAPI] {M : Hy (FOp 3 I K)} (h : Dim p) (g : Machine 0 M) :
    Dim (onFst _ M p) :=
  ⟨by simpa using h.little.leftOp (fun d => (g.bd d).mono sharp_le),
   left_debt h.debt g⟩

lemma pay (d : Debt p) (e : PairOpCost sharp p N⁻¹) : Dim p :=
  ⟨(e.mono sharp_le).trans_rel (by aprice []),d⟩

end
variable [Later]

variable [SmoothFastAPI]

lemma fast (h : SmoothFast p N⁻¹) : Dim p :=
  pay h.pairCost h.pairOpCost

lemma tail [PairBoundsAPI] (h : SmoothFast p 1) :
    Dim (onFst _ (trim - LinearMap.id) p) :=
  pay ((h.pairCost.leftHS spill_bd).trans (by aprice []))
    ((h.pairOpCost.leftOp spill_bd).trans (by aprice []))

lemma through [QTAPI] [PairBoundsAPI] [TargetAPI]
    {q : Map J I} (fq : RapidSym 0 q) (h : Dim (p - target N q))
    {a : Map I K} (g : Daylight a) :
    Dim (onFst _ (clipped (qt 0 a)) p - target N (fun z => a z * q z)) := by
  let c : Map J K := fun z => a z * q z
  have fc : RapidSym 0 c := by simpa using fq.left_mul g.symbol
  have w : Dim (onFst _ (qt 0 a) (target N q) - target N c) :=
    fast (by simpa [Real.rpow_neg_one] using fq.left_fast g.leading)
  refine (((h.left g.machine).add w).left trimmer |>.add
    (tail (p:=target N c) (by simpa using fc.fast))).congr ?_
  exact .of_forall (by simp [clipped,onFst_comp,c]; intro; rfl)
end Dim

abbrev head (u : Stock I) (ω : Toss) : Family (NoiseSlot → FSeq 3 I) := u ω .a
abbrev bg (u : Stock I) (ω : Toss) : Family (NoiseSlot → FSeq 3 I) :=
  hSingle ω.dice (u ω)

structure Link (S : Session) (q : Map J I) (u : Stock I) (v : Stock J) : Prop where
  rapid : RapidSym 0 q
  main : ∀ᶠ ω in S.hp, Dim (pairing N (head u ω) (head v ω) - target N q)
  cross : ∀ᶠ ω in S.hp,
    Debt (pairing N (head u ω) (bg v ω) + pairing N (bg u ω) (head v ω))

lemma rapid_congr {q q' : Map J I} (h : RapidSym 0 q) (e : Ev (q = q')) :
    RapidSym 0 q' :=
  fun d => (h d).congr (filter_all _ => by beta_reduce; rw [¡e])

namespace Link

lemma sound [MaskTheory] (ok : Sound S T) : Link S T.q T.run T.run where
  rapid := ok.rapid
  main := (proper_sound ok).pairing.mono fun _ p => ⟨p.1.close,p.1.cost⟩
  cross := (proper_sound ok).pairing.mono fun _ p => p.2

variable {q : Map J I} {u : Stock I} {v : Stock J}

lemma congr (h : Link S q u v) {q' : Map J I} (e : Ev (q = q')) :
    Link S q' u v where
  rapid := rapid_congr h.rapid e
  main := h.main.mono fun _ p => p.congr (filter_all _ => by rw [¡e])
  cross := h.cross

def projected (a : Map I K) (u : Stock I) (w : Stock K) :=
  relay (clipped (qt 0 a)) u + w

omit [Fintype K] in
lemma head_proj (a : Map I K) (u : Stock I) {w : Stock K} (hw : Quiet w) (ω) [UIdx] :
    head (projected a u w) ω = fun i => clipped (qt 0 a) (head u ω i) := by
  change _ + w ω .a = _
  rw [hw.at_slot ω .a (by decide) (by decide), add_zero]
  rfl

omit [Fintype K] in
lemma bg_proj (a : Map I K) (u : Stock I) {w : Stock K} (hw : Quiet w) (ω) [UIdx] :
    bg (projected a u w) ω = fun i => clipped (qt 0 a) (bg u ω i) := by
  funext i
  simp only [projected,bg,hSingle,Pi.add_apply,hw.at_slot ω .h1 (by decide) (by decide),
    hw.at_slot ω .h3 (by decide) (by decide),Pi.zero_apply,add_zero,map_add]
  exact congrArg₂ (· + ·) rfl (map_wickEval' ..).symm

variable [Later] [SmoothFastAPI] [PairBoundsAPI] [TargetAPI]

lemma swap (h : Link S q u v) : Link S (swapSym q) v u where
  rapid := h.rapid.swap
  main := by
    have d : Dim (swapPair (target N q) - target N (swapSym q)) :=
      .fast (by simpa [Real.rpow_neg_one] using h.rapid.swap_fast)
    filter_upwards [h.main] with _ hw
    simpa [swapPair_pairing] using hw.swap.add d
  cross := by
    filter_upwards [h.cross] with _ hw
    exact hw.swapHS.congr
      (.of_forall (by intro; rw [map_add,swapPair_pairing,swapPair_pairing,add_comm]))

variable [QTAPI]

lemma left (h : Link S q u v) {a : Map I K} (g : Daylight a) {w : Stock K} (hw : Quiet w) :
    Link S (fun z => a z * q z) (projected a u w) v where
  rapid := by simpa using h.rapid.left_mul g.symbol
  main := by
    filter_upwards [h.main] with _ d
    simpa only [head_proj _ _ hw,onFst_pairing] using Dim.through h.rapid d g
  cross := by
    filter_upwards [h.cross] with _ d
    simpa only [head_proj _ _ hw,bg_proj _ _ hw,map_add,onFst_pairing] using
      Dim.left_debt d g.machine.clip

lemma right (h : Link S q u v) {a : Map J K} (g : Daylight a) {w : Stock K} (hw : Quiet w) :
    Link S (fun z => q z * (a z)ᴴ) u (projected a v w) := by
  refine (h.swap.left g hw).swap.congr ?_
  filter_upwards [g.real] with i e
  funext z
  rw [swapSym,Matrix.transpose_mul]
  have k : (a (z.1,-z.2))ᵀ = (a z)ᴴ := by ext; simp [e]
  simp [k,swapSym]
end Link

lemma Link.proper {q : Map I I} {u : Stock I} (h : Link S q u u) (b : Pack S u) :
    Proper S q u :=
  ⟨b,(h.main.and h.cross).mono (fun _ p => ⟨⟨p.1.little,p.1.debt⟩, p.2⟩)⟩

section
variable [WickTheory] [TorBoxAPI] [Harmony] [MaskTheory] [Later] [QTAPI]
  [SmoothFastAPI] [PairBoundsAPI] [TargetAPI]

lemma Broadcast.ready {y : Shot (J → ℝ)} {a : Map I J}
    (ok : Sound S T) (h : Broadcast S T y a) :
    Ready S (fun z => a z * T.q z * (a z)ᴴ) (fun ω => reel (y ω)) := by
  obtain ⟨_,w,d⟩ := h.shown ok
  exact d.ready ((((Link.sound ok).left h.day w).right h.day w).proper d.toPack)
end

/-! ## Spectral mean -/

def power (q : MSym 3 I I) (m n : Row I) : MSym 3 Unit Unit :=
  fun z => asMap m z * q z * (asMap n z)ᴴ

section
open MeasureTheory

def seat : Matrix Unit Unit ℂ →L[ℝ] ℂ :=
  (Matrix.entryLinearMap ℝ ℂ () ()).toContinuousLinearMap

omit [Freq] in
lemma intensity_eq (q : MSym 3 I I) (m n : Row I) (z) :
    intensity q m n z = seat (power q m n z) := by
  change _ = power q m n z () ()
  simp only [intensity,power,asMap,Matrix.mul_apply,Matrix.of_apply,
    Matrix.conjTranspose_apply,Finset.sum_mul,Complex.star_def]
  rw [Finset.sum_comm]

omit [Freq] in
lemma real_integral {f : V 3 → ℂ} (h : ∀ ξ, f (-ξ) = conj (f ξ)) :
    ((∫ ξ, f ξ).re : ℂ) = ∫ ξ, f ξ := by
  rw [← Complex.conj_eq_iff_re, ← integral_conj]
  simp_rw [← h]
  exact integral_neg_eq_self ..

variable [Later] [TargetAPI] {m n : Hy (Row I)}

lemma power_fast (ok : Sound S T) (h : ValidRow m) (g : ValidRow n) :
    RapidSym 0 (power T.q m n) := by
  have p := (ok.rapid.left_mul (daylight h).symbol).right_mul_swap (daylight g).symbol
  simp only [add_zero] at p
  refine rapid_congr p ?_
  filter_upwards [(daylight g).real] with i e
  funext z
  have l : swapSym (asMap n) z = (asMap n z)ᴴ := by ext; simp [swapSym,e]
  rw [power,l]

variable [FiberMeanAPI]

lemma integrable_power (ok : Sound S T) (h : ValidRow m) (g : ValidRow n) :
    Ev (∀ x, Integrable (fun ξ => intensity T.q m n (x,ξ))) := by
  simp only [intensity_eq]
  filter_upwards [(power_fast ok h g).mean_integrable] with _ e
  exact fun x => seat.integrable_comp (e x)

/-- Identification of the diagonal phase-space mean with our principal tone. -/
lemma mean_eq (ok : Sound S T) (h : ValidRow m) (g : ValidRow n) :
    Ev (pairMean N (power T.q m n) = fun x _ => (tone N T.q m n x : ℂ)) := by
  filter_upwards [ok.reality, (power_fast ok h g).mean_integrable,
    eventually_all.mpr (fun i => (h i).reality),
    eventually_all.mpr (fun i => (g i).reality)] with _ r int p q
  funext x _
  have e (ξ) : intensity T.q m n (x,-ξ) = conj (intensity T.q m n (x,ξ)) := by
    simp [intensity,p,q,r]
  change seat (fiberMean N (power T.q m n) x) = _
  rw [fiberMean, map_smul, ← seat.integral_comp_comm (int x),
    tone,Complex.ofReal_mul,real_integral e]
  simp only [intensity_eq, Complex.real_smul]

lemma macro_tone [Harmony] (ok : Sound S T) (h : ValidRow m) (g : ValidRow n) :
    Macro (tone N T.q m n) 1 := by
  let a : Hy (FSeq 3 (Unit × Unit)) := vanalyze (pairMean N (power T.q m n))
  have p := power_fast ok h g
  have quick : VQuick a := ⟨by
    filter_upwards [mean_eq ok h g] with i e
    unfold a
    rw [vflipConj_vanalyze,e]
    apply congrArg; funext x j; simp,
    fun d => (p.mean_ball d).fits⟩
  intro k
  refine ((quick.sob (by simpa using p.mean_ball k)).map
    (ContinuousLinearMap.proj ((),()))).congr ?_
  filter_upwards [p.synth_mean, mean_eq ok h g] with i f e
  funext x
  change (vsynth a x ((),())).re = _
  unfold a
  rw [f,e]
  rfl
end

/-! ## Checkout from the pair diagonal -/

abbrev row : FSeq 3 (Unit × Unit) →ₗ[ℂ] Arr (Λ 3) := pr ((),())

section
omit [Freq]
variable {r : ℝ}

lemma row_outer (hr : r ≠ 0) (a b : Line) (h : FinSupp a ∨ FinSupp b) :
    ((r^3 : ℝ) : ℂ) • row (pairDiag r (outer a b)) = pr () (join a b) := by
  funext d
  have s : Summable (fun k => b (d-k,()) * a (k,())) := by
    rcases h with h|h
    · exact ((h.pr ()).mul_left _).summable
    · exact (((h.pr ()).reindex (sub_right_injective (b:=d))).mul_right (pr () a)).summable
  rw [Pi.smul_apply,pr_apply,pairDiag_apply,smul_eq_mul,
    ← mul_assoc,← Complex.ofReal_mul,mul_inv_cancel₀ (pow_ne_zero _ hr),
    Complex.ofReal_one,one_mul,pr_apply,join_eq]
  simp_rw [outer_apply, mul_comm (a _)]
  rw [hsum_eq s, freqSum_eq s]

lemma row_diag (hr : r ≠ 0) (a b : I → Line) (h : ∀ i, FinSupp (a i) ∨ FinSupp (b i)) :
    row (pairDiag r (pairing r a b)) = pr () (tie a b) := by
  simp only [tie,pairing_def,map_smul,map_sum,Finset.smul_sum]
  exact Finset.sum_congr rfl (fun i _ => row_outer hr _ _ (h i))

end

lemma read_row {d : ℝ} {p : Hy (FSeq 3 (Unit × Unit))} {a : Hy Line}
    (b : OBall sharp (vsob d) p N⁻¹) (he : Ev (row p = pr () a)) : Bill d a :=
  RBall.of_pr fun _ => (b.pr ((),())).congr he

lemma flat_diag [PairBoundsAPI] {p : Hy (FPair Unit Unit)} (h : Debt p) :
    OBall sharp (vsob 0) (pairDiag N p) N⁻¹ := by
  simpa using h.diag (le_refl 0)

omit [Freq] in
lemma rise_std (d) : StdOp sharp d (rise (I:=Unit) d) := by
  intro _
  refine ⟨fun z => ((brk z.2 ^ d : ℝ) : ℂ) • (1 : Matrix Unit Unit ℂ), ?_, ?_⟩
  · apply SymOn.matrix; rintro ⟨⟩ ⟨⟩
    simp
    exact (SymOn.brk_power le_rfl d).map Complex.ofRealCLM
  · simpa only [qt_diag 0 (fun ξ => ((brk ξ ^ d : ℝ) : ℂ)),rise,height,sub_self]
      using (OrdOp.zero (n:=3) (I:=Unit) (J:=Unit) (b:=sharp) (m:=_))

variable [Later] [TargetAPI] [SmoothFastAPI] [PairBoundsAPI] [FiberMeanAPI]

omit [FiberMeanAPI] in
lemma light_diag (S : Session) {p : Hy (FPair Unit Unit)} {q : Map Unit Unit}
    (hq : RapidSym 0 q) (h : Debt (p - target N q)) :
    OBall sharp (vsob S.s) (pairDiag N (onSnd _ (rise (-1)) p)) N⁻¹ := by
  have t := ((hq.fast.right (rise_std (-1))).diag S.s).trans (s:=N⁻¹) (by aprice [])
  have o : OrdOp sharp (-1) (rise (I:=Unit) (-1)) := .weight
  have w := ((h.rightHS o.bd).diag (s:=S.s) (by linarith [S.lower])).trans (s:=N⁻¹)
    (by aprice [S.upper])
  simpa using w.add t

omit [TargetAPI] [SmoothFastAPI] in
lemma mean_diag {p : Hy (FPair Unit Unit)} {q : Map Unit Unit}
    (hq : RapidSym 0 q) (h : Debt (p - target N q)) :
    OBall sharp (vsob 0) (pairDiag N p - vanalyze (pairMean N q)) N⁻¹ := by
  have t := (hq.diag_target 0).trans (s:=N⁻¹) (by aprice [])
  simpa using (flat_diag h).add t

lemma Link.checkout {q : Map Unit Unit} {u v : Stock Unit} (h : Link S q u v)
    (pu : Pack S u) (pv : Pack S v) {τ : Stage ℝ} (g : Macro τ 1)
    (e : Ev (pairMean N q = fun x _ => (τ x : ℂ))) :
    Checkout S u v τ := by
  have fin (u : Stock Unit) (p : Pack S u) :
      ∀ᶠ ω in S.hp, Ev (∀ i, FinSupp (head u ω i)) :=
    (p.packet .a).shape.mono (fun _ hp => hp.mono (fun w i => (band_of (w i).2).fin))
  refine ⟨g, ?_, ?_, ?_⟩
  · filter_upwards [fin u pu,h.main] with ω f d
    refine read_row (mean_diag h.rapid d.debt) ?_
    filter_upwards [f,e,n_rate.1] with _ k he r
    rw [map_sub,map_sub,row_diag r.ne' _ _ (fun i => .inl (k i)),he]
    rfl
  · filter_upwards [fin u pu,h.main] with ω f d
    refine read_row (light_diag S h.rapid d.debt) ?_
    filter_upwards [f,n_rate.1] with _ k r
    rw [onSnd_pairing]
    exact row_diag r.ne' _ _ (fun i => .inl (k i))
  · filter_upwards [fin u pu,fin v pv,h.cross] with ω f f' d
    refine read_row (flat_diag d) ?_
    filter_upwards [f,f',n_rate.1] with _ k k' r
    have z : tie (bg u ω) (head v ω) = tie (head v ω) (bg u ω) :=
      Finset.sum_congr rfl (fun i _ => (join_comm (k' i) _).symm)
    rw [map_add,map_add,row_diag r.ne' _ _ (fun i => .inl (k i)),
      row_diag r.ne' _ _ (fun i => .inr (k' i)),z,map_add]
    rfl

lemma Reads.checkout [WickTheory] [TorBoxAPI] [Harmony] [MaskTheory] [QTAPI]
    (ok : Sound S T) {y z : Shot ℝ} {m n : Hy (Row I)}
    (h : Reads S T y m) (g : Reads S T z n) :
    ∃ u v, Cast S u y ∧ Cast S v z ∧ Checkout S u v (tone N T.q m n) := by
  obtain ⟨_,a,d⟩ := h.shown ok
  obtain ⟨_,b,e⟩ := g.shown ok
  exact ⟨_,_,d,e, (((Link.sound ok).left h.day a).right g.day b).checkout d.toPack e.toPack
    (macro_tone ok h.valid g.valid) (mean_eq ok h.valid g.valid)⟩

end

section

open Ultra Micro Stat Stat.Rf Filter

/-- Expose the concrete codec as well as abstract existence. -/
class AirAPI : Prop where
  rules [Freq] [Later] {S : Session} {I : Type} [Fintype I] {T : Tape I}
    (ok : Sound S T) : Rules S T emit (Blur S) (Reads S T)

def air [AirAPI] [Freq] [Later] (S : Session) : Codec S where
  emit := emit
  Blur := Blur S
  Reads := Reads S
  rules := AirAPI.rules

theorem makeAir [WickTheory] [TorBoxAPI] [Harmony] [MaskTheory] [QTAPI]
    [PairBoundsAPI] [TargetAPI] [SmoothFastAPI] [FiberMeanAPI] : AirAPI where
  rules ok := {
    valid := Reads.valid
    congr := Reads.congr
    add := Broadcast.add
    mul := fun h g => Reads.mul ok h g
    blur := Reads.blur
    paid := Blur.paid
    begin := Reads.begin ok
    end_chart := fun h => Broadcast.ready ok (Reads.stack h)
    play := fun h g => Reads.play ok h g
    light := Reads.light ok
    grad := Reads.grad ok
    in_light := by
      intro _ _ _ _ h g
      obtain ⟨_,_,k,l,p⟩ := Reads.checkout ok h g
      exact p.in_light k l
    out_light := by
      intro _ _ _ _ h g
      obtain ⟨_,_,k,l,p⟩ := Reads.checkout ok h g
      exact p.out_light k l
    integrable := integrable_power ok
    macro_tone := macro_tone ok
    wide := Reads.bounds ok
    thin := Blur.thin
    product := by
      intro _ _ _ h g
      obtain ⟨_,_,k⟩ := Broadcast.shown ok h
      exact Cast.product k g
  }

theorem makeSignal [WickTheory] [TorBoxAPI] [Harmony] [MaskTheory] [QTAPI]
    [PairBoundsAPI] [TargetAPI] [SmoothFastAPI] [FiberMeanAPI] : SignalAPI where
  get_codec S :=
    letI : AirAPI := makeAir
    ⟨air S⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.DeckStat.Rh.Signals.makeSignal
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.DeckStat.Rh.Signals.makeAir

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Rh.Signals
