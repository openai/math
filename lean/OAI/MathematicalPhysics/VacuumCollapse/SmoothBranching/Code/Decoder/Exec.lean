module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Code.Decoder.Stability
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Spec.CoreExec
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas.ExecElementary
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierFrequency
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow

/-!
# Computing decoder coefficients

They are finite sums of samples of compact packet responses. We compute
the latter by integral closure; throughout the compact run all spectra are
Lipschitz with moderate constants at moderate frequencies.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Code.Decoder

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open scoped FilterAll Ultra.Grow Ultra.UPar

open Ultra CPU CPU.Spec Param Cal Feas

/-! ## Tame spectra at a given precision -/

/-- Two moderate values, with a specified bound on their difference. -/
structure Linked (B : Budget) (ε : Hy ℝ) {E : Type} [NormedAddCommGroup E]
    (x y : Hy E) : Prop where
  left : ‖x‖ ≲[B] 1
  right : ‖y‖ ≲[B] 1
  diff : ‖x-y‖ ≲[B] ε

/-- The spectral invariant for the execution proof: mild regularity together with
a moderate Lipschitz estimate (at moderate frequencies), and feasibility at any
feasible input (also under refinement). -/
structure Tame (P : Plan) (W : Work) {E : Type} [NormedAddCommGroup E] [Coords E]
    (f : Var (ℝ → E)) : Prop where
  cont : Here W (Continuous f)
  link [Point] (a : Active W) {ε x y : Hy ℝ} (h : Linked P.poly ε x y) :
    Linked P.poly ε (f x) (f y)
  eval {U : Work} (e : U ⊒[P] W) {x : Var ℝ} (h : Comp P U x) : Comp P U (f x)

namespace Linked

variable {B : Budget} {ε : Hy ℝ} {E F : Type} [NormedAddCommGroup E]
  [NormedAddCommGroup F] {x y z w : Hy E}

lemma same (h : ‖x‖ ≲[B] 1) : Linked B ε x x :=
  ⟨h, h, by simp only [sub_self, norm_zero]; vgrow []⟩

lemma add (h : Linked B ε x y) (k : Linked B ε z w) : Linked B ε (x+z) (y+w) where
  left := by vgrow [h.left,k.left]
  right := by vgrow [h.right,k.right]
  diff := by simp only [add_sub_add_comm]; vgrow [h.diff,k.diff]

lemma map (h : Linked B ε x y) {f : E → F}
    (lip : ∀ x y, ‖f x - f y‖ ≤ ‖x-y‖) : Linked B ε (f x) (f y) := by
  have b (v : Hy E) (hv : ‖v‖ ≲[B] 1) : ‖f v‖ ≲[B] 1 := by
    vgrow! [hv, show Ev (‖f v - f 0‖ ≤ ‖v-0‖) from .of_forall (lip ..)]
  exact ⟨b _ h.left, b _ h.right,
    (Budget.Bound.of_le (.of_forall (norm_nonneg _)) (.of_forall (lip ..))).trans h.diff⟩

lemma sub (h : Linked B ε x y) (k : Linked B ε z w) : Linked B ε (x-z) (y-w) := by
  simp only [sub_eq_add_neg]
  exact h.add (k.map (f := (-·)) (fun x y => by rw [← neg_sub', norm_neg]))

lemma mul {K : Type} [NormedField K] {a b c d : Hy K}
    (h : Linked B ε a b) (k : Linked B ε c d) : Linked B ε (a*c) (b*d) where
  left := by vgrow [h.left,k.left]
  right := by vgrow [h.right,k.right]
  diff := by
    have e : Ev (a*c-b*d = (a-b)*c + b*(c-d)) := .of_forall (by intro; ring)
    vgrow [e,h.diff,k.left,h.right,k.diff]

end Linked

attribute [mk_iff tame_iff] Tame
attribute [mk_iff linked_iff] Linked

namespace Tame
open scoped Ultra.LocalTactic

variable {P : Plan} {W : Work}

lemma id : Tame P W (fun x => x) :=
  ⟨.of_all continuous_id, fun _ _ _ _ h => h, fun _ _ h => h⟩

section
variable {E F : Type} [NormedAddCommGroup E] [Coords E]
  [NormedAddCommGroup F] [Coords F] {f g : Var (ℝ → E)}

lemma localAt {k : ℕ} (hk : k ≤ P.k) :
    Local k (fun f : Var (ℝ → E) => Tame P W f) := by
  have hke : k ≤ P.stage := hk.trans P.early.le
  simp only [tame_iff, linked_iff]
  refine Local.and ?_ (Local.and ?_ ?_) <;> show_local <;> assumption

lemma map (h : Tame P W f) {L : E → F} (c : Continuous L)
    (lip : ∀ x y, ‖L x - L y‖ ≤ ‖x-y‖)
    (run : ∀ {U : Work} {x : Var E}, Comp P U x → Comp P U (L x)) :
    Tame P W (fun q => L (f q)) where
  cont := here_all c.comp ¿h.cont
  link a _ _ _ t := (h.link a t).map lip
  eval e _ t := run (h.eval e t)

variable [NormedSpace ℝ E] [CoordSpace E]

lemma const {x : Var E} (h : Comp P W x) : Tame P W (fun _ => x) where
  cont := .of_all continuous_const
  link a _ _ _ _ := .same (h.bound_norm a)
  eval e _ _ := h.mono e

lemma add (h : Tame P W f) (k : Tame P W g) : Tame P W (fun q => f q + g q) where
  cont := here_all (¿h.cont).add ¿k.cont
  link a _ _ _ t := (h.link a t).add (k.link a t)
  eval e _ t := (h.eval e t).add (k.eval e t)

lemma sub (h : Tame P W f) (k : Tame P W g) : Tame P W (fun q => f q - g q) where
  cont := here_all (¿h.cont).sub ¿k.cont
  link a _ _ _ t := (h.link a t).sub (k.link a t)
  eval e _ t := (h.eval e t).sub (k.eval e t)

end

section
variable {K : Type} [NormedField K] [Coords K] [CompField K]
  {f g : Var (ℝ → K)}

lemma mul (h : Tame P W f) (k : Tame P W g) : Tame P W (fun q => f q * g q) where
  cont := here_all (¿h.cont).mul ¿k.cont
  link a _ _ _ t := (h.link a t).mul (k.link a t)
  eval e _ t := (h.eval e t).kmul (k.eval e t)

variable [NormedSpace ℝ K] [CoordSpace K]

lemma one : Tame P W (fun _ => (1 : K)) := const .kone

lemma pow (h : Tame P W f) {n : Hy ℕ} (hn : Std P.k n) :
    Tame P W (fun q => f q ^ n) := by
  have l : Local P.k (fun n : Hy ℕ => Tame P W (fun q => f q ^ n)) := by
    show_local [localAt (E := K) (P := P) (W := W) le_rfl]
  refine l.induction ?_ ?_ _ hn
  · simp only [pow_zero]; exact one
  · intro n _ ih
    simp only [pow_succ]
    exact ih.mul h

end

variable {f g : Var (ℝ → ℝ)}

lemma div (h : Tame P W f) {x : Var ℝ} (hx : Comp P W x⁻¹) :
    Tame P W (fun q => f q / x) := by
  simpa only [div_eq_mul_inv] using h.mul (const hx)

lemma abs (h : Tame P W f) : Tame P W (fun q => |f q|) :=
  h.map continuous_abs abs_abs_sub_abs_le_abs_sub (fun c => c.abs)

lemma relu (h : Tame P W f) : Tame P W (fun q => max (f q) 0) :=
  h.map (L := fun x => max x 0) (continuous_id.max continuous_const)
    (fun x y => abs_max_sub_max_le_abs x y 0) (fun c => c.max .zero)

lemma max' (h : Tame P W f) (k : Tame P W g) : Tame P W (fun q => max (f q) (g q)) := by
  simpa [← max_add_add_right] using (h.sub k).relu.add k

lemma min' (h : Tame P W f) (k : Tame P W g) : Tame P W (fun q => min (f q) (g q)) := by
  have eq (x y : ℝ) : x - max (x-y) 0 = min x y := by grind
  simpa only [eq] using h.sub (h.sub k).relu

lemma ofReal (h : Tame P W f) : Tame P W (fun q => (f q : ℂ)) :=
  h.map Complex.continuous_ofReal (by intros; simp [← Complex.ofReal_sub]) (fun c => c.ofReal)

lemma cis (h : Tame P W f) : Tame P W (fun q => Micro.cis (f q)) :=
  h.map Micro.continuous_cis Micro.norm_cis_sub_le
    (fun c => c.exp_I.congr (here_all congrArg _ (mul_comm ..)))

private lemma cis_eq (x : ℝ) : Micro.cis x = Complex.exp (x * Complex.I) :=
  congrArg _ (mul_comm ..)

lemma cos (h : Tame P W f) : Tame P W (fun q => Real.cos (f q)) := by
  simpa only [cis_eq, Complex.exp_ofReal_mul_I_re] using
    h.cis.map Complex.continuous_re (fun x y => Complex.abs_re_le_norm (x-y)) (fun c => c.re)

lemma sin (h : Tame P W f) : Tame P W (fun q => Real.sin (f q)) := by
  simpa only [cis_eq, Complex.exp_ofReal_mul_I_im] using
    h.cis.map Complex.continuous_im (fun x y => Complex.abs_im_le_norm (x-y)) (fun c => c.im)

lemma pi_mul (h : Tame P W f) : Tame P W (fun q => Real.pi * f q) :=
  (const .real_pi).mul h

lemma half (h : Tame P W f) : Tame P W (fun q => f q / 2) :=
  h.div ((Comp.rat (2⁻¹)).congr (.of_all (by norm_num)))

lemma stamp (h : Tame P W f) (k : Tame P W g) {m : Hy ℕ} (hm : Std P.k m) :
    Tame P W (fun q => stamp m (f q) (g q)) :=
  (h.pi_mul.half.cos.mul k.pi_mul.sin).pow (hm.map (2*·))

lemma hetero (h : Tame P W f) : Tame P W (fun q => hetero (f q)) := by
  simpa [Code.hetero, cis_eq] using h.pi_mul.half.cis

section
variable {z t : Var Spec1}

lemma conj (h : Tame P W z) : Tame P W (fun q => starRingEnd ℂ (z q)) :=
  h.map Complex.continuous_conj (by intros; rw [← map_sub, RCLike.norm_conj]) (fun c => c.conj)

lemma mono (h : Tame P W z) {U : Work} (e : U ⊒[P] W) : Tame P U z where
  cont := h.cont.mono e
  link a := h.link (e.1.ev a)
  eval r := h.eval (r.trans e)

lemma comp (hz : Tame P W z) (hf : Tame P W f) : Tame P W (fun q => z (f q)) where
  cont := here_all (¿hz.cont).comp ¿hf.cont
  link a _ _ _ r := hz.link a (hf.link a r)
  eval e _ r := hz.eval e (hf.eval e r)

lemma congr (h : Tame P W z) (e : Here W (z = t)) : Tame P W t where
  cont := here_all (congrArg Continuous (¿e)).mp (¿h.cont)
  link a _ x y r := by
    have g := h.link a r
    have ex := e.ev a
    constructor
    · vgrow [g.left, ex.mono (congrFun · x)]
    · vgrow [g.right, ex.mono (congrFun · y)]
    · vgrow [g.diff, ex.mono (congrArg (fun z => z x - z y))]
  eval r _ k := (h.eval r k).congr (here_all congrFun (¿(e.mono r)) _)

lemma integral (h : Tame P W z) {a : ℝ} (ha : Comp P W a) (hn : |a| ≤ 1) :
    Comp P W (∫ x in a..1, z x) := by
  refine Comp.intervalIntegral ha .one _ (here_all (¿h.cont).intervalIntegrable _ _)
    ?_ (fun _ e _ r _ => h.eval e r)
  intro _ w x hx y hy d
  have b (t : Hy ℝ) (ht : Ev (t ∈ Set.uIcc a 1)) : ‖t‖ ≲[P.poly] 1 := by
    refine .of_le (.of_forall (norm_nonneg _)) (ht.mono ?_)
    have ha := (abs_le.mp hn)
    rw [Set.uIcc_of_le ha.2]
    exact fun _ h => abs_le.mpr ⟨ha.1.trans h.1,h.2⟩
  have l : Linked P.poly ‖x-y‖ x y :=
    ⟨b x hx,b y hy,.of_le (.of_forall (norm_nonneg _)) (.of_forall le_rfl)⟩
  vgrow [(h.link w l).diff,d]

end
end Tame

/-! ## Tame convolution -/

open MeasureTheory

lemma Linked.integral {B : Budget} {ε : Hy ℝ} {f g : Hy Spec1}
    (cf : Ev (Continuous f)) (cg : Ev (Continuous g))
    (h : ∀ x : Hy ℝ, ‖x‖ ≲[B] 1 → Linked B ε (f x) (g x)) :
    Linked B ε (∫ x in (-1:ℝ)..1, f x) (∫ x in (-1:ℝ)..1, g x) := by
  have b {u : Hy Spec1} {e : Hy ℝ}
      (m : ∀ x : Hy ℝ, ‖x‖ ≲[B] 1 → ‖u x‖ ≲[B] e) :
      ‖∫ x in (-1:ℝ)..1, u x‖ ≲[B] e := by
    refine .norm_intervalIntegral (fun x hx => ?_)
    have bx : ‖x‖ ≲[B] 1 := by
      refine .of_le (.of_forall (norm_nonneg _)) (hx.mono ?_)
      simp only [Set.uIoc_of_le (by norm_num : (-1:ℝ) ≤ 1)]
      exact fun p => abs_le.mpr ⟨p.1.le,p.2⟩
    ugrow [m x bx]
  refine ⟨b (fun x hx => (h x hx).left), b (fun x hx => (h x hx).right), ?_⟩
  refine Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _)) ?_)
    (b (u := fun x => f x - g x) (fun x hx => (h x hx).diff))
  filter_upwards [cf,cg] with _ a b
  rw [intervalIntegral.integral_sub (a.intervalIntegrable ..) (b.intervalIntegrable ..)]

def smallConv (K f : Spec1) : Spec1 := fun q => ∫ x in (-1:ℝ)..1, K x * f (q-x)

lemma conv_eq {K f : Spec1} (ck : Continuous K) (cf : Continuous f)
    (s : ∀ x, K x ≠ 0 → |x| ≤ 1) :
    smallConv K f = blur K f := by
  funext q
  rw [smallConv, intervalIntegral.integral_of_le (by norm_num),
    ← integral_Icc_eq_integral_Ioc, blur_apply,
    setIntegral_eq_integral_of_forall_compl_eq_zero, Micro.hintegral_eq]
  · rw [← integral_sub_left_eq_self _ _ q]
    simp only [sub_sub_cancel, Pi.mul_apply]
  · have h : HasCompactSupport (fun x => K (q-x) * f x) := by
      refine HasCompactSupport.of_support_subset_isCompact
        (isCompact_Icc (a := q-1) (b := q+1)) (fun x hx => ?_)
      have p := abs_le.mp (s _ (mul_ne_zero_iff.mp hx).1)
      constructor <;> linarith
    exact ((ck.comp (continuous_const.sub continuous_id)).mul cf).integrable_of_hasCompactSupport h
  · intro x hx
    by_contra h
    exact hx (abs_le.mp (s _ (mul_ne_zero_iff.mp h).1))

lemma Tame.blur {P : Plan} {W : Work} {K f : Var Spec1}
    (k : Tame P W K) (h : Tame P W f)
    (s : Here W (∀ x, K x ≠ 0 → |x| ≤ 1)) :
    Tame P W (blur K f) := by
  refine Tame.congr ?_ (here_all conv_eq (¿k.cont) (¿h.cont) (¿s))
  constructor
  · exact here_all intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (((¿k.cont).comp continuous_snd).mul ((¿h.cont).comp
        (continuous_fst.sub continuous_snd))) _ _
  · intro _ a ε x y r
    have c (t : Hy ℝ) : Ev (Continuous (fun u => K u * f (t-u))) := by
      filter_upwards [k.cont.ev a, h.cont.ev a] with _ gh fh
      exact gh.mul (fh.comp (continuous_const.sub continuous_id))
    exact Linked.integral (c x) (c y) fun _ b =>
      (k.link a (.same b)).mul (h.link a (r.sub (.same b)))
  · intro _ e x q
    exact ((k.mono e).mul ((h.mono e).comp ((Tame.const q).sub Tame.id))).integral
      Comp.one.neg (by simp)

/-! ## Feasible fixed numbers -/

lemma comp_number {P : Plan} {W : Work} {x : Hy ℝ} (hx : Std P.stage x)
    (h : Ev (∃ q : ℚ, (q:ℝ) = x)) : Comp P W x := by
  obtain ⟨q,hq,e⟩ := (hx.map fun x (q : ℚ) => (q:ℝ) = x).ev_exists.mp h
  exact (Comp.rat_std hq).congr (here_all ¡e)

structure Exponent (a : Hy ℝ) : Prop where
  std : Std ReaderLvl a
  rat : ∀ [UIdx], ∃ q : ℚ, (q:ℝ) = a

namespace Exponent

lemma invNat {n : Hy ℕ} (h : Std ReaderLvl n) : Exponent (n:ℝ)⁻¹ :=
  ⟨h.map (fun n => (n:ℝ)⁻¹), ⟨(n:ℚ)⁻¹, by push_cast; rfl⟩⟩

lemma neg {a : Hy ℝ} (ha : Exponent a) : Exponent (-a) := by
  refine ⟨ha.std.map _, ?_⟩
  intro
  obtain ⟨q,h⟩ := ha.rat
  exact ⟨-q, by rw [Rat.cast_neg,h]⟩

lemma ap (ap : Hy Aperture) : Exponent (apσ ap) := by
  constructor
  · obtain ⟨a,e⟩ := std_zero_iff.mp (std_ap ap)
    have s : Std ReaderLvl (apσ a) := by cases a <;> upar
    exact s.congr (e.mono fun h => by rw [h])
  · intro
    refine ⟨(1-2*(D:ℚ)⁻¹)/(2*apM ap), ?_⟩
    push_cast
    cases ap <;> rfl

lemma lift (p : Hy Aperture) : Exponent (liftσ p) := by
  constructor
  · obtain ⟨a,e⟩ := std_zero_iff.mp (std_ap p)
    have s : Std ReaderLvl (liftσ a) := by cases a <;> upar
    exact s.congr (e.mono fun h => by rw [h])
  · intro
    have both (a b : Aperture) : ∃ q : ℚ, (q:ℝ) = (apσ a + apσ b)/2 := by
      obtain ⟨x,h⟩ := (ap a).rat
      obtain ⟨y,k⟩ := (ap b).rat
      exact ⟨(x+y)/2, by push_cast; rw [h,k]⟩
    unfold liftσ
    split
    · exact both .W .I
    · exact both .I .R

lemma iota : Exponent ι := invNat (by upar)

lemma radius : Exponent eR := invNat (by upar)

lemma rad : Exponent β := invNat (by upar)

lemma span : Exponent (e/2) :=
  ⟨by upar, ⟨(giant 1110:ℚ)⁻¹/2, by push_cast; rfl⟩⟩

lemma width : Exponent (1 - σT) :=
  ⟨by upar, ⟨1 - (giant 1030:ℚ)⁻¹, by push_cast; rfl⟩⟩

lemma Hg : Exponent (1 - 0.82 * δ) :=
  ⟨by upar, ⟨1 - 0.82 * ((invHalf + 0.5:ℚ)⁻¹ / 5), by push_cast; rfl⟩⟩

end Exponent

lemma comp_inv [Session] (p : Precision) {W : Work} {t : Hy ℝ}
    (st : Std TicketLvl t) (ct : Comp (plan p) W t) (ht : Ev (|t| < 1)) :
    Comp (plan p) W (decodeCoeff finalM t)⁻¹ := by
  have sm : Std ReaderLvl finalM := by upar
  have tame := Tame.id.hetero.mul (((Tame.const ct).stamp Tame.id (sm.mono p.min)).ofReal)
  have c : Comp (plan p) W (decodeCoeff finalM t) := tame.integral .zero (by norm_num)
  refine c.kinv ?_
  intro _ _
  have im : Std TicketLvl ‖decodeCoeff finalM t‖⁻¹ :=
    (sm.mono (by decide)).map₂ st (fun m t => ‖decodeCoeff m t‖⁻¹)
  have ne : Ev (0 < ‖decodeCoeff finalM t‖) :=
    ht.mono fun h => norm_pos_iff.mpr (decodeCoeff_ne _ h)
  ugrow [im.level_bound.mono (plan p).stage_le_poly, ne]

theorem profileExec : ProfileExec where
  printGain_comp p W := by
    simp only [printGain, div_eq_mul_inv]
    exact ((Comp.rat_complex 100).congr (.of_all (by norm_num))).kmul
      (comp_inv p (.const 0) .zero (.of_forall (by norm_num)))
  guardGain_comp p W := by
    simp only [Grid.guardGain, div_eq_mul_inv]
    have s : Std TicketLvl grid.ratio := (std_grid.map Grid.ratio).mono (by decide)
    exact ((Comp.rat_complex 4).congr (.of_all (by norm_num))).kmul (comp_inv p s
      (comp_number s (.of_forall ⟨(2^grid.edge:ℚ)⁻¹, by push_cast; rfl⟩))
      (.of_forall (by intro; rw [abs_of_pos (Grid.ratio_pos _)]; exact grid.ratio_lt)))

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Code.Decoder.profileExec

/-! ## The active year and its scales -/

variable [Device] [Session]

abbrev planD : Plan := plan .low

structure Window (W : Work) (y : Var ℕ) : Prop where
  alive [Point] (a : Active W) : AliveYear y
  base : Comp planD W (cal.h y)

namespace Window
variable {W U : Work} {y : Var ℕ} (h : Window W y)
include h

lemma mono (r : U ⊒[model] W) : Window U y :=
  ⟨fun a => h.alive (r.1.ev a), h.base.mono r⟩

lemma base_sep [Point] (a : Active W) : 1 ≲[planD.poly] cal.h y :=
  Precision.low.hh_same.2.trans ((h.alive a).same.2.mono
    (level_le_sub.trans Precision.low.sub_le))

lemma pow {a : Hy ℝ} (ha : Exponent a) : Comp planD W (cal.h y ^ a) := by
  refine h.base.rpow (comp_number (ha.std.mono planD.early.le) (.of_forall ha.rat))
    (.of_all (cal.h_pos _)) h.base_sep (fun act => ?_)
  exact ((exactH (h.alive act) (ha.std.mono (by decide))).upper.mono Precision.low.sub_le).trans
    (Precision.low.hh_rpow ha.std).1

lemma inv_pow {a : Hy ℝ} (ha : Exponent a) : Comp planD W (cal.h y ^ a)⁻¹ :=
  (h.pow ha.neg).congr (.of_all (Real.rpow_neg (cal.h_pos _).le _))

lemma width : Comp planD W (grid.width y) :=
  (h.pow .width).congr (here_all ((¡grid_width) _).symm)

lemma width_inv : Comp planD W (grid.width y)⁻¹ :=
  (h.inv_pow .width).congr (here_all congrArg Inv.inv ((¡grid_width) _).symm)

lemma radius_inv : Comp planD W (grid.radius y)⁻¹ :=
  (h.inv_pow .radius).congr (here_all congrArg Inv.inv ((¡grid_radius) _).symm)

lemma wide : Tame planD W (grid.wide y) :=
  (Tame.id.sub Tame.one).div h.radius_inv

lemma fine {x : Var ℝ} (hx : Comp planD W x) : Tame planD W (fineAt y x) :=
  (Tame.id.sub (.const hx)).div h.width_inv

lemma ramp {f : Var (ℝ → ℝ)} (hf : Tame planD W f) :
    Tame planD W (fun q => ramp y (f q)) :=
  (Tame.const .zero).max' (Tame.one.min' ((hf.div (h.inv_pow .iota)).sub Tame.one))

lemma paint {x : Var ℝ} (hx : Comp planD W x) : Tame planD W (paint y x) := by
  have hf := h.fine hx
  have sm : Std ReaderLvl stampOrder := by upar
  exact (((h.wide.stamp hf sm).mul (h.ramp (Tame.one.sub h.wide.abs))).mul
    (h.ramp (hf.min' (Tame.one.sub hf)))).ofReal

lemma X (op : Hy Op) : Tame planD W (op.frame y).X :=
  ((Tame.id.sub Tame.one).div (h.inv_pow .span)).ofReal

def tune₁ : Op → ℤ
  | .direct _ _ k => k.1
  | _ => 0

def tune₂ : Op → ℤ
  | .direct _ _ k => 4*k.2
  | .out => 1
  | _ => 0

omit h [Device] [Session] in
private lemma tune_eq [UIdx] (y x op q) :
    Micro.cis (Real.pi * (tune₁ op * grid.wide y q + tune₂ op * fineAt y x q / 2)) =
      modulation y x op q := by
  cases op <;> simp [Micro.cis, tune₁, tune₂, modulation, mode, hetero] <;> ring_nf

lemma modulation {x : Var ℝ} (hx : Comp planD W x)
    {op : Hy Op} (ho : Ev (op ∈ ops)) :
    Tame planD W (modulation y x op) := by
  have s : Std TicketLvl op :=
    (element_std (std_ops.mono (by decide)) ho).mono (by decide)
  exact (((Tame.const (Comp.int_std (s.map tune₁))).mul h.wide).add
    ((Tame.const (Comp.int_std (s.map tune₂))).mul (h.fine hx)).half).pi_mul.cis.congr
      (.of_all (funext (tune_eq _ _ _)))

end Window

local instance [Point] : Fact Scale.Ok := ⟨session_ok⟩

/-! ## Compact kernels -/

section
variable [Point]

omit [Device] in
lemma wash_linked {K : Hy Spec1} {k : Hy ℕ} {a μ : Hy ℝ}
    (ha : Std ReaderLvl a) (hμ : ExactCost a μ)
    (h : Wash μ k 0 K) (hk : Ev (1 ≤ k))
    {x y ε : Hy ℝ} (r : Linked planD.poly ε x y) :
    Linked planD.poly ε (K x) (K y) := by
  have p := Precision.low.sub_le
  have m : 1 ≲[planD.poly] μ := (Precision.low.hh_rpow ha).2.trans (hμ.lower.mono p)
  have b (x : Hy ℝ) : ‖K x‖ ≲[planD.poly] 1 := by
    have bd := (h.bound x).mono p
    simp only [Real.rpow_zero] at bd
    ugrow [bd,m]
  refine ⟨b _, b _, Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _))
    ((wash_lip hμ (ha.mono (by decide)) h hk).mono (fun t => t x y))) ?_⟩
  have s : Std ReaderLvl (-2*a-2*ι) := ha.map₂ Exponent.iota.std (fun a i => -2*a-2*i)
  ugrow [r.diff, Precision.low.hh_rpow s]
end

lemma compact_unit [Point] {y : Hy ℕ} (hy : AliveYear y) {H : Hy ℝ}
    (h : ApertureOK H) (f : Hy Spec1) :
    Ev (∀ x, compactK y H f x ≠ 0 → |x| ≤ 1) := by
  have b : Cost 0.5 (cal.h y / H) := by
    have g := (ExactCost.base 0.5).mul (.base 0.5)
    simp only [show (0.5:ℝ)+0.5 = 1 by norm_num] at g
    apply Cost.of_real
    have t := hy.same.1.mono level_le_sub
    have u := g.lower
    simp only [Real.rpow_one] at u
    ugrow [t,u,h.lower,h.pos]
  have lt := (((Cost.const 2).mul_left
    (exactH hy (a := -ι) (by upar)).cost).mul b).lt
      (.const one_pos) (by upar) (by upar) (by upar)
  filter_upwards [h.pos,lt] with _ p l x hx
  exact le_trans (compact_radius p hx) l.le

namespace Window

variable [SpecTheory] [CoreExecAPI] {W : Work} {y : Var ℕ} (h : Window W y)
include h

lemma filter {f : Var Spec1} (hf : Tame planD W f)
    {σ : Hy ℝ} (hs : Exponent σ)
    {k : Hy ℕ} {m : Var Mask}
    (hl : ∀ [Point], Active W → Legal (cal.h y ^ σ) k m)
    (coreComp : ∀ {U : Work}, U ⊒[model] W →
      ∀ v : Var ℝ, Comp planD U v → Comp planD U (core m.1 v)) :
    Tame planD W (blur (compactK y (cal.h y ^ σ) m.1) f) := by
  apply Tame.blur _ hf (.of fun a => compact_unit (h.alive a) (hl a).ap _)
  constructor
  · exact .of fun a => ((hl a).wash (h.alive a)).diff.mono ContDiff.continuous
  · intro _ a ε x z r
    have hy := h.alive a
    have em := (exactH hy (.const 1)).div (exactH hy (hs.std.mono (by decide)))
    simp only [Real.rpow_one] at em
    have ew := (hl a).wash hy
    refine wash_linked (hs.std.map (1-·)) em ew ?_ r
    filter_upwards [(hl a).high] with _ hp
    have := rpos
    omega
  · intro U e q c
    have t := h.mono e
    have cm : Comp planD U (cal.h y / (cal.h y ^ σ))⁻¹ :=
      ((t.pow hs).div t.base t.base_sep).congr (.of_all (inv_div ..).symm)
    have cq : Comp planD U (q / (cal.h y / (cal.h y ^ σ))) := by
      simp only [div_eq_mul_inv] at cm ⊢
      exact c.mul cm
    refine (cm.ofReal.congr (.of_all (Complex.ofReal_inv _))).kmul
      ((CoreExecAPI.window ?_).kmul (coreComp e _ cq))
    simpa only [div_eq_mul_inv] using cq.mul (t.inv_pow Exponent.iota.neg)

lemma liftInput {f : Var Spec1} (hf : Tame planD W f)
    (op : Hy Op) (s : Hy (Fin 4)) {j : Hy ℕ} (hj : Std YY j) :
    Tame planD W (liftInput y op s j f) :=
  h.filter (k := cpOrder + 2) (m := momentMask (cpOrder+2) j) hf (.lift op.src.ap)
    (fun a => input_legal (h.alive a) op s hj) (fun _ _ => CoreExecAPI.moment hj)

lemma raw {x : Var ℝ} (hx : Comp planD W x)
    {op : Hy Op} (ho : Ev (op ∈ ops))
    {p : Hy Powers} (hp : Ev (p ∈ powers order))
    {f : Var Quad} (hf : ∀ s : Hy (Fin 4), Tame planD W (f s)) :
    Tame planD W (raw y x op p f) := by
  have inT (s : Hy (Fin 4)) :=
    h.liftInput (hf s) op s (std_left (std_power hp) s)
  have sp : Std ReaderLvl p :=
    ((std_order'.mono (by decide)).map (fun n => (powers n : Set Powers))).of_mem_finite
      (.of_forall (by simp)) hp
  refine (h.modulation hx ho).mul (((h.X op).pow (sp.map Prod.snd)).mul ?_)
  exact (((inT 0).mul (inT 1)).mul (inT 2).conj).mul (inT 3).conj

end Window

structure Executable (W : Work) (y : Var ℕ) (d : Var Decoder) : Prop where
  win : Window W y
  ok [Point] (a : Active W) : OK d
  load : Access W d

namespace Executable

variable {W U : Work} {y : Var ℕ} {d : Var Decoder} (h : Executable W y d)
include h

lemma mono (e : U ⊒[model] W) : Executable U y d where
  win := h.win.mono e
  ok a := h.ok (e.1.ev a)
  load := {
    tag := fun s c hc => (h.load.tag s c hc).mono e
    table := fun op ho c hc i hi p hp _ u =>
      h.load.table op ho c hc i hi p hp (u.trans e)
  }

variable [SpecTheory] [CoreExecAPI] {x : Var ℝ}

lemma rule (hx : Comp planD W x)
    {op : Hy Op} (ho : Ev (op ∈ ops))
    {c : Hy Chan} (hc : Ev (c ∈ channels))
    {i : Hy Input} (hi : Ev (i ∈ inputs))
    {p : Hy Powers} (hp : Ev (p ∈ powers order))
    {f : Var Quad} (hf : ∀ s : Hy (Fin 4), Tame planD W (f s)) :
    Tame planD W (cutRule d y x op c i p f) := by
  refine h.win.filter (m := d.table op c i p) (k := logicOrder _)
    (h.win.raw hx ho hp hf) (.ap (portAp op.dst))
    (fun a => (h.ok a).legal (h.win.alive a) ho hc hi hp) ?_
  intro U e _
  exact CoreExecAPI.mask (fun _ r _ =>
    h.load.table _ ho _ hc _ hi _ hp (r.trans e))
    (fun a => (h.ok (e.1.ev a)).table _ ho _ hc _ hi _ hp)
    (Leading.std_logicOrder _) (Leading.logicOrder_large _)

variable {c : Hy Chan}

lemma output (hx : Comp planD W x) (hc : Ev (c ∈ channels)) :
    Tame planD W (output d y x (paint y x) c) := by
  have closed : Closed (Z := Query inferInstance) (Tame planD W) :=
    ⟨Tame.localAt (by change 1221 ≤ ReaderLvl; decide), Tame.const .zero, Tame.add⟩
  let r : Var Rule := cutRule d y x
  let f : Var Slots := d.atD 0 (paint y x)
  refine closed.run (r := @r) (f := @f) ?_ ?_ _ hc
  · intro op ho c hc i hi p hp g hg
    exact h.rule hx ho hc hi hp (f := g inferInstance) hg
  · intro s c hc
    exact (Tame.const (h.load.tag s c hc)).mul (h.win.paint hx)

lemma packet (hx : Comp planD W x) (hc : Ev (c ∈ channels))
    {q : Var ℝ} (cq : Comp planD W q) :
    Comp planD W (packet d y c q x) :=
  (h.output hx hc).eval .rfl cq

lemma moment (hc : Ev (c ∈ channels)) {q : Var ℝ} (cq : Comp planD W q)
    {j : Hy ℕ} (sj : Std ReaderLvl j) :
    Comp planD W (pMoment y (Decoder.packet d y c) q j) := by
  have cr : Comp planD W (Int.cast (R := ℝ) (reach y)) := by
    simp only [Int.cast_natCast, reach_eq]
    exact h.win.base.inv h.win.base_sep
  unfold pMoment lattice
  refine Comp.sum_int_Icc (by simpa only [Int.cast_neg] using cr.neg) cr _ ?_
  intro U e k ck _
  have cs : Comp planD U (step y k) :=
    ((Comp.ofNat).mul (h.win.width.mono e)).mul ck
  have cg : Comp planD U (step y k / Hg y) := by
    simp only [div_eq_mul_inv]
    exact cs.mul ((h.win.mono e).inv_pow Exponent.Hg)
  have cf : Comp planD U (j.factorial : ℂ)⁻¹ := by
    have r := (sj.mono planD.early.le).map (fun n => (n.factorial : ℚ)⁻¹)
    exact (Comp.rat_std r).ofReal.congr (.of_all (by intros; push_cast; rfl))
  have pd := (h.mono e).packet ((cq.mono e).add cs) hc (cq.mono e)
  exact (((Comp.rat_complex 0.04).congr (.of_all (by norm_num))).kmul pd).kmul
    (cf.kmul (cg.ofReal.pow_std sj))

lemma coeff (hc : Ev (c ∈ channels)) {a b : Hy ℕ}
    (ha : Ev (a < cpOrder)) (hb : Ev (b < cpOrder)) :
    Comp planD W (pCoeff y (Decoder.packet d y c) a b) := by
  have sr : Std ReaderLvl cpOrder := by upar
  have st := sr.mono planD.early.le
  unfold pCoeff Decoder.coeff nodes
  refine Comp.sum_range_std st ?_
  intro i hi
  have sa := st.of_le (ha.mono le_of_lt)
  have si := st.of_le (hi.mono le_of_lt)
  have cw : Comp planD W (weight i a) := by
    have sw : Std planD.stage (weight i a) := by
      unfold weight
      ustd [sa,st,si]
    exact comp_number sw (.of_forall ⟨_, (Stab.Laser.P1.cw_rat _ _ _).symm⟩)
  exact cw.ofReal.kmul (h.moment hc (.add .one ((h.win.pow .rad).mul (.nat_std si)))
    (sr.of_le (hb.mono le_of_lt)))

end Executable

end

open Ultra CPU CPU.Spec Cal

attribute [local instance] makeData

theorem decoderExec [Device] [SpecTheory] [CoreExecAPI] : DecoderExec where
  decode_apoly y _ hd _ hc i j _ _ := hd.coeff y hc i j
  decode_comp hy hw hd h _ hc _ _ hi hj :=
    Executable.coeff ⟨⟨hy,hw⟩,hd,h⟩ hc hi hj

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Code.Decoder.decoderExec

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Code.Decoder
