module

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.TransportRicFormula
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Exact
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveTransportCurve
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Rough
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Rules
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Plan.TimeRules
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWeight
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Ric.Q.TransportRicQual
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveTransportWeyl
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF.TransportDualDefs

/-!
# Symbol calculations for the adjoint problem

Builds on the qualitative Riccati operators. Window is the
whole line here. See `Second.Render.Adj`.

* `Control.generator`: two leading orders after Sobolev shift,
  in the form used in the crossing argument.
* `Control.triangular`: recovery from the two signs modulo gain
  of one order. `Control.recover`: shifted version, with prescribed
  principals for recovery operators.

Here "prescribed" is in the strong sense of `TailRep`: using
representatives of symbols which at high frequencies are given
exactly by homogeneous data.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Ric.Q

set_option autoImplicit false

open scoped Accelerate FastAdditive FastMat WeylNotation

@[expose] public section
noncomputable section

open scoped Price
open HF HF.Weyl Ray PDO Filter Topology
open Torus (br br_pos one_le_br brR_eq)
open scoped Matrix.Norms.Elementwise

abbrev world : Window := ⟨Set.univ, Ev.all isOpen_univ⟩

theorem here {t : ℋ ℝ} : Ev (t ∈ world.I) := Ev.all trivial

/-! ## Frequencies at infinity

Near infinity, |ξ| and |ξ|⁻² are analytical functions
of ⟨ξ⟩ satisfying |ξ|² = ⟨ξ⟩²−1. We extend smoothly
with two-order improvement on the error versus Bessel weights.
-/

abbrev weight (j : ℝ) : Symb 3 ℝ := fun z => br z.2 ^ j

def clamp (x : ℝ) := x * Real.smoothTransition (2 - 4*x)

def err1 : Symb 3 ℝ :=
  weight (-1) * (fun z => -(1 + Real.sqrt (1 - clamp (weight (-2) z)))⁻¹)

def err2 : Symb 3 ℝ :=
  weight (-4) * (fun z => (1 - clamp (weight (-2) z))⁻¹)

def nu1 := weight 1 + err1
def nu2 := weight (-2) + err2

theorem nu_high {z : Phase 3} (hz : 2 < freq z) :
    nu1 z = freq z ∧ nu2 z = ((freq z)^2)⁻¹ := by
  have hb := br_pos z.2
  have he : br z.2 ^2 = 1 + freq z ^2 := by
    rw [br, brR_eq, Real.sq_sqrt (by positivity), one_pow]; rfl
  have hh : 0 < freq z := lt_trans (by norm_num) hz
  have h1 : 4 < br z.2 ^2 := by rw [he]; nlinarith only [hz]
  have hc : 1 ≤ 2 - 4 * (br z.2 ^2)⁻¹ := by
    field_simp; linarith only [h1]
  have eq : 1 - (br z.2 ^2)⁻¹ = (freq z / br z.2)^2 := by
    field_simp; linarith only [he]
  simp only [nu1, nu2, err1, err2, clamp, weight, Pi.add_apply, Pi.mul_apply,
    Real.rpow_neg hb.le, Real.rpow_one, Real.rpow_two,
    Real.smoothTransition.one_of_one_le hc, mul_one, eq,
    Real.sqrt_sq (div_nonneg hh.le hb.le),
    show br z.2 ^ (4:ℝ) = br z.2 ^ (4:ℕ) by norm_cast]
  constructor <;> field_simp <;> linarith only [he]

abbrev S (m : ℝ) (a : Symb 3 ℝ) := bridge.raw.S m 1 a
private theorem weight_sym (m) : S m (weight m) := bridge.raw.s_weight m

private theorem post {g : ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    S 0 (fun z => g (weight (-2) z)) := by
  refine ⟨Ev.all (fun _ _ _ => rfl), fun z => ?_⟩
  have h := ((weight_sym (-2)).order (by norm_num : (-2:ℝ) ≤ 0)).jet z
  simp only [Real.rpow_zero, one_mul] at h ⊢
  refine h.smooth (S := Set.univ) (fun _ _ => hg.contDiffAt) ?_
  exact (Gauge.Safe.of_compact (s := Set.Icc 0 1) isCompact_Icc (by
    evt []; exact ⟨Real.rpow_nonneg (br_pos _).le _,
      Real.rpow_le_one_of_one_le_of_nonpos (one_le_br _) (by norm_num)⟩)).univ

private theorem pos (x : ℝ) : 0 < 1 - clamp x := by
  by_cases h : 2 - 4*x ≤ 0
  · simp [clamp, Real.smoothTransition.zero_of_nonpos h]
  unfold clamp
  nlinarith [Real.smoothTransition.nonneg (2-4*x), Real.smoothTransition.le_one (2-4*x)]

private theorem smooth_clamp : ContDiff ℝ (⊤ : ℕ∞) clamp :=
  contDiff_id.mul (Real.smoothTransition.contDiff.comp (f := fun x : ℝ => 2 - 4*x) (by fun_prop))

theorem s_err1 : S (-1) err1 := by
  have h := (contDiff_const.add
    ((contDiff_const.sub smooth_clamp).sqrt fun x => (pos x).ne')).inv
      (fun x => by exact (add_pos_of_pos_of_nonneg one_pos (Real.sqrt_nonneg _)).ne')
  simpa only [add_zero, one_mul] using! (weight_sym (-1)).mul (post h.neg)

theorem s_err2 : S (-4) err2 := by
  have h := (contDiff_const.sub smooth_clamp).inv fun x => (pos x).ne'
  simpa only [add_zero, one_mul] using! (weight_sym (-4)).mul (post h)

theorem s_nu1 : S 1 nu1 := (weight_sym 1).add (s_err1.order (by norm_num))
theorem s_nu2 : S (-2) nu2 := (weight_sym (-2)).add (s_err2.order (by norm_num))

/-! ## Generator expansions -/

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def negStar (a : TM ι) : TM ι := fun t z => -(a t z).conjTranspose

/-- Adjoint generator at base level. -/
def backward (L : LinearEq ι) (e : Bool) := negStar (A L e)

/-- Conjugate a time-dependent symbol by Λ^w. -/
abbrev conjugate (w : ℝ) (S : TM ι) : TM ι := fun t => shiftM 1 w (S t)

def num (p : TSy ℝ) : TSy ℝ :=
  ∑ i, fun t z => z.2 i * -dx i (p t) z

theorem num_eq (p : TSy ℝ) (t : ℝ) (z : Phase 3) :
    num p t z = z.2 ⬝ᵥ (hamil (p t) z).2 := by
  simp only [num, Finset.sum_apply]; rfl

/-- Sobolev-shift correction with a choice of frequency weight w. -/
def corr (j : ℝ) (w : Symb 3 ℝ) (p : TSy ℝ) : TM ι :=
  fun t z => (j * (num p t z * w z)) • 1

omit [Fintype ι] in
theorem corr_def (j : ℝ) (p : TSy ℝ) (t : ℝ) :
    corr (ι := ι) j (weight (-2)) p t = rateM 1 j (p t) := by
  funext z
  simp only [corr, weight, num_eq, rateM, logRate,
    Real.rpow_neg (br_pos _).le, Real.rpow_two, div_eq_mul_inv]
  rfl

abbrev RT (k : ℕ) (m : ℝ) (a b : TSy E) := world.Rep 0 k m a b

private theorem static {a : Symb 3 ℝ} {m : ℝ} {k} (h : S m a) :
    RT k m (fun _ => a) (fun _ => a) :=
  (Bridge.Rep.refl h).ts

private def diagL : ℝ →L[ℝ] EndMat ι :=
  ContinuousLinearMap.toSpanSingleton ℝ 1

private theorem corr_rep {p q : TSy ℝ} {m : ℝ} {w : Symb 3 ℝ} {k}
    (hp : RT (k+1) 1 p q) (hw : S m w) (j : ℝ) :
    RT k (2+m) (corr (ι := ι) j w p) (corr j w q) := by
  have hn : RT k 2 (num p) (num q) := by
    refine Bridge.TRep.sum fun i _ => ?_
    simpa only [one_mul, one_add_one_eq_two] using!
      (static (bridge.raw.s_coord i)).mul (dx_rep hp i).neg
  simpa only [one_mul] using! ((hn.mul (static hw)).const_smul j).map (diagL (ι := ι))

omit [DecidableEq ι] in
private theorem negStar_rep {a b : TM ι} {k m} (ha : RT k m a b) :
    RT k m (negStar a) (negStar b) :=
  Bridge.TRep.of_entry fun i j =>
    ((ha.entry j i).map Complex.conjCLE.toContinuousLinearMap).neg

private theorem phase {k m} {a : ℋ (TSy E)} (ha : world.Str k m a)
    {r : ℕ∞} (hr : r ≤ k := by decide) :
    plan.TStrong world.t 1 0 r m 1 a :=
  (ha.lower_time bot_le).lower hr

namespace Control
variable {l : ℋ (LinearEq ι)} (h : Control world l) (e : Bool)
include h

theorem back : world.Str 12 1 (backward l e) :=
  (h.graph e).conjTranspose.neg

theorem back_zero : world.Str 12 0 (backward l e - (smooth l).C e) := by
  refine (h.zero_order e).conjTranspose.neg.congr ?_
  evt []
  intro t _
  funext z
  simp only [Pi.sub_apply, Pi.neg_apply, Matrix.conjTranspose_sub, backward, negStar,
    Seed.C, conjTranspose_skew]; abel

end Control

namespace Control
variable {L : LinearEq ι} (h : Control world L) (e : Bool)
include h

private theorem p_rep :
    RT 31 1 (p 1 L e) ((smooth L).root e) :=
  drop (h.root e)

omit [DecidableEq ι] in
private theorem base : L.Backdrop 1 Set.univ := Ev.const_iff.mp h.backdrop1

omit [Fintype ι] h in
private theorem corr_high (t : ℝ) {z} (hz : 2 < freq z) (j : ℝ) :
    corr (ι := ι) j nu2 (p 1 L e) t z =
      (j * freqRate ((flow L e).p t) z) • 1 := by
  have he : p 1 L e t =ᶠ[𝓝 z] (flow L e).p t :=
    p_high_near one_pos (by simpa using hz)
  have hamilton :
      (hamil (p 1 L e t) z).2 = (hamil ((flow L e).p t) z).2 :=
    funext fun _ => congrArg Neg.neg (pd_congr _ he)
  simp only [corr, num_eq, hamilton, (nu_high hz).2, freqRate, div_eq_mul_inv]

theorem generator (r : ℝ) :
    Generator (((flow L e).shift r).dual) (conjugate (-r) (backward L e)) := by
  have hp := h.p_rep e
  refine ⟨_, negStar ((smooth L).B e) + corr (-r) nu2 ((smooth L).root e),
    ⟨_, hp.lower (by decide), _, fun t z hz => p_high one_pos hz⟩, ?_, ?_⟩
  · have c := corr_rep (ι := ι) hp s_nu2 (-r)
    rw [add_neg_cancel] at c
    refine ⟨_, (negStar_rep (drop (h.Bmat e))).add c, 2, fun t z hz => ?_⟩
    have hh : cplx (B 1 L e t) z = (flow L e).b t z :=
      congrArg (·.map Complex.ofReal)
        (B_high (h.base.reg _ trivial).fst (h.base.good _ trivial) one_pos (by simpa using hz))
    simp only [Pi.add_apply, negStar, hh, corr_high e t hz, Flow.dual, Flow.shift,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
      star_trivial, Matrix.conjTranspose_one, neg_mul, neg_smul]
    abel
  · have c := (corr_rep (ι := ι) hp s_err2 (-r)).strong
    have rem := Plan.TStrong.shift_skew_lower (plan.strong_weightM ι (-r))
      (plan.strong_weightM ι _) (l := 3) ((hp.lower (by decide)).strong) (phase (h.back_zero e))
      (a := backward L e)
    simp only [add_neg_cancel, zero_sub] at rem
    refine ((rem.sub (phase (h.tail e)).conjTranspose).sub
      ((c.lower (by decide)).order (by norm_num))).congr ?_
    evt []
    intro t _
    funext z
    simp only [Pi.sub_apply, Pi.add_apply, conjugate, show (@plan 3).R = 1 from rfl,
      ← corr_def (-r) ((smooth L).root e) t, corr, nu2, mul_add, add_smul,
      Matrix.conjTranspose_sub, Matrix.conjTranspose_add, Seed.C, conjTranspose_skew,
      backward, negStar]
    abel

end Control

/-! ## Triangular reconstruction

Write Qₑ for `backward`. Given (x,v), put yₑ = x − Qₑ v. Thus
y₊ − y₋ = (Q₋ − Q₊) v. But Q₋ − Q₊ is just the adjoint
graph gap. We have a leading parametrix P, say P (Q₋ − Q₊) = 1 − R.
Hence one order of reconstruction:

```
v = P (y₊ − y₋) + R v,
x = y₋ + Q₋ v.
```
-/

def signState (L : LinearEq ι) (e : Bool) (t : ℝ) (x v : V 3 ι) :=
  x - backward L e t ⋆ₒ v

def P (L : LinearEq ι) : TM ι := fun t => ct ((smooth L).Linv true t)
def rem (L : LinearEq ι) : TM ι := 1 - P L ⋆ₜ (backward L false - backward L true)

namespace Control
variable {l : ℋ (LinearEq ι)} (h : Control world l)
include h

theorem param : world.Str 20 (-1) (P l) :=
  (h.Linv true).conjTranspose

theorem remainder : world.Str 11 (-1) (rem l) := by
  refine (h.param_rough true).conjTranspose.congr (Ev.all ?_)
  intro _ t _
  have e : backward l false t - backward l true t = ct (A l true t - A l false t) := by
    funext z; simp [backward, negStar, ct, sub_eq_add_neg, add_comm]
  simp only [rem, wcirc, P, Pi.sub_apply, e, compM_star,
    show (1:ℝ)-1/2=1/2 by norm_num, Matrix.conjTranspose_sub]
  funext z; simp

theorem triangular {s : ℝ} (t : ℋ ℝ) (x : ℋ (V 3 ι)) {v : ℋ (V 3 ι)} (hv : Has s v) :
    Ev (v = P l t ⋆ₒ (signState l true t x v - signState l false t x v) + rem l t ⋆ₒ v) := by
  have p := h.param.ts.eval t here
  have q e := (h.back e).ts.eval t here
  have i : Op (d := 3) (κ := ι) (ι := ι) 0 1 := Plan.S.const _
  have g := (q false).sub (q true)
  evt [i.sub_act (p.cir g) hv, p.cir_act g hv, (q false).sub_act (q true) hv] with h₁ h₂ h₃
  simp only [rem, Pi.sub_apply, Pi.one_apply, wcirc, h₁, h₂, h₃, opM_one, signState,
    sub_sub_sub_cancel_left, add_sub_cancel]

end Control

/-! ## First-order representative calculus

Take depth 10: a representative is unique modulo an operator one
order better. And the representative property isn't spoiled by adding
a term one order better through depth 9 (the last derivative
may be taken in the weak symbol class). This gives closure
under composition: the raw symbols just multiply.
-/

abbrev Lead (m : ℝ) (a b : TSy E) := RT 10 m a b

namespace Lead

variable {m n : ℝ}

theorem error {b : TSy E} (h : plan.TStrong world.t 1 0 9 (m-1) 1 b) :
    Lead m 0 b := by
  refine Bridge.TRep.base .zero (h.ts.order (by price only)) fun t ht => ?_
  have lo (w : List (Letter 3)) (hw : w.length ≤ 9) :
      plan.S (m - 1 + sharp.deg w) 1 (pds w (b t)) := by
    simpa only [Plan.deg_sharp, sub_eq_add_neg, one_pow, mul_one] using
      h.eval t ht w (by exact_mod_cast hw)
  have g (w : List (Letter 3)) (hw : w.length ≤ 10) :
      plan.S (m + sharp.deg w - 0.1 * (10 - w.length)) 1 (pds w (b t)) := by
    by_cases hl : w.length ≤ 9
    · exact (lo w hl).order (by price only)
    rw [show w.length = 10 by omega]
    cases w with
    | nil => simp at hl
    | cons i w =>
      refine ((lo w (by rw [List.length_cons] at hw; omega)).pd i).order ?_
      have hc : plan.cost i ≤ 1 + sharp.cost i := by cases i <;> norm_num [plan, rates,
        Rates.ord, sharp, Rates.iso, Rates.cost]
      rw [Rates.deg_cons]
      price only [hc]
  refine ⟨.zero, fun w hw => (g w hw).order ?_, fun w hw z => ?_⟩
  · change _ ≤ m + sharp.deg w
    price only [hw]
  have hz : pds w (0 : Symb 3 E) = 0 := funext fun _ => pds_zero _
  simpa only [Pi.zero_apply, hz, sub_zero, Nat.cast_ofNat] using! (g w hw).val z

theorem adjust {a b c : TSy E} (h : Lead m a b)
    (e : plan.TStrong world.t 1 0 9 (m-1) 1 (c-b)) :
    Lead m a c := by
  simpa only [zero_add, sub_add_cancel] using! (error e).add h

variable {a b c d : TM ι}

omit [DecidableEq ι] in
theorem comp (h : Lead m a b) (g : Lead n c d) :
    Lead (m+n) (a * c) (b ⋆ₜ d) := by
  have p : Lead (m+n) (a * c) (b * d) := by simpa only [one_mul] using! h.mat_mul g
  refine p.adjust ?_
  simpa only [one_mul, one_pow] using!
    h.strong.compSub g.strong (1/2) (r' := 9) (by decide)

theorem shift (h : Lead m a b) (j : ℝ) : Lead m a (fun t => shiftM 1 j (b t)) := by
  refine h.adjust ?_
  simpa only [add_neg_cancel_right, one_pow, mul_one] using!
    h.strong.shift_sub (plan.strong_weightM ι j) (plan.strong_weightM ι _) (l := 9) (by decide)

end Lead

/-! ## Reconstruction symbols

We also need recovery at shifted levels. Put w = 1−r. Suppose
the data are Λ^{-r} yₑ and targets Λ^w v and Λ^w x.
For a pseudodifferential operator S write S[w] = Λ^w S Λ^{-w}.
Then our triangular reconstruction gives rows (in the order +, −)

```
(V, −V),     V = P[w] Λ
(D, Λ − D),  D = (Q₋)[w] V
```

We verify `TailRep` for these symbols.
-/

def Λ : TM ι := fun _ => Weyl.wt 1
def freqM : TM ι := fun _ z => nu1 z • 1

theorem lead_weight : Lead 1 (freqM (ι := ι)) Λ := by
  have g : Lead 1 (freqM (ι := ι)) freqM := (static s_nu1).map (diagL (ι := ι))
  refine g.adjust ?_
  have e : freqM (ι := ι) = Λ + fun _ z => diagL (err1 z) := by
    funext t z; exact add_smul _ _ _
  simp only [e, ← sub_sub, sub_self, zero_sub]
  exact ((static (k := 9) s_err1).map (diagL (ι := ι))).strong.neg.order (by norm_num)

section
variable (L : LinearEq ι) (w : ℝ)

def vel := conjugate w (P L) ⋆ₜ Λ
def disp := conjugate w (backward L false) ⋆ₜ vel L w

abbrev branches {B : Type} (x y : B) (e : Bool) := bif e then x else y

def rawVel := let v := -(raw L).Linv true * freqM; branches v (-v)

end

namespace Control
variable {L : LinearEq ι} (h : Control world L) (w : ℝ)
include h

private theorem lead_back : Lead 1 ((raw L).C false) (backward L false) := by
  have g : Lead 1 ((raw L).C false) ((smooth L).C false) :=
    ((h.p_rep false).lower (by decide)).map (skewL (ι := ι))
  refine g.adjust ?_
  rw [sub_self]
  exact phase (h.back_zero false)

private theorem lead_P : Lead (-1) (-(raw L).Linv true) (P L) := by
  have i : RT 10 (-1) (raw L).inv (smooth L).inv := drop h.inv
  rw [show P L = -(smooth L).Linv true from funext fun _ => funext fun _ => conjTranspose_skew _ _]
  exact ((i.const_smul (-Wave.sign true / 2)).map (skewL (ι := ι))).neg

theorem lead_vel : Lead 0 (rawVel L true) (vel L w) := by
  simpa only [neg_add_cancel] using! (h.lead_P.shift w).comp lead_weight

private theorem gap_vel (e) :
    ((raw L).C (!e) - (raw L).C e) * rawVel L e = freqM := by
  have hx : (raw L).errEye = 0 := by
    have g : (raw L).invErr = 0 :=
      funext fun t => Ev.const_iff.mp ((Calm.invErr h).mono fun g => g trivial)
    funext t z; simp [Seed.errEye, g]
  suffices ((raw L).C (!true) - (raw L).C true) * rawVel L true = freqM by
    cases e
    · rw [show rawVel L false = -_ from rfl, ← neg_sub, neg_mul_neg]
      exact this
    · exact this
  rw [← neg_sub, (raw L).lin_sub true]
  simp [rawVel, ← mul_assoc, Seed.linv, hx]

omit [Fintype ι] h in
private theorem c_high (e t) {z} (hz : 2 < freq z) :
    (raw L).C e t z = (-Complex.I * Wave.ham L.prin e t z) • 1 := by
  rw [Seed.C, raw, seed_root, skew, p_high one_pos (by simpa using hz)]

private theorem vel_high (e t) {z} (hz : 2 < freq z) :
    rawVel L e t z = velSym L e t z := by
  have g := congrFun (congrFun (h.gap_vel e) t) z
  simp only [Pi.mul_apply, Pi.sub_apply, c_high _ _ hz, ← sub_smul,
    smul_mul_assoc, one_mul, freqM, (nu_high hz).1, ← mul_sub] at g
  rw [neg_mul, ← mul_neg, neg_sub] at g
  unfold velSym
  rw [div_eq_inv_mul, mul_smul, Complex.coe_smul, ← g]
  nontriviality EndMat ι
  have hn := ((by norm_num : (0:ℝ) < 2).trans hz).ne'
  exact (inv_smul_smul₀ (left_ne_zero_of_smul (g ▸ smul_ne_zero hn one_ne_zero)) _).symm

theorem vel_tail (e) :
    TailRep 10 0 (velSym L e) (branches (vel L w) (-vel L w) e) := by
  refine ⟨rawVel L e, ?_, 2, fun t _ hz => h.vel_high e t hz⟩
  cases e
  · exact (h.lead_vel w).neg
  · exact h.lead_vel w

theorem disp_tail (e) :
    TailRep 10 1 (dispSym L e) (branches (disp L w) (Λ - disp L w) e) := by
  refine ⟨(raw L).C (!e) * rawVel L e, ?_, 2, fun t _ hz => ?_⟩
  · have plus : Lead 1 ((raw L).C false * rawVel L true) (disp L w) := by
      simpa only [add_zero] using! (h.lead_back.shift w).comp (h.lead_vel w)
    cases e
    · change Lead 1 ((raw L).C true * -rawVel L true) (Λ - disp L w)
      have g := h.gap_vel true
      rw [sub_mul, Bool.not_true] at g
      simpa only [← g, sub_sub_cancel_left, mul_neg] using! lead_weight.sub plus
    · exact plus
  · rw [dispSym, Pi.mul_apply, Pi.mul_apply, c_high _ _ hz, h.vel_high _ _ hz, smul_mul_assoc, one_mul]

end Control

omit [DecidableEq ι] in
theorem neg_act (a : MatSym 3 ι ι) (x : V 3 ι) : (-a) ⋆ₒ x = -(a ⋆ₒ x) := by
  simpa only [neg_one_smul] using opM_smul_left (1/2) (-1) a x

theorem Control.recover {L : LinearEq ι} (h : Control world L)
    {r t : ℝ} {x v : V 3 ι} {y : Bool → ℝ → V 3 ι}
    (hx : Has (-(r+1)) x) (hv : Has (1-(r+1)) v)
    (eqn : ∀ e, y e t = up (-r) (signState L e t x v)) :
    FromSigns t y 1 (dispSym L) (up (1-r) x) ∧
    FromSigns t y 0 (velSym L) (up (1-r) v) := by
  let w := 1-r
  let z e := signState L e t x v
  have eΛ e : Weyl.wt 1 ⋆ₒ y e t = up w (z e) := by
    rw [wt_act, eqn, up_up]; rfl
  have p := h.param.ts.eval t here
  have q e := (h.back e).ts.eval t here
  have k := (h.lead_vel w).smooth.eval t here
  have hz e : Has (-(r+1)) (z e) := hx.sub ((q e).act hv).lower
  have hy e : Has (-1) (y e t) := by rw [eqn]; exact (hz e).lift _
  -- Velocity recovery error is the shifted triangular error.
  have vk e : vel L w t ⋆ₒ y e t = up w (P L t ⋆ₒ z e) := by
    have g : Op (-1) (shiftM 1 w (P L t)) := p.shiftM w
    rw [vel, wcirc, conjugate, Λ, Ev.const_iff.mp (g.cir_act (wt_op 1) (hy e)),
      eΛ, Ev.const_iff.mp (p.shift_act w (hz e))]
  let err := up w v - (vel L w t ⋆ₒ y true t - vel L w t ⋆ₒ y false t)
  have he : Has 0 err := by
    unfold err
    rw [vk, vk, ← up_sub, ← up_sub, ← Ev.const_iff.mp (p.act_sub (hz true) (hz false)),
      show v - P L t ⋆ₒ (z true - z false) = _ from
        sub_eq_iff_eq_add'.mpr (Ev.const_iff.mp (h.triangular t x hv))]
    exact ((h.remainder.ts.eval t here).act hv).lift w (by unfold w; price only)
  -- In displacement recovery this is passed through a first-order operator.
  let a := conjugate w (backward L false) t
  have ha : Op 1 a := (q false).shiftM w
  have split : up w x = Weyl.wt 1 ⋆ₒ y false t + a ⋆ₒ up w v := by
    rw [eΛ, show a ⋆ₒ up w v = _ from Ev.const_iff.mp ((q false).shift_act w hv), ← up_add]
    simp [z, signState]
  refine ⟨⟨_, h.disp_tail w, ?_⟩, ⟨_, h.vel_tail w, ?_⟩⟩
  · have hvw : Has (-1) (up w v) := hv.lift w (by unfold w; price only)
    have g e := k.act (hy e)
    convert Ev.const_iff.mp ((ha.act he).lower (t := -1)) using 1
    unfold err
    rw [Fintype.sum_bool, split]
    simp only [branches, Bool.cond_true, Bool.cond_false, Pi.sub_apply, Λ, disp, wcirc]
    rw [Ev.const_iff.mp ((wt_op 1).sub_act (ha.cir k) (hy false)),
      Ev.const_iff.mp (ha.act_sub hvw ((g true).sub (g false))),
      Ev.const_iff.mp (ha.act_sub (g true) (g false)),
      ← Ev.const_iff.mp (ha.cir_act k (hy true)), ← Ev.const_iff.mp (ha.cir_act k (hy false))]
    abel
  · simpa only [neg_zero, Fintype.sum_bool, branches, Bool.cond_true, Bool.cond_false, Pi.neg_apply,
      neg_act, ← sub_eq_add_neg] using! Ev.const_iff.mp he

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Ric.Q
