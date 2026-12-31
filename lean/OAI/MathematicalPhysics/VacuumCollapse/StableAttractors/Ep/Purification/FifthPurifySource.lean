module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Purification.FifthPurifyCasing

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FifthCarrierAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthCarrierDenEst
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.FifthCarrierRemAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthFarSceneOK
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthEngineLawAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthEngineLowBand
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewWorkAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Rims
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneLowAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeRimsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveCoeffAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinCoeffAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc

/-!
# Source terms for applying purification

The slowly varying equation, with carrier RHS (Far.2):

* Fix the low reference jet (`ref`); it defines the linear wave operator
  in our frame. Assume an actual field which splits into carriers, and a
  kernel field u there (`Trial`).
* Algebraically, subtract a multiple of the kernel equation (squared
  ratio of denominators, actual over reference). Get a sum along jet slots.
  Coefficients use only **reference** denominator to invert, otherwise
  polynomial.
* Recover component estimates: corresponding jet slots agree up to
  tiny errors in carrier algebra (`pair_jet`). Likewise after applying
  our polynomial expressions.
* For metric slots the variation is a derivative of u on both sides. So
  we get scattering with tiny coefficient (difference of polynomials).
  For frozen settings the variation is slow (at the actual field only —
  the reference operator freezes settings). Hence source terms built from
  carriers.

See `variation` and `combined` for the algebra,
`forced_term` for the individual summands, `sound` for the conclusion.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Purification

set_option autoImplicit false
noncomputable section

open scoped Tactic.Generic

open ER ER.Rem Purify Far Topology
open scoped Accelerate FastAdditive

/-! ## Slot formula -/

def DiffSlot (i : IdI) : Prop :=
  ∃ (w : List (Fin 4)) (j : IdS), w.length ≤ 2 ∧
    ∀ (s : Frozen) g x, s.input g x i = pds w g x j

lemma slot : ∀ i : IdI, DiffSlot i ∨ ∃ j, i = .data j
  | .g j => .inl ⟨[], j, by decide, fun _ _ _ => rfl⟩
  | .p k j => .inl ⟨[k], j, by simp, fun _ _ _ => rfl⟩
  | .q k l j => .inl ⟨[k, l], j, by simp, fun _ _ _ => rfl⟩
  | .data j => .inr ⟨j, rfl⟩

/-- Polynomial coefficient of slot n in the variation with denominator cleared. -/
def coeff (i : IdS) (n : IdI) (j : Inp ℝ) (d : ℝ) : ℝ :=
  (first i (.h n)).val (slots j d 0 0 0)

lemma variation (i : IdS) (s t : Frozen) (g v : TenF) (x : X 4) (d : ℝ)
    (hj : (s.input g x).den ≠ 0) :
    ∑ n, t.input v x n * coeff i n (s.input g x) d =
      (d * (s.input g x).den)^2 * s.varF g t v x i := by
  obtain ⟨hu, hr⟩ := Inp.real_inverse hj
  exact first_linF hu hr d (t.input v x) i

def project (i : IdS) : Ten ℝ →L[ℝ] ℂ := Complex.ofRealCLM.comp (.proj i)

def realCL : Ten ℝ →L[ℝ] Ten ℂ := .pi project

lemma reduced_lhs (s : Frozen) (g v : TenF) (x : X 4) (ht : Temporal (tensor g x))
    (hv : CAt 2 v x) (i : IdS) :
    lhs (s.eWave g) (toC v) x i = (s.linF g v x i : ℂ) := by
  have ha : (s.eWave g x).acc (toC v) x i = Complex.ofReal ((s.eWave g x).acc v x i) :=
    congrFun ((s.eWave g x).acc_clm Complex.ofRealCLM hv) i
  have hb : pd 0 (pd 0 (toC v)) x i = (pd 0 (pd 0 v) x i : ℂ) :=
    congrFun (pds_clm realCL [0, 0] hv) i
  rw [s.linF_eq_acc ht hv, lhs, Pi.sub_apply, Pi.sub_apply, ha, hb, Complex.ofReal_sub]

/-! ## Decomposing the forcing -/

abbrev CField := X 4 → ℂ
abbrev RField := X 4 → ℝ

def lift (v : RField) : CField := fun x => v x

section Fixed
open scoped Dominance Price
variable [Epoch]

/-- Kernel test, through cutoff time T. -/
public structure Trial (T : ℋ ℝ) (G u : ℋ TenF) : Prop where
  near : (workV 25).Band 0 1 (-0.9 * b) (G - gStar)
  /-- Carrier split of field (relative to low reference), modulo null error. -/
  beam : ∃ (w : ℋ Entry) (C : ℝ),
    (workV 25).Env carrier eps0 C w ∧
    (workV 25).Null (toC (G - g0) - carrier.realize w)
  mode : collar.Cap freq u
  /-- Linearized kernel (including settings variation). -/
  kernel (x : ℋ (X 4)) (_ : (reach T).has x) : K.Negl (law.linF G u x)

abbrev ref : ℋ (X 4 → Inp ℝ) := frozenStar.input g0
abbrev actual [Cur] (G : TenF) := (law.freeze G).input G

def denInv : ℋ RField := fun x => (ref x).den⁻¹

/-- Contribution from jet slot n, subtracting the rescaled kernel equation. -/
def term [Cur] (G u : TenF) (i : IdS) (n : IdI) (x : X 4) : ℝ :=
  (0 : Frozen).input u x n * coeff i n (ref x) (denInv x) -
    (law.varFreeze G u).input u x n * coeff i n (actual G x) (denInv x)

lemma combined [Cur] (G u : TenF) (x : X 4)
    (h₁ : (ref x).den ≠ 0) (h₂ : (actual G x).den ≠ 0)
    (ht : Temporal (geom x)) (hu : CAt 2 u x) (i : IdS) :
    lhs (frozenStar.eWave g0) (toC u) x i - (↑(∑ n, term G u i n x) : ℂ) =
      (↑((denInv x * (actual G x).den)^2 * law.linF G u x i) : ℂ) := by
  rw [reduced_lhs _ _ _ _ ht hu, ← Complex.ofReal_sub]
  unfold term ref actual
  rw [Finset.sum_sub_distrib, variation _ _ _ _ _ _ _ h₁, variation _ _ _ _ _ _ _ h₂]
  have he : denInv x * (frozenStar.input g0 x).den = 1 := inv_mul_cancel₀ h₁
  rw [he, one_pow, one_mul, Frozen.linF, sub_sub_cancel]
  rfl

/-! ## Carrier algebra estimates -/

/-- Crude growth exponent budget for evaluating expressions at jets.
The coefficient expressions here are all fixed (no epoch dependence),
so we can assume a common bound on these fees, very small compared to b. -/
def fee {σ : Type} : Expr σ → ℝ
  | .zero | .const _ => 0
  | .atom _ => 2
  | .add x y => max (fee x) (fee y)
  | .mul x y => fee x + fee y

def rate (i : IdS) (n : IdI) := fee (first i (.h n))

class Supply : Prop where
  carrier_ok (d : View K (X 4)) : d.CarrierOK carrier eps0
  rim : Rims
  arc : LawArcKit
  base : (workV 55).Band (root/8) z 2 ref
  budget (i n) : rate i n ≤ freq

local notation "gain" => 0.8 * Ep.b

variable {T : ℋ ℝ} {G u : ℋ TenF}

/-- Field belongs to the carrier algebra at exponent a. -/
def Rep (T : ℋ ℝ) (a : ℝ) (v : ℋ RField) : Prop :=
  ∃ w : ℋ (Charge → CField), (reach T).Env carrier 0.001 a w ∧
    (reach T).Null (lift v - carrier.realize w)

namespace Rep

variable {v v' : ℋ RField} {a a' : ℝ}

lemma germ (h : Rep T a v)
    (he : ∀ x : ℋ (X 4), (reach T).has x → Ev (v =ᶠ[𝓝 x] v')) : Rep T a v' := by
  obtain ⟨w, hw, hn⟩ := h
  exact ⟨w, hw, hn.germ fun x hx =>
    (he x hx).mono fun e => (e.fun_comp Complex.ofReal).sub .rfl⟩

lemma congr (h : Rep T a v) (he : Ev (v = v')) : Rep T a v' :=
  h.germ fun _ _ => he.mono fun h => h ▸ .rfl

lemma mono (h : Rep T a v) (ha : a ≤ a') : Rep T a' v := by
  obtain ⟨w, hw, hn⟩ := h
  exact ⟨w, hw.mono ha, hn⟩

lemma add (h : Rep T a v) (h' : Rep T a v') : Rep T a (v + v') := by
  obtain ⟨w, hw, hn⟩ := h
  obtain ⟨w', hw', hn'⟩ := h'
  refine ⟨w+w', hw.add hw', (hn.add hn').congr ?_⟩
  evt []
  have e : lift (v+v') = lift v + lift v' := funext fun _ => Complex.ofReal_add ..
  rw [e, Carrier.realize_add, add_sub_add_comm]
  rfl

variable [Supply]

lemma low (hv : (reach T).Band 0 0.001 a v) : Rep T a v := by
  have hc := Supply.carrier_ok (reach T)
  refine ⟨carrier.pure (lift v), .pure hc hv.complex, .congr .zero ?_⟩
  evt [hc.realize_pure (lift v)] with he
  rw [he, sub_self]
  rfl

lemma const {x : ℋ ℝ} (h : K.Bd a x) : Rep T a (fun _ => x) :=
  low ((View.Band.const h).restrict View.of_sub_all)

lemma zero : Rep T a 0 := const .zero

lemma band (h : Rep T a v) : (reach T).Band 0 1 a v := by
  obtain ⟨w, hw, hn⟩ := h
  exact ((hw.realize (Supply.carrier_ok _) (by norm_num)).of_null hn.symm).re

lemma mul (h : Rep T a v) (h' : Rep T a' v') : Rep T (a + a') (v * v') := by
  have hv' := h'.band.complex
  obtain ⟨w, hw, hn⟩ := h
  obtain ⟨w', hw', hn'⟩ := h'
  have hs : (reach T).SubMul (reach T) (reach T) := View.SubMul.right
  have hc := Supply.carrier_ok (reach T)
  have error := (hn.mul_right hv'.cap).add
    (hn'.mul_left (hw.realize hc (by norm_num)).cap)
  refine ⟨_, hw.mul hw' hs hc hc.small,
    (error.congr ?_).trans (hw.realize_mul hw' hs hc).symm⟩
  evt []
  funext x
  simp only [Pi.sub_apply, Pi.mul_apply, lift, Complex.ofReal_mul]
  rw [sub_mul, mul_sub, sub_add_sub_cancel]

lemma neg (h : Rep T a v) : Rep T a (-v) := by
  have hb := (const (K.const_bd (-1))).mul h
  rw [zero_add] at hb
  exact hb.congr (Ev.all (funext fun _ => neg_one_mul _))

lemma pd (h : Rep T a v) (i : Fin 4) : Rep T (a + 1) (pd i v) := by
  have hv := h.band
  obtain ⟨w, hw, hn⟩ := h
  have hc := Supply.carrier_ok (reach T)
  refine ⟨_, hw.diff hc hc.small (by norm_num) i, (hn.pd i).germ fun x hx => ?_⟩
  evt [hv.uc x hx 1 le_top, (hw.realize hc (by norm_num)).uc x hx 1 le_top,
    hw.realize_diff hc i hx] with h1 h2 he
  filter_upwards [h1.ev_nat, h2.ev_nat, he] with y h1 h2 he
  have eq : StableAttractors.pd i (lift v) y = lift (StableAttractors.pd i v) y := pds_clm Complex.ofRealCLM [i] h1
  rw [Pi.sub_apply, he, ← eq]
  exact pd_sub i (h1.clm Complex.ofRealCLM).diff1 h2.diff1

lemma pds (h : Rep T a v) (w : List (Fin 4)) :
    Rep T (a + w.length) (pds w v) := by
  induction w with
  | nil => exact h.mono (by simp)
  | cons i w ih => exact (ih.pd i).mono (by simp only [List.length_cons]; price only)

end Rep

/-- Two bounded fields in carrier algebra, with a gain for their difference. -/
structure Pair (T : ℋ ℝ) (a : ℝ) (g h : ℋ RField) : Prop where
  right : Rep T a h
  gap : Rep T (a - gain) (g - h)

namespace Pair
variable {a b : ℝ} {g h : ℋ RField}

lemma mono (p : Pair T a g h) (r : a ≤ b) : Pair T b g h :=
  ⟨p.right.mono r, p.gap.mono (by price only [r])⟩

lemma left [Ladder] (p : Pair T a g h) : Rep T a g :=
  ((p.gap.mono (by price only)).add p.right).congr (Ev.all (sub_add_cancel ..))

variable [Supply]

lemma refl (hg : Rep T a g) : Pair T a g g :=
  ⟨hg, Rep.zero.congr (Ev.all (sub_self _).symm)⟩

lemma expr [Ladder] {σ : Type} (p : Expr σ) {x y : ℋ (X 4 → σ → ℝ)}
    (h : ∀ i, Pair T 2 (fun t => x t i) (fun t => y t i)) :
    Pair T (fee p) (fun t => p.val (x t)) (fun t => p.val (y t)) := by
  induction p with
  | zero => exact refl Rep.zero
  | const q => exact refl (Rep.const (K.const_bd _))
  | atom i => exact h i
  | add r s hr hs =>
    have pr := hr.mono (le_max_left _ (fee s))
    have ps := hs.mono (le_max_right (fee r) _)
    exact ⟨pr.right.add ps.right,
      (pr.gap.add ps.gap).congr (Ev.all (add_sub_add_comm ..).symm)⟩
  | mul r s hr hs =>
    rw [fee]
    refine ⟨hr.right.mul hs.right,
      (((hr.gap.mul hs.left).mono (by price only)).add
        ((hr.right.mul hs.gap).mono (by price only))).congr ?_⟩
    evt []
    rw [sub_mul, mul_sub, sub_add_sub_cancel]
    rfl

end Pair

-- Abstract j, k, d here, to avoid expensive defeqs (kernel could try to
-- reduce denInv while comparing it to an expression in slots).

lemma pair_coeff [Supply] [Ladder] (i : IdS) (n : IdI)
    {j k : ℋ (X 4 → Inp ℝ)} {d : ℋ RField}
    (hj : ∀ m, Pair T 2 (fun x => j x m) (fun x => k x m))
    (hd : Rep T 0 d) :
    Pair T freq
      (fun x => coeff i n (j x) (d x))
      (fun x => coeff i n (k x) (d x)) := by
  refine Pair.mono ?_ (Supply.budget i n)
  apply Pair.expr
  rintro (m | _ | (_ | (_ | _)))
  · exact hj _
  · exact Pair.refl (hd.mono (by norm_num))
  all_goals exact Pair.refl Rep.zero

/-! ## Source sums -/

/-- Real field is an admissible source in the one-scale theorem. -/
def Forced (T : ℋ ℝ) (u : ℋ TenF) (v : ℋ RField) : Prop :=
  (frame T u).Source (lift v)

namespace Forced

variable {j k : ℋ RField}

lemma congr (h : Forced T u j) (he : Ev (j = k)) : Forced T u k := by
  obtain ⟨w, hw, hn⟩ := h
  refine ⟨w, hw, fun x hx => (hn x hx).congr ?_⟩
  evt [he]
  rw [he]

lemma source {a : ℝ} (h : Rep T a j) : Forced T u j := by
  obtain ⟨w, hw, he⟩ := h
  exact ⟨_, .source hw, fun x hx a => (he.bd a).of_val x hx⟩

lemma add (hj : Forced T u j) (hk : Forced T u k) : Forced T u (j+k) := by
  obtain ⟨w, hw, hj⟩ := hj
  obtain ⟨z, hz, hk⟩ := hk
  refine ⟨w+z, hw.add hz, fun x hx => ((hj x hx).add (hk x hx)).congr ?_⟩
  evt []
  simp only [lift, Pi.add_apply, Complex.ofReal_add]
  exact (add_sub_add_comm ..).symm

lemma scatter (hu : (reach T).Cap freq u) (hv : Rep T (-10000 * freq) j)
    (i : IdS) (w : List (Fin 4)) (hw : w.length ≤ 2) :
    Forced T u (fun x => pds w u x i * j x) := by
  obtain ⟨v, hv, he⟩ := hv
  obtain ⟨B, hB⟩ := hu
  have hn := he.mul_right ((hB.pds w).eval i).complex.cap
  refine ⟨_, .scatter i w hv hw, fun x hx a => ((hn.bd a).of_val x hx).congr ?_⟩
  evt [hB.uc x hx w.length le_top] with h
  change _ = _ - _ * pds w (fun y => toC u y i) x
  simp only [Pi.sub_apply, lift, Complex.ofReal_mul]
  have eq : pds w (fun y => toC u y i) x = (pds w u x i : ℂ) :=
    pds_clm (project i) w h
  rw [eq, sub_mul, mul_comm _ ((j x : ℝ) : ℂ)]
  rfl

lemma sum [Supply] {ι : Type} [Fintype ι] {v : ℋ (ι → RField)}
    (hv : ∀ i, Forced T u (v i)) :
    Forced T u (fun x => ∑ i, v i x) := by
  simpa only [Finset.sum_fn] using seq_sum_induction (f := v) (s := Finset.univ)
    (Forced T u) add (source (a := 0) Rep.zero) (fun i _ => hv i)

end Forced

/-! ## Jet slots -/

variable [Supply] [LowBook] [Ladder]

/-- Recover small carrier coefficients from small metric gap. -/
lemma metric_rep (h : Trial T G u) (j : IdS) :
    Rep T (-gain) (fun x => (G - g0) x j) := by
  have hs := LowBook.gap.restrict
    (show (workV 25).Sub _ from View.of_sub_all)
  have hd : (workV 25).Low 0 (-gain) (G - g0) := by
    have h₁ := h.near.low.grow (show -0.9*b ≤ -gain by price only)
    exact h₁.sub_trans ((hs.lower (Nat.zero_le _)).grow (by price only))
  obtain ⟨w, C, hw, hn⟩ := h.beam
  -- Recover at exponent -gain.
  have hf : eps0 ≤ 0.001 := by price only
  have hb := (hd.map realCL).of_null hn
  have he := (hw.raise hf).recover (Supply.carrier_ok _) (Supply.rim.work_reg
    (Ev.all ⟨by norm_num, by norm_num⟩)) (by norm_num) hb.bd
  have sub : (reach T).Sub (workV 25) := reach_work Supply.rim (by norm_num)
  refine ⟨_, (he.apply j).restrict sub, ((hn.eval j).restrict sub).congr ?_⟩
  evt []
  funext y
  rw [Pi.sub_apply, Pi.sub_apply, Carrier.realize_apply]
  rfl

lemma metric_band (h : Trial T G u) : (reach T).Band 0 1 (-gain) (G - g0) :=
  .pi fun j => (metric_rep h j).band

omit [LowBook] [Ladder] in
lemma Trial.near' (h : Trial T G u) :
    (workV 20).Band 0 1.01 (-0.9 * b) (G - gStar) :=
  (h.near.restrict (Supply.rim.work_sub (by norm_num))).widen (by norm_num)

lemma pair_jet (h : Trial T G u) (i : IdI) :
    Pair T 2 (fun x => actual G x i) (fun x => ref x i) := by
  have hr : (reach T).Band 0 0.001 2 ref :=
    (Supply.base.restrict (reach_work Supply.rim (by norm_num))).mono
      (Nat.zero_le _) (by price only) le_rfl
  refine ⟨Rep.low (hr.eval i), ?_⟩
  rcases slot i with ⟨w, j, len, he⟩ | ⟨j, rfl⟩
  · refine (((metric_rep h j).pds w).mono (by price only [len])).germ fun x hx => ?_
    evt [(metric_band h).uc x hx w.length le_top, LowBook.smooth] with hd hg
    filter_upwards [hd.ev_nat] with y hd
    have ht : CAt w.length g0 y := (hg y trivial).lower le_top
    have hG : CAt w.length G y := sub_add_cancel G g0 ▸ (hd.add ht)
    unfold actual ref
    rw [pds_apply w hd, Pi.sub_apply, he, he]
    exact congrFun (pds_sub w hG ht) j
  · have hd := Supply.arc.data h.near' (by price only)
    exact Rep.low (((hd.eval j).restrict (reach_work Supply.rim (by norm_num))).mono
      le_rfl (by norm_num) (by price only))

/-! ## Denominators -/

omit [Supply] [Ladder] in
lemma ref_mag (x : ℋ (X 4)) : K.Mag 0 (ref x).den :=
  Scale.den_mag_base LowBook.temporal LowBook.size frozenStar x

omit [Supply] in
lemma ref_g (T : ℋ ℝ) : (reach T).bare.Band 0 0.001 0 (fun x => (ref x).g) :=
  (LowBook.cap.restrict View.of_sub_all).widen (by price only)

lemma actual_mag (h : Trial T G u) (x : ℋ (X 4)) (hx : (reach T).has x) :
    K.Mag 0 (actual G x).den :=
  (Scale.den_perturb (k := actual G x) ((ref_g T).bd.bare_val x hx) (ref_mag x)
    (by price only : -gain < 0) ((metric_band h).bd.of_val x hx)).1

/-! ## Assemble -/

lemma forced_term (h : Trial T G u) (i : IdS) (n : IdI) :
    Forced T u (term G u i n) := by
  have den : Rep T 0 denInv :=
    Rep.low (View.den_inv_band (j := ref) (ref_g T) fun x _ => (ref_mag x).lo)
  have hc := pair_coeff i n (pair_jet h) den
  rcases slot n with ⟨w, j, len, he⟩ | ⟨j, rfl⟩
  · refine (Forced.scatter (h.mode.restrict reach_sub) (hc.gap.neg.mono (by price only))
      j w len).congr ?_
    evt []
    funext x
    rw [term, he, he, Pi.neg_apply, Pi.sub_apply, neg_sub, mul_sub]
  · obtain ⟨a, ha⟩ := Supply.arc.varData (h.near'.grow (by price only))
      (h.mode.restrict (to_collar Supply.rim))
    have hd : Rep T a (fun x => (law.varFreeze G u).data x j) :=
      .low (((ha.eval j).restrict View.of_sub_all).widen (by norm_num))
    refine .source ((hd.mul hc.left).neg.congr ?_)
    evt []
    funext x
    have h0 : (0 : Frozen).input u x (.data j) = 0 :=
      congrFun (congrFun Frozen.data_zero x) j
    rw [term, h0, zero_mul, zero_sub]
    rfl

lemma error (h : Trial T G u) (i : IdS) (x : ℋ (X 4)) (hx : (reach T).has x) :
    K.Negl ((frame T u).force x i - (↑(∑ n, term G u i n x) : ℂ)) := by
  obtain ⟨_, hu⟩ := h.mode.restrict (reach_sub (T := T))
  have h₁ := ref_mag x
  have h₂ := actual_mag h x hx
  have h₃ : K.Mag 0 (denInv x) := by rw [← neg_zero]; exact h₁.inv
  have hz : K.Negl (law.linF G u x i) := fun a =>
    (h.kernel x hx a).mono_left (Ev.all (norm_le_pi_norm _ _))
  have hh : K.Negl (Complex.ofReal ((denInv x * (actual G x).den)^2 * law.linF G u x i)) := by
    dominance only [h₃, h₂, hz]
  refine hh.congr ?_
  evt [h₁.lo.ne_zero, h₂.lo.ne_zero, LowBook.temporal, hu.uc x hx 2 le_top] with h₁ h₂ ht hu
  exact (combined G u x h₁ h₂ (ht _) hu i).symm

end Fixed

lemma budget : Usually (∀ i n, rate i n ≤ freq) := by
  unfold Usually
  refine Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun n => ?_
  exact Usually.mono ((Early.const 500000 (rate i n)).lt_big) fun h => h.le

/-- All frame hypotheses hold when testing a kernel field. -/
public theorem sound : Usually (∀ T G u, Trial T G u → (frame T u).Sound) := by
  generic ep =>
    have : Ladder := demand% ladder
    have : LowBook := demand% lowBook
    have : Supply := {
      carrier_ok := demand% carrierOK
      rim := demand% rims
      arc := (demand% lawKit).arc
      base := demand% Inp.vreg_id.jetZero (ε := 2) (by norm_num)
      budget := demand% budget
    }
    intro T G u h
    obtain ⟨_, hu⟩ := h.mode.restrict (reach_sub (T := T))
    refine ⟨(demand% scene) T u, (demand% geometry) T u, (demand% action) T u,
      (hu.map realCL).cap, fun i => ?_⟩
    obtain ⟨v, hv, he⟩ := Forced.sum (v := term G u i) (forced_term h i)
    exact ⟨v, hv, fun x hx => ((error h i x hx).add (he x hx)).congr
      (Ev.all (sub_add_sub_cancel ..))⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Purification
