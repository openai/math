module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BroadInversion.SpinJetsAndGateCondition
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BroadInversion.InterpolationForBroadEnergies
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.VerticalPacketOperators
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.OpVert
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.Analysis.AsymptoticField.JetScale

/-!
# Wake contraction budgets

## Energies and grades

These are the auxiliary norms used in A10's broad wake iteration. At
fixed angular mode, the reduced pressure costs its `Plus` energy; a graph
change is instead measured by energies of two spacetime derivatives
(plus lower orders weighted, using the spin scale). For the angular mean,
the graph costs only **one** derivative. This is because of the extra
spacetime derivative on displacement in the density response; likewise
we will charge one derivative on the axial flux.

We use the same scale of norms for areas themselves (base energy
`Plus`), for density and flux moments (base energy `Minus`, hence plus
after area integration), and for fields without a radial variable
(base `Energy`).
-/

open OAI.Analysis
open scoped NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.BroadInversion

open AsymptoticField Set Filter
open scoped FastPack Topology

section

def order (m : ℤ) : ℕ := if m = 0 then 1 else 2

/-- Relative price allowance for pressure vs graph. -/
abbrev premium : ℝ := Real.exp 0.004

/-- Gain factor required of the Jacobi moment solve. -/
abbrev discount : ℝ := Real.exp (-0.002)

variable [Scale]

/-- Slow derivatives in the Jacobi calculation (horizontal at the vacuum rate,
vertical at unit rate). -/
def Jac.macroCap : Set BandPt :=
  {v | ‖v.1‖ ≤ ‖sig‖⁻¹ ∧ ‖v.2‖ ≤ 1}

/-- A bill at grade `n`: base energy `P`, spin weight `wt b m`.
Each horizontal derivative up to `n` removes one power of the
weight (making the bill more stringent). Additional derivatives
are free in the underlying energy spaces.

For the cycle itself we charge grade `order m` on the graph. The
Jacobi calculation will use grades 0–2, relative to that same weight.
Larger grades give weaker requirements. -/
def Grade (P : HalfOrder)
    (b : Bank) (m : ℤ) (n : ℕ) (f : BandPt → 𝓒) (C : ℝ) : Prop :=
  ∀ vs : List BandPt, (∀ v ∈ vs, v ∈ bandCap) →
    BandEnergy P (fun x => wt b m x.1 ^ (n - vs.length) * cds univ vs f x) C

/-- On rows without radial variable, cheaper budgets suffice:
weaken the weight to the slow vacuum rate. -/
def GradeE (m : ℤ) (f : BasePt → 𝓒) (C : ℝ) : Prop :=
  ∀ vs : List BasePt, (∀ v ∈ vs, v ∈ baseCap) →
    Energy (cds univ vs f) (C / ‖sig‖ ^ (order m - vs.length))

end

/-!
## Weight arithmetic

Calculus of graded moment estimates in A10. The wake weights are
slow factors; the grade counts how many copies of the weight must
be inserted (roughly, how many derivatives are still "missing").

* `Grade.cd`: each derivative improves the grade by one.
* `Grade.of_ins`: to verify grade 0–2 from bounds with weights
  *inside* derivatives; for Jacobi probe estimates.
* `Grade.mul_slow`: multiplier controlled just in the wake;
  for adding back a local shear term.
* And the radial integration and trace lemmas.
-/

open Jac (macroCap)

theorem order_zero : order 0 = 1 := rfl

theorem order_eq {m} (h : m ≠ 0) : order m = 2 := ite_eq_right h

theorem order_pos (m) : 0 < order m := by unfold order; split <;> decide

theorem order_le_two (m) : order m ≤ 2 := by unfold order; split <;> decide

/-! ### Slow multipliers -/

variable [Scale]

private lemma band_macro : bandCap ⊆ macroCap := fun _ hv =>
  have h := bandCap_mem.mp hv
  ⟨h.1.trans (by tfast), by simp [h.2]⟩

private lemma y_macro : ((0, 1) : BandPt) ∈ macroCap :=
  ⟨by rw [norm_zero]; positivity, (norm_one ..).le⟩

private lemma sig_pos : 0 < ‖sig‖ := by tfast

theorem dirDerivWithin_macro {f : BandPt → 𝓒} {M : ℝ} {x v}
    (hf : JetBound macroCap f x M) (hv : v ∈ bandCap) :
    JetBound macroCap (dirDerivWithin univ v f) x (‖sig‖ * M) := by
  have hcap : sig⁻¹ • v ∈ macroCap := by
    obtain ⟨h₁, h₂⟩ := bandCap_mem.mp hv
    constructor
    · rw [Prod.smul_fst, norm_smul, norm_inv]
      exact mul_le_of_le_one_right (by positivity) h₁
    · simp [h₂]
  have h := hf.dirDerivWithin_of_smul_mem (inv_ne_zero (norm_pos_iff.mp sig_pos)) hcap
  rwa [norm_inv, div_inv_eq_mul, mul_comm] at h

theorem regular_strip_wt (b m) : Regular (fun x : BandPt => wt b m x.1) := by
  have := regular_wt b m
  fun_prop

theorem slow_strip_wt (b m x) :
    JetBound macroCap (fun x => wt b m x.1) x ‖wt b m x.1‖ :=
  (jet_wt b m x.1).comp (.of_clm (P := macroCap)
    (.fst 𝓡 BasePt 𝓡) (show ‖(0 : BasePt)‖ ≤ ‖sig‖⁻¹ from by rw [norm_zero]; positivity)
      (fun _ h => h.1))

private theorem wt_unit (b m x) : ‖wt b m x‖ ≤ 1 :=
  (norm_wt_le b m x).trans (by tfast)

theorem factor_wt (b m) (n : ℕ) : Factor (fun x => wt b m x.1 ^ n) 1 :=
  .of_jet (((regular_strip_wt b m).mono (subset_univ _)).pow n)
    (fun _ _ => ((slow_strip_wt ..).pow n).mono (pow_le_one₀ (norm_nonneg _) (wt_unit ..)))
    band_macro y_macro

private theorem iwt (b m) (n : ℕ) :
    Factor (fun x => (wt b m x.1)⁻¹ ^ n) ((‖sig‖ ^ n)⁻¹) := by
  have h := ((regular_strip_wt b m).mono (subset_univ ySlab.dom)).inv (fun _ _ => wt_ne _ _ _)
  refine .of_jet (h.pow n)
    (fun _ _ => (((slow_strip_wt ..).inv (wt_ne _ _ _) le_rfl).pow n).mono ?_)
    band_macro y_macro
  rw [inv_pow]
  exact inv_anti₀ (pow_pos sig_pos _)
    (pow_le_pow_left₀ sig_pos.le (sig_le_wt ..) _)

/-- Cost of commuting the weight through a derivative. -/
private theorem factor_wt_dirDerivWithin (b m) {v} (hv : v ∈ bandCap) :
    Factor (fun x => dirDerivWithin univ v (fun y => wt b m y.1) x * (wt b m x.1)⁻¹ ^ 2) 1 := by
  refine .of_jet ?_ ?_ band_macro y_macro
  · exact (((regular_strip_wt b m).mono (subset_univ _)).cds_univ ySlab.isOpen [v]).mul
      (iwt b m 2).reg
  · intro x _
    have h := slow_strip_wt b m x
    refine ((dirDerivWithin_macro h hv).mul ((h.inv (wt_ne _ _ _) le_rfl).pow 2)).mono ?_
    rw [inv_pow, ← div_eq_mul_inv, div_le_one (pow_pos (norm_pos_iff.mpr (wt_ne _ _ _)) _), sq]
    exact mul_le_mul_of_nonneg_right (sig_le_wt ..) (norm_nonneg _)

namespace Grade
variable {b : Bank} {m : ℤ} {n : ℕ} {f g : BandPt → 𝓒} {M N : ℝ}

/-! ### Common arithmetic -/

section

variable {P : HalfOrder}

theorem base (hf : Grade P b m n f M) :
    BandEnergy P (fun x => wt b m x.1 ^ n * f x) M :=
  hf [] (by simp)

theorem high (hf : Grade P b m n f M) (vs) (hv : ∀ v ∈ vs, v ∈ bandCap) (h : n ≤ vs.length) :
    BandEnergy P (cds univ vs f) M := by
  simpa only [Nat.sub_eq_zero_of_le h, pow_zero, one_mul] using hf vs hv

theorem cd (hf : Grade P b m n f M) {v} (hv : v ∈ bandCap) :
    Grade P b m (n - 1) (dirDerivWithin univ v f) M := by
  intro vs hs
  have h : ∀ w ∈ vs ++ [v], w ∈ bandCap := by
    rwa [List.forall_mem_append, List.forall_mem_singleton, and_iff_left hv]
  simpa only [cds_append, cds_singleton, List.length_append, List.length_singleton,
    Nat.sub_sub, add_comm vs.length] using hf _ h

theorem nonneg (hf : Grade P b m n f M) : 0 ≤ M := hf.base.nonneg

private lemma cancel {a : 𝓒} (ha : a ≠ 0) (n : ℕ) (y : 𝓒) :
    a⁻¹ ^ n * (a ^ n * y) = y := by
  rw [inv_pow, inv_mul_cancel_left₀ (pow_ne_zero _ ha)]

theorem field (hf : Grade P b m n f M) : FieldOn f :=
  ((iwt b m n).toFieldOn.mul hf.base.toFieldOn).congr fun _ _ => cancel (wt_ne _ _ _) _ _

theorem mono (hf : Grade P b m n f M) (h : M ≤ N) : Grade P b m n f N :=
  fun _ hv => (hf _ hv).mono h

theorem congr (hf : Grade P b m n f M) (h : EqOn f g ySlab.dom) :
    Grade P b m n g M :=
  fun _ hv => (hf _ hv).congr fun _ hx => congrArg (_ * ·)
    (cds_congr_nhds (h.eventuallyEq_of_mem (ySlab.isOpen.mem_nhds hx)) _)

theorem add (hf : Grade P b m n f M) (hg : Grade P b m n g M) :
    Grade P b m n (fun x => f x + g x) M := by
  refine fun _ hv => ((hf _ hv).add (hg _ hv)).congr fun _ hx => ?_
  rw [(hf.field.localReg hx).cdr.cds_add (hg.field.localReg hx).cdr, mul_add]

theorem const_mul (hf : Grade P b m n f M) (c : 𝓒) :
    Grade P b m n (fun x => c * f x) (‖c‖ * M) := by
  refine fun _ hv => ((hf _ hv).const_mul c).congr fun _ hx => ?_
  rw [(hf.field.localReg hx).cdr.cds_const_mul, mul_left_comm]

theorem neg (hf : Grade P b m n f M) : Grade P b m n (fun x => -f x) M := by
  simpa using hf.const_mul (-1)

theorem sub (hf : Grade P b m n f M) (hg : Grade P b m n g M) :
    Grade P b m n (fun x => f x - g x) M := by
  simp only [sub_eq_add_neg]
  exact hf.add hg.neg

theorem zero : Grade P b m n (fun _ => 0) 0 := by
  refine fun vs _ => BandEnergy.zero.congr fun _ _ => ?_
  rw [cds_zero, mul_zero]

end

/-! ### Removing weight -/

theorem free (hf : Grade .plus b m n f M) (vs) (hv : ∀ v ∈ vs, v ∈ bandCap) :
    Plus (cds univ vs f) (M / ‖sig‖ ^ (n - vs.length)) := by
  rw [div_eq_inv_mul]
  exact ((iwt b m _).timesPlus (hf _ hv)).congr fun _ _ => cancel (wt_ne _ _ _) _ _

/-! ### Establishing grades -/

/-- Higher grades are cheaper. -/
theorem raise (hf : Grade .minus b m n f M) {k} (hk : n ≤ k) :
    Grade .minus b m k f M := by
  intro vs hv
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (Nat.sub_le_sub_right hk vs.length)
  have h := (factor_wt b m r).timesMinus (hf _ hv)
  rw [hr, add_comm _ r]
  simpa only [pow_add, mul_assoc, one_mul] using h

theorem of_minus (hf : Minus f M) : Grade .minus b m n f M := by
  intro vs hv
  simpa only [one_mul] using (factor_wt b m _).timesMinus (hf.cds hv)

private lemma mul_inv_square {a : 𝓒} (ha : a ≠ 0) (x y : 𝓒) :
    x * a⁻¹ ^ 2 * (a ^ 2 * y) = x * y := by
  rw [mul_assoc, cancel ha]

/-- It suffices to prove estimates with the weight inside derivatives.
Only requires commuting one derivative with one factor of the weight. -/
theorem of_ins (hn : n ≤ 2) (hf : FieldOn f)
    (h : ∀ vs : List BandPt, (∀ v ∈ vs, v ∈ bandCap) → vs.length ≤ n →
      Minus (cds univ vs (fun x => wt b m x.1 ^ (n - vs.length) * f x)) M) :
    Grade .minus b m n f M := by
  have low := h [] (by simp) (Nat.zero_le _)
  intro vs hv
  induction vs with
  | nil => exact low
  | cons v vs ih =>
    rcases lt_trichotomy (v :: vs).length n with hk | hk | hk
    · -- one derivative on the product
      have hv' := hv v List.mem_cons_self
      have : n = 2 := by simp only [List.length_cons] at hk; omega
      subst n
      have : vs = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hk; omega)
      subst vs
      have here := h _ hv hk.le
      simp [cds_singleton, cds_nil] at low here ⊢
      have extra := (factor_wt_dirDerivWithin b m hv').timesMinus low
      rw [one_mul] at extra
      refine (here.sub extra).congr fun _ hx => ?_
      dsimp only
      rw [((regular_strip_wt b m).regAt univ_mem).cdr.dirDerivWithin_mul (hf.localReg hx).cdr,
        mul_inv_square (wt_ne _ _ _), add_sub_cancel_left]
    · -- no weight
      simpa only [hk, Nat.sub_self, pow_zero, one_mul] using h _ hv hk.le
    · -- extra derivative is free
      have hk' : n ≤ vs.length := by simpa using hk
      rw [List.forall_mem_cons] at hv
      have top := ih hv.2
      simp only [Nat.sub_eq_zero_of_le hk', Nat.sub_eq_zero_of_le hk.le, pow_zero, one_mul]
        at top ⊢
      exact top.cd hv.1

/-! ### Multiplier controlled just on the support -/

private lemma pay_less (hg : FieldOn g) (hf : Plus f M) (hn : 0 ≤ N)
    (h : ∀ x ∈ ySlab.dom, ‖g x‖ ≤ N * ‖f x‖) : Minus g (N * M) := by
  refine hg.minus fun y hy => ⟨hg.eval hy, fun {R} hr => ?_⟩
  exact (R.vol.l2_le_mul ((hg.eval hy).niBox hr) ((hf.eval hy).toSheet.niBox hr) hn
    (fun _ hx => h _ ⟨hr.sub hx, hy⟩)).trans
      (mul_le_mul_of_nonneg_left ((hf.eval hy).bound hr) hn)

private lemma field_mul (hf : FieldOn f) (hn : 0 ≤ N) (hg : RegularOn g ySlab.dom)
    (jet : ∀ x ∈ ySlab.dom, (∀ᶠ y in 𝓝 x, f y = 0) ∨ JetBound macroCap g x N) :
    FieldOn (fun x => g x * f x) := by
  obtain ⟨c, hc⟩ := hf.jet
  refine ⟨hg.mul hf.reg, N * c, fun x hx => ?_⟩
  rcases jet x hx with zero | good
  · have m := mul_nonneg hn ((norm_nonneg _).trans (hc x hx).norm)
    refine ((JetBound.const (0 : 𝓒)).mono (by simpa using m)).congr ?_
    filter_upwards [zero] with y hy using by simp [hy]
  · exact (good.mono_set band_macro).mul (hc x hx)

-- Leibniz induction: k derivatives already landed on the multiplier;
-- as σ ≤ weight ≤ 1, they count at least as much as k more powers
-- of the weight.
private lemma mul_iter (r : ℕ)
    (hf : Grade .plus b m n f M) (hn : 0 ≤ N) (hg : RegularOn g ySlab.dom)
    (k : ℕ) (jet : ∀ x ∈ ySlab.dom,
      (∀ᶠ y in 𝓝 x, f y = 0) ∨ JetBound macroCap g x (‖sig‖ ^ k * N))
    (vs : List BandPt) (hv : ∀ v ∈ vs, v ∈ bandCap) (len : n ≤ r + k + vs.length) :
    Minus (fun x => wt b m x.1 ^ r * cds univ vs (fun x => g x * f x) x) (N * M) := by
  induction vs using List.reverseRecOn generalizing n f g k with
  | nil =>
    simp only [cds_nil]
    have field := (factor_wt b m r).toFieldOn.mul (field_mul hf.field (by positivity) hg jet)
    refine pay_less field hf.base hn (fun x hx => ?_)
    rcases jet x hx with zero | good
    · simp [zero.self_of_nhds]
    rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, ← mul_assoc, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    have h : ‖g x‖ ≤ ‖wt b m x.1‖ ^ k * N :=
      good.norm.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (sig_le_wt ..) _) hn)
    apply (mul_le_mul_of_nonneg_left h (pow_nonneg (norm_nonneg _) r)).trans
    rw [← mul_assoc, ← pow_add, mul_comm N]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one (norm_nonneg _) (wt_unit ..) len) hn
  | append_singleton vs v ih =>
    rw [List.length_append, List.length_singleton] at len
    rw [List.forall_mem_append, List.forall_mem_singleton] at hv
    have dg : RegularOn (AsymptoticField.dirDerivWithin univ v g) ySlab.dom :=
      hg.cds_univ ySlab.isOpen [v]
    have df := hf.cd hv.2
    have l := ih hf dg (k + 1) (fun x hx => (jet x hx).imp_right fun h =>
      (dirDerivWithin_macro h hv.2).mono (by rw [pow_succ', mul_assoc])) hv.1 (by omega)
    have s := ih df hg k (fun x hx => (jet x hx).imp_left fun zero =>
      zero.eventually_nhds.mono fun _ h => cds_zero_near h [v]) hv.1 (by omega)
    refine (l.add s).congr fun _ hx => ?_
    have nh := ySlab.isOpen.mem_nhds hx
    dsimp only
    rw [← mul_add, ← ((dg.mul hf.field.reg).regAt nh).cdr.cds_add
      ((hg.mul df.field.reg).regAt nh).cdr, cds_append, cds_singleton]
    refine congrArg (_ * ·) (cds_congr_nhds ?_ _)
    filter_upwards [nh] with y hy
    exact ((hg.regAt (ySlab.isOpen.mem_nhds hy)).cdr.dirDerivWithin_mul
      (hf.field.localReg hy).cdr _).symm

/-- Multiplication by a slow coefficient doesn't cost grade or weight.
We take the output in the weaker norm, using the energy estimate at
each y — so no need to cut off before multiplying. -/
theorem mul_slow (hf : Grade .plus b m n f M) (hn : 0 ≤ N) (hg : RegularOn g ySlab.dom)
    (jet : ∀ x ∈ ySlab.dom, (∀ᶠ y in 𝓝 x, f y = 0) ∨ JetBound macroCap g x N) :
    Grade .minus b m n (fun x => g x * f x) (N * M) :=
  fun _ hv => mul_iter _ hf hn hg 0 (by simpa only [pow_zero, one_mul]) _ hv (by omega)

end Grade

/-!
## Graded integration

Application of radial gain of a derivative (minus to plus), commuting
exactly with the horizontal weights. Also weaken the weight to the
constant vacuum rate (as at the core bank), especially for taking traces.
-/

variable {b : Bank} {m : ℤ} {n : ℕ} {M : ℝ}

section

variable {f : BandPt → 𝓒} {y : 𝓡}

private theorem graded_primitive (hf : Grade .minus b m n f M) :
    Grade .plus b m n (primitive f) M := by
  refine fun ws hw => (hf ws hw).primitive.congr ?_
  intro x hx
  dsimp only
  rw [prim_cds hf.field _ hw hx]
  have s := yBand.ordConnected.uIcc_subset zero_mem_yBand hx.2
  have ni := (hf.field.cds hw).reg.ni.holdLeft hx.1
  exact intervalIntegral_clm (ni.mono s) (ContinuousLinearMap.mul 𝓡 𝓒 (wt b m x.1 ^ (n - ws.length)))

private theorem Grade.hold (hf : Grade .plus b m n f M) (hy : y ∈ yBand.dom) :
    Grade .plus b m n (fun x => f (x.1, y)) M := by
  have g := (hf.field.eval hy).band
  refine fun ws hw => ((hf ws hw).eval hy).band.congr ?_
  obtain ⟨vs, rfl⟩ := liftable hw
  intro x hx
  exact congrArg (wt b m x.1 ^ _ * ·)
    (((hf.field.localReg (x := (x.1, y)) ⟨hx.1, hy⟩).cds_left vs).symm.trans
      ((g.localReg hx).cds_left vs))

theorem Grade.down (hf : Grade .plus b m n f M) :
    Grade .plus .core m n f M := by
  intro ws hw
  simp only [wt, Q, reduceCtorEq, ↓reduceIte, mul_zero, ite_self, add_zero]
  refine ((hf.free ws hw).const_mul _).mono ?_
  rw [norm_pow, norm_algebraMap', mul_div_cancel₀ _ (pow_ne_zero _ sig_pos.ne')]

theorem Grade.traceE {g : BasePt → 𝓒} (hf : Grade .plus b m (order m) f M)
    (hy : y ∈ yBand.dom) (h : EqOn (fun x => f (x, y)) g slab.dom) : GradeE m g M := by
  intro vs hv
  have hw : ∀ w ∈ lifted vs, w ∈ bandCap := List.forall_mem_map.mpr fun v h => ⟨hv v h, rfl⟩
  rw [← show (lifted vs).length = vs.length by simp [lifted]]
  exact ((hf.free _ hw).eval hy).congr fun x hx =>
    ((hf.field.localReg (x := (x, y)) ⟨hx, hy⟩).cds_left vs).symm.trans
      (cds_congr_nhds (h.eventuallyEq_of_mem (slab.isOpen.mem_nhds hx)) vs)

end

/-! ### Packet operations -/

variable {f : Ypk} {i : Label}

private theorem pri_eq : EqOn (primitive (f i)) (priY f i) ySlab.dom :=
  fun _ h => (priY_apply _ _ h.1 h.2).symm

private theorem int_eq :
    EqOn (fun x => primitive (f i) (x.1, Block.core.len))
      (liftY (intY .core f) i) ySlab.dom := by
  intro x h
  rw [liftY_apply _ _ h, intY_apply _ _ _ h.1]

theorem Energy.lift {u : Skt} (h : Energy (u i) M) :
    Plus (liftY u i) M :=
  h.band.congr fun _ hx => (liftY_apply _ _ hx).symm

theorem BandEnergy.pri (hf : Minus (f i) M) :
    Plus (priY f i) M :=
  hf.primitive.congr pri_eq

theorem BandEnergy.integral (hf : Minus (f i) M) :
    Plus (liftY (intY .core f) i) M :=
  (hf.primitive.eval Block.core.len_mem).band.congr int_eq

theorem Grade.integral (hf : Grade .minus b m n (f i) M) :
    Grade .plus b m n (liftY (intY .core f) i) M :=
  ((graded_primitive hf).hold Block.core.len_mem).congr int_eq

theorem Grade.upp (hf : Grade .minus b m n (f i) M) :
    Grade .plus b m n (uppY .core f i) M :=
  hf.integral.sub ((graded_primitive hf).congr pri_eq)

end HarmonicTransfer.BroadInversion

end

end OAI.MathematicalPhysics.NavierStokes
