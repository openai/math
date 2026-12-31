module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Paint
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Power.RfDecay
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.PDOStdAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Sharp
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.BudgetOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.FreqBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.PDOExact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierPeriodic

/-!
# Static costs for the renderer energy estimates

* Frequency localization (`Paid`): restriction between sharply
  incomparable frequency sets should be smoothing. This is the
  localization scale robust to changes of chart. Such operators are
  closed under composition (using Voronoi-type buffer sets).
* Scalar commutator estimate (`Prompt`), including for mildly exotic
  symbols.
* `Launch.insert`: inserting low-rate multiplication on a high slot.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Power

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix

open Micro Ultra Stat
open scoped Matrix Matrix.Norms.Elementwise ComplexConjugate
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

section

variable {n : ℕ} {I J K : Type} {b : Budget} {m l : ℝ}

-- Opt-in instance shortcuts (as in FastInstances) for arrays and their
-- operators. Canonical structures (using reducible aliases);
-- kept independent of possible finiteness assumptions on I, J.

namespace OpShortcut
@[reducible] scoped instance (priority := 1110) : AddCommGroup (Arr I) := by infer_instance
@[reducible] scoped instance (priority := 1110) : AddCommMonoid (Arr I) := by infer_instance
@[reducible] scoped instance (priority := 1110) : Module ℂ (Arr I) := by infer_instance
@[reducible] scoped instance (priority := 1110) : Module ℝ (Arr I) := by infer_instance
@[reducible] scoped instance (priority := 1110) : SMul ℂ (Arr I) := by infer_instance
@[reducible] scoped instance (priority := 1110) : SMul ℝ (Arr I) := by infer_instance
@[reducible] scoped instance (priority := 1110) : DistribSMul ℝ (Arr I) := by infer_instance
@[reducible] scoped instance (priority := 1110) : Add (Arr I) := by infer_instance
@[reducible] scoped instance (priority := 1110) : Sub (Arr I) := by infer_instance
@[reducible] scoped instance (priority := 1110) : AddCommGroup (Op I J) := by infer_instance
@[reducible] scoped instance (priority := 1110) : AddCommMonoid (Op I J) := by infer_instance
@[reducible] scoped instance (priority := 1110) : Module ℂ (Op I J) := by infer_instance
@[reducible] scoped instance (priority := 1110) : SMul ℂ (Op I J) := by infer_instance
@[reducible] scoped instance (priority := 1110) : SMul ℝ (Op I J) := by infer_instance
@[reducible] scoped instance (priority := 1110) : DistribSMul ℝ (Op I J) := by infer_instance
@[reducible] scoped instance (priority := 1110) : Add (Op I J) := by infer_instance
@[reducible] scoped instance (priority := 1110) : Sub (Op I J) := by infer_instance
scoped instance (priority := 1110) : IsScalarTower ℝ ℂ (Arr I) := by infer_instance
scoped instance (priority := 1110) : SMulCommClass ℂ ℝ (Arr I) := by infer_instance
scoped instance (priority := 1110) : IsScalarTower ℝ ℂ (Op I J) := by infer_instance
scoped instance (priority := 1110) : SMulCommClass ℂ ℝ (Op I J) := by infer_instance
end OpShortcut
open scoped OpShortcut

/-! ## Frequency localization -/

/-- Masses in A and B have no sharp scale in common. -/
def Apart (A : Hy (Set (Λ n × I))) (B : Hy (Set (Λ n × J))) : Prop :=
  ∀ (i : Hy (Λ n × I)) (j : Hy (Λ n × J)), Ev (i ∈ A) → Ev (j ∈ B) →
    ¬ mass i ≐[sharp] mass j

/-- Order bound plus smoothing away from sharp scales. -/
structure Paid (b : Budget) (m : ℝ) (T : Hy (FOp n I J)) : Prop where
  ord : OrdOp b m T
  hush {B : Hy (Set (Λ n × J))} {A : Hy (Set (Λ n × I))} (h : Apart B A) :
    Hush b (projOp B ∘ₗ T ∘ₗ projOp A)

variable {A : Hy (Set (Λ n × I))} {B : Hy (Set (Λ n × J))}

theorem Apart.symm (h : Apart A B) : Apart B A :=
  fun j i hj hi he => h i j hi hj he.symm

private def gap (i : Λ n × I) (k : Λ n × K) : ℝ :=
  max (mass i / mass k) (mass k / mass i)

private theorem closer {i : Hy (Λ n × I)} {j : Hy (Λ n × J)} {k : Hy (Λ n × K)}
    (le : Ev (gap i k ≤ gap j k)) (h : mass j ≐[sharp] mass k) :
    mass i ≐[sharp] mass j := by
  have hj : gap j k ≲[sharp] 1 := .max h.1.div_one h.2.div_one
  have h₁ : mass i / mass k ≲[sharp] 1 := .trans (.of_le
    (.of_forall (div_nonneg (mass_pos _).le (mass_pos _).le))
    (le.mono fun e => (le_max_left ..).trans e)) hj
  have h₂ : mass k / mass i ≲[sharp] 1 := .trans (.of_le
    (.of_forall (div_nonneg (mass_pos _).le (mass_pos _).le))
    (le.mono fun e => (le_max_right ..).trans e)) hj
  refine .trans ⟨?_, ?_⟩ h.symm
  · simpa only [one_mul] using h₁.div_unscale (.of_forall (mass_pos _).ne')
  · simpa only [one_mul] using h₂.div_unscale (.of_forall (mass_pos _).ne')

private theorem Apart.buffer (h : Apart A B) (K : Type) :
    ∃ C : Hy (Set (Λ n × K)), Apart A Cᶜ ∧ Apart C B := by
  let C : Hy (Set (Λ n × K)) := {k | ∃ i ∈ A, ∀ j ∈ B, gap i k ≤ gap j k}
  refine ⟨C, ?_, Apart.symm ?_⟩
  · intro i k hi hk he
    have ex : Ev (∃ j ∈ B, gap j k ≤ gap i k) := (hi.and hk).mono fun e => by
      by_contra! hz
      exact e.2 ⟨i, e.1, fun j hj => (hz j hj).le⟩
    obtain ⟨j, hg⟩ := ev_exists.mp ex
    exact h.symm j i (hg.mono And.left) hi (closer (hg.mono And.right) he)
  · intro j k hj hk he
    have ex : Ev (∃ i ∈ A, gap i k ≤ gap j k) := (hj.and hk).mono fun e =>
      let ⟨i, hi, hle⟩ := e.2
      ⟨i, hi, hle j e.1⟩
    obtain ⟨i, hg⟩ := ev_exists.mp ex
    exact h i j (hg.mono And.left) hj (closer (hg.mono And.right) he)

variable {T S : Hy (FOp n I J)} {U : Hy (FOp n J K)} {b' : Budget}

namespace Hush

private theorem congr (h : Hush b T) (he : Ev (T = S)) : Hush b S :=
  fun m => (h m).congr he

private theorem add (h : Hush b T) (g : Hush b S) : Hush b (T + S) :=
  fun m => (h m).add (g m)

private theorem mono (h : Hush b T) (le : b ≤ b') : Hush b' T :=
  fun m => (h m).mono_budget le

private theorem left (h : Hush b T) (g : OrdOp b m U) : Hush b (U ∘ₗ T) :=
  fun r => (g.comp (h (r-m))).cong_order (add_sub_cancel ..)

private theorem right (g : Hush b U) (h : OrdOp b m T) : Hush b (U ∘ₗ T) :=
  fun r => ((g (r-m)).comp h).cong_order (sub_add_cancel ..)

private theorem paid (h : Hush b T) (m : ℝ) : Paid b m T :=
  ⟨h m, fun _ => (h.right (.proj _)).left (.proj _)⟩

end Hush

namespace Paid

theorem congr (h : Paid b m T) (he : Ev (T = S)) : Paid b m S :=
  ⟨h.ord.congr he, fun ab => (h.hush ab).congr (he.mono fun e => by rw [e])⟩

private theorem mono (h : Paid b m T) (le : m ≤ l) : Paid b l T :=
  ⟨h.ord.mono_order le, fun ab => h.hush ab⟩

theorem mono_budget (h : Paid b m T) (le : b ≤ b') : Paid b' m T :=
  ⟨h.ord.mono_budget le, fun ab => (h.hush ab).mono le⟩

private theorem add (h : Paid b m T) (g : Paid b m S) : Paid b m (T + S) :=
  ⟨h.ord.add g.ord, fun ab r => by
    simp only [LinearMap.add_comp, LinearMap.comp_add]
    exact (h.hush ab r).add (g.hush ab r)⟩

theorem smul (h : Paid b m T) {c : Hy ℂ} (hc : ‖c‖ ≲[b] 1) : Paid b m (c • T) :=
  ⟨h.ord.smul hc, fun ab r => by
    simp only [LinearMap.smul_comp, LinearMap.comp_smul]
    exact (h.hush ab r).smul hc⟩

theorem rsmul (h : Paid b m T) {c : Hy ℝ} (hc : c ≲[b] 1) : Paid b m (c • T) :=
  ⟨h.ord.rsmul hc, fun ab r => by
    simp only [LinearMap.smul_comp, LinearMap.comp_smul]
    exact (h.hush ab r).rsmul hc⟩

theorem comp (h : Paid b m U) (g : Paid b l T) : Paid b (m+l) (U ∘ₗ T) := by
  refine ⟨h.ord.comp g.ord, ?_⟩
  intro A B ab
  obtain ⟨C, ac, cb⟩ := ab.buffer J
  have hl := (g.hush cb).left ((OrdOp.proj A).comp h.ord)
  have hr := (h.hush ac).right (g.ord.comp (.proj B))
  refine (hl.add hr).congr (.of_forall ?_)
  intro
  refine LinearMap.ext fun x => ?_
  simp only [LinearMap.add_apply, LinearMap.comp_apply, ← map_add, projOp_add_compl]

end Paid

theorem mat_cut {A : Set (Λ n × I)} {B : Set (Λ n × J)} (T : FOp n I J)
    (k : Λ n × J) (l : Λ n × I) [Decidable (k ∈ B ∧ l ∈ A)] :
    mat (projOp B ∘ₗ T ∘ₗ projOp A) k l = if k ∈ B ∧ l ∈ A then mat T k l else 0 := by
  rw [projOp, projOp, mat_diagOp_comp, mat_comp_diagOp]
  by_cases hk : k ∈ B <;> by_cases hl : l ∈ A <;> simp [hk, hl]

/-- Leakage estimate also used in the vertex arguments. -/
class Leak (P : Rf.Paint) : Prop where
  decay [QTAPI] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {m : ℝ}
    {T : Hy (FOp 3 I J)} (h : Rf.InkOp P b m T) : Decay b T

private theorem Paid.of_decay [Fintype I] [Fintype J] (h : OrdOp b m T)
    (decay : Decay b T) :
    Paid b m T := by
  classical
  refine ⟨h, ?_⟩
  intro B A ab r
  refine decay.scrap ((OrdOp.proj B).comp (h.comp (.proj A))).byRows ?_ r
  intro k l nz
  simp only [mat_cut] at nz ⊢
  have e := nz.mono fun g => of_not_not fun he => g (ite_eq_right he)
  exact ⟨.of_ev_eq (e.mono fun g => congrArg _ (ite_eq_left g)),
    far_radial (ab k l (e.mono And.left) (e.mono And.right))⟩

private theorem shift_big {k : Hy (Λ n × J)} {i : Hy (Λ n × I)}
    (h : Ev (¬Radial k.1 i.1)) : mass i ≲[b] brk (freq (k.1 - i.1)) := by
  apply mass_le_of_twice
  simp only [mass, freq_sub]
  filter_upwards [h] with _ h
  by_contra e
  apply h
  constructor
  · have a := brk_add_le (freq k.1 - freq i.1) (freq i.1)
    rw [sub_add_cancel] at a
    linarith only [e, a, brk_pos (freq i.1)]
  · have a := brk_sub_le (freq k.1) (freq k.1 - freq i.1)
    rw [sub_sub_cancel] at a
    linarith only [e, a]

private theorem Decay.of_shift {δ : ℝ} (hδ : δ < 1)
    (decay : ∀ (k : Hy (Λ n × J)) (i : Hy (Λ n × I)) {d : ℝ}, 0 ≤ d →
      ‖mat T k i‖ * sob d (k.1-i.1) ≲[b] vsob (m+δ*d) i) :
    Decay b T := by
  intro k i far D r
  let d := max (max 0 D) ((m + D - r) / (1 - δ))
  have hd : 0 ≤ d := le_max_of_le_left (le_max_left ..)
  have hD : D ≤ d := le_max_of_le_left (le_max_right ..)
  have le : m + δ*d ≤ r + (d-D) := by
    have a : m + D - r ≤ d * (1 - δ) := (div_le_iff₀ (sub_pos.mpr hδ)).mp (le_max_right ..)
    linarith only [a]
  have big : vsob (d-D) i ≲[b] sob (d-D) (k.1-i.1) :=
    rpow_bound (shift_big far) (.of_forall (brk_nonneg _)) (sub_nonneg.mpr hD)
  refine .cancel_right (.trans (.mul .rfl big) ?_)
    (.of_forall ((vsob (d-D)).pos _).ne')
  simp only [mul_assoc, ← Wt.mul_apply, ← vsob_add, ← sob_add, add_sub_cancel]
  exact (decay k i hd).trans (.of_le (.of_forall ((vsob _).nonneg _))
    (.of_forall (vsob_mono le _)))

private theorem Paid.of_symbol [QTAPI] [Fintype I] [Fintype J] {ρ δ : ℝ} {a : Hy (MSym n I J)}
    (ha : Symb b ρ δ m a) (good : QTGood ρ δ) : Paid b m (qt 0 a) := by
  apply Paid.of_decay (QTAPI.qt_order ha good _)
  refine .of_shift (m := m) (good.lt.trans_le good.le) fun k i d hd => ?_
  refine .trans (.mul (.of_le (.of_forall (norm_nonneg _)) (.of_forall ?_)) .rfl)
    (QTAPI.xhat_decay ha good (k.1-i.1) (freq i.1) hd)
  intro
  rw [show mat (qt 0 a) k i = _ from mat_qt _ a k.1 k.2 i.1 i.2, qtCenter_zero]
  exact Matrix.norm_entry_le_entrywise_sup_norm _

private theorem Decay.of_std [QTAPI] [Fintype I] [Fintype J] (h : StdOp b m T) : Decay b T := by
  refine .of_shift (m := m) zero_lt_one fun k i d _ => ?_
  simpa only [zero_mul, add_zero] using h.mat_decay k i d

instance : Leak .std where
  decay h := .of_std h

theorem Paid.of_ink [QTAPI] {P : Rf.Paint} [P.Law] [Leak P] [Fintype I] [Fintype J]
    {F : Hy (FOp 3 I J)} (h : Rf.InkOp P b m F) : Paid b m F :=
  .of_decay h.ord (Leak.decay h)

private theorem Paid.of_std [QTAPI] [Fintype I] [Fintype J] (h : StdOp b m T) : Paid b m T :=
  .of_decay h.ord (.of_std h)

private theorem Paid.of_diag [Fintype I] {d : Hy (Arr (Λ n × I))} (h : OrdOp b m (diagOp d)) :
    Paid b m (diagOp d) := by
  refine .of_decay h fun k i far D r => ?_
  have ne : Ev (k ≠ i) := far.mono fun h e => h (e.symm ▸ radial_self _)
  exact .of_abs_le (ne.mono fun e => by rw [mat_diagOp, unit_of_ne e]; simp)

end

/-! ## Negligible errors

`Mute` operators are smoothing with tiny seminorms. A restriction smoothing
at subpower cost is mute when one side is at power-large frequencies.
-/

section
open scoped OpShortcut

variable [Freq] {n : ℕ} {I J K : Type}

/-- All-orders smoothing with tiny norms. -/
def Mute (T : Hy (FOp n I J)) : Prop :=
  ∀ s t : ℝ, RBd poly.Little (vsob t) (vsob s) T 1

variable {T : Hy (FOp n I J)} {U : Hy (FOp n J K)} {m : ℝ}

omit [Freq] in
private theorem of_little {x y : Hy ℝ} {a b : Budget} (h : x ≺₀[a] y) : x ≲[b] y := by
  rcases h with h|h
  · exact .trans (.of_ev_eq h) .zero
  · exact b.of_bound h.strict.bound

namespace Mute

private theorem bd (h : Mute T) (b : Budget) (s t : ℝ) : OBd b (vsob t) (vsob s) T 1 :=
  let ⟨c, hc, sm⟩ := h s t
  ⟨c, hc, of_little sm⟩

private theorem hush (h : Mute T) (b : Budget) : Hush b T :=
  fun _ => .of_bd fun _ => h.bd b _ _

theorem left (h : Mute T) (g : OrdOp poly m U) : Mute (U ∘ₗ T) := by
  intro s t
  simpa only [one_mul] using (g.bd s).comp_right (h (s+m) t)

private theorem right (h : Mute U) (g : OrdOp poly m T) : Mute (U ∘ₗ T) := by
  intro s t
  simpa only [one_mul] using (h s (t-m)).comp (g.bd_in t)

private theorem congr (h : Mute T) {S : Hy (FOp n I J)} (he : Ev (T = S)) : Mute S :=
  fun s t => (h s t).congr he

end Mute

/-- A set at frequencies ≥ |x| modulo subpowers, with |x| power-large. -/
structure Tall (A : Hy (Set (Λ n × I))) (x : Hy ℝ) : Prop where
  big : 1 ≺[subpow] x
  mass (i : Hy (Λ n × I)) : Ev (i ∈ A) → x ≲[subpow] Power.mass i

variable {A : Hy (Set (Λ n × I))} {B : Hy (Set (Λ n × J))} {x : Hy ℝ}

theorem Tall.gain (h : Tall A x) (s : ℝ) (k : ℕ) :
    OBd subpow (vsob (s+k)) (vsob s) (projOp A) (x ^ k)⁻¹ := by
  refine rBd_diagOp fun i => ?_
  by_cases hi : Ev (i ∈ A)
  · have hone : ‖A.indicator (fun _ => (1:ℂ)) i‖ ≲[subpow] 1 :=
      .of_ev_eq (hi.mono fun he => by rw [Set.indicator_of_mem he, norm_one])
    have b : x ^ k ≲[subpow] vsob k i := by
      change _ ≲[subpow] Power.mass i ^ (k:ℝ)
      simpa only [Real.rpow_natCast] using (h.mass i hi).pow k
    have nz := h.big.nz.mono (pow_ne_zero k)
    have one : 1 ≲[subpow] (x ^ k)⁻¹ * vsob k i :=
      .trans (.of_ev_eq (nz.mono fun he => (inv_mul_cancel₀ he).symm)) (.mul .rfl b)
    simp only [vsob_add, Wt.mul_apply]
    exact .trans (.mul .rfl (hone.trans one)) (.of_ev_eq (.of_forall (mul_left_comm ..)))
  exact .of_abs_le ((ev_not.mpr hi).mono fun he => by
    rw [Set.indicator_of_notMem he, norm_zero, mul_zero, abs_zero]
    exact abs_nonneg _)

private theorem by_decay (big : 1 ≺[subpow] x) {s t : ℝ}
    (h : ∀ k : ℕ, OBd subpow (vsob t) (vsob s) T (x ^ k)⁻¹) :
    RBd poly.Little (vsob t) (vsob s) T 1 := by
  refine RBd.iff.mpr ⟨(h 0).maps, .inr ?_⟩
  exact tiny_of_growth big .rfl fun k =>
    .trans (.mul .rfl (h k).norm)
      (.of_ev_eq (big.nz.mono fun e => mul_inv_cancel₀ (pow_ne_zero _ e)))

omit [Freq] in
private theorem Hush.bd {b : Budget} (h : Hush b T) (s t : ℝ) : OBd b (vsob t) (vsob s) T 1 :=
  (h (t-s)).bd_le (add_sub_cancel ..).le

private theorem Hush.in_tall (h : Hush subpow T) (g : Tall A x) : Mute (T ∘ₗ projOp A) := by
  intro s t
  refine by_decay g.big fun k => ?_
  simpa only [one_mul, sub_add_cancel] using (h.bd s (t-k)).comp (g.gain (t-k) k)

private theorem Hush.out_tall (h : Hush subpow T) (g : Tall B x) : Mute (projOp B ∘ₗ T) := by
  intro s t
  refine by_decay g.big fun k => ?_
  simpa only [mul_one] using (g.gain s k).comp (h.bd _ t)

theorem Paid.in_tall (h : Paid subpow m T) (ab : Apart B A) (g : Tall A x) :
    Mute (projOp B ∘ₗ T ∘ₗ projOp A) :=
  ((h.hush ab).in_tall g).congr (.of_forall (LinearMap.ext fun _ => by
    simp only [LinearMap.comp_apply, projOp_idem]))

theorem Paid.out_tall (h : Paid subpow m T) (ab : Apart B A) (g : Tall B x) :
    Mute (projOp B ∘ₗ T ∘ₗ projOp A) :=
  ((h.hush ab).out_tall g).congr (.of_forall (LinearMap.ext fun _ => by
    simp only [LinearMap.comp_apply, projOp_idem]))

end

/-!
## Scalar commutator algebra

`Prompt μ m T` denotes an order-`m` paid operator for which commuting
any standard scalar left quantization past `T` drops one order, at cost μ. The
scalar symbol can use an enlarged budget (e.g. logarithmic losses).

In particular multiplying by a spatial coefficient smooth at
frequency μ, gated on input at a higher frequency, is prompt.
-/

section
open scoped OpShortcut

variable {n : ℕ} {I J K : Type} {b : Budget} {m l : ℝ}

open Classical in
def shell (I : Type) (q : PS n → ℂ) : MSym n I I :=
  fun z => q z • 1

theorem shell_eq (I : Type) [DecidableEq I] (q : PS n → ℂ) :
    shell I q = fun z => q z • 1 := by
  unfold shell
  congr!

/-- Scalar left quantization. -/
def test (I : Type) [Fintype I] (q : PS n → ℂ) : FOp n I I :=
  qt 0 (shell I q)

variable [Fintype I] [Fintype J] [Fintype K]

/-- Commutator with the test, `[test, T]`. -/
def kick (q : PS n → ℂ) : FOp n I J →ₗ[ℂ] FOp n I J where
  toFun T := (test J q ∘ₗ T) - (T ∘ₗ test I q)
  map_add' _ _ := by rw [LinearMap.comp_add, LinearMap.add_comp, add_sub_add_comm]
  map_smul' _ _ := by rw [LinearMap.comp_smul, LinearMap.smul_comp, smul_sub]; rfl

/-- Price for operators whose scalar commutators drop order. Commute at
cost μ (assumed nonzero in applications). -/
structure Prompt (μ : Hy ℝ) (m : ℝ) (T : Hy (FOp n I J)) : Prop where
  paid : Paid sharp m T
  comm {b k} {q : Hy (PS n → ℂ)} (hb : sharp ≤ b) (hq : Symb b 1 0 k q) :
    OrdOp b (m+k-1) (μ⁻¹ • kick q T)

theorem kick_eq (q : PS n → ℂ) (T : FOp n I J) :
    kick q T = (test J q ∘ₗ T) - (T ∘ₗ test I q) := rfl

private theorem kick_comp (q : PS n → ℂ) (U : FOp n J K) (T : FOp n I J) :
    kick q (U ∘ₗ T) = (kick q U ∘ₗ T) + (U ∘ₗ kick q T) := by
  simp only [kick_eq, LinearMap.sub_comp, LinearMap.comp_sub, LinearMap.comp_assoc,
    sub_add_sub_cancel]

variable {q : Hy (PS n → ℂ)}

private theorem sym_shell (I : Type) [Fintype I] {ρ δ : ℝ} (hq : Symb b ρ δ m q) :
    Symb b ρ δ m (shell I q) := by
  classical
  simpa only [shell_eq, add_zero] using hq.smul (.const (1 : Matrix I I ℂ))

theorem lead_test (I : Type) [Fintype I] [DecidableEq I] (hq : Symb b 1 0 m q) :
    Leading b m (test I q) (fun z => q z • 1) := by
  simpa only [test, shell_eq] using Leading.qt_left (sym_shell I hq)

theorem paid_test [QTAPI] (I : Type) [Fintype I] (hq : Symb b 1 0 m q) :
    Paid b m (test I q) :=
  .of_symbol (sym_shell I hq) .standard

variable {μ : Hy ℝ} {T S : Hy (FOp n I J)} {U : Hy (FOp n J K)}

namespace Prompt

theorem congr (h : Prompt μ m T) (e : Ev (T = S)) : Prompt μ m S :=
  ⟨h.paid.congr e, fun hb hq => (h.comm hb hq).congr (e.mono fun he => by rw [he])⟩

theorem order (h : Prompt μ m T) (eq : m = l) : Prompt μ l T := eq ▸ h

theorem add (h : Prompt μ m T) (g : Prompt μ m S) : Prompt μ m (T + S) :=
  ⟨h.paid.add g.paid, fun hb hq => by
    simp only [map_add, smul_add]
    exact (h.comm hb hq).add (g.comm hb hq)⟩

theorem comp (h : Prompt μ m U) (g : Prompt μ l T) : Prompt μ (m+l) (U ∘ₗ T) := by
  refine ⟨h.paid.comp g.paid, ?_⟩
  intro b k q hb hq
  have h₁ := (h.comm hb hq).comp (g.paid.ord.mono_budget hb)
  have h₂ := (h.paid.ord.mono_budget hb).comp (g.comm hb hq)
  simp only [LinearMap.smul_comp] at h₁
  simp only [LinearMap.comp_smul] at h₂
  simp only [kick_comp, smul_add]
  exact .add (h₁.cong_order (by abel)) (h₂.cong_order (by abel))

variable [QTAPI]

private theorem of_lower (h : Paid sharp m T) (lo : OrdOp sharp (m-1) (μ⁻¹ • T)) :
    Prompt μ m T := by
  refine ⟨h, ?_⟩
  intro b k q hb hq
  simp only [← LinearMap.map_smul_of_tower]
  simp only [kick_eq]
  exact .sub (((paid_test _ hq).ord.comp (lo.mono_budget hb)).cong_order (by abel))
    (((lo.mono_budget hb).comp (paid_test _ hq).ord).cong_order (by abel))

theorem lower (h : Paid sharp (m-1) T) (cost : μ⁻¹ ≲[sharp] 1) : Prompt μ m T :=
  of_lower (h.mono (sub_le_self _ zero_le_one)) (h.ord.rsmul cost)

theorem of_std (h : StdOp sharp m T) (cost : μ⁻¹ ≲[sharp] 1) : Prompt μ m T := by
  refine ⟨.of_std h, ?_⟩
  intro b k q hb hq
  classical
  exact (((h.mono_budget hb).comm_scalar (lead_test I hq) (lead_test J hq)).ord.sub_symm).rsmul
    (cost.mono hb)

end Prompt

/-! ## Promptness from mildly exotic symbols

We need a sharp (one-order) product remainder for pairs of left symbols
of type `(1, δ)` if even the first spatial derivatives of the second symbol
are of its same order. We expand deeply and peel a derivative from each
non-principal term.
-/

variable {δ : ℝ}

private theorem mix_left_succ (j : ℕ) (a : MSym n J K) (c : MSym n I J) :
    mixTerm (.comp 0 0 0) (j+1) a c =
      ((j+1 : ℂ)⁻¹ * (1 / Complex.I)) •
        ∑ i, mixTerm (.comp 0 0 0) j (pξ i a) (px i c) := by
  funext z
  rw [Pi.smul_apply, Finset.sum_apply, mixTerm, mixIter_succ', mixD]
  rw [Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mixTerm, Nat.factorial_succ]
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Mix.comp, sub_zero, neg_zero,
    Complex.ofReal_zero, Complex.ofReal_one, zero_div, zero_smul, zero_add, add_zero,
    smul_smul, mul_inv]
  rw [mul_right_comm]

section
variable [QTAPI]

private theorem prod_rem {a : Hy (MSym n J K)} {c : Hy (MSym n I J)}
    (good : QTGood 1 δ) (ha : Symb b 1 δ m a) (hc : Symb b 1 δ l c)
    (der : ∀ i, Symb b 1 δ l (px i c)) :
    OrdOp b (m+l-1) ((qt 0 a ∘ₗ qt 0 c) - qt 0 (fun z => a z * c z)) := by
  obtain ⟨N, hN, le⟩ := good.exists_deep (m+l) (m+l-1) 1
  cases N with
  | zero => cases hN
  | succ N =>
    refine ((QTAPI.qt_comp ha hc good 0 0 0 _).mono_order le).sub_trans ?_
    simp only [Finset.sum_range_succ', mixTerm_zero, map_add, add_sub_cancel_right]
    refine QTAPI.qt_order (.sum fun j _ => ?_) good 0
    simp only [mix_left_succ]
    refine .const_smul (.sum fun i _ => ?_) _
    refine ((ha.pξ i).mixTerm (der i) _ j).mono_order ?_
    rw [sub_add_eq_add_sub]
    exact sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr good.lt.le))

private theorem kick_rem {a : Hy (MSym n I J)} (good : QTGood 1 δ)
    (ha : Symb b 1 δ m a) (der : ∀ i, Symb b 1 δ m (px i a))
    (hq : Symb b 1 0 l q) : OrdOp b (m+l-1) (kick q (qt 0 a)) := by
  classical
  have h₁ := prod_rem good ((sym_shell J hq).weaken le_rfl good.nonneg) ha der
  have h₂ := prod_rem good ha ((sym_shell I hq).weaken le_rfl good.nonneg) (fun i =>
    (((sym_shell I hq).px i).cong_order (add_zero l)).weaken le_rfl good.nonneg)
  simp only [kick_eq, test, shell_eq]
  simp only [shell_eq, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one] at h₁ h₂
  rw [add_comm l] at h₁
  exact h₁.sub_trans h₂.sub_symm

private theorem Prompt.of_exotic {a : Hy (MSym n I J)} (good : QTGood 1 δ)
    (cost : μ⁻¹ ≲[sharp] 1) (ha : Symb sharp 1 δ m a)
    (der : ∀ i, Symb sharp 1 δ m (px i (μ⁻¹ • a))) :
    Prompt μ m (qt 0 a) := by
  refine ⟨.of_symbol ha good, ?_⟩
  intro b k q hb hq
  simp only [← LinearMap.map_smul_of_tower]
  exact kick_rem good ((ha.const_smul_of_bound cost.abs).mono_budget hb)
    (fun i => (der i).mono_budget hb) hq

end

/-! ## Soft spatial coefficients -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Jets controlled at spatial scale `μ⁻¹` (derivatives cost μ). -/
structure Soft (b : Budget) (μ C : Hy ℝ) (f : Hy (V n → E)) : Prop where
  per : Ev (TPer f)
  zoom (x : Hy (V n)) : AllJetAt b C (fun y => f (x + μ⁻¹ • y)) 0

namespace Soft

variable {f : Hy (V n → E)} {C p : Hy ℝ}

theorem pd_zoom (f : V n → E) (x : V n) (r : ℝ) (i : Fin n) :
    pd i (fun y => f (x + r • y)) = fun y => r • pd i f (x + r • y) := by
  funext y
  rw [pd, fderiv_comp_smul (f := fun y => f (x+y)), fderiv_comp_add_left]
  rfl

private theorem deriv (h : Soft b μ C f) (i : Fin n) :
    Soft b μ C (fun x => μ⁻¹ • pd i f x) :=
  ⟨h.per.mono fun hf => (hf.pd i).const_smul _, fun x => by
    simpa only [pd_zoom] using (h.zoom x).pd i⟩

private theorem stretch (h : Soft b μ C f) (nz : Ev (μ ≠ 0)) (hp : μ * p ≲[b] 1) (x : Hy (V n)) :
    AllJetAt b C (fun y => f (x + p • y)) 0 := by
  have id : AllJetAt b 1 (fun y : V n => y) 0 := .id (.const _)
  have s := id.const_smul hp
  simp only [one_mul] at s
  refine (s.comp_left ((h.zoom x).congr_point (.of_forall (smul_zero _).symm))).congr ?_
  exact nz.mono fun nz => .of_forall fun _ => by simp only [smul_smul, inv_mul_cancel_left₀ nz]

end Soft

/-- Prices for two frequency scales μ and p with `μ ≲ p^δ`, `δ < 1`. -/
structure Rise (μ p : Hy ℝ) (δ : ℝ) : Prop where
  one : Ev (1 ≤ μ)
  pos : Ev (1 ≤ p)
  good : QTGood 1 δ
  less : μ ≲[sharp] p ^ δ

variable {p : Hy ℝ}

theorem Rise.nz (r : Rise μ p δ) : Ev (μ ≠ 0) :=
  r.one.mono fun h => (zero_lt_one.trans_le h).ne'

private theorem Rise.large (r : Rise μ p δ) : 1 ≲[sharp] p :=
  .of_le (.of_forall zero_le_one) r.pos

private theorem Rise.cost (r : Rise μ p δ) : μ⁻¹ ≲[sharp] 1 := by
  have h : 1 ≲[sharp] μ := .of_le (.of_forall zero_le_one) r.one
  simpa only [one_div] using h.div_one

private theorem Rise.shift (r : Rise μ p δ) {ξ : Hy (V n)} (h : Ev (p ≤ brk ξ)) :
    μ * brk ξ ^ (-δ) ≲[sharp] 1 := by
  have le : p ≲[sharp] brk ξ := .of_le (r.pos.mono fun h => zero_le_one.trans h) h
  have b := r.less.trans (rpow_bound le (.of_forall (brk_nonneg _)) r.good.nonneg)
  simpa only [Real.rpow_neg (brk_nonneg _), div_eq_mul_inv] using b.div_one

private def lifted (p : ℝ) (f : V n → E) (z : PS n) : E :=
  (1 - lpLowSym p z.2) • f z.1

private theorem Soft.lift {f : Hy (V n → E)} (h : Soft sharp μ 1 f) (r : Rise μ p δ) :
    Symb sharp 1 δ 0 (lifted p f) := by
  refine ⟨fun _ => h.per.mono fun hf ξ => hf.const_smul (1-lpLowSym p ξ), fun z _ j _ => ?_⟩
  simp only [Real.rpow_zero]
  by_cases le : Ev (p ≤ brk z.2)
  · have hi := ((SymOn.const 1).sub (symb_lpLow (n := n) r.large)).weaken le_rfl r.good.nonneg
    have hi := hi.allJet z
    simp only [Real.rpow_zero] at hi
    have id : AllJetAt sharp 1 (fun y : PS n => y) 0 := .id (.const _)
    have w := hi.smul (id.fst.comp_left (h.stretch r.nz (r.shift le) z.1))
    simp only [one_mul] at w
    exact w j
  refine JetAt.zero.congr ((ev_not.mpr le).mono fun he => ?_)
  have c : Continuous (fun y => brk (symZoom 1 δ z y).2) :=
    continuous_brk.comp (symZoom_cd (k := 0)).continuous.snd
  have lt := not_le.mp he
  refine (c.continuousAt.eventually (gt_mem_nhds (by simpa only [symZoom_zero] using lt))).mono
    fun y hy => ?_
  have e := lpLowSym_eq_one ((brk_pos _).trans lt) ((eucl_le_brk _).trans hy.le)
  simp only [lifted, e, sub_self, zero_smul]

private theorem px_eq_pd {a : PS n → E} (ha : Differentiable ℝ a) (i : Fin n) (x ξ : V n) :
    px i a (x, ξ) = pd i (fun y => a (y, ξ)) x := by
  have dp : DifferentiableAt ℝ (fun y => (y, ξ)) x :=
    differentiableAt_id.prodMk (differentiableAt_const _)
  rw [pd_fun_comp (ha _) dp,
    pd_prodMk differentiableAt_id (differentiableAt_const _),
    show pd i (fun y => y) x = _ from pd_id, pd_const]
  rfl

private theorem Soft.lift_px {f : Hy (V n → E)} (h : Soft sharp μ 1 f) (r : Rise μ p δ)
    (i : Fin n) : Symb sharp 1 δ 0 (px i (μ⁻¹ • lifted p f)) := by
  have cd := ((h.lift r).const_smul_of_bound (show ‖μ⁻¹‖ ≲[sharp] 1 from r.cost.abs)).cd
    (j := 1) le_top
  refine ((h.deriv i).lift r).congr (cd.mono fun g => ?_)
  funext ⟨x, ξ⟩
  dsimp only at g ⊢
  rw [px_eq_pd (g.differentiable (by simp))]
  simp only [Pi.smul_apply, lifted, pd_fun_const_smul]
  exact smul_comm ..

omit [Fintype J] in
private theorem qt_diag_right (a : MSym n I J) (d : V n → ℂ) :
    qt 0 a ∘ₗ diagOp (fun k => d (freq k.1)) = qt 0 (fun z => d z.2 • a z) := by
  classical
  rw [← qt_diag 0 d, qt_freq _ (fun ξ => d ξ • (1 : Matrix I I ℂ)),
    qt_zero_comp_mmulOp a (fun ξ => d ξ • 1)]
  simp only [Matrix.mul_smul, Matrix.mul_one]

omit [Fintype I] in
def high (p : ℝ) : FOp n I I :=
  1 - lpLow p

omit [Fintype I] in
private theorem high_diag (p : ℝ) :
    (high p : FOp n I I) = diagOp (fun k => ↑(1 - lpLowSym p (freq k.1))) := by
  refine LinearMap.ext fun x => funext fun k => ?_
  simp [high, lpLow_apply, diagOp_apply, sub_mul]

private theorem qt_lifted (p : ℝ) (f : V n → Matrix J I ℂ) :
    qt 0 (lifted p f) = vmulOp f ∘ₗ high p := by
  rw [← qt_position 0 f, high_diag,
    qt_diag_right _ (fun ξ => ↑(1-lpLowSym p ξ))]
  simp only [Complex.coe_smul]
  rfl

private theorem Soft.prompt [QTAPI] {f : Hy (V n → Matrix J I ℂ)}
    (h : Soft sharp μ 1 f) (r : Rise μ p δ) : Prompt μ 0 (vmulOp f ∘ₗ high p) :=
  (Prompt.of_exotic r.good r.cost (h.lift r) (h.lift_px r)).congr
    (.of_forall (qt_lifted _ _))

namespace Soft
variable {C D : Hy ℝ} {f : Hy (V n → E)}

theorem mono_budget (h : Soft b μ C f) {b' : Budget} (le : b ≤ b') : Soft b' μ C f :=
  ⟨h.per, fun x => (h.zoom x).mono_budget le⟩

private theorem mono (h : Soft b μ C f) (le : C ≲[b] D) : Soft b μ D f :=
  ⟨h.per, fun x => (h.zoom x).mono le⟩

private theorem scale (h : Soft b μ C f) (c : Hy ℝ) : Soft b μ (c*C) (c • f) :=
  ⟨h.per.mono fun hf => hf.const_smul _, fun x => (h.zoom x).const_smul .rfl⟩

theorem of_plain (hp : Ev (TPer f)) (h : ∀ x : Hy (V n), AllJetAt b C f x)
    (cost : μ⁻¹ ≲[b] 1) : Soft b μ C f := by
  refine ⟨hp, fun x => ?_⟩
  have id : AllJetAt b 1 (fun y : V n => y) 0 := .id (.const _)
  have s := id.const_smul cost
  simp only [one_mul] at s
  exact s.comp_left ((h _).comp_add_left x)

theorem plain (h : Soft b μ C f) (nz : Ev (μ ≠ 0)) (cost : μ ≲[b] 1) (x : Hy (V n)) :
    AllJetAt b C f x := by
  have s := h.stretch nz (p := 1) (by simpa only [mul_one]) x
  have s := (s.congr_point (.of_forall (neg_add_cancel x).symm)).comp_add_left _
  simpa only [one_smul, add_neg_cancel_left] using s

end Soft

/-! ## Inserting a soft multiplication -/

private def upper (p : ℝ) : Set (Λ n × I) := {i | p ≤ mass i}

omit [Fintype I] in
private theorem upper_high (p : ℝ) :
    projOp (upper p) ∘ₗ high p = (high p : FOp n I I) := by
  refine LinearMap.ext fun x => funext fun i => ?_
  rw [LinearMap.comp_apply]
  by_cases h : i ∈ upper p
  · exact projOp_mem _ h
  have le : mass i ≤ p := (not_le.mp h).le
  rw [projOp_notMem _ h, high_diag, diagOp_apply,
    lpLowSym_eq_one ((mass_pos _).trans_le le) ((eucl_le_brk _).trans le)]
  simp

omit [Fintype I] in
private theorem low_upper {p : ℝ} (hp : 1 ≤ p) :
    lpLow p ∘ₗ projOp (upper (3*p))ᶜ = (lpLow p : FOp n I I) := by
  refine LinearMap.ext fun x => funext fun i => ?_
  rw [LinearMap.comp_apply, lpLow_apply, lpLow_apply]
  by_cases h : lpLowSym p (freq i.1) = 0
  · simp [h]
  have hi : i ∈ (upper (3*p))ᶜ := by
    have lt := lpLowSym_support (zero_lt_one.trans_le hp) h
    change ¬ 3*p ≤ brk (freq i.1)
    linarith only [hp, lt, brk_le_one_add_eucl (freq i.1)]
  rw [projOp_mem _ hi]

variable {ν : Hy ℝ}

omit [Fintype I] [Fintype J] in
private theorem apart_upper (sep : p ≺[sharp] ν) (hν : Ev (0 ≤ ν)) :
    Apart ((upper (3*p))ᶜ : Hy (Set (Λ n × J))) (upper ν : Hy (Set (Λ n × I))) := by
  intro j i hj hi he
  have low : mass j ≲[sharp] p :=
    .trans (.of_le (.of_forall (mass_pos _).le)
      (hj.mono fun hj => (show mass j < 3*p from not_le.mp hj).le)) (.mul_left (.const _) .rfl)
  exact sep ((show ν ≲[sharp] mass i from .of_le hν hi).trans (he.2.trans low))

private theorem paid_upper (hv : Ev (0 ≤ ν)) (cheap : μ ≲[b] ν) (d : ℕ) :
    Paid b d (μ ^ d • (projOp (upper ν) : FOp n I I)) := by
  simp only [projOp, ← LinearMap.map_smul_of_tower]
  refine .of_diag (.diag fun i => ?_)
  by_cases hi : Ev (i ∈ upper ν)
  · have lo := cheap.trans (show ν ≲[b] mass i from .of_le hv hi)
    change _ ≲[b] mass i ^ (d:ℝ)
    simp only [Real.rpow_natCast]
    exact .trans (.of_ev_eq (hi.mono fun hi => by
      rw [Pi.smul_apply, Set.indicator_of_mem hi, norm_smul, norm_one, mul_one]; rfl))
        (lo.pow d).abs
  exact .of_abs_le ((ev_not.mpr hi).mono fun hi => by simp [hi])

private theorem std_high (h : 1 ≲[b] ν) : StdOp b 0 (high ν : Hy (FOp n I I)) :=
  .sub .id (.lpLow h)

variable [Freq]

/-- Scales usable for an insertion: μ low, ν high, room in between. -/
structure Launch (μ ν : Hy ℝ) : Prop where
  rate : μ ≲[poly] 1
  nonneg : Ev (0 ≤ ν)
  tall : 1 ≺[subpow] ν
  cheap : μ ≲[sharp] ν
  rise : ∃ (p : Hy ℝ) (δ : ℝ), Rise μ p δ ∧ p ≺[sharp] ν

namespace Launch

private theorem large (w : Launch μ ν) : 1 ≲[sharp] ν :=
  let ⟨_, _, r, sep⟩ := w.rise
  r.large.trans sep.bound

theorem cost (w : Launch μ ν) : μ⁻¹ ≲[sharp] 1 :=
  let ⟨_, _, r, _⟩ := w.rise
  r.cost

variable [QTAPI]

omit [Fintype J] in
/-- High-pass input pays for any powers of μ, charging operator order. -/
private theorem paid (w : Launch μ ν) (h : Paid sharp m T) (d : ℕ) :
    Paid sharp (m+d) (μ ^ d • (T ∘ₗ high ν)) := by
  have hi : Paid sharp 0 (high ν : Hy (FOp n I I)) := .of_std (std_high w.large)
  have z := h.comp ((paid_upper w.nonneg w.cheap d).comp hi)
  simpa only [LinearMap.smul_comp, upper_high, LinearMap.comp_smul, add_zero] using z

/-- In fact the compensated operator is prompt. In the lower-order case
`d>0` this does not even require promptness of the original `T`: charge one
less order and use the trivial commutator estimate. -/
private theorem prompt (w : Launch μ ν) (h : Paid sharp m T) (d : ℕ)
    (top : d = 0 → Prompt μ m T) : Prompt μ (m+d) (μ ^ d • (T ∘ₗ high ν)) := by
  cases d with
  | zero =>
    simp only [pow_zero, one_smul, Nat.cast_zero]
    exact (top rfl).comp (.of_std (std_high w.large) w.cost)
  | succ d =>
    refine .of_lower (w.paid h _) ?_
    rw [Nat.cast_succ, ← add_assoc, add_sub_cancel_right]
    obtain ⟨_, _, r, _⟩ := w.rise
    exact (w.paid h d).ord.congr (r.nz.mono fun nz => by
      rw [smul_smul, pow_succ', inv_mul_cancel_left₀ nz])

variable [Later]

private theorem mute (w : Launch μ ν) (h : Paid sharp m T)
    (r : Rise μ p δ) (sep : p ≺[sharp] ν) :
    Mute (lpLow p ∘ₗ T ∘ₗ high ν) := by
  have tall : Tall (upper ν : Hy (Set (Λ n × I))) ν :=
    ⟨w.tall, fun _ hi => .of_le w.nonneg hi⟩
  have mute := (h.mono_budget sharp_le).in_tall (apart_upper sep w.nonneg) tall
  have le := sharp_le.trans subpow_le_poly
  refine ((mute.left (StdOp.lpLow (r.large.mono le)).ord).right
    (std_high (w.large.mono le)).ord).congr (r.pos.mono fun hp => ?_)
  rw [← LinearMap.comp_assoc, low_upper hp]
  simp only [LinearMap.comp_assoc, upper_high]

/-- Insert low-rate multiplication after a high-pass input slot.
Split at intermediate frequency `p` between μ and ν. The low side
is mute by frequency separation. On the high side use the exotic
commutator bound, normalizing by μ powers moved to the right. -/
theorem insert (w : Launch μ ν) (h : Paid sharp m T) (d : ℕ)
    (top : d = 0 → Prompt μ m T) {f : Hy (V n → Matrix K J ℂ)}
    (hf : Soft sharp μ (μ ^ d) f) : Prompt μ (m+d) (vmulOp f ∘ₗ T ∘ₗ high ν) := by
  obtain ⟨p, δ, r, sep⟩ := w.rise
  have nz := r.nz.mono (pow_ne_zero d)
  have hp := (hf.mono_budget (sharp_le.trans subpow_le_poly)).mono
    (by simpa only [one_pow] using w.rate.pow d : μ^d ≲[poly] 1)
  have low := (w.mute h r sep).left (Leading.position hp.per (hp.plain r.nz w.rate)).ord
  have norm : Soft sharp μ 1 ((μ^d)⁻¹ • f) :=
    (hf.scale _).mono (.of_ev_eq (nz.mono inv_mul_cancel₀))
  have main := (norm.prompt r).comp (w.prompt h d top)
  rw [zero_add] at main
  refine (main.add (.lower ((low.hush sharp).paid _) w.cost)).congr (nz.mono fun ne => ?_)
  rw [LinearMap.comp_smul, LinearMap.map_smul_of_tower, LinearMap.smul_comp,
    LinearMap.smul_comp, smul_smul, mul_inv_cancel₀ ne, one_smul]
  simp only [LinearMap.comp_assoc, ← LinearMap.comp_add]
  rw [← LinearMap.add_comp, high, sub_add_cancel]
  rfl

end Launch
end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Power
