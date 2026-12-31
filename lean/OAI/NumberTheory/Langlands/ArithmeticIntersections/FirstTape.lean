module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.OrdFrame.Format
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.SimultaneousIndex
public import OAI.NumberTheory.Langlands.Operate
public import OAI.NumberTheory.Langlands.LabelKit.HasReps.FullPlan
public import OAI.NumberTheory.Langlands.ScaleBasic
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Prime.Basic

/-! Coherent radix factors on ordinary tapes. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.OrdFrame

open Filter Topology Mixed

def factor (i : Ix) (n : ℕ) : ℕ :=
  i.prod (fun p a => (p : ℕ) ^ ticks p a n)

lemma factor_pos (i : Ix) (n) : 0 < factor i n :=
  Finset.prod_pos (fun p _ => pow_pos p.prop.pos _)

lemma factor_zero (n) : factor 0 n = 1 := by simp [factor]

lemma factor_eq {i : Ix} (n) {s : Finset Nat.Primes} (h : i.support ⊆ s) :
    factor i n = ∏ p ∈ s, (p : ℕ)^ticks p (i p) n :=
  Finset.prod_subset h (fun p _ hp => by rw [Finsupp.notMem_support_iff.mp hp]; simp)

lemma factor_single (p : Nat.Primes) (a : ℝ) (n) :
    factor (Finsupp.single p a) n = (p : ℕ)^ticks p a n := by
  rw [factor_eq n Finsupp.support_single_subset]
  simp

variable {i j : Ix}

lemma factor_add (hi : 0 ≤ i) (hj : 0 ≤ j) :
    ∀ᶠ n in atTop, factor (i+j) n = factor i n * factor j n := by
  let s := i.support ∪ j.support
  have h : ∀ᶠ n in atTop, ∀ p ∈ s, ticks p (i p + j p) n = ticks p (i p) n + ticks p (j p) n :=
    (eventually_all_finset _).mpr fun p _ => ticks_add p (hi p) (hj p)
  filter_upwards [h] with n hn
  rw [factor_eq n Finsupp.support_add,
    factor_eq n (s := s) Finset.subset_union_left,
    factor_eq n (s := s) Finset.subset_union_right, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun p hp => by rw [Finsupp.add_apply, hn p hp, pow_add]

lemma factor_coprime (hd : Disjoint i.support j.support) (n) :
    Nat.Coprime (factor i n) (factor j n) := by
  refine Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun q hq => ?_
  exact ((Nat.coprime_primes p.prop q.prop).mpr
    (fun e => Finset.disjoint_left.mp hd hp ((Subtype.ext e).symm ▸ hq))).pow _ _

def widthOf (o : OrdFrame) (i : Ix) (hi : 0 ≤ i) : Width o where
  L n := ⟨factor i n, factor_pos i n⟩
  w := i.degree
  tends := by
    have h (p : Nat.Primes) :
        Tendsto (fun n => Real.log ((((p : ℕ) ^ ticks p (i p) n) : ℕ) : ℝ)
          / n.factorial) o.U.f (𝓝 (i p)) := by
      have h := (o.ppow p (i p)).tends
      rw [ppow_w p (hi p)] at h
      exact h
    apply (tendsto_finsetSum i.support (fun p _ => h p)).congr
    intro n
    change _ = Real.log (factor i n) / _
    rw [factor_eq n (Finset.Subset.refl _), Nat.cast_prod, Real.log_prod]
    · simp only [div_eq_mul_inv, Finset.sum_mul]
    · intro p _
      exact_mod_cast (pow_pos p.prop.pos _).ne'

def Width.mul {o : OrdFrame} (U V : Width o) : Width o where
  L n := U.L n * V.L n
  w := U.w + V.w
  tends := by
    apply (U.tends.add V.tends).congr
    intro n
    change _ = Real.log (((((U.L n):ℕ) * (V.L n:ℕ)) : ℕ) : ℝ) / _
    rw [Nat.cast_mul, Real.log_mul, add_div] <;> positivity

end OAI.NumberTheory.Langlands.ArithmeticIntersections.OrdFrame

/-!
## Dual ordinary tapes

Concrete rows with literal-map arrows (`arrow`) and radices (`rad`).
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.OrdFrame

variable (o : OrdFrame)

/-- Full rows presentation. -/
@[instance_reducible]
def plan : ALab.Plan o.kit := o.labScale.hasReps.plan o.labScale.nulls

lemma full_plan : o.plan.Full := o.labScale.hasReps.full_plan _

def wire (A) : o.plan.Wire A := o.full_plan.wire A

end OAI.NumberTheory.Langlands.ArithmeticIntersections.OrdFrame

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First
open OrdFrame NumberField Filter ALab

variable {o : OrdFrame}
  {K L M : Type} [Field K] [NumberField K]
  [Field L] [NumberField L] [Field M] [NumberField M]
  {m l k : o.Axes}

open Mixed
open scoped Ac

variable (K m)

def wire (U : o.Width) : o.plan.Wire (vecLab K m U) := o.wire _

/-- Dual tape. -/
abbrev tape (U : o.Width) := (wire K m U).row

variable {K m} (U V W : o.Width)

/-- Arrow attached to any literal operation, whether or not the widths fit.
The `Fits` condition is needed only to continue composing. -/
def arrow : Op K m L l →+ Mor (tape L l V) (tape K m U) :=
  ((wire K m U).dual (wire L l V)).comp (AddMonoidHom.mk' (step U V) (step_add U V))

lemma arrow_id :
    arrow (K := K) (m := m) U U (fun _ => .id _) = aid _ := by
  unfold arrow
  rw [AddMonoidHom.comp_apply, AddMonoidHom.mk'_apply, step_id]
  exact (wire K m U).dual_id

lemma arrow_dual (f : Op K m L l) :
    arrow U V f = (wire K m U).dual (wire L l V) (step U V f) := rfl

lemma arrow_comp (f : Op K m L l) (g : Op L l M k) (h : Fits f U.w V.w) :
    arrow V W g ≫ₐ arrow U V f = arrow U W (fun n => (g n).comp (f n)) := by
  rw [arrow_dual, arrow_dual, arrow_dual, ← Plan.Wire.dual_comp]
  exact ((wire K m U).dual_eq _).mpr (step_comp U V W f g h)

lemma arrow_congr {f g : Op K m L l} (h : ∀ᶠ n in o.U.f, f n = g n) :
    arrow U V f = arrow U V g := by rw [arrow_dual, arrow_dual, step_congr _ _ h]

variable (K m)

/-- Equal widths. -/
def swap (h : U.w = V.w) : IsoA (tape K m U) (tape K m V) where
  hom := arrow V U (fun _ => .id _)
  inv := arrow U V (fun _ => .id _)
  hom_inv := (arrow_comp _ _ _ _ _ (Fits.id h.le)).trans (arrow_id U)
  inv_hom := (arrow_comp _ _ _ _ _ (Fits.id h.ge)).trans (arrow_id V)

variable {K m}

/-- Multiply by a natural factor on sheets. -/
def scaleOp (c : ℕ → ℕ) : Op K m K m :=
  fun n => (c n) • AddMonoidHom.id _

omit [NumberField K] in
lemma scaleOp_apply (c : ℕ → ℕ) (n) (x : sheet K m n) :
    scaleOp c n x = (c n) • x := by simp [scaleOp]

lemma scale_fits {u v : ℝ} (h : u + U.w ≤ v) :
    Fits (K := K) (m := m) (scaleOp (fun n => U.L n)) u v := by
  rintro A x ⟨g, hg⟩
  rw [add_comm] at h
  refine Controlled.mono ⟨(Gauge.ofWidth U).mul g, ?_⟩ h
  filter_upwards [hg] with n hn a i
  rw [scaleOp_apply, Pi.smul_apply]
  change house (algebraMap (𝓞 K) K _) ≤ _
  rw [map_nsmul, nsmul_eq_mul, house_nat_mul]
  exact mul_le_mul_of_nonneg_left (hn a i) (by positivity)

variable (K m)

/-- Radix of multi-index `i`, from width `U` to width `V`. -/
def rad (i : Ix) : Mor (tape K m U) (tape K m V) :=
  arrow V U (scaleOp (factor i))

lemma factor_fits {u v : ℝ} {i : Ix} (hi : 0 ≤ i) (h : u + i.degree ≤ v) :
    Fits (K := K) (m := m) (scaleOp (factor i)) u v :=
  scale_fits (widthOf o i hi) h

lemma rad_zero :
    rad K m U V 0 = arrow V U (fun _ => .id _) := by
  apply arrow_congr
  refine Eventually.of_forall fun n => ?_
  simp [scaleOp, factor_zero]

lemma rad_id : rad K m U U 0 = aid _ := by rw [rad_zero, arrow_id]

lemma rad_comp {i j : Ix} (hi : 0 ≤ i) (hj : 0 ≤ j) (h : W.w + j.degree ≤ V.w) :
    rad K m U V i ≫ₐ rad K m V W j = rad K m U W (i+j) := by
  refine (arrow_comp _ _ _ _ _ (factor_fits K m hj h)).trans (arrow_congr _ _ ?_)
  filter_upwards [(factor_add hi hj).filter_mono o.free] with n hn
  apply AddMonoidHom.ext
  intro x
  rw [AddMonoidHom.comp_apply, scaleOp_apply, scaleOp_apply, scaleOp_apply, hn, mul_smul]

lemma rad_swap {U V U' V' : o.Width} (hu : U.w = U'.w) (hv : V.w = V'.w) {i : Ix}
    (hi : 0 ≤ i) (h : V.w + i.degree ≤ U.w) :
    rad K m U V i ≫ₐ (swap K m V V' hv).hom =
      (swap K m U U' hu).hom ≫ₐ rad K m U' V' i := by
  change _ ≫ₐ arrow _ _ _ = arrow _ _ _ ≫ₐ _
  rw [← rad_zero, ← rad_zero, rad_comp, rad_comp, add_zero, zero_add]
  · exact le_rfl
  · exact hi
  · rwa [← hu, ← hv]
  · exact hi
  · exact le_rfl
  · rw [map_zero, add_zero, hv]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First
