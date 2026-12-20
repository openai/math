module
public import OAI.NumberTheory.BSD.RADCOM.ST.ZFacts
public import Mathlib.Topology.Semicontinuity.Basic

@[expose] public section
open Set Function MeasureTheory Filter

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM

structure Profile (G : QGroup) where
  toFun : Z G → ℝ
  nonneg : ∀ z, 0 ≤ toFun z
  measurable : Measurable toFun
  bddAbove : BddAbove (Set.range toFun)
  hasCompactSupport : HasCompactSupport toFun

namespace Profile

variable {G : QGroup} (P Q : Profile G)

instance : CoeFun (Profile G) (fun _ => Z G → ℝ) where
  coe := toFun

@[ext]
theorem ext {P Q : Profile G} (h : ∀ z, P z = Q z) : P = Q := by
  cases P; cases Q
  congr
  exact funext h

theorem coe_injective : Injective (toFun (G := G)) :=
  fun _ _ h => ext (congrFun h)

@[simp] theorem coe_mk (f : Z G → ℝ) (hf hg hh hi) :
    ((⟨f, hf, hg, hh, hi⟩ : Profile G) : Z G → ℝ) = f := rfl

initialize_simps_projections Profile (toFun → apply)

attribute [fun_prop] Profile.measurable

/-! ### Height and support -/

def support : Set (Z G) := Function.support P

@[simp] theorem mem_support {z : Z G} : z ∈ P.support ↔ 0 < P z :=
  (P.nonneg z).lt_iff_ne'.symm

theorem isCompact_closure_support : IsCompact (closure P.support) :=
  P.hasCompactSupport

def height : ℝ := ⨆ z, P z

theorem le_height (z : Z G) : P z ≤ P.height := le_ciSup P.bddAbove _

theorem height_nonneg : 0 ≤ P.height := (P.nonneg 1).trans (P.le_height 1)

/-- Thinness at a point: closed inequalities, using one bound for height & support radius. -/
structure ThinAt (z : Z G) (h : ℝ) : Prop where
  le : ∀ x, P x ≤ h
  dist_le : ∀ {x}, 0 < P x → dist x z ≤ h

def Lsc : Prop := LowerSemicontinuous P

/-- Strict hypograph (nonnegative heights only). -/
def hypo : Set (Z G × ℝ) := {x | 0 ≤ x.2 ∧ x.2 < P x.1}

@[simp] theorem mem_hypo {x : Z G × ℝ} :
    x ∈ P.hypo ↔ 0 ≤ x.2 ∧ x.2 < P x.1 := Iff.rfl

def CompactlyBelow : Prop := closure P.hypo ⊆ Q.hypo

scoped infix:50 " ≪ₚ " => CompactlyBelow

def Rect (F H : Profile G) : Prop :=
  ∀ ⦃x y⦄, 0 < F x → 0 < H y →
    x.R * F x + y.R * H y ≤ y.R * P (y * x⁻¹)

/-! ### Algebra -/

/-- Auxiliary bound constructor. -/
theorem bddAbove_of_le {f : Z G → ℝ} (b : ℝ) (hf : ∀ z, f z ≤ b) :
    BddAbove (range f) :=
  ⟨b, by rintro _ ⟨z, rfl⟩; exact hf z⟩

instance : Zero (Profile G) := ⟨⟨0, fun _ => le_rfl, measurable_const,
  bddAbove_of_le 0 (fun _ => le_rfl), HasCompactSupport.zero⟩⟩

instance : Inhabited (Profile G) := ⟨0⟩

@[simp] theorem zero_apply (z : Z G) : (0 : Profile G) z = 0 := rfl

instance : Add (Profile G) where
  add P Q :=
    { toFun := fun z => P z + Q z
      nonneg := fun z => add_nonneg (P.nonneg z) (Q.nonneg z)
      measurable := P.measurable.add Q.measurable
      bddAbove := bddAbove_of_le _ (fun z => add_le_add (P.le_height z) (Q.le_height z))
      hasCompactSupport := P.hasCompactSupport.add Q.hasCompactSupport }

@[simp] theorem add_apply (z : Z G) : (P + Q) z = P z + Q z := rfl

instance : AddCommMonoid (Profile G) where
  add_assoc _ _ _ := ext fun _ => add_assoc _ _ _
  add_comm _ _ := ext fun _ => add_comm _ _
  add_zero _ := ext fun _ => add_zero _
  zero_add _ := ext fun _ => zero_add _
  nsmul := nsmulRec

@[simp] theorem nsmul_apply (n : ℕ) (z : Z G) : (n • P) z = n • P z := by
  induction n with
  | zero => rw [zero_smul, zero_smul]; rfl
  | succ n ih => rw [succ_nsmul, succ_nsmul, add_apply, ih]

/-- Builder for profiles dominated by a profile. -/
def mkBelow (f : Z G → ℝ) (hf : ∀ z, 0 ≤ f z) (hg : ∀ z, f z ≤ P z)
    (hm : Measurable f) : Profile G where
  toFun := f
  nonneg := hf
  measurable := hm
  bddAbove := bddAbove_of_le P.height (fun z => (hg z).trans (P.le_height z))
  hasCompactSupport :=
    P.hasCompactSupport.mono (fun z hz => ((lt_of_le_of_ne (hf z) (Ne.symm hz)).trans_le (hg z)).ne')

instance : Max (Profile G) where
  max P Q :=
    (P + Q).mkBelow (fun z => P z ⊔ Q z)
      (fun z => (P.nonneg z).trans le_sup_left)
      (fun z => sup_le (le_add_of_nonneg_right (Q.nonneg z))
                        (le_add_of_nonneg_left (P.nonneg z)))
      (P.measurable.sup Q.measurable)

instance : Min (Profile G) where
  min P Q :=
    P.mkBelow (fun z => P z ⊓ Q z)
      (fun z => le_inf (P.nonneg z) (Q.nonneg z))
      (fun _ => inf_le_left)
      (P.measurable.inf Q.measurable)

instance : LE (Profile G) := ⟨fun P Q => P.toFun ≤ Q.toFun⟩
instance : LT (Profile G) := ⟨fun P Q => P.toFun < Q.toFun⟩

instance : DistribLattice (Profile G) :=
  coe_injective.distribLattice toFun Iff.rfl Iff.rfl (fun _ _ => rfl) (fun _ _ => rfl)

theorem le_def : P ≤ Q ↔ ∀ z, P z ≤ Q z := Iff.rfl

@[simp] theorem sup_apply (z : Z G) : (P ⊔ Q) z = P z ⊔ Q z := rfl
@[simp] theorem inf_apply (z : Z G) : (P ⊓ Q) z = P z ⊓ Q z := rfl

instance : OrderBot (Profile G) where
  bot := 0
  bot_le Q := Q.nonneg

instance : IsOrderedCancelAddMonoid (Profile G) :=
  Function.Injective.isOrderedCancelAddMonoid toFun (fun _ _ => rfl) Iff.rfl

instance : Sub (Profile G) where
  sub P Q :=
    P.mkBelow (fun z => max (P z - Q z) 0)
      (fun _ => le_max_right ..)
      (fun z => max_le (sub_le_self _ (Q.nonneg z)) (P.nonneg z))
      ((P.measurable.sub Q.measurable).sup measurable_const)

-- Not simp: often prefer `sub_apply_of_le`.
theorem sub_apply (z : Z G) : (P - Q) z = max (P z - Q z) 0 := rfl

theorem sub_apply_of_le {P Q : Profile G} (h : Q ≤ P) (z : Z G) :
    (P - Q) z = P z - Q z :=
  max_eq_left (sub_nonneg.mpr (h z))

instance : OrderedSub (Profile G) where
  tsub_le_iff_right X Y W := by
    simp only [le_def, sub_apply, add_apply, max_le_iff, W.nonneg, and_true, sub_le_iff_le_add]

instance : CanonicallyOrderedAdd (Profile G) where
  exists_add_of_le {A B} h := ⟨B - A, ext fun z => by
    rw [add_apply, sub_apply_of_le h, add_sub_cancel]⟩
  le_add_self A B z := le_add_of_nonneg_left (B.nonneg z)
  le_self_add A B z := le_add_of_nonneg_right (B.nonneg z)

/-! ### Operations -/

/-- Multiply by a continuous nonnegative weight. -/
def weight (w : Z G → ℝ) (hw : Continuous w) (h0 : ∀ z, 0 ≤ w z) : Profile G where
  toFun z := w z * P z
  nonneg z := mul_nonneg (h0 z) (P.nonneg z)
  measurable := hw.measurable.mul P.measurable
  bddAbove := by
    obtain ⟨c, hc⟩ := P.isCompact_closure_support.bddAbove_image hw.continuousOn
    refine bddAbove_of_le (max c 0 * P.height) (fun z => ?_)
    by_cases hz : P z = 0
    · rw [hz, mul_zero]
      exact mul_nonneg (le_max_right ..) P.height_nonneg
    · have hz' : w z ≤ c := hc ⟨z, subset_closure hz, rfl⟩
      exact mul_le_mul (hz'.trans (le_max_left ..)) (P.le_height z) (P.nonneg z) (le_max_right ..)
  hasCompactSupport := P.hasCompactSupport.mul_left (f := w)

/-- Thickness scaling by `max 0 c`. -/
def scale (c : ℝ) : Profile G :=
  P.weight (fun _ => max 0 c) continuous_const (fun _ => le_max_left ..)

theorem scale_apply (c : ℝ) (z : Z G) : P.scale c z = max 0 c * P z := rfl

theorem scale_apply_of_nonneg {c : ℝ} (hc : 0 ≤ c) (z : Z G) : P.scale c z = c * P z := by
  rw [scale_apply, max_eq_right hc]

def pull (e : Z G ≃ₜ Z G) : Profile G where
  toFun z := P (e z)
  nonneg _ := P.nonneg _
  measurable := P.measurable.comp e.continuous.measurable
  bddAbove := bddAbove_of_le P.height (fun _ => P.le_height _)
  hasCompactSupport := P.hasCompactSupport.comp_homeomorph e

/-- Right translate `P_y`. -/
def rt (y : Z G) : Profile G := P.pull (Homeomorph.mulRight y⁻¹)

@[simp] theorem rt_apply (y z : Z G) : P.rt y z = P (z * y⁻¹) := rfl

/-- Left translate (no thickness scaling). -/
def ltv (y : Z G) : Profile G := P.pull (Homeomorph.mulLeft y⁻¹)

@[simp] theorem ltv_apply (y z : Z G) : P.ltv y z = P (y⁻¹ * z) := rfl

/-- Reversal `\check P`. -/
def rev : Profile G :=
  (P.weight Z.R Z.continuous_R (fun z => z.R_pos.le)).pull (Homeomorph.inv _)

theorem rev_apply (z : Z G) : P.rev z = z⁻¹.R * P z⁻¹ := rfl

@[simp] theorem rev_rev : P.rev.rev = P := by
  ext z
  rw [rev_apply, rev_apply, inv_inv, Z.R_inv, inv_mul_cancel_left₀ z.R_pos.ne']

@[simp] theorem rev_add : (P + Q).rev = P.rev + Q.rev :=
  ext fun _ => mul_add _ _ _

instance : StarAddMonoid (Profile G) where
  star := rev
  star_involutive := rev_rev
  star_add := rev_add

@[simp low] theorem star_eq_rev : star P = P.rev := rfl
@[simp] theorem rev_zero : (0 : Profile G).rev = 0 := star_zero _

@[simp] theorem rev_nsmul (n : ℕ) : (n • P).rev = n • P.rev := star_nsmul _ _

open Classical in
/-- Restrict to a measurable piece. Reduced to zero if not measurable. -/
def piece (S : Set (Z G)) : Profile G :=
  if h : MeasurableSet S then
    P.mkBelow (S.indicator P)
      (fun _ => indicator_nonneg (fun z _ => P.nonneg z) _)
      (indicator_le_self' (fun z _ => P.nonneg z))
      (P.measurable.indicator h)
  else 0

theorem piece_apply {S : Set (Z G)} (h : MeasurableSet S) (z : Z G) :
    P.piece S z = S.indicator P z := by rw [piece, dite_eq_left h]; rfl

open Classical in
/-- Height `max 0 b` on `S`, zero elsewhere.
Reduced to zero if `S` is not bounded and measurable. -/
def step (S : Set (Z G)) (b : ℝ) : Profile G :=
  if h : MeasurableSet S ∧ Bornology.IsBounded S then
    { toFun := S.indicator (fun _ => max 0 b)
      nonneg := indicator_nonneg (fun _ _ => le_max_left ..)
      measurable := measurable_const.indicator h.1
      bddAbove := bddAbove_of_le (max 0 b) (indicator_le_self' (fun _ _ => le_max_left ..))
      hasCompactSupport :=
        .of_support_subset_isCompact h.2.isCompact_closure
          (support_indicator_subset.trans subset_closure) }
  else 0

theorem step_apply {S : Set (Z G)} (hm : MeasurableSet S) (hs : Bornology.IsBounded S)
    (b : ℝ) (z : Z G) :
    step S b z = S.indicator (fun _ => max 0 b) z := by
  rw [step, dite_eq_left (And.intro hm hs)]

theorem step_apply_of_nonneg {S : Set (Z G)} (hm : MeasurableSet S)
    (hs : Bornology.IsBounded S) {b : ℝ} (hb : 0 ≤ b) (z : Z G) :
    step S b z = S.indicator (fun _ => b) z := by rw [step_apply hm hs, max_eq_right hb]

/-! ### Integrals -/

theorem integrable' (μ : Measure (Z G)) [IsFiniteMeasureOnCompacts μ] :
    Integrable P μ := by
  refine (integrableOn_iff_integrable_of_support_subset subset_closure).mp ?_
  refine IntegrableOn.of_bound P.isCompact_closure_support.measure_lt_top
    P.measurable.aestronglyMeasurable P.height <| Eventually.of_forall (fun z => ?_)
  rw [Real.norm_of_nonneg (P.nonneg z)]
  exact P.le_height z

theorem integrable : Integrable P (kappa G) := P.integrable' _

theorem integrable_R : Integrable (fun z => z.R * P z) (kappa G) :=
  (P.weight Z.R Z.continuous_R (fun z => z.R_pos.le)).integrable

def mass : ℝ := ∫ z, P z ∂kappa G

def comass : ℝ := ∫ z, z.R * P z ∂kappa G

def toL1 : Lp ℝ 1 (kappa G) := P.integrable.toL1 P

theorem coeFn_toL1 : P.toL1 =ᵐ[kappa G] P := P.integrable.coeFn_toL1

instance : PseudoMetricSpace (Profile G) := PseudoMetricSpace.induced toL1 inferInstance

theorem dist_eq : dist P Q = ∫ z, |P z - Q z| ∂kappa G := by
  change dist P.toL1 Q.toL1 = _
  rw [L1.dist_eq_integral_dist]
  apply integral_congr_ae
  filter_upwards [P.coeFn_toL1, Q.coeFn_toL1] with z hz hz'
  exact (congrArg₂ dist hz hz').trans (Real.dist_eq ..)

end Profile

end OAI.NumberTheory.BSD.RADCOM
