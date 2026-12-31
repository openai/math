module

public import OAI.NumberTheory.Langlands.TimeGroup.Measure
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Age profiles

Signed test class for endgame spectral analysis (P9 `sw:S1`, modified).
We take pointwise functions, not a.e. classes. Our regularity condition:
BV-like in every one-parameter direction, in terms of L¹ translation moduli.
This is simpler than piecewise Hölder and useful for the strip bound.
Use a fixed exponential decay envelope.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.Langlands

open MeasureTheory Filter Set Multiplicative
open scoped Topology

namespace OAI.Analysis.Langlands.Age

open MeasureTheory.Langlands
open TimeGroup

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

section
omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

/-- Pitch exponential. -/
def u (z : TimeGroup G) : ℝ := Real.exp z.1.toAdd
/-- Square root. -/
def rt (z : TimeGroup G) : ℝ := Real.exp (z.1.toAdd / 2)

theorem u_pos (z : TimeGroup G) : 0 < u z := Real.exp_pos _
theorem rt_pos (z : TimeGroup G) : 0 < rt z := Real.exp_pos _
theorem rt_mul_rt (z : TimeGroup G) : rt z * rt z = u z := by
  rw [rt, u, ← Real.exp_add, add_halves]
end

section
omit [Group G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

@[fun_prop] theorem continuous_u : Continuous (u (G := G)) := by unfold u; fun_prop
@[fun_prop] theorem continuous_rt : Continuous (rt (G := G)) := by unfold rt; fun_prop
end

section
omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G]

@[simp] theorem u_one : u (1 : TimeGroup G) = 1 := Real.exp_zero
@[simp] theorem u_mul (x y : TimeGroup G) : u (x * y) = u x * u y := Real.exp_add _ _
@[simp] theorem u_inv (z : TimeGroup G) : u z⁻¹ = (u z)⁻¹ := Real.exp_neg _
@[simp] theorem rt_one : rt (1 : TimeGroup G) = 1 := by simp [rt]
@[simp] theorem rt_mul (x y : TimeGroup G) : rt (x * y) = rt x * rt y := by
  simp [rt, add_div, Real.exp_add]
@[simp] theorem rt_inv (z : TimeGroup G) : rt z⁻¹ = (rt z)⁻¹ := by
  simp [rt, neg_div, Real.exp_neg]
end

/-- One-parameter subgroup in the time group. -/
abbrev Path (G : Type) [Group G] [TopologicalSpace G] :=
  Multiplicative ℝ →ₜ* TimeGroup G

/-- Displacement by conjugate, on either side. (`false`: left.) -/
def shift (P : Path G) (t : ℝ) (a : TimeGroup G) (side : Bool)
    (z : TimeGroup G) : TimeGroup G :=
  let h := a * P (ofAdd t) * a⁻¹
  if side then z * h else h * z

variable {E : Type*}

/-- L¹ translation bound along P and conjugates, both sides. -/
def Modulus [NormedAddCommGroup E] (F : TimeGroup G → E) (P : Path G) (B : ℝ) : Prop :=
  ∀ t a side, |t| ≤ 1 →
    ∫ z, ‖F (shift P t a side z) - F z‖ ∂kappa G ≤ B * |t|

/-- Our regularity condition on signals. -/
structure Regular (F : TimeGroup G → ℝ) : Prop where
  measurable : Measurable F
  ae_cont : ∀ᵐ z ∂kappa G, ContinuousAt F z
  bound : ∃ C, 0 ≤ C ∧ ∀ z, |F z| ≤ C * Real.exp (-|z.1.toAdd|)
  modulus : ∀ P, ∃ B, 0 ≤ B ∧ Modulus F P B

theorem pitch_preserving :
    MeasurePreserving (fun z => z.1.toAdd) (kappa G) volume :=
  preserving_toAdd.comp (measurePreserving_fst (ν := haarProb G))

theorem integrable_exp {c : ℝ} (hc : 0 < c) :
    Integrable (fun z => Real.exp (-c * |z.1.toAdd|)) (kappa G) := by
  have : Integrable (fun x : ℝ => Real.exp (-c * |x|)) := by
    rw [← integrableOn_univ, ← (show Iic (0 : ℝ) ∪ Ioi 0 = univ from Iic_union_Ioi)]
    refine IntegrableOn.union
      ((integrableOn_exp_mul_Iic hc 0).congr_fun ?_ measurableSet_Iic)
      ((integrableOn_exp_mul_Ioi (neg_neg_of_pos hc) 0).congr_fun ?_ measurableSet_Ioi)
    · intro x hx
      simp only [abs_of_nonpos (show x ≤ 0 from hx), neg_mul_neg]
    · intro x hx
      simp only [abs_of_pos (show 0 < x from hx)]
  exact (pitch_preserving (G := G)).integrable_comp_of_integrable this

variable {F H : TimeGroup G → ℝ}

theorem Regular.integrable (h : Regular F) : Integrable F (kappa G) := by
  obtain ⟨C, -, hC⟩ := h.bound
  refine ((integrable_exp one_pos).const_mul C).mono'
    h.measurable.aestronglyMeasurable ?_
  simpa only [neg_one_mul, Real.norm_eq_abs] using ae_of_all (kappa G) hC

theorem shift_preserving (P : Path G) (t : ℝ) (a : TimeGroup G) (side : Bool) :
    MeasurePreserving (shift P t a side) (kappa G) (kappa G) := by
  cases side
  · exact measurePreserving_mul_left _ _
  · exact measurePreserving_mul_right _ _


section

variable [NormedAddCommGroup E]
variable {F H : TimeGroup G → E} {P : Path G} {B C : ℝ}

theorem int_delta (hf : Integrable F (kappa G))
    (P : Path G) (t : ℝ) (a : TimeGroup G) (s : Bool) :
    Integrable (fun z => ‖F (shift P t a s z) - F z‖) (kappa G) :=
  (((shift_preserving P t a s).integrable_comp_of_integrable hf).sub hf).norm

theorem Modulus.mono (hf : Modulus F P B) (h : B ≤ C) : Modulus F P C :=
  fun t a s ht => (hf t a s ht).trans (mul_le_mul_of_nonneg_right h (abs_nonneg t))

theorem Modulus.zero : Modulus (0 : TimeGroup G → E) P 0 := by
  intro t a s _
  simp

theorem Modulus.add (hf : Modulus F P B) (hg : Modulus H P C)
    (if_ : Integrable F (kappa G)) (ig : Integrable H (kappa G)) :
    Modulus (F + H) P (B + C) := by
  intro t a s ht
  rw [add_mul]
  refine le_trans ?_ (add_le_add (hf t a s ht) (hg t a s ht))
  rw [← integral_add (int_delta if_ ..) (int_delta ig ..)]
  refine integral_mono (int_delta (if_.add ig) ..)
    ((int_delta if_ ..).add (int_delta ig ..)) ?_
  intro z
  dsimp
  rw [add_sub_add_comm]
  exact norm_add_le _ _

theorem Modulus.of_le {E' : Type*} [NormedAddCommGroup E'] {H : TimeGroup G → E'}
    (hf : Modulus F P B) (if_ : Integrable F (kappa G)) (hC : 0 ≤ C)
    (h : ∀ x y, ‖H x - H y‖ ≤ C * ‖F x - F y‖) :
    Modulus H P (C * B) := by
  intro t a s ht
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hf t a s ht) hC)
  rw [← integral_const_mul]
  exact integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
    ((int_delta if_ ..).const_mul C) (ae_of_all _ fun _ => h _ _)

theorem Modulus.smul [NormedSpace ℝ E] (hf : Modulus F P B)
    (if_ : Integrable F (kappa G)) (c : ℝ) :
    Modulus (c • F) P (|c| * B) :=
  hf.of_le if_ (abs_nonneg _) fun x y => by simp [← smul_sub, norm_smul]

end

namespace Regular

theorem zero : Regular (0 : TimeGroup G → ℝ) where
  measurable := measurable_const
  ae_cont := ae_of_all _ fun _ => continuousAt_const
  bound := ⟨0, le_rfl, by simp⟩
  modulus _ := ⟨0, le_rfl, Modulus.zero⟩

theorem add (hf : Regular F) (hg : Regular H) : Regular (F + H) where
  measurable := hf.measurable.add hg.measurable
  ae_cont := (hf.ae_cont.and hg.ae_cont).mono fun _ h => h.1.add h.2
  bound := by
    obtain ⟨C, hC, h⟩ := hf.bound
    obtain ⟨D, hD, h'⟩ := hg.bound
    refine ⟨C + D, add_nonneg hC hD, fun z => ?_⟩
    rw [add_mul]
    exact (abs_add_le ..).trans (add_le_add (h z) (h' z))
  modulus P := by
    obtain ⟨C, hC, h⟩ := hf.modulus P
    obtain ⟨D, hD, h'⟩ := hg.modulus P
    exact ⟨_, add_nonneg hC hD, h.add h' hf.integrable hg.integrable⟩

theorem comp {φ : ℝ → ℝ} {c : NNReal} (hφ : LipschitzWith c φ) (h0 : φ 0 = 0)
    (hf : Regular F) : Regular (φ ∘ F) where
  measurable := hφ.continuous.measurable.comp hf.measurable
  ae_cont := hf.ae_cont.mono fun _ h => hφ.continuous.continuousAt.comp h
  bound := by
    obtain ⟨C, hC, h⟩ := hf.bound
    refine ⟨_, mul_nonneg c.coe_nonneg hC, fun z => ?_⟩
    rw [mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (h z) c.coe_nonneg)
    simpa [Real.dist_eq, h0] using hφ.dist_le_mul (F z) 0
  modulus P := by
    obtain ⟨C, hC, h⟩ := hf.modulus P
    exact ⟨_, mul_nonneg c.coe_nonneg hC, h.of_le hf.integrable c.coe_nonneg fun x y =>
      by simpa only [dist_eq_norm, Function.comp_apply] using hφ.dist_le_mul (F x) (F y)⟩

theorem smul (c : ℝ) (hf : Regular F) : Regular (c • F) :=
  hf.comp (φ := (c * ·)) (lipschitzWith_smul c) (mul_zero _)

theorem neg (hf : Regular F) : Regular (-F) := by simpa using hf.smul (-1)

theorem sub (hf : Regular F) (hg : Regular H) : Regular (F - H) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

theorem pos (hf : Regular F) : Regular (F ⊔ 0) :=
  hf.comp (φ := fun x => max x 0) (LipschitzWith.id.max (LipschitzWith.const _)) (max_self _)

theorem sup (hf : Regular F) (hg : Regular H) : Regular (F ⊔ H) := by
  rw [← show ((F - H) ⊔ 0) + H = F ⊔ H by rw [sup_add, sub_add_cancel, zero_add]]
  exact (hf.sub hg).pos.add hg

theorem inf (hf : Regular F) (hg : Regular H) : Regular (F ⊓ H) := by
  rw [← neg_neg (F ⊓ H), neg_inf]
  exact (hf.neg.sup hg.neg).neg

end Regular



section
omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

def signal : (TimeGroup G → ℝ) →ₗ[ℝ] TimeGroup G → ℝ where
  toFun f z := rt z * f z
  map_add' _ _ := funext fun _ => mul_add _ _ _
  map_smul' _ _ := funext fun _ => mul_left_comm _ _ _

theorem signal_sup (f g : TimeGroup G → ℝ) :
    signal (f ⊔ g) = signal f ⊔ signal g :=
  funext fun z => mul_max_of_nonneg _ _ (rt_pos z).le

theorem signal_inf (f g : TimeGroup G → ℝ) :
    signal (f ⊓ g) = signal f ⊓ signal g :=
  funext fun z => mul_min_of_nonneg _ _ (rt_pos z).le

end

variable (G) in
def submodule : Submodule ℝ (TimeGroup G → ℝ) where
  carrier := { f | Regular (signal f) }
  zero_mem' := show Regular _ by rw [map_zero]; exact Regular.zero
  add_mem' hf hg := show Regular _ by rw [map_add]; exact Regular.add hf hg
  smul_mem' c f hf := show Regular _ by rw [map_smul]; exact Regular.smul c hf

end OAI.Analysis.Langlands.Age

namespace OAI.Analysis.Langlands

variable (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- Signed age profile. -/
def Age : Type := Age.submodule G
  deriving AddCommGroup, Module ℝ, PartialOrder


namespace Age
variable {G}
open TimeGroup

instance : FunLike (Age G) (TimeGroup G) ℝ where
  coe := Subtype.val
  coe_injective := Subtype.val_injective

@[ext] theorem ext {f g : Age G} (h : ∀ z, f z = g z) : f = g := DFunLike.ext _ _ h

/-- The corresponding signal. -/
def sig (f : Age G) : TimeGroup G → ℝ := signal f

theorem sig_apply (f : Age G) (z : TimeGroup G) : f.sig z = rt z * f z := rfl

theorem regular (f : Age G) : Regular f.sig := f.2

def mk (f : TimeGroup G → ℝ) (h : Regular (signal f)) : Age G := ⟨f, h⟩

@[simp] theorem coe_mk (f : TimeGroup G → ℝ) (h) : (mk f h : _ → _) = f := rfl

instance : Max (Age G) :=
  ⟨fun f g => mk (⇑f ⊔ ⇑g) (by rw [signal_sup]; exact f.regular.sup g.regular)⟩

instance : Min (Age G) :=
  ⟨fun f g => mk (⇑f ⊓ ⇑g) (by rw [signal_inf]; exact f.regular.inf g.regular)⟩

instance : Lattice (Age G) :=
  DFunLike.coe_injective.lattice _ Iff.rfl Iff.rfl (fun _ _ => rfl) (fun _ _ => rfl)


theorem le_iff {f g : Age G} : f ≤ g ↔ ∀ z, f z ≤ g z := Iff.rfl

instance : IsOrderedAddMonoid (Age G) where
  add_le_add_left _ _ h _ z := add_le_add_left (le_iff.mp h z) _

instance : IsOrderedModule ℝ (Age G) where
  smul_le_smul_of_nonneg_left _ hc _ _ h z := mul_le_mul_of_nonneg_left (le_iff.mp h z) hc
  smul_le_smul_of_nonneg_right _ hf _ _ h z := mul_le_mul_of_nonneg_right h (le_iff.mp hf z)

section
variable (f g : Age G) (c : ℝ) (z : TimeGroup G)

@[simp] theorem zero_apply : (0 : Age G) z = 0 := rfl
@[simp] theorem add_apply : (f + g) z = f z + g z := rfl
@[simp] theorem neg_apply : (-f) z = -f z := rfl
@[simp] theorem sub_apply : (f - g) z = f z - g z := rfl
@[simp] theorem smul_apply : (c • f) z = c * f z := rfl
@[simp] theorem sup_apply : (f ⊔ g) z = max (f z) (g z) := rfl
@[simp] theorem inf_apply : (f ⊓ g) z = min (f z) (g z) := rfl
@[simp] theorem abs_apply : (|f|) z = |f z| := rfl

def eval (z : TimeGroup G) : Age G →ₗ[ℝ] ℝ where
  toFun f := f z
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem sum_apply {ι : Type*} (s : Finset ι) (f : ι → Age G) (z) :
    (∑ i ∈ s, f i) z = ∑ i ∈ s, f i z := map_sum (eval z) _ _

def sigLinear : Age G →ₗ[ℝ] TimeGroup G → ℝ := signal.comp (submodule G).subtype

@[simp] theorem sig_zero : (0 : Age G).sig = 0 := map_zero sigLinear
@[simp] theorem sig_add : (f + g).sig = f.sig + g.sig := map_add sigLinear f g
@[simp] theorem sig_neg : (-f).sig = -f.sig := map_neg sigLinear f
@[simp] theorem sig_sub : (f - g).sig = f.sig - g.sig := map_sub sigLinear f g
@[simp] theorem sig_smul : (c • f).sig = c • f.sig := map_smul sigLinear c f
@[simp] theorem sig_sup : (f ⊔ g).sig = f.sig ⊔ g.sig := signal_sup _ _
@[simp] theorem sig_inf : (f ⊓ g).sig = f.sig ⊓ g.sig := signal_inf _ _
@[simp] theorem sig_abs : (|f|).sig = |f.sig| := by simp [abs]
@[simp] theorem sig_sum {ι : Type*} (s : Finset ι) (f : ι → Age G) :
    (∑ i ∈ s, f i).sig = ∑ i ∈ s, (f i).sig := map_sum sigLinear _ _

end

theorem sig_ext {f g : Age G} (h : ∀ z, f.sig z = g.sig z) : f = g :=
  ext fun z => mul_left_cancel₀ (rt_pos z).ne' (h z)

@[simp] theorem sig_le_sig {f g : Age G} : f.sig ≤ g.sig ↔ f ≤ g :=
  forall_congr' fun z => mul_le_mul_iff_right₀ (rt_pos z)

@[simp] theorem sig_nonneg {f : Age G} : 0 ≤ f.sig ↔ 0 ≤ f := by
  rw [← sig_zero, sig_le_sig]

theorem apply_eq (f : Age G) (z : TimeGroup G) : f z = (rt z)⁻¹ * f.sig z :=
  (inv_mul_cancel_left₀ (rt_pos z).ne' _).symm

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] in
theorem ofSig_eq (F : TimeGroup G → ℝ) :
    signal (fun z => (rt z)⁻¹ * F z) = F :=
  funext fun z => mul_inv_cancel_left₀ (rt_pos z).ne' _

def ofSig (F : TimeGroup G → ℝ) (h : Regular F) : Age G :=
  mk (fun z => (rt z)⁻¹ * F z) (by rw [ofSig_eq]; exact h)

@[simp] theorem sig_ofSig (F : TimeGroup G → ℝ) (h) : (ofSig F h).sig = F := ofSig_eq F

@[fun_prop] theorem measurable (f : Age G) : Measurable f := by
  rw [funext f.apply_eq]
  exact continuous_rt.measurable.inv.mul f.regular.measurable

theorem ae_cont (f : Age G) : ∀ᵐ z ∂kappa G, ContinuousAt f z := by
  rw [funext f.apply_eq]
  exact f.regular.ae_cont.mono fun z hz =>
    (continuous_rt.continuousAt.inv₀ (rt_pos z).ne').mul hz

theorem rt_mul_sig (f : Age G) (z) : rt z * f.sig z = u z * f z := by
  rw [sig_apply, ← mul_assoc, rt_mul_rt]

theorem bound (f : Age G) :
    ∃ C, 0 ≤ C ∧ ∀ z,
      max |f z| |u z * f z| ≤ C * Real.exp (-(1/2) * |z.1.toAdd|) := by
  obtain ⟨C, hC, h⟩ := f.regular.bound
  refine ⟨_, hC, fun z => ?_⟩
  rw [← f.rt_mul_sig, f.apply_eq z, rt, ← Real.exp_neg]
  have step (t : ℝ) (ht : t ≤ |z.1.toAdd|/2) :
      |Real.exp t * f.sig z| ≤ C * Real.exp (-(1/2) * |z.1.toAdd|) := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    refine le_trans (mul_le_mul_of_nonneg_left (h z) (Real.exp_pos t).le) ?_
    rw [mul_left_comm, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hC
  exact max_le (step _ (by linarith [neg_le_abs z.1.toAdd]))
    (step _ (by linarith [le_abs_self z.1.toAdd]))

theorem bounded (f : Age G) : ∃ C, ∀ z, |f z| ≤ C := by
  obtain ⟨C, hC, h⟩ := f.bound
  exact ⟨C, fun z => le_trans (le_of_max_le_left (h z))
    (mul_le_of_le_one_right hC (Real.exp_le_one_iff.mpr (by
      rw [neg_mul, neg_nonpos]
      positivity)))⟩

theorem integrable (f : Age G) : Integrable f (kappa G) := by
  obtain ⟨C, -, h⟩ := f.bound
  refine ((integrable_exp one_half_pos).const_mul C).mono' f.measurable.aestronglyMeasurable
    (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs]
  exact le_of_max_le_left (h z)

theorem integrable_u (f : Age G) : Integrable (fun z => u z * f z) (kappa G) := by
  obtain ⟨C, -, h⟩ := f.bound
  refine ((integrable_exp one_half_pos).const_mul C).mono'
    (continuous_u.measurable.mul f.measurable).aestronglyMeasurable
    (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs]
  exact le_of_max_le_right (h z)

/-- First (horizontal) degree. -/
def H : Age G →ₗ[ℝ] ℝ where
  toFun f := ∫ z, f z ∂kappa G
  map_add' f g := integral_add f.integrable g.integrable
  map_smul' _ _ := integral_const_mul _ _

/-- Second (vertical) degree. -/
def V : Age G →ₗ[ℝ] ℝ where
  toFun f := ∫ z, u z * f z ∂kappa G
  map_add' f g := by
    simp only [add_apply, mul_add]
    exact integral_add f.integrable_u g.integrable_u
  map_smul' c f := by
    simp only [smul_apply, mul_left_comm (u _) c]
    exact integral_const_mul _ _

theorem H_def (f : Age G) : H f = ∫ z, f z ∂kappa G := rfl
theorem V_def (f : Age G) : V f = ∫ z, u z * f z ∂kappa G := rfl

theorem H_mono : Monotone (H (G := G)) :=
  fun f g h => integral_mono f.integrable g.integrable h

theorem V_mono : Monotone (V (G := G)) :=
  fun f g h => integral_mono f.integrable_u g.integrable_u
    fun z => mul_le_mul_of_nonneg_left (le_iff.mp h z) (u_pos z).le

theorem H_nonneg {f : Age G} (h : 0 ≤ f) : 0 ≤ H f := by simpa using H_mono h
theorem V_nonneg {f : Age G} (h : 0 ≤ f) : 0 ≤ V f := by simpa using V_mono h

theorem abs_H_le (f : Age G) : |H f| ≤ H (|f|) :=
  abs_le'.mpr ⟨H_mono (le_abs_self _), by rw [← map_neg]; exact H_mono (neg_le_abs _)⟩

theorem abs_V_le (f : Age G) : |V f| ≤ V (|f|) :=
  abs_le'.mpr ⟨V_mono (le_abs_self _), by rw [← map_neg]; exact V_mono (neg_le_abs _)⟩

/-- Pointwise pitch support. -/
def InPitch (f : Age G) (I : Set ℝ) : Prop :=
  ∀ z, z.1.toAdd ∉ I → f z = 0

/-- Bounded pitch support. -/
def Compact (f : Age G) : Prop :=
  ∃ R, InPitch f (Icc (-R) R)

/-- Independent of label. -/
def Scalar (f : Age G) : Prop :=
  ∀ z, f z = f (z.1, 1)

end Age
end OAI.Analysis.Langlands

