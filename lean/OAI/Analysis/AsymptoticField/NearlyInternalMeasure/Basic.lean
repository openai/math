module

public import OAI.Analysis.AsymptoticField.Param
public import OAI.Analysis.AsymptoticField.NI
public import OAI.Analysis.AsymptoticField.Point

/-!
# Finite positive integrals in nearly-internal calculus

Think integration on an internal box; or its pushforward, or a product. These
are **not** defined as σ-additive measures. The main example here is interval integration,
extended algebraically to all functions. See `CIvl.vol`, `CMeasure.prod`.
`intR` integrates into 𝓡, `intC` into 𝓒, and `l2` gives the associated
real-valued L² seminorm on NI inputs (see the file `L2`).

NI-linear functionals (`IsNIFunctional`) already commute with interval
integration; we axiomatize the resulting Fubini rule here. Our axioms tensorize,
so the framework handles products and iterated integrals without returning to
the sequence level.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

@[expose] public noncomputable section
namespace NearlyInternalMeasure

open Set
open scoped FastCol

variable [Scale]

/-- Integration on `base`: linear, positive on NI inputs,
preserves NI dependence on parameters, commutes with NI functionals.
For easier algebra we include a linear extension to arbitrary inputs,
without positivity or commutation requirements there. -/
structure CMeasure (X : Type) {X₀ : ℕ → Type} [Model X X₀] where
  base : Set X
  intR : (X → 𝓡) → 𝓡
  intR_add (f g) : intR (fun x => f x + g x) = intR f + intR g
  intR_const_mul (c f) : intR (fun x => c * f x) = c * intR f
  mono {f g} : NearlyInternalOn f base → NearlyInternalOn g base →
    (∀ x ∈ base, f x ≤ g x) → intR f ≤ intR g
  niOn {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀]
      {s : Set Y} {f : Y → X → 𝓡} :
    NearlyInternalOn (fun p => f p.1 p.2) (s ×ˢ base) →
    NearlyInternalOn (fun y => intR (f y)) s
  comm {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀]
      {t : Set Y} {L : (Y → 𝓡) → 𝓡} {f : X → Y → 𝓡}
      (k : IsNIFunctional t L) :
    NearlyInternalOn (fun p => f p.1 p.2) (base ×ˢ t) →
      intR (fun x => L (f x)) = L (fun y => intR (fun x => f x y))

variable {X Y : Type} {X₀ Y₀ : ℕ → Type}
variable [Model X X₀] [Model Y Y₀]

namespace CMeasure

attribute [fun_prop] niOn

variable (μ : CMeasure X)

/-- Total mass. -/
def mass : 𝓡 := μ.intR (fun _ => 1)

/-- 𝓒-valued integration. -/
def intC (f : X → 𝓒) : 𝓒 :=
  (μ.intR (fun x => cre (f x)) : 𝓒) + (μ.intR (fun x => cim (f x)) : 𝓒) * cI

/-- L² seminorm on NI functions (ultrametric triangle inequality). -/
@[irreducible] def l2 (f : X → 𝓒) : ℝ :=
  √‖μ.intC (fun x => star (f x) * f x)‖

/-! ## Integration of 𝓡-valued functions -/

theorem intR_mul_const (f c) : μ.intR (fun x => f x * c) = μ.intR f * c := by
  simp_rw [mul_comm _ c, μ.intR_const_mul]

@[simp] theorem intR_zero : μ.intR (fun _ => 0) = 0 := by
  simpa only [zero_mul] using μ.intR_const_mul 0 (fun _ => 0)

theorem intR_neg (f) : μ.intR (fun x => -f x) = -μ.intR f := by
  have hn (x : 𝓡) : (-1) * x = -x := neg_one_mul x
  simpa only [hn] using μ.intR_const_mul (-1) f

theorem intR_sub (f g) : μ.intR (fun x => f x - g x) = μ.intR f - μ.intR g := by
  simp only [sub_eq_add_neg, μ.intR_add, μ.intR_neg]

theorem intR_nonneg {f} (hf : NearlyInternalOn f μ.base) (h : ∀ x ∈ μ.base, 0 ≤ f x) :
    0 ≤ μ.intR f :=
  μ.intR_zero ▸ μ.mono (.const 0) hf h

theorem intR_congr {f g} (h : EqOn f g μ.base) :
    μ.intR f = μ.intR g := by
  have e : EqOn (fun x => f x - g x) (fun _ => 0) μ.base :=
    fun _ hx => sub_eq_zero.mpr (h hx)
  have ni := (NearlyInternalOn.const _).congr e
  rw [← sub_eq_zero, ← μ.intR_sub, ← μ.intR_zero]
  exact le_antisymm
    (μ.mono ni (.const _) (fun _ hx => (e hx).le))
    (μ.mono (.const _) ni (fun _ hx => (e hx).ge))

/-- Integration is an NI functional; this gives e.g. differentiation
under the integral via `IsNIFunctional.diff`. -/
theorem functional : IsNIFunctional μ.base μ.intR where
  congr := μ.intR_congr
  add _ _ := μ.intR_add ..
  smul _ _ := μ.intR_const_mul ..
  ni := μ.niOn

theorem intR_const (c) : μ.intR (fun _ => c) = μ.mass * c := by
  simpa only [mass, one_mul] using μ.intR_mul_const (fun _ => 1) c

/-! ## Integration of 𝓒-valued functions -/

@[simp] theorem cre_intC (f) :
    cre (μ.intC f) = μ.intR (fun x => cre (f x)) := by
  simp [intC, cre_mul]

@[simp] theorem cim_intC (f) :
    cim (μ.intC f) = μ.intR (fun x => cim (f x)) := by
  simp [intC, cim_mul]

theorem intC_congr {f g} (h : EqOn f g μ.base) :
    μ.intC f = μ.intC g := by
  apply cext
  · rw [cre_intC, cre_intC]
    apply μ.intR_congr
    exact fun _ hx => congrArg cre (h hx)
  · rw [cim_intC, cim_intC]
    apply μ.intR_congr
    exact fun _ hx => congrArg cim (h hx)

theorem intC_ofReal (f : X → 𝓡) :
    μ.intC (fun x => (f x : 𝓒)) = (μ.intR f : 𝓒) := by
  apply cext <;> simp

@[simp] theorem intC_zero : μ.intC (fun _ => 0) = 0 := by
  apply cext <;> simp

theorem intC_const (c) : μ.intC (fun _ => c) = (μ.mass : 𝓒) * c := by
  apply cext <;> simp [intR_const, cre_mul, cim_mul]

theorem intC_add (f g) : μ.intC (fun x => f x + g x) = μ.intC f + μ.intC g := by
  apply cext <;> simp [μ.intR_add]

theorem intC_neg (f) : μ.intC (fun x => -f x) = -μ.intC f := by
  apply cext <;> simp [μ.intR_neg]

theorem intC_sub (f g) : μ.intC (fun x => f x - g x) = μ.intC f - μ.intC g := by
  simp only [sub_eq_add_neg, intC_add, intC_neg]

theorem intC_sum {ι : Type} (s : Finset ι) (f : ι → X → 𝓒) :
    μ.intC (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, μ.intC (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp only [Finset.sum_insert ha, intC_add, ih]

theorem intC_const_mul (c f) : μ.intC (fun x => c * f x) = c * μ.intC f := by
  apply cext
  · simp only [cre_mul, cre_intC, cim_intC, μ.intR_sub, μ.intR_const_mul]
  · simp only [cim_mul, cim_intC, cre_intC, μ.intR_add, μ.intR_const_mul]

theorem intC_mul_const (f c) : μ.intC (fun x => f x * c) = μ.intC f * c := by
  simp_rw [mul_comm _ c, intC_const_mul]

theorem intC_star (f) : μ.intC (fun x => star (f x)) = star (μ.intC f) := by
  apply cext
  · simp only [cre_intC, cre_star]
  · simp only [cim_intC, cim_star, μ.intR_neg]

@[fun_prop] theorem intC_niOn {f : Y → X → 𝓒} {s : Set Y}
    (hf : NearlyInternalOn (fun p => f p.1 p.2) (s ×ˢ μ.base)) :
    NearlyInternalOn (fun y => μ.intC (f y)) s :=
  NearlyInternalOn.add ((μ.niOn hf.cre).ofReal) (((μ.niOn hf.cim).ofReal).mul (.const _))

variable (ν : CMeasure Y)

theorem intR_swap {f : X → Y → 𝓡}
    (hf : NearlyInternalOn (fun p => f p.1 p.2) (μ.base ×ˢ ν.base)) :
    μ.intR (fun x => ν.intR (f x)) = ν.intR (fun y => μ.intR (fun x => f x y)) :=
  μ.comm ν.functional hf

theorem intC_swap {f : X → Y → 𝓒}
    (hf : NearlyInternalOn (fun p => f p.1 p.2) (μ.base ×ˢ ν.base)) :
    μ.intC (fun x => ν.intC (f x)) = ν.intC (fun y => μ.intC (fun x => f x y)) := by
  apply cext
  · simp only [cre_intC]
    exact μ.intR_swap ν hf.cre
  · simp only [cim_intC]
    exact μ.intR_swap ν hf.cim

variable {μ}

theorem intR_witness {f} (h : μ.intR f ≠ 0) :
    ∃ x ∈ μ.base, f x ≠ 0 := by
  by_contra! z
  exact h ((μ.intR_congr (fun _ hx => z _ hx)).trans μ.intR_zero)

theorem intC_witness {f} (h : μ.intC f ≠ 0) :
    ∃ x ∈ μ.base, f x ≠ 0 := by
  by_contra! z
  exact h ((μ.intC_congr (fun _ hx => z _ hx)).trans μ.intC_zero)

end CMeasure

namespace NearlyInternalOn

variable {s : Set X}

theorem intR {μ : CMeasure Y} {f : X × Y → 𝓡}
    (hf : NearlyInternalOn f (s ×ˢ μ.base)) :
    NearlyInternalOn (fun x => μ.intR (fun y => f (x, y))) s :=
  μ.niOn hf

theorem intC {μ : CMeasure Y} {f : X × Y → 𝓒}
    (hf : NearlyInternalOn f (s ×ˢ μ.base)) :
    NearlyInternalOn (fun x => μ.intC (fun y => f (x, y))) s :=
  μ.intC_niOn hf

end NearlyInternalOn

/-! ## Constructions -/

namespace CMeasure

/-- Point mass. -/
def dirac (x : X) : CMeasure X where
  base := {x}
  intR f := f x
  intR_add _ _ := rfl
  intR_const_mul _ _ := rfl
  mono _ _ h := h x rfl
  niOn hf := hf.holdRight rfl
  comm _ _ := rfl

@[simp] theorem base_dirac (x : X) : (dirac x).base = {x} := rfl
@[simp] theorem intR_dirac (x : X) (f) : (dirac x).intR f = f x := rfl
@[simp] theorem mass_dirac (x : X) : (dirac x).mass = 1 := rfl
@[simp] theorem intC_dirac (x : X) (f) : (dirac x).intC f = f x := cre_add_cim _

variable (μ : CMeasure X) (ν : CMeasure Y)

/-- Pushforward to a chosen target set. -/
def map {φ : X → Y} (n : NearlyInternalOn φ μ.base) {t : Set Y} (h : MapsTo φ μ.base t) :
    CMeasure Y where
  base := t
  intR f := μ.intR (fun x => f (φ x))
  intR_add _ _ := μ.intR_add ..
  intR_const_mul _ _ := μ.intR_const_mul ..
  mono hf hg le := μ.mono (hf.comp n h) (hg.comp n h) fun _ hx => le _ (h hx)
  niOn hf := μ.niOn (hf.comp (NearlyInternalOn.id.fst.prod n.liftRight) fun _ hx => ⟨hx.1, h hx.2⟩)
  comm k hf := μ.comm k (hf.comp (n.liftLeft.prod NearlyInternalOn.id.snd) fun _ hx => ⟨h hx.1, hx.2⟩)

/-- Product measure. -/
def prod : CMeasure (X × Y) where
  base := μ.base ×ˢ ν.base
  intR f := μ.intR (fun x => ν.intR (fun y => f (x, y)))
  intR_add f g := by simp only [intR_add]
  intR_const_mul c f := by simp only [intR_const_mul]
  mono hf hg h := μ.mono (NearlyInternalOn.intR hf) (NearlyInternalOn.intR hg) fun x hx =>
    ν.mono (hf.holdLeft hx) (hg.holdLeft hx) fun y hy => h (x, y) ⟨hx, hy⟩
  niOn hf := by
    apply μ.niOn
    apply ν.niOn
    exact hf.comp
      (NearlyInternalOn.id.fst.fst.prod (NearlyInternalOn.id.fst.snd.prod NearlyInternalOn.id.snd))
      (fun _ h => ⟨h.1.1, h.1.2, h.2⟩)
  comm := by
    intro Z Z₀ _ t L f k hf
    calc
      _ = μ.intR (fun x => L (fun z => ν.intR (fun y => f (x, y) z))) := by
        apply μ.intR_congr
        intro x hx
        exact ν.comm k (hf.comp
          (((NearlyInternalOn.const x).prod NearlyInternalOn.id.fst).prod NearlyInternalOn.id.snd)
          fun _ h => ⟨⟨hx, h.1⟩, h.2⟩)
      _ = _ := μ.comm k (ν.niOn (hf.comp
        ((NearlyInternalOn.id.fst.fst.prod NearlyInternalOn.id.snd).prod NearlyInternalOn.id.fst.snd)
        fun _ h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩))

@[simp] theorem base_prod :
    (μ.prod ν).base = μ.base ×ˢ ν.base := rfl

theorem intR_prod (f) :
    (μ.prod ν).intR f = μ.intR (fun x => ν.intR (fun y => f (x, y))) := rfl

@[simp] theorem mass_prod :
    (μ.prod ν).mass = μ.mass * ν.mass := μ.intR_const _

theorem intC_prod (f) :
    (μ.prod ν).intC f = μ.intC (fun x => ν.intC (fun y => f (x, y))) := by
  apply cext
  · simp only [cre_intC, intR_prod]
  · simp only [cim_intC, intR_prod]

theorem intC_prod_symm {f}
    (hf : NearlyInternalOn f (μ.base ×ˢ ν.base)) :
    (μ.prod ν).intC f = ν.intC (fun y => μ.intC (fun x => f (x, y))) :=
  (μ.intC_prod ν f).trans (μ.intC_swap ν hf)

end CMeasure

/-! ## Intervals and rectangles -/

/-- A closed, nonempty, not necessarily nondegenerate interval. -/
@[ext]
structure CIvl where
  lo : 𝓡
  hi : 𝓡
  le : lo ≤ hi

namespace CIvl

/-- Closed interval as a set. -/
abbrev set (I : CIvl) : Set 𝓡 := Icc I.lo I.hi

/-- Length of the interval. -/
def len (I : CIvl) := I.hi - I.lo

/-- Length has norm one. -/
def Unit (I : CIvl) := ‖I.len‖ = 1

variable (I : CIvl)

theorem len_nonneg : 0 ≤ I.len := sub_nonneg.mpr I.le

theorem uIcc_eq : uIcc I.lo I.hi = I.set := uIcc_of_le I.le

theorem interval_extension :
    ∃ L : (𝓡 → 𝓡) →ₗ[𝓡] 𝓡, ∀ {f}, NearlyInternalOn f I.set → L f = intervalIntegral I.lo I.hi f := by
  let N : Submodule 𝓡 (𝓡 → 𝓡) :=
    { carrier := {f | NearlyInternalOn f (uIcc I.lo I.hi)}
      zero_mem' := .const _
      add_mem' := NearlyInternalOn.add
      smul_mem' := fun c _ h => NearlyInternalOn.smul (.const c) h }
  let A : N →ₗ[𝓡] 𝓡 :=
    { toFun := fun f => intervalIntegral I.lo I.hi f.1
      map_add' := fun f g => intervalIntegral_add f.2 g.2
      map_smul' := fun c f => intervalIntegral_smul f.2 c }
  obtain ⟨L, h⟩ := A.exists_extend
  refine ⟨L, fun {f} hf => DFunLike.congr_fun h ⟨f, ?_⟩⟩
  exact show NearlyInternalOn f (uIcc I.lo I.hi) from I.uIcc_eq ▸ hf

/-- Interval integration (on NI functions) with arbitrary linear extension. -/
def vol : CMeasure 𝓡 where
  base := I.set
  intR := I.interval_extension.choose
  intR_add := map_add I.interval_extension.choose
  intR_const_mul := map_smul I.interval_extension.choose
  mono := by
    intro f g hf hg h
    rw [I.interval_extension.choose_spec hf, I.interval_extension.choose_spec hg]
    exact intervalIntegral_mono I.le hf hg h
  niOn := by
    intro W W₀ _ s f hf
    have h : NearlyInternalOn (fun w => intervalIntegral I.lo I.hi (f w)) s :=
      NearlyInternalOn.intervalIntegral_const (I.uIcc_eq ▸ hf)
    exact h.congr fun _ hw => I.interval_extension.choose_spec (hf.holdLeft hw)
  comm k hf := by
    rw [I.interval_extension.choose_spec (k.ni hf), k.comm_intervalIntegral (I.uIcc_eq ▸ hf)]
    exact k.congr fun _ hy => (I.interval_extension.choose_spec (hf.holdRight hy)).symm

@[simp] theorem base_vol : I.vol.base = I.set := rfl

theorem intR_eq {f} (hf : NearlyInternalOn f I.set) :
    I.vol.intR f = intervalIntegral I.lo I.hi f :=
  I.interval_extension.choose_spec hf

theorem intC_eq {f} (hf : NearlyInternalOn f I.set) :
    I.vol.intC f = intervalIntegral I.lo I.hi f := by
  have hf' : NearlyInternalOn f (uIcc I.lo I.hi) := I.uIcc_eq ▸ hf
  apply cext
  · rw [CMeasure.cre_intC, I.intR_eq hf.cre, intervalIntegral_clm hf' cre]
  · rw [CMeasure.cim_intC, I.intR_eq hf.cim, intervalIntegral_clm hf' cim]

@[simp] theorem mass_vol : I.vol.mass = I.len := by
  rw [CMeasure.mass, I.intR_eq (.const _), intervalIntegral_const, smul_eq_mul, mul_one, len]

end CIvl

/-- Closed rectangle with axes indexed t and z. -/
@[ext] structure CRect where
  t : CIvl
  z : CIvl

abbrev CRect.set (R : CRect) := R.t.set ×ˢ R.z.set

def CRect.vol (R : CRect) := R.t.vol.prod R.z.vol

/-- Both sides have length of norm D. -/
def CRect.Size (R : CRect) (D : ℝ) : Prop :=
  ‖R.t.len‖ = D ∧ ‖R.z.len‖ = D

@[simp] theorem CRect.base_vol (R : CRect) : R.vol.base = R.set := rfl

end NearlyInternalMeasure

end

end OAI.Analysis.AsymptoticField
