module

public import OAI.NumberTheory.Langlands.FRep.Swan
public import OAI.NumberTheory.Langlands.FRep.OpenKer
import OAI.NumberTheory.Langlands.FRep.NoSmall
import OAI.NumberTheory.Langlands.FRep.FixedExact
import OAI.NumberTheory.Langlands.FRep.FixedScalar
import OAI.NumberTheory.Langlands.FRep.FixedTensor
import OAI.NumberTheory.Langlands.FRep.FRepExact
import OAI.NumberTheory.Langlands.FRep.ScalarBasic

/-!
# Further Swan conductor properties
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FRep

open UpperRam Filter MeasureTheory

variable {k : Type} [Field k] {W : Type*} [Group W] [TopologicalSpace W]
  [WeilDegree W] [UpperRam W] {X Y Z : FRep k W}

theorem OpenKer.ramFinite (h : X.OpenKer) : X.RamFinite :=
  eventually_ram_subset W (h.mem_nhds X.ρ.ker.one_mem)

theorem IsContinuous.ramFinite {X : FRep ℂ W} (h : X.IsContinuous) : X.RamFinite := by
  obtain ⟨_, hs, hu⟩ := h.exists_small
  exact (eventually_ram_subset W hs).mono (fun _ => hu _)

theorem SES.ramCodim (h : X.SES Y Z) (r : ℝ)
    (hs : (Y.comp (ram r).subtype).Semisimple) :
    Y.ramCodim r = X.ramCodim r + Z.ramCodim r := by
  have hd := (h.fixed (ram r) hs).dim
  simp only [dim_fixed] at hd
  rw [FRep.ramCodim, FRep.ramCodim, FRep.ramCodim, hd, h.dim, Nat.cast_add, Nat.cast_add]
  abel

theorem SES.swan (h : X.SES Y Z) (hy : Y.RamFinite)
    (hs : ∀ r, (Y.comp (ram r).subtype).Semisimple) :
    Y.swan = X.swan + Z.swan := by
  have he : Y.ramCodim = _ := funext (fun r => h.ramCodim r (hs r))
  rw [ramFinite_iff, he] at hy
  have h' : ∀ᶠ r in atTop, X.ramCodim r = 0 ∧ Z.ramCodim r = 0 :=
    hy.mono (fun _ => (add_eq_zero_iff_of_nonneg
      (X.ramCodim_nonneg _) (Z.ramCodim_nonneg _)).mp)
  rw [eventually_and, ← ramFinite_iff, ← ramFinite_iff] at h'
  rw [FRep.swan, FRep.swan, FRep.swan, he]
  exact integral_add h'.1.integrable h'.2.integrable

variable (X)

@[simp] theorem ramCodim_map {l : Type} [Field l] (σ : k →+* l) :
    (X.map σ).ramCodim = X.ramCodim := by
  funext
  simp [ramCodim]

@[simp] theorem swan_map {l : Type} [Field l] (σ : k →+* l) :
    (X.map σ).swan = X.swan := by
  rw [swan, ramCodim_map]
  rfl

theorem ramCodim_dual (r : ℝ) (hs : (X.comp (ram r).subtype).Semisimple) :
    X.dual.ramCodim r = X.ramCodim r := by
  have he := (fixed_dual _ hs).dim
  rw [dim_dual, dim_fixed, dim_fixed] at he
  rw [ramCodim, ramCodim, dim_dual, he]

theorem swan_dual (hs : ∀ r, (X.comp (ram r).subtype).Semisimple) :
    X.dual.swan = X.swan := by
  rw [swan, funext (fun r => X.ramCodim_dual r (hs r))]
  rfl

theorem ramCodim_twist (χ : W →* k) (r : ℝ) (h : ram r ≤ χ.ker) :
    (X.twist χ).ramCodim r = X.ramCodim r := by
  rw [ramCodim, ramCodim, dim_twist, fixedDim_twist _ _ _ h]

theorem swan_twist (χ : W →* k) (h : WeilDegree.inertia W ≤ χ.ker) :
    (X.twist χ).swan = X.swan := by
  rw [swan, funext (fun r => X.ramCodim_twist χ r ((ram_le W r).trans h))]
  rfl

variable {V : Type*} [Group V] [TopologicalSpace V] [WeilDegree V] [UpperRam V]

theorem ramCodim_comp (f : V →* W) (r : ℝ) (h : (ram r).map f = ram r) :
    (X.comp f).ramCodim r = X.ramCodim r := by
  rw [ramCodim, ramCodim, dim_comp, fixedDim_comp, h]

theorem swan_comp (f : V →* W) (h : ∀ r, (ram r).map f = ram r) :
    (X.comp f).swan = X.swan := by
  rw [swan, funext (fun r => X.ramCodim_comp f r (h r))]
  rfl

end OAI.NumberTheory.Langlands.FRep
