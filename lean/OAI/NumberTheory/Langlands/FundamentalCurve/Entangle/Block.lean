module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Probes
public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Chart

/-! Single-block charts. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Entangle

open scoped Matrix.Norms.Elementwise ENNReal

variable {ι : Type}

/-- Extract one block. -/
def focus (b : Fin 2) : Test ι →ₗ[ℝ] Test ι where
  toFun X c := if c = b then X c else 0
  map_add' X Y := by
    funext c; by_cases h : c = b <;> simp [h]
  map_smul' t X := by
    funext c; by_cases h : c = b <;> simp [h]

lemma focus_apply (b) (X : Test ι) (c) :
    focus b X c = if c = b then X c else 0 := rfl

@[simp] lemma focus_focus (b) (X : Test ι) :
    focus b (focus b X) = focus b X := by
  funext c; by_cases h : c = b <;> simp [h,focus_apply]

lemma focus_focus_of_ne {b c} (h : b ≠ c) (X : Test ι) :
    focus b (focus c X) = 0 := by
  funext i; by_cases h' : i = b <;> simp [focus_apply,h',h]

lemma focus_sym (b) (X : Test ι) :
    focus b (sym X) = sym (focus b X) := by
  funext c; by_cases h : c = b <;> simp [focus_apply,sym_apply,h]

@[simp] lemma focus_probe (b) (x : ι → ℝ) :
    focus b (probe b x) = probe b x := by
  funext c; by_cases h : c = b <;> simp [h,focus_apply,probe]

lemma focus_probe_of_ne {b c} (h : b ≠ c) (x : ι → ℝ) :
    focus b (probe c x) = 0 := by rw [←focus_probe,focus_focus_of_ne h]

@[simp] lemma focus_mix (b) (x y : ι → ℝ) :
    focus b (mix b x y) = mix b x y := by simp [mix_polar]


lemma focus_mem (b) {X : Test ι} (hx : X ∈ tests ι) :
    focus b X ∈ tests ι := by
  intro c
  rw [←focus_sym,focus_apply]
  split
  · exact hx c
  · exact Matrix.PosSemidef.zero

namespace Chart
variable [Fintype ι]

variable {L : Type*} [CompleteLattice L]

def Only (a : Chart L ι) (b : Fin 2) : Prop :=
  ∀ x, a.reg x → ∀ X, a.deg x (focus b X) = a.deg x X

lemma Only.zero {a : Chart L ι} {b c} (h : a.Only b)
    (hne : b ≠ c) {x} (hx : a.reg x) (X) :
    a.deg x (focus c X) = 0 := by
  rw [←h _ hx, focus_focus_of_ne hne,map_zero]

def plus (a b : Chart L ι) : Chart L ι where
  reg x := a.reg x ∧ b.reg x
  deg x := a.deg x + b.deg x
  reg_bot := ⟨a.reg_bot,b.reg_bot⟩
  reg_top := ⟨a.reg_top,b.reg_top⟩
  reg_sup hx hy := ⟨a.reg_sup hx.1 hy.1,b.reg_sup hx.2 hy.2⟩
  reg_inf hx hy := ⟨a.reg_inf hx.1 hy.1,b.reg_inf hx.2 hy.2⟩
  deg_bot := by simp [deg_bot]
  deg_sym hx X := by simp [a.deg_sym hx.1,b.deg_sym hx.2]
  bounded X h := by
    obtain ⟨A,ha⟩ := a.bounded X h
    obtain ⟨B,hb⟩ := b.bounded X h
    exact ⟨A+B,fun x hx => add_le_add (ha x hx.1) (hb x hx.2)⟩
  supermod X h _ _ hx hy := by
    simp only [LinearMap.add_apply]
    linear_combination a.supermod X h hx.1 hy.1 + b.supermod X h hx.2 hy.2

variable {a b : Chart L ι}

lemma plus_deg_zero (ha : a.Only 0) (hb : b.Only 1)
    {x} (hx : (a.plus b).reg x) (X) :
    (a.plus b).deg x (focus 0 X) = a.deg x X := by
  rw [plus,LinearMap.add_apply,hb.zero (by decide) hx.2, ha _ hx.1,add_zero]

lemma plus_deg_one (ha : a.Only 0) (hb : b.Only 1)
    {x} (hx : (a.plus b).reg x) (X) :
    (a.plus b).deg x (focus 1 X) = b.deg x X := by
  rw [plus,LinearMap.add_apply,ha.zero (by decide) hx.1, hb _ hx.2,zero_add]
