module
public import OAI.NumberTheory.EllipticRank.Oracle.Realize
public import OAI.NumberTheory.RankCircuits.Grid.Array

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w
open Growth

namespace Oracle
variable {full : Prop} (ω : Observer full)

/-! The master oracle evaluates linearly. -/

@[simp] theorem Observer.eval_const (x : ℝˢ) : ω.eval (iconst _ x) = x := by
  obtain ⟨σ,h,e⟩ := (ω.normal.and (ω.see (iconst _ x))).exists
  rw [e]
  standardize with h
  exact h.const x

@[simp] theorem Observer.eval_add (f g : Read) : ω.eval (f + g) = ω.eval f + ω.eval g := by
  obtain ⟨σ,h,a,b⟩ := ((ω.see (f+g)).and ((ω.see f).and (ω.see g))).exists
  rw [h,a,b]
  standardize
  exact σ.map_add _ _

@[simp] theorem Observer.eval_smul (x : ℝˢ) (f : Read) : ω.eval (x • f) = x * ω.eval f := by
  obtain ⟨σ,h,e⟩ := ((ω.see (x • f)).and (ω.see f)).exists
  rw [h,e]
  standardize
  exact σ.map_smul _ _

def Observer.functional : Read →ₗ[ℝˢ] ℝˢ where
  toFun := ω.eval
  map_add' := ω.eval_add
  map_smul' := ω.eval_smul

@[simp] theorem Observer.functional_apply (f : Read) : ω.functional f = ω.eval f := rfl

@[simp] theorem Observer.eval_zero : ω.eval 0 = 0 := ω.functional.map_zero
@[simp] theorem Observer.eval_neg (f : Read) : ω.eval (-f) = -ω.eval f := map_neg ω.functional f
@[simp] theorem Observer.eval_sub (f g : Read) : ω.eval (f-g) = ω.eval f - ω.eval g := map_sub ω.functional f g

/-! ### Positivity -/

@[internal] def Bounded (f : Read) := ∃ b, ∀ w, |f w| ≤ b

theorem bounded_const (x : ℝˢ) : Bounded (iconst _ x) :=
  ⟨|x|, fun _ => by simp⟩

variable {f g : Read}

theorem Bounded.neg (hf : Bounded f) : Bounded (-f) :=
  hf.imp fun _ h w => by rw [Arr.neg_apply,abs_neg]; exact h w

theorem Bounded.add (hf : Bounded f) (hg : Bounded g) : Bounded (f+g) :=
  let ⟨a,ha⟩ := hf
  let ⟨b,hb⟩ := hg
  ⟨a+b,fun w => by
    rw [Arr.add_apply]
    exact (abs_add_le ..).trans (add_le_add (ha w) (hb w))⟩

theorem Bounded.sub (hf : Bounded f) (hg : Bounded g) : Bounded (f-g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

theorem Bounded.smul (hf : Bounded f) (x : ℝˢ) : Bounded (x • f) :=
  let ⟨a,ha⟩ := hf
  ⟨|x| * a,fun w => by
    rw [Arr.smul_apply,abs_mul]
    exact mul_le_mul_of_nonneg_left (ha w) (abs_nonneg _)⟩

theorem Observer.eval_nonneg (hf : Bounded f) (h : ∀ w, 0 ≤ f w) : 0 ≤ ω.eval f := by
  obtain ⟨σ,n,e⟩ := (ω.normal.and (ω.see f)).exists
  rw [e]
  standardize with n hf h
  obtain ⟨b,hb⟩ := hf
  exact n.positive _ b hb (fun w _ => h w)

theorem Observer.eval_mono (hf : Bounded f) (hg : Bounded g)
    (h : ∀ w, f w ≤ g w) : ω.eval f ≤ ω.eval g :=
  sub_nonneg.mp ((ω.eval_sub ..) ▸ ω.eval_nonneg (hg.sub hf)
    (fun w => by rw [Arr.sub_apply,sub_nonneg]; exact h w))

theorem Observer.abs_eval_le {b : ℝˢ} (h : ∀ w, |f w| ≤ b) : |ω.eval f| ≤ b := by
  have hf : Bounded f := ⟨b,h⟩
  rw [abs_le]
  exact ⟨(ω.eval_const (-b)).symm.le.trans (ω.eval_mono (bounded_const _) hf
      (fun w => by rw [iconst_apply]; exact (abs_le.mp (h w)).1)),
    (ω.eval_mono hf (bounded_const b)
      (fun w => by rw [iconst_apply]; exact (abs_le.mp (h w)).2)).trans (ω.eval_const b).le⟩

/-- A world including the given tickets, within the size budget. -/
@[internal] def Good (t w : Worlds) := rcard w ≤ width ∧ ★(t ⊆ w)

variable {t : Worlds}

theorem Observer.eval_nonneg_on (ready : full) (ht : Fits t) (hf : Bounded f)
    (h : ∀ w, Good t w → 0 ≤ f w) : 0 ≤ ω.eval f := by
  obtain ⟨σ,n,e⟩ := ((ω.honors ready ht).and (ω.see f)).exists
  rw [e]
  unfold Honors at n
  standardize with n hf h
  obtain ⟨b,hb⟩ := hf
  exact n.positive _ b hb h

theorem Observer.eval_mono_on (ready : full) (ht : Fits t) (hf : Bounded f) (hg : Bounded g)
    (h : ∀ w, Good t w → f w ≤ g w) : ω.eval f ≤ ω.eval g := by
  rw [← sub_nonneg,← ω.eval_sub]
  apply ω.eval_nonneg_on ready ht (hg.sub hf)
  intro w hw
  rw [Arr.sub_apply,sub_nonneg]; exact h w hw

end Oracle
end OAI.NumberTheory.RankCircuits.NSA
