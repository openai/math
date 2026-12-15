module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.Module.LinearMap.Basic

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Beal

/-- A mean on bounded functions. Only use positivity on bounded functions. -/
structure Mean (X : Type*) where
  toLinearMap : (X → ℝ) →ₗ[ℝ] ℝ
  const' (c : ℝ) : toLinearMap (fun _ => c) = c
  nonneg' {f : X → ℝ} (h : ∀ x, 0 ≤ f x) {c : ℝ} (hc : ∀ x, f x ≤ c) : 0 ≤ toLinearMap f

namespace Mean

variable {X Y : Type*}

/-- Bounded function. -/
def Bdd (f : X → ℝ) : Prop := ∃ c : ℝ, ∀ x, |f x| ≤ c

namespace Bdd

lemma const (c : ℝ) : Bdd (fun _ : X => c) := ⟨|c|, fun _ => le_rfl⟩

lemma of_interval {f : X → ℝ} {a b : ℝ} (ha : ∀ x, a ≤ f x) (hb : ∀ x, f x ≤ b) : Bdd f := by
  refine ⟨max b (-a), fun x => ?_⟩
  exact max_le_max (hb x) (neg_le_neg (ha x))

lemma comp {f : X → ℝ} (hf : Bdd f) (g : Y → X) : Bdd (f ∘ g) :=
  hf.imp (fun _ h y => h (g y))

lemma add {f g : X → ℝ} (hf : Bdd f) (hg : Bdd g) : Bdd (f + g) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  exact ⟨a+b, fun x => (abs_add_le (f x) (g x)).trans (add_le_add (ha x) (hb x))⟩

lemma neg {f : X → ℝ} (hf : Bdd f) : Bdd (-f) := by
  obtain ⟨a, ha⟩ := hf
  exact ⟨a, fun x => (abs_neg (f x)).le.trans (ha x)⟩

lemma sub {f g : X → ℝ} (hf : Bdd f) (hg : Bdd g) : Bdd (f - g) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

lemma smul {f : X → ℝ} (hf : Bdd f) (c : ℝ) : Bdd (c • f) := by
  obtain ⟨a, ha⟩ := hf
  exact ⟨|c| * a, fun x => (abs_mul c (f x)).le.trans
    (mul_le_mul_of_nonneg_left (ha x) (abs_nonneg c))⟩

end Bdd

instance : FunLike (Mean X) (X → ℝ) ℝ where
  coe m := m.toLinearMap
  coe_injective := by
    rintro ⟨_,_,_⟩ ⟨_,_,_⟩ h
    congr
    ext f
    exact congrFun h f

instance : LinearMapClass (Mean X) ℝ (X → ℝ) ℝ where
  map_add m := m.toLinearMap.map_add'
  map_smulₛₗ m := m.toLinearMap.map_smul'

variable (m : Mean X)

@[simp] lemma const (c : ℝ) : m (fun _ => c) = c := m.const' c

lemma nonneg {f : X → ℝ} (hf : Bdd f) (h : ∀ x, 0 ≤ f x) : 0 ≤ m f := by
  obtain ⟨a, ha⟩ := hf
  exact m.nonneg' h fun x => (le_abs_self (f x)).trans (ha x)

lemma mono {f g : X → ℝ} (hf : Bdd f) (hg : Bdd g) (h : ∀ x, f x ≤ g x) : m f ≤ m g := by
  rw [← sub_nonneg, ← map_sub]
  exact m.nonneg (hg.sub hf) fun x => sub_nonneg.mpr (h x)

lemma le_const {f : X → ℝ} {c : ℝ} (hf : Bdd f) (h : ∀ x, f x ≤ c) : m f ≤ c :=
  (m.mono hf (.const c) h).trans (m.const c).le

lemma const_le {f : X → ℝ} {c : ℝ} (hf : Bdd f) (h : ∀ x, c ≤ f x) : c ≤ m f :=
  (m.const c).ge.trans (m.mono (.const c) hf h)

lemma abs_le {f : X → ℝ} {c : ℝ} (h : ∀ x, |f x| ≤ c) : |m f| ≤ c :=
  _root_.abs_le.mpr ⟨m.const_le ⟨c,h⟩ fun x => (_root_.abs_le.mp (h x)).1,
    m.le_const ⟨c,h⟩ fun x => (_root_.abs_le.mp (h x)).2⟩

include m in
lemma nonempty : Nonempty X := by
  by_contra h
  have hz : (0 : ℝ) < 1 := zero_lt_one
  have hg : ∀ x : X, (1:ℝ) ≤ 0 := fun x => (h ⟨x⟩).elim
  exact hz.not_ge ((m.const_le (.const _) hg).trans (m.const 0).le)

/-- Pushforward. -/
def map (g : X → Y) : Mean Y where
  toLinearMap := {
    toFun := fun f => m (f ∘ g)
    map_add' := fun f h => map_add m (f ∘ g) (h ∘ g)
    map_smul' := fun c f => map_smul m c (f ∘ g)
  }
  const' := m.const'
  nonneg' h _ hc := m.nonneg' (fun x => h (g x)) (fun x => hc (g x))

@[simp] lemma map_apply (g : X → Y) (f : Y → ℝ) : m.map g f = m (f ∘ g) := rfl

/-- Evaluation mean. -/
def pure (x : X) : Mean X where
  toLinearMap := {
    toFun := fun f => f x
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  }
  const' := fun _ => rfl
  nonneg' h _ _ := h x

@[simp] lemma pure_apply (x : X) (f : X → ℝ) : pure x f = f x := rfl

/-! Helper forms of linearity for rewriting expressions under binders. -/

lemma add (f g : X → ℝ) : m (fun x => f x + g x) = m f + m g := map_add m f g
lemma sub (f g : X → ℝ) : m (fun x => f x - g x) = m f - m g := map_sub m f g
lemma neg (f : X → ℝ) : m (fun x => -f x) = -m f := map_neg m f
lemma mul (a : ℝ) (f : X → ℝ) : m (fun x => a * f x) = a * m f := map_smul m a f

lemma sum {I : Type*} (s : Finset I) (f : I → X → ℝ) :
    m (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, m (f i) := by
  rw [← map_sum]
  congr
  ext x
  simp

lemma Bdd.sum {I : Type*} (s : Finset I) (f : I → X → ℝ)
    (hf : ∀ i ∈ s, Bdd (f i)) : Bdd (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Bdd.const (X:=X) 0)
  | insert i s his ih =>
    simp only [Finset.sum_insert his]
    exact (hf i (by simp)).add (ih fun j hj => hf j (by simp [hj]))

end Mean
end OAI.NumberTheory.Beal
