module
public import OAI.NumberTheory.HeckeWeil.T.Compare

/-!
# Law basics

Utilities for bounded functions, point masses and averaging.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.ExtendedRiemannHypothesis (View)
open scoped Classical

namespace Bounded

variable {X : Type*} {f g : X → ℝ}

lemma const (c : ℝ) : Bounded (fun _ : X => c) := ⟨_, fun _ => le_rfl⟩

lemma add (hf : Bounded f) (hg : Bounded g) : Bounded (fun x => f x + g x) := by
  obtain ⟨a, ha⟩ := hf; obtain ⟨b, hb⟩ := hg
  exact ⟨a + b, fun x => (abs_add_le ..).trans (add_le_add (ha x) (hb x))⟩

lemma neg (hf : Bounded f) : Bounded (fun x => -f x) := by
  obtain ⟨a, ha⟩ := hf
  exact ⟨a, fun x => (abs_neg _).le.trans (ha x)⟩

lemma sub (hf : Bounded f) (hg : Bounded g) : Bounded (fun x => f x - g x) := by
  simp only [sub_eq_add_neg]; exact hf.add hg.neg

lemma mul (hf : Bounded f) (hg : Bounded g) : Bounded (fun x => f x * g x) := by
  obtain ⟨a, ha⟩ := hf; obtain ⟨b, hb⟩ := hg
  exact ⟨_, fun x => (abs_mul ..).le.trans
    (mul_le_mul (ha x) (hb x) (abs_nonneg _) ((abs_nonneg _).trans (ha x)))⟩

lemma comp {Y : Type*} (hf : Bounded f) (k : Y → X) : Bounded (f ∘ k) :=
  hf.imp fun _ ha y => ha (k y)

lemma sum {I : Type*} (s : Finset I) {u : I → X → ℝ} (h : ∀ i ∈ s, Bounded (u i)) :
    Bounded (fun x => ∑ i ∈ s, u i x) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact const _
  | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

end Bounded

namespace Law

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {K : Type} [Field K] {C : Tariff K}
variable {X R : Type} [Finite X] [Finite R]

@[simp] lemma dirac_score (P : Price E C) (V : View E X) (s : X → ℝ) (T : X → K) :
    (dirac P).score V s T = P.scoreReal V s T := rfl

@[simp] lemma dirac_hubReal (P : Price Site C) (r : ℝ) (g : Gen K R) (J : ℝ) :
    (dirac P).hubReal r g J = P.hubReal r g J := rfl

@[simp] lemma dirac_vol (P : Price Site C) (r : ℝ) (g : Gen K R) :
    (dirac P).vol r g = P.vol r g := rfl

@[simp] lemma dirac_total (P : Price Site C) (r : ℝ) (g : Gen K R) :
    (dirac P).total r g = P.total r g := rfl

lemma exists_price (L : Law E C) : Nonempty (Price E C) := ⟨L.nonempty.some⟩

variable (L : Law E C) (f g : Price E C → ℝ)

lemma avg_add : L.avg (fun P => f P + g P) = L.avg f + L.avg g :=
  map_add L.avg f g

lemma avg_sub : L.avg (fun P => f P - g P) = L.avg f - L.avg g :=
  map_sub L.avg f g

lemma avg_neg : L.avg (fun P => -f P) = -L.avg f :=
  map_neg L.avg f

lemma avg_const_mul (c : ℝ) : L.avg (fun P => c * f P) = c * L.avg f :=
  map_smul L.avg c f

lemma avg_mul_const (c : ℝ) : L.avg (fun P => f P * c) = L.avg f * c := by
  simp only [mul_comm _ c, avg_const_mul]

lemma avg_div (c : ℝ) : L.avg (fun P => f P / c) = L.avg f / c := by
  simp only [div_eq_mul_inv, avg_mul_const]

lemma avg_sum {I : Type*} (s : Finset I) (u : I → Price E C → ℝ) :
    L.avg (fun P => ∑ i ∈ s, u i P) = ∑ i ∈ s, L.avg (u i) := by
  simp [← Finset.sum_apply]

lemma avg_total (L : Law Site C) (r : ℝ) (g : Gen K R) :
    L.avg (fun P => P.total r g) = L.total r g :=
  L.avg_const_mul (fun P => P.vol r g) _

variable {f g}

lemma avg_congr (hf : Bounded f) (hg : Bounded g)
    (h : ∀ P ∈ L.support, f P = g P) : L.avg f = L.avg g :=
  le_antisymm (L.mono hf hg fun _ hx => (h _ hx).le) (L.mono hg hf fun _ hx => (h _ hx).ge)

lemma avg_le (hf : Bounded f) {c : ℝ} (h : ∀ P ∈ L.support, f P ≤ c) : L.avg f ≤ c :=
  (L.mono hf (.const c) h).trans_eq (L.const c)

lemma le_avg (hf : Bounded f) {c : ℝ} (h : ∀ P ∈ L.support, c ≤ f P) : c ≤ L.avg f :=
  (L.const c).symm.trans_le (L.mono (.const c) hf h)

lemma abs_avg_le (hf : Bounded f) {c : ℝ} (h : ∀ P ∈ L.support, |f P| ≤ c) :
    |L.avg f| ≤ c :=
  abs_le.mpr ⟨L.le_avg hf fun _ hx => (abs_le.mp (h _ hx)).1,
    L.avg_le hf fun _ hx => (abs_le.mp (h _ hx)).2⟩

end Law

end OAI.NumberTheory.HeckeWeil.T
