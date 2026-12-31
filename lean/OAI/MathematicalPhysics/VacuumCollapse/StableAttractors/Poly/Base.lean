module

public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.Algebra.BigOperators.GroupWithZero.Action
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Prod

/-!
# Bounded degree polynomial maps

Defined by restriction to polynomial curves: we can develop interpolation
and degree tracking using only univariate coefficients.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Poly

set_option autoImplicit false

variable {E F H : Type*}
variable [AddCommGroup E] [Module ℝ E]
variable [AddCommGroup F] [Module ℝ F]
variable [AddCommGroup H] [Module ℝ H]

/-- Real univariate polynomial, degree ≤ d. -/
def Uni (d : ℕ) (f : ℝ → E) : Prop :=
  ∃ c : Fin (d + 1) → E, ∀ t, f t = ∑ i, t ^ i.val • c i

/-- Composes univariate polynomials to polynomials, with degree factor d. -/
def Map (d : ℕ) (f : E → F) : Prop :=
  ∀ ⦃n : ℕ⦄ ⦃x : ℝ → E⦄, Uni n x → Uni (n * d) (fun t => f (x t))

variable {a b d : ℕ} {ι : Type*}

namespace Uni

variable {f g : ℝ → E}

theorem congr (hf : Uni d f) (h : ∀ t, f t = g t) : Uni d g :=
  funext h ▸ hf

theorem mono_pow {i : ℕ} (h : i ≤ d) (c : E) :
    Uni d (fun t => t ^ i • c) := by
  let j : Fin (d + 1) := ⟨i, Nat.lt_succ_of_le h⟩
  refine ⟨fun k => if k = j then c else 0, fun t => ?_⟩
  simp only [smul_ite, smul_zero, Fintype.sum_ite_eq', j]

theorem const (c : E) : Uni d (fun _ => c) :=
  (mono_pow (Nat.zero_le d) c).congr fun _ => by rw [pow_zero, one_smul]

theorem add (hf : Uni d f) (hg : Uni d g) : Uni d (fun t => f t + g t) := by
  obtain ⟨c, h⟩ := hf
  obtain ⟨c', h'⟩ := hg
  refine ⟨fun i => c i + c' i, fun t => ?_⟩
  simp only [h, h', smul_add, Finset.sum_add_distrib]

theorem sum (s : Finset ι) {f : ι → ℝ → E} (h : ∀ i ∈ s, Uni d (f i)) :
    Uni d (fun t => ∑ i ∈ s, f i t) :=
  (Finset.sum_induction f (Uni d) (fun _ _ => add) (const 0) h).congr
    fun _ => Finset.sum_apply ..

theorem mono (hf : Uni a f) (h : a ≤ d) : Uni d f := by
  obtain ⟨c, hc⟩ := hf
  rw [funext hc]
  exact sum _ fun i _ => mono_pow ((Nat.le_of_lt_succ i.isLt).trans h) (c i)

theorem id : Uni 1 (fun t => t) :=
  (mono_pow (i := 1) le_rfl (1 : ℝ)).congr fun _ => by rw [pow_one, smul_eq_mul, mul_one]

theorem linear (hf : Uni d f) (L : E →ₗ[ℝ] F) : Uni d (fun t => L (f t)) := by
  obtain ⟨c, hc⟩ := hf
  refine ⟨fun i => L (c i), fun t => ?_⟩
  simp only [hc, map_sum, map_smul]

theorem neg (hf : Uni d f) : Uni d (fun t => -f t) :=
  hf.linear (-LinearMap.id)

theorem sub (hf : Uni d f) (hg : Uni d g) : Uni d (fun t => f t - g t) :=
  (hf.add hg.neg).congr fun _ => (sub_eq_add_neg ..).symm

theorem bilinear {g : ℝ → F} (hf : Uni a f) (hg : Uni b g)
    (B : E →ₗ[ℝ] F →ₗ[ℝ] H) :
    Uni (a + b) (fun t => B (f t) (g t)) := by
  obtain ⟨u, hu⟩ := hf
  obtain ⟨v, hv⟩ := hg
  simp only [hu, hv, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
    Finset.smul_sum, smul_smul, ← pow_add]
  exact sum _ fun i _ => sum _ fun j _ => mono_pow (by omega) _

theorem smul {r : ℝ → ℝ} (hr : Uni a r) (hf : Uni b f) :
    Uni (a + b) (fun t => r t • f t) :=
  hr.bilinear hf (LinearMap.lsmul ℝ E)

theorem smul_const {r : ℝ → ℝ} (hr : Uni d r) (v : E) :
    Uni d (fun t => r t • v) :=
  hr.smul (const (d := 0) v)

theorem const_smul (hf : Uni d f) (c : ℝ) : Uni d (fun t => c • f t) :=
  hf.linear (c • LinearMap.id)

theorem mul {R : Type*} [Ring R] [Algebra ℝ R] {u v : ℝ → R}
    (hu : Uni a u) (hv : Uni b v) : Uni (a + b) (fun t => u t * v t) :=
  hu.bilinear hv (LinearMap.mul ℝ R)

theorem pow {R : Type*} [Ring R] [Algebra ℝ R] {u : ℝ → R}
    (hu : Uni d u) (n : ℕ) : Uni (d * n) (fun t => u t ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact const _
  | succ n ih =>
    simp only [pow_succ, Nat.mul_succ]
    exact ih.mul hu

theorem finprod {R : Type*} [CommRing R] [Algebra ℝ R] (s : Finset ι)
    {g : ι → ℝ → R} {e : ι → ℕ} (h : ∀ i ∈ s, Uni (e i) (g i)) :
    Uni (∑ i ∈ s, e i) (fun t => ∏ i ∈ s, g i t) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact const _
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi, Finset.prod_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).mul
      (ih fun j hj => h _ (Finset.mem_insert_of_mem hj))

theorem comp {r : ℝ → ℝ} (hf : Uni d f) (hr : Uni a r) :
    Uni (a * d) (fun t => f (r t)) := by
  obtain ⟨c, hc⟩ := hf
  rw [funext hc]
  refine sum _ fun i _ => ?_
  exact ((hr.pow i.val).smul_const (c i)).mono
    (Nat.mul_le_mul_left a (Nat.le_of_lt_succ i.isLt))

theorem pi {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℝ (V i)]
    {g : ℝ → (i : ι) → V i} (h : ∀ i, Uni d (fun t => g t i)) :
    Uni d g := by
  choose c hc using h
  refine ⟨fun k i => c i k, fun t => funext fun i => ?_⟩
  simpa only [Finset.sum_apply, Pi.smul_apply] using hc i t

theorem eval {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℝ (V i)]
    {g : ℝ → (i : ι) → V i} (h : Uni d g) (i : ι) :
    Uni d (fun t => g t i) := by
  obtain ⟨c, hc⟩ := h
  refine ⟨fun k => c k i, fun t => ?_⟩
  simp only [hc, Finset.sum_apply, Pi.smul_apply]

theorem map (hf : Uni d f) : Map d f :=
  fun _ _ => hf.comp

theorem prod {g : ℝ → F} (hf : Uni d f) (hg : Uni d g) :
    Uni d (fun t => (f t, g t)) :=
  ((hf.linear (LinearMap.inl ℝ E F)).add (hg.linear (LinearMap.inr ℝ E F))).congr
    fun _ => Prod.ext (add_zero _) (zero_add _)

theorem fst {h : ℝ → E × F} (hh : Uni d h) : Uni d (fun t => (h t).1) :=
  hh.linear (LinearMap.fst ℝ E F)

theorem snd {h : ℝ → E × F} (hh : Uni d h) : Uni d (fun t => (h t).2) :=
  hh.linear (LinearMap.snd ℝ E F)

end Uni

namespace Map

variable {f g : E → F}

theorem uni {r : ℝ → E} (hr : Map d r) : Uni d r := by
  simpa only [Nat.one_mul] using hr Uni.id

theorem congr (hf : Map d f) (h : ∀ x, f x = g x) : Map d g :=
  funext h ▸ hf

theorem mono (hf : Map a f) (h : a ≤ d) : Map d f :=
  fun n _ hx => (hf hx).mono (Nat.mul_le_mul_left n h)

theorem const (v : F) : Map d (fun _ : E => v) :=
  fun _ _ _ => Uni.const v

theorem add (hf : Map d f) (hg : Map d g) : Map d (fun x => f x + g x) :=
  fun _ _ hx => (hf hx).add (hg hx)

theorem neg (hf : Map d f) : Map d (fun x => -f x) :=
  fun _ _ hx => (hf hx).neg

theorem sub (hf : Map d f) (hg : Map d g) : Map d (fun x => f x - g x) :=
  fun _ _ hx => (hf hx).sub (hg hx)

theorem sum (s : Finset ι) {f : ι → E → F} (h : ∀ i ∈ s, Map d (f i)) :
    Map d (fun t => ∑ i ∈ s, f i t) :=
  fun _ _ hx => Uni.sum _ fun i hi => h i hi hx

theorem const_smul (hf : Map d f) (c : ℝ) : Map d (fun x => c • f x) :=
  fun _ _ hx => (hf hx).const_smul _

theorem smul_const {r : E → ℝ} (hr : Map d r) (v : F) :
    Map d (fun x => r x • v) :=
  fun _ _ hx => (hr hx).smul_const _

theorem smul {r : E → ℝ} (hr : Map a r) (hf : Map b f) :
    Map (a + b) (fun x => r x • f x) := by
  intro n _ hx
  rw [Nat.mul_add]
  exact (hr hx).smul (hf hx)

theorem linear (hf : Map d f) (L : F →ₗ[ℝ] H) :
    Map d (fun x => L (f x)) :=
  fun _ _ hx => (hf hx).linear _

theorem bilinear {G : Type*} [AddCommGroup G] [Module ℝ G] {g : E → G}
    (hf : Map a f) (hg : Map b g) (B : F →ₗ[ℝ] G →ₗ[ℝ] H) :
    Map (a + b) (fun x => B (f x) (g x)) := by
  intro n _ hx
  rw [Nat.mul_add]
  exact (hf hx).bilinear (hg hx) _

theorem mul {R : Type*} [Ring R] [Algebra ℝ R] {u v : E → R}
    (hu : Map a u) (hv : Map b v) : Map (a + b) (fun x => u x * v x) :=
  hu.bilinear hv (LinearMap.mul ℝ R)

theorem pow {R : Type*} [Ring R] [Algebra ℝ R] {u : E → R}
    (hu : Map d u) (n : ℕ) : Map (d * n) (fun x => u x ^ n) := by
  intro _ _ hx
  rw [← Nat.mul_assoc]
  exact (hu hx).pow _

theorem finprod {R : Type*} [CommRing R] [Algebra ℝ R] (s : Finset ι)
    {g : ι → E → R} {e : ι → ℕ} (h : ∀ i ∈ s, Map (e i) (g i)) :
    Map (∑ i ∈ s, e i) (fun t => ∏ i ∈ s, g i t) := by
  intro _ _ hx
  rw [Finset.mul_sum]
  exact Uni.finprod s fun i hi => h i hi hx

theorem id : Map 1 (fun x : E => x) := by
  intro _ _ hx
  rw [Nat.mul_one]
  exact hx

theorem comp {g : H → E} (hf : Map d f) (hg : Map a g) :
    Map (a * d) (fun x => f (g x)) := by
  intro _ _ hx
  rw [← Nat.mul_assoc]
  exact hf (hg hx)

theorem line (hf : Map d f) (x v : E) :
    Uni d (fun t => f (x + t • v)) := by
  simpa only [Nat.one_mul] using hf ((Uni.const x).add (Uni.id.smul_const v))

theorem pi {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℝ (V i)]
    {g : E → (i : ι) → V i} (h : ∀ i, Map d (fun t => g t i)) :
    Map d g :=
  fun _ _ hx => Uni.pi fun i => h i hx

theorem eval {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℝ (V i)]
    {g : E → (i : ι) → V i} (h : Map d g) (i : ι) :
    Map d (fun t => g t i) :=
  fun _ _ hx => (h hx).eval i

theorem prod {g : E → H} (hf : Map d f) (hg : Map d g) :
    Map d (fun t => (f t, g t)) :=
  fun _ _ hx => (hf hx).prod (hg hx)

theorem fst {h : E → F × H} (hh : Map d h) : Map d (fun t => (h t).1) :=
  fun _ _ hx => (hh hx).fst

theorem snd {h : E → F × H} (hh : Map d h) : Map d (fun t => (h t).2) :=
  fun _ _ hx => (hh hx).snd

end Map

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Poly
