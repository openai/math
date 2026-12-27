module
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Coordinate regularity

Used both with holomorphic functions and with polynomial growth.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath

open Filter Topology

variable {I : Type*}
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- Vector indexed by I with coefficients in S. -/
def Reg (S : Subalgebra ℂ (I → ℂ)) (f : I → V) : Prop :=
  ∀ l : Module.Dual ℂ V, (fun i => l (f i)) ∈ S

namespace Reg

variable {S : Subalgebra ℂ (I → ℂ)} {f g : I → V}

lemma const (x : V) : Reg S (fun _ => x) :=
  fun l => S.algebraMap_mem (l x)

lemma congr (h : Reg S f) {g : I → V} (eq : ∀ i, f i = g i) : Reg S g := funext eq ▸ h

lemma map (h : Reg S f) (u : V →ₗ[ℂ] W) : Reg S (fun i => u (f i)) :=
  fun l => h (l.comp u)


lemma add (h : Reg S f) (k : Reg S g) : Reg S (fun i => f i + g i) := by
  intro l; simp_rw [map_add]; exact S.add_mem (h l) (k l)

lemma sub (h : Reg S f) (k : Reg S g) : Reg S (fun i => f i - g i) := by
  intro l; simp_rw [map_sub]; exact S.sub_mem (h l) (k l)

lemma smul {c : I → ℂ} (hc : c ∈ S) (h : Reg S f) :
    Reg S (fun i => c i • f i) := by
  intro l; simp_rw [map_smul]; exact S.mul_mem hc (h l)

lemma sum {J : Type*} {s : Finset J} {f : J → I → V} (h : ∀ j ∈ s, Reg S (f j)) :
    Reg S (fun i => ∑ j ∈ s, f j i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; exact const _
  | insert _ _ hj ih =>
    simp_rw [Finset.sum_insert hj]
    exact add (h _ (by simp)) (ih fun j hj => h j (by simp [hj]))

lemma apply {f : I → V →ₗ[ℂ] W} (h : Reg S f) (x : V) :
    Reg S (fun i => f i x) := h.map (LinearMap.flip .id x)


lemma iff_mem {c : I → ℂ} : Reg S c ↔ c ∈ S :=
  ⟨fun h => h .id, fun h => (smul h (const (1:ℂ))).congr (by simp)⟩

lemma pi {J : Type*} [Finite J] {f : I → J → V} (h : ∀ j, Reg S (fun i => f i j)) :
    Reg S f := by
  classical
  let := Fintype.ofFinite J
  exact (sum (s:=Finset.univ) fun j _ => (h j).map (LinearMap.single ℂ (fun _ => V) j)).congr
    (fun i => LinearMap.sum_single_apply _ _)

lemma linear {J : Type*} [Finite J] (B : Module.Basis J ℂ V)
    {f : I → V →ₗ[ℂ] W} (h : ∀ j, Reg S (fun i => f i (B j))) : Reg S f := by
  refine ((pi (f:= fun i j => f i (B j)) h).map (B.constr ℂ).toLinearMap).congr fun i => ?_
  exact B.ext (by simp)

lemma basis {J : Type*} [Fintype J] (B : Module.Basis J ℂ V)
    (h : ∀ j, (fun i => B.coord j (f i)) ∈ S) : Reg S f :=
  (sum (s:=Finset.univ) fun j _ => smul (h j) (const (B j))).congr (fun i => B.sum_repr (f i))

variable [FiniteDimensional ℂ V]

lemma eval {f : I → V →ₗ[ℂ] W} (h : Reg S f) (k : Reg S g) :
    Reg S (fun i => f i (g i)) := by
  let B := Module.finBasis ℂ V
  refine (sum (s:=Finset.univ) fun j _ => smul (k (B.coord j)) (h.apply (B j))).congr fun i => ?_
  simp_rw [← (f i).map_smul, ← map_sum]; exact congrArg _ (B.sum_repr _)


lemma of_apply {f : I → V →ₗ[ℂ] W} (h : ∀ x, Reg S (fun i => f i x)) : Reg S f :=
  linear (Module.finBasis _ _) (fun _ => h _)

lemma mul {f g : I → Module.End ℂ V} (h : Reg S f) (k : Reg S g) :
    Reg S (fun i => f i * g i) :=
  of_apply fun x => h.eval (k.apply x)

lemma pow {f : I → Module.End ℂ V} (h : Reg S f) (n : ℕ) :
    Reg S (fun i => (f i)^n) := by
  induction n with
  | zero => simp; exact const _
  | succ n ih => simp_rw [pow_succ]; exact mul ih h

end Reg

def holAt (z : ℂ) : Subalgebra ℂ (ℂ → ℂ) where
  carrier := {f | AnalyticAt ℂ f z}
  add_mem' := AnalyticAt.add
  mul_mem' := AnalyticAt.mul
  algebraMap_mem' _ := analyticAt_const
  zero_mem' := analyticAt_const
  one_mem' := analyticAt_const

lemma mem_holAt {z} {f} : f ∈ holAt z ↔ AnalyticAt ℂ f z := Iff.rfl

namespace Reg

variable {z : ℂ}

lemma local_congr {f g : ℂ → V} (h : Reg (holAt z) f) (eq : f =ᶠ[𝓝 z] g) :
    Reg (holAt z) g :=
  fun l => (mem_holAt.mp (h l)).congr (eq.fun_comp l)


end Reg

/-- Polynomial growth upper bound in a radius r. -/
def Slow (r f : I → ℝ) : Prop :=
  ∃ n : ℕ, ∀ i, f i ≤ (max 2 (r i)) ^ n

namespace Slow

variable {r f g : I → ℝ}

lemma mono (h : Slow r g) (le : ∀ i, f i ≤ g i) : Slow r f :=
  h.imp fun _ hh i => (le i).trans (hh i)

lemma comp (h : Slow r f) {J : Type*} (u : J → I) : Slow (r ∘ u) (f ∘ u) :=
  h.imp fun _ hh j => hh (u j)

lemma height : Slow r (fun i => max 2 (r i)) := ⟨1, by simp⟩

lemma self : Slow r r := height.mono fun _ => le_max_right ..

lemma const (x : ℝ) : Slow r (fun _ => x) := by
  obtain ⟨n,h⟩ := pow_unbounded_of_one_lt x (show (1:ℝ) < 2 by norm_num)
  exact ⟨n, fun _ => h.le.trans (pow_le_pow_left₀ (by norm_num) (le_max_left ..) _)⟩

lemma max' (h : Slow r f) (k : Slow r g) : Slow r (fun i => max (f i) (g i)) := by
  obtain ⟨m,h⟩ := h; obtain ⟨n,k⟩ := k
  refine ⟨max m n, fun i => ?_⟩
  have hr : 1 ≤ max 2 (r i) := le_max_of_le_left (by norm_num)
  exact max_le ((h i).trans (pow_le_pow_right₀ hr (le_max_left ..)))
    ((k i).trans (pow_le_pow_right₀ hr (le_max_right ..)))


lemma mul (h : Slow r f) (k : Slow r g) (hg : ∀ i, 0 ≤ g i) :
    Slow r (fun i => f i * g i) := by
  obtain ⟨m,h⟩ := h; obtain ⟨n,k⟩ := k
  refine ⟨m+n, fun i => ?_⟩
  rw [pow_add]
  exact mul_le_mul (h i) (k i) (hg i) (by positivity)

lemma add (h : Slow r f) (k : Slow r g) : Slow r (fun i => f i + g i) :=
  ((h.max' k).mul (const 2) (fun _ => by norm_num)).mono
    (fun i => by rw [mul_two]; exact add_le_add (le_max_left ..) (le_max_right ..))

lemma pow (h : Slow r f) (hf : ∀ i, 0 ≤ f i) (n : ℕ) :
    Slow r (fun i => (f i)^n) := by
  induction n with
  | zero => simpa using (const (r:=r) 1)
  | succ n ih => simp_rw [pow_succ]; exact ih.mul h hf

lemma trans (h : Slow r f) (k : Slow f g) : Slow r g := by
  obtain ⟨n,k⟩ := k
  exact (((const 2).max' h).pow (fun _ => by positivity) n).mono k

/-- Uniformity for finite families. -/
lemma uniform {J : Type*} [Finite J] {I : J → Type*} {r f : ∀ j, I j → ℝ}
    (h : ∀ j, Slow (r j) (f j)) :
    ∃ n : ℕ, ∀ j i, f j i ≤ max 2 (r j i) ^ n := by
  choose n hn using h
  obtain ⟨m,hm⟩ := (Set.finite_range n).bddAbove
  exact ⟨m, fun j i => (hn j i).trans (pow_le_pow_right₀ (le_max_of_le_left (by norm_num)) (hm (Set.mem_range_self j)))⟩

lemma cover {J : Type*} [Finite J] (S : J → I → Prop) (cov : ∀ i, ∃ j, S j i)
    (h : ∀ j, Slow (fun i : {i // S j i} => r i.1) (fun i => f i.1)) :
    Slow r f := by
  obtain ⟨n,hn⟩ := uniform h
  exact ⟨n,fun i => (cov i).elim fun j hj => hn j ⟨i,hj⟩⟩

end Slow

def moderate (r : I → ℝ) : Subalgebra ℂ (I → ℂ) where
  carrier := {f | Slow r (fun i => ‖f i‖)}
  add_mem' := fun hf hg => (Slow.add hf hg).mono fun _ => norm_add_le ..
  mul_mem' := fun hf hg => (Slow.mul hf hg (fun _ => norm_nonneg _)).mono
    fun _ => norm_mul_le ..
  zero_mem' := Slow.const ‖(0:ℂ)‖
  one_mem' := Slow.const ‖(1:ℂ)‖
  algebraMap_mem' z := Slow.const ‖z‖

abbrev Modest (r : I → ℝ) := Reg (V:=V) (moderate r)

namespace Modest

variable {r : I → ℝ} {f : I → V}

lemma bound (h : Modest r f) (l : Module.Dual ℂ V) :
    Slow r (fun i => ‖l (f i)‖) := h l

lemma along (h : Modest r f) {J : Type*} (u : J → I) {s}
    (hs : Slow s (fun j => r (u j))) : Modest s (fun j => f (u j)) :=
  fun l => hs.trans ((bound h l).comp u)


lemma cover {J : Type*} [Finite J] (S : J → I → Prop) (cov : ∀ i, ∃ j, S j i)
    (h : ∀ j, Modest (fun i : {i // S j i} => r i.1) (fun i => f i.1)) :
    Modest r f :=
  fun l => Slow.cover S cov (fun j => bound (h j) l)

lemma compact {J : Type*} [TopologicalSpace J] {K : Set J} (hK : IsCompact K)
    {g : J → V} (h : ∀ l : Module.Dual ℂ V, ContinuousOn (l ∘ g) K)
    {u : I → J} (hu : ∀ i, u i ∈ K) : Modest r (fun i => g (u i)) := by
  intro l
  obtain ⟨b,hb⟩ := (hK.image_of_continuousOn (h l).norm).bddAbove
  exact (Slow.const b).mono fun i => hb ⟨_,hu i,rfl⟩

lemma finite (h : (Set.range f).Finite) : Modest r f := by
  intro l
  obtain ⟨b,hb⟩ := (h.image (fun x => ‖l x‖)).bddAbove
  exact (Slow.const b).mono fun i => hb ⟨_,Set.mem_range_self i,rfl⟩

end Modest

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath
