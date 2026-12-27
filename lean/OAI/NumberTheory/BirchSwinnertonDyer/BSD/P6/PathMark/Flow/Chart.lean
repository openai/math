module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath.Splitting
public import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Projectors via right-corrected path frames
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Flow

open BSD.Common.TruncPath Filter Topology
open scoped Matrix

variable {I ι V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Bookkeeping for cochain basis elements. -/
structure Tag (ι : Type*) where
  level : ι → ℕ
  fuel : ι → ℕ

def Tag.high (t : Tag ι) (i) := 0 < t.fuel i

abbrev Capture (V ι : Type*) [AddCommGroup V] [Module ℂ V] := V →ₗ[ℂ] (ι → ℂ)

structure Chart (t : Tag ι) (W : ℕ → Submodule ℂ V) (F : Submodule ℂ V)
    (e : Capture V ι) : Prop where
  bij : Function.Bijective e
  level (n x) : x ∈ W n ↔ ∀ i, t.level i < n → e x i = 0
  high (x) : x ∈ F ↔ ∀ i, t.high i → e x i = 0

variable {t : Tag ι} {W : ℕ → Submodule ℂ V} {F F' K : Submodule ℂ V} {e e' : Capture V ι}

namespace Chart

private lemma level_le (a : Chart t W F e) (b : Chart t W F' e')
    (layer : ∀ i, ∀ x ∈ W (t.level i), e x i = e' x i) (n) :
    F ⊓ W n ≤ (F' ⊓ W n) ⊔ W (n+1) := by
  rintro x ⟨hx, hn⟩
  obtain ⟨y, hy⟩ := b.bij.surjective (e x)
  refine Submodule.mem_sup.mpr ⟨y, ⟨(b.high y).mpr ?_, (b.level _ y).mpr ?_⟩,
    x - y, (b.level _ _).mpr ?_, by abel⟩
  · rw [hy]
    exact (a.high x).mp hx
  · rw [hy]
    exact (a.level n x).mp hn
  · intro i hi
    rw [map_sub, hy, Pi.sub_apply, layer, sub_self]
    rw [a.level]
    exact fun j hj => (a.level n x).mp hn j (by omega)

lemma graded (a : Chart t W F e) (b : Chart t W F' e')
    (layer : ∀ i, ∀ x ∈ W (t.level i), e x i = e' x i) : SameGr W F F' :=
  fun n => le_antisymm (sup_le (a.level_le b layer n) le_sup_right)
    (sup_le (b.level_le a (fun _ _ h => (layer _ _ h).symm) n) le_sup_right)

section
variable [Fintype ι] [DecidableEq ι]

def Low (t : Tag ι) (m : Matrix ι ι ℂ) : Prop :=
  ∀ i j, t.level i ≤ t.level j → m i j = (1 : Matrix ι ι ℂ) i j

private def act (a : Chart t W F e) (m : Matrix ι ι ℂ) : Module.End ℂ V :=
  ((LinearEquiv.ofBijective e a.bij).symm.toLinearMap.comp m.mulVecLin).comp e

omit [DecidableEq ι] in
private lemma act_eval (a : Chart t W F e) (m : Matrix ι ι ℂ) (x) :
    e (a.act m x) = m *ᵥ e x :=
  (LinearEquiv.ofBijective e a.bij).apply_symm_apply _

private lemma raises (a : Chart t W F e) {m} (h : Low t m) :
    Raises W (1 - a.act m) := by
  intro n x hx
  rw [a.level]
  intro i hi
  change e (x - a.act m x) i = _
  rw [map_sub, a.act_eval, Pi.sub_apply, sub_eq_zero]
  nth_rw 1 [← Matrix.one_mulVec (e x)]
  exact Finset.sum_congr rfl fun j _ => by
    change (1 : Matrix ι ι ℂ) i j * e x j = m i j * e x j
    by_cases hj : t.level i ≤ t.level j
    · rw [h i j hj]
    · rw [(a.level n x).mp hx j (by omega), mul_zero, mul_zero]

private lemma Low.mul {l m} (hl : Low t l) (hm : Low t m) : Low t (l * m) := by
  intro i j hi
  rw [← hl i j hi, Matrix.mul_apply, Finset.sum_eq_single j]
  · rw [hm j j le_rfl, Matrix.one_apply_eq, mul_one]
  · intro k _ hk
    by_cases hj : t.level k ≤ t.level j
    · rw [hm k j hj, Matrix.one_apply_ne hk, mul_zero]
    · rw [hl i k (by omega), Matrix.one_apply_ne, zero_mul]
      rintro rfl; exact hj hi
  · simp

structure Link (t : Tag ι) (e e' : Capture V ι) (m : Matrix ι ι ℂ) : Prop where
  low (i j) (h : t.level i ≤ t.level j) : m i j = (1 : Matrix ι ι ℂ) i j
  link (x) : e x = m *ᵥ e' x

private lemma apply_high (a : Chart t W F e) (b : Chart t W F' e')
    {m} (h : Link t e e' m) (s : Matrix ι ι ℂ)
    (hs : ∀ i j, t.high i → ¬t.high j → s i j = 0)
    (x) (hx : x ∈ F) :
    a.act (m*s) x ∈ F' := by
  obtain ⟨y, hy⟩ := b.bij.surjective (s *ᵥ e x)
  have eq : a.act (m*s) x = y := a.bij.injective (by
    rw [act_eval, h.link y, hy, Matrix.mulVec_mulVec])
  rw [eq, b.high, hy]
  intro i hi
  exact Finset.sum_eq_zero fun j _ => by
    change s i j * e x j = _
    by_cases hj : t.high j
    · rw [(a.high x).mp hx j hj, mul_zero]
    · rw [hs i j hi hj, zero_mul]

variable {N : ℕ} (a : Chart t W F e) (fin : FinFil W N) (k : Split W K F)
include a fin k

lemma regAux (A : Subalgebra ℂ (I → ℂ))
    {f : I → Submodule ℂ V} {g : I → Capture V ι} {m : I → Matrix ι ι ℂ}
    (b : ∀ z, Chart t W (f z) (g z)) (k' : ∀ z, Split W K (f z))
    (h : ∀ z, Link t e (g z) (m z))
    (s : I → Matrix ι ι ℂ) (hs : ∀ z, Low t (s z))
    (sep : ∀ z i j, t.high i → ¬t.high j → s z i j = 0)
    (reg : ∀ i j, (fun z => (m z * s z) i j) ∈ A) :
    Reg A (fun z => Split.pr K (f z)) := by
  have : FiniteDimensional ℂ V := FiniteDimensional.of_injective e a.bij.injective
  refine Split.reg_change fin (fun _ => k) k'
    (fun z => a.apply_high (b z) (h z) _ (sep z))
    (fun z => a.raises (Low.mul (h z).low (hs z))) ?_ (Reg.const _)
  apply Reg.of_apply
  intro x
  have w : Reg A (fun z => (m z * s z) *ᵥ e x) := by
    apply Reg.pi
    intro i
    change Reg A (fun z => ∑ j, (m z * s z) i j • e x j)
    exact Reg.sum fun j _ => Reg.smul (reg i j) (Reg.const _)
  exact w.map (LinearEquiv.ofBijective e a.bij).symm.toLinearMap

lemma reg (A : Subalgebra ℂ (I → ℂ))
    {f : I → Submodule ℂ V} {g : I → Capture V ι} {m : I → Matrix ι ι ℂ}
    (b : ∀ z, Chart t W (f z) (g z)) (k' : ∀ z, Split W K (f z))
    (h : ∀ z, Link t e (g z) (m z))
    (r : ∀ i j, (fun z => m z i j) ∈ A) :
    Reg A (fun z => Split.pr K (f z)) :=
  a.regAux fin k A b k' h (fun _ => 1)
    (fun _ _ _ _ => rfl)
    (fun _ i j hi hj => Matrix.one_apply_ne (by rintro rfl; contradiction))
    (by simpa)

omit a fin k

def dot (z : ℂ) (D : Set ℂ) : Subalgebra ℂ (D → ℂ) where
  carrier := {f | ∃ g : ℂ → ℂ, DifferentiableAt ℂ g z ∧ ∀ x : D, g x = f x}
  zero_mem' := ⟨fun _ => 0, differentiableAt_const _, fun _ => rfl⟩
  add_mem' := by
    rintro _ _ ⟨_, ha, ea⟩ ⟨_, hb, eb⟩
    exact ⟨_, ha.add hb, fun x => congrArg₂ (· + ·) (ea x) (eb x)⟩
  mul_mem' := by
    rintro _ _ ⟨_, ha, ea⟩ ⟨_, hb, eb⟩
    exact ⟨_, ha.mul hb, fun x => congrArg₂ (· * ·) (ea x) (eb x)⟩
  algebraMap_mem' x := ⟨fun _ => x, differentiableAt_const _, fun _ => rfl⟩

variable {D : Set ℂ}

lemma dot_out (ho : IsOpen D) (z : D) (f : ℂ → ℂ)
    (h : (fun w : D => f w) ∈ dot z D) : DifferentiableAt ℂ f z := by
  obtain ⟨g, hg, e⟩ := h
  refine hg.congr_of_eventuallyEq ?_
  filter_upwards [ho.mem_nhds z.2] with w hw
  exact (e ⟨w, hw⟩).symm

end

end Chart
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Flow
