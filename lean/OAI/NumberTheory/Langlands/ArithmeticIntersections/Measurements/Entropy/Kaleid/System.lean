module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Kaleid.Syntax
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Kaleid.Hall

/-!
# Equivariant frequency resolution: the kernel statement

The statement's interface uses finite sets of numbered slots.
We always allow an extra argument z; the no-extra version
is obtained by passing 1.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

namespace Kaleid

open Zoom Film Filter
open scoped Topology RealInnerProductSpace

set_option autoImplicit false

open Air

def h (H : ℕ) : ℝ := 1/H
def subdiv (N : ℕ) {H : ℕ} (p : Fin H) : ℝ :=
  ((p.val : ℝ)+1/(N+1:ℝ))*h H

/-- A grid end: e=0 is 0, e=H+1 is 1. -/
def endpt (N H e : ℕ) : ℝ :=
  if e = 0 then 0
  else if lt : e-1 < H then subdiv N ⟨_,lt⟩
  else 1

@[simp] lemma endpt_zero (N H) : endpt N H 0 = 0 := by simp [endpt]

@[simp] lemma endpt_one (N H) : endpt N H (H+1) = 1 := by simp [endpt]

lemma endpt_cut (N) {H} (p : Fin H) :
    endpt N H (p.val+1) = subdiv N p := by simp [endpt]

open Function (update)

/-- A box label. Only values in the relevant slots matter. -/
abbrev Label (H : ℕ) := ℕ → Fin (H+1)

/-- A system for given tube. -/
abbrev Reflect (H : ℕ) (D : Tube) :=
  Finset ℕ → Label H → (ℕ → Air D) → Air D → Air D

variable {H : ℕ} {D : Tube}

/-- The kernel conclusions. `C` is the accuracy constant. -/
structure Exact (N : ℕ) (C : ℝ) (K : Reflect H D) : Prop where
  kernel {s : Finset ℕ} : s.card ≤ N → ∀ b, Kernel s (K s b)
  empty (b x z) : K ∅ b x z = z
  symmetry {s t : Finset ℕ} {b b' x y} :
    s.card ≤ N → t.card ≤ N →
    bag s (fun i => (b i,x i)) = bag t (fun i => (b' i,y i)) →
    K s b x = K t b' y
  step {s : Finset ℕ} : s.card ≤ N → ∀ i ∈ s, ∀ b x z,
    ∑ j, K s (update b i j) x z = K (s.erase i) b x (x i*z)
  loc {s : Finset ℕ} {v a e b x z} :
    s.card ≤ N → 0 < v → Row v s a e x z → K s b x z ≠ 0 →
    ∀ i ∈ s, a i ∈ Set.Icc (endpt N H (b i) - C*h H^2)
      (endpt N H ((b i).val+1) + C*h H^2)

/-- Vary labels on t; keep the other labels. -/
def vary (b : Label H) (t : Finset ℕ) (a : t → Fin (H+1)) : Label H :=
  fun i => if hi : i ∈ t then a ⟨i,hi⟩ else b i

namespace Exact

variable {i : ℕ} {s t : Finset ℕ}

def extend (hi : i ∉ t) :
    (t → Fin (H+1)) × Fin (H+1) ≃ (↥(insert i t) → Fin (H+1)) where
  toFun p j := if hj : j.val ∈ t then p.1 ⟨j,hj⟩ else p.2
  invFun y := (fun j => y ⟨j,Finset.mem_insert_of_mem j.property⟩,
    y ⟨i,Finset.mem_insert_self ..⟩)
  left_inv p := by simp [hi]
  right_inv y := by
    funext j
    obtain ⟨j,hj⟩ := j
    rcases Finset.mem_insert.mp hj with rfl|hj <;> simp_all

lemma vary_insert (hi : i ∉ t) (b : Label H) (a j) :
    vary b (insert i t) (extend hi (a,j)) = update (vary b t a) i j := by
  funext k
  by_cases e : k=i
  · subst k; simp [vary,extend,hi]
  · by_cases l : k∈t <;> simp [vary,extend,e,l]

variable {N : ℕ} {C : ℝ} {K : Reflect H D} (ex : Exact N C K)
include ex

/-- Omit t. -/
theorem marginal (l : s.card ≤ N) (sub : t ⊆ s) (b x z) :
    ∑ a, K s (vary b t a) x z = K (s \ t) b x ((∏ i ∈ t, x i)*z) := by
  induction t using Finset.induction generalizing s z with
  | empty =>
    have e (a) : vary b ∅ a = b := by funext i; simp [vary]
    simp [e]
  | insert i t hi ih =>
    obtain ⟨is,sub⟩ := Finset.insert_subset_iff.mp sub
    rw [← (extend hi).sum_comp,Fintype.sum_prod_type]
    simp_rw [vary_insert,ex.step l i is]
    rw [ih ((Finset.card_le_card (Finset.erase_subset ..)).trans l)
        (Finset.subset_erase.mpr ⟨sub,hi⟩),Finset.prod_insert hi]
    rw [show s \ insert i t = s.erase i \ t by ext; simp; tauto,
      mul_comm (x i) (∏ j ∈ t, x j), mul_assoc]

theorem total (l : s.card ≤ N) (b x z) :
    ∑ a, K s (vary b s a) x z = (∏ i ∈ s, x i)*z := by
  rw [ex.marginal l le_rfl, Finset.sdiff_self, ex.empty]

theorem location {m : ℕ → ℝ} {e : ℝ} {x : ℕ → Air D} {z b} (l : s.card ≤ N)
    (nn : ∀ i ∈ s, 0 ≤ m i) (ne : 0 ≤ e)
    (px : ∀ i ∈ s, Pure (m i) (x i)) (pz : Pure e z)
    {v : ℝ} (tot : (∑ i ∈ s, m i)+e = v) (pos : 0 < v) (nz : K s b x z ≠ 0)
    (i) (hi : i ∈ s) :
    m i / v ∈ Set.Icc (endpt N H (b i) - C*h H^2) (endpt N H ((b i).val+1) + C*h H^2) := by
  apply ex.loc (a := fun j => m j / v) (e := e/v) l pos _ nz i hi
  exact ⟨fun j hj => div_nonneg (nn j hj) pos.le, div_nonneg ne pos.le,
    fun j hj => by rw [div_mul_cancel₀ _ pos.ne']; exact px j hj,
    by rwa [div_mul_cancel₀ _ pos.ne'],
    by rw [← Finset.sum_div,← add_div,tot,div_self pos.ne']⟩

end Exact

/-- Systems varying with tube and scratch. -/
abbrev Device (H : ℕ) := ∀ D, ℕ → Reflect H D

def useDevice (K : Device H) (s : Finset ℕ) (b : Label H) : Loom :=
  fun D k _ => K D k s b

structure Image (N : ℕ) (C : ℝ) (d : ℕ) (K : Device H) : Prop where
  exact (D k) : Exact N C (K D k)
  render {s : Finset ℕ} : s.card ≤ N →
    ∀ b, Perform (h H^5) s d (useDevice K s b)

end Kaleid

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
