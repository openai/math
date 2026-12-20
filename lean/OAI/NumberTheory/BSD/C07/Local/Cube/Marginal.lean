module

public import OAI.NumberTheory.BSD.C12.Test.Pos
public import OAI.NumberTheory.BSD.C09.Wave.Phase
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Small cells in phase space

We will have finitely additive charges on rectangles in
phase space squared, with constraints on their margins. This file
treats one margin: if a finitely additive real quantity is bounded
above on every cell by a mean square residual minimized over
representatives, it's nonpositive on compacts.

Only the consequence of integral formulas we need is axiomatized
as a definition here (`Marginal`).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C07.Local

open MeasureTheory Set
open scoped Quaternion


structure FA {X : Type*} [MeasurableSpace X] {A : Type*} [Add A]
    (f : Set X → A) : Prop where
  union {s t} (hs : MeasurableSet s) (ht : MeasurableSet t) (h : Disjoint s t) :
    f (s ∪ t) = f s + f t

theorem FA.empty {X : Type*} [MeasurableSpace X] {A : Type*} [AddGroup A]
    {f : Set X → A} (h : FA f) : f ∅ = 0 := by
  simpa using h.union .empty .empty (by simp)

theorem FA.add {X : Type*} [MeasurableSpace X] {A : Type*} [AddCommSemigroup A]
    {f g : Set X → A} (h : FA f) (k : FA g) : FA (fun s => f s + g s) where
  union hs ht d := by rw [h.union hs ht d, k.union hs ht d, add_add_add_comm]

/-- Bound by local checks, using a finite subcover. -/
private theorem FA.bound_compact
    {X : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    {f g : Set X → ℝ} (hf : FA f) (hg : FA g)
    {s : Set X} (hs : IsCompact s) (U : s → Set X)
    (op : ∀ i, IsOpen (U i)) (mem : ∀ i : s, (i : X) ∈ U i)
    (loc : ∀ i, ∀ t, MeasurableSet t → t ⊆ s → t ⊆ U i → f t ≤ g t) :
    f s ≤ g s := by
  classical
  have sub : s ⊆ ⋃ i, U i := fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩, mem _⟩
  obtain ⟨a,ha⟩ := hs.elim_finite_subcover U op sub
  suffices h : ∀ b : Finset s, ∀ t, MeasurableSet t → t ⊆ s →
      t ⊆ ⋃ i ∈ b, U i → f t ≤ g t from h a s hs.measurableSet .rfl ha
  intro b
  induction b using Finset.induction_on with
  | empty =>
    intro t ht hts h
    simp at h
    rw [h, hf.empty, hg.empty]
  | @insert i b _ ih =>
    intro t ht hts h
    rw [Finset.set_biUnion_insert] at h
    have m := (op i).measurableSet
    rw [← inter_union_sdiff t (U i), hf.union (ht.inter m) (ht.diff m) disjoint_inf_sdiff,
        hg.union (ht.inter m) (ht.diff m) disjoint_inf_sdiff]
    exact add_le_add
      (loc i _ (ht.inter m) (inter_subset_left.trans hts) inter_subset_right)
      (ih _ (ht.diff m) (sdiff_subset.trans hts) (fun _ hx => Or.resolve_left (h hx.1) hx.2))

abbrev Phase := Z ⊤

def err (y x : Axis) (a : Phase) : QRow :=
  y.qrow - a.mark • x.qrow

def Marginal (y x : Axis) (K : Set Phase → QPair) : Prop :=
  ∃ m : Set Phase → ℝ, FA m ∧
    ∀ (a : Phase) (ε : ℝ), ∀ s, MeasurableSet s →
      (∀ w : Phase, w ∈ s → ‖w.mark - a.mark‖^2 ≤ ε) →
      (K s).diag (err y x a) ≤ ε * m s

namespace Marginal

variable {y x : Axis} {K L : Set Phase → QPair}

theorem congr (h : Marginal y x K)
    (e : ∀ s, MeasurableSet s → ∀ a,
      (K s).diag (err y x a) = (L s).diag (err y x a)) :
    Marginal y x L := by
  obtain ⟨m,hm,b⟩ := h
  exact ⟨m,hm,fun a ε s hs d => (e s hs a).symm.trans_le (b a ε s hs d)⟩

theorem zero : Marginal y x (fun _ => 0) :=
  ⟨fun _ => 0, ⟨fun _ _ _ => (zero_add _).symm⟩, by intros; simp [QPair.diag]⟩

theorem add (h : Marginal y x K) (k : Marginal y x L) :
    Marginal y x (fun s => K s + L s) := by
  obtain ⟨m,hm,b⟩ := h
  obtain ⟨m',hm',b'⟩ := k
  refine ⟨_,hm.add hm',fun a ε s hs d => ?_⟩
  rw [QPair.diag, QPair.add_apply, Quaternion.re_add, mul_add]
  exact add_le_add (b a ε s hs d) (b' a ε s hs d)

theorem of_integral
    (μ : Measure Phase) [IsFiniteMeasure μ] {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ s, MeasurableSet s → ∀ a,
      (K s).diag (err y x a) = r * ∫ w in s, ‖w.mark - a.mark‖^2 ∂μ) :
    Marginal y x K := by
  refine ⟨(fun s => r * μ.real s), ⟨?_⟩, ?_⟩
  · intro s t _ ht d
    rw [measureReal_union d ht, mul_add]
  intro a ε s hs d
  rw [h s hs, mul_left_comm ε]
  apply mul_le_mul_of_nonneg_left _ hr
  rw [mul_comm ε, ← smul_eq_mul, ← setIntegral_const]
  exact integral_mono_of_nonneg
    (.of_forall fun _ => sq_nonneg _) (integrable_const ε)
    ((ae_restrict_mem hs).mono d)

open Filter Topology

theorem vanish (h : Marginal y x K)
    {v : Set Phase → ℝ} (hv : FA v) {s : Set Phase} (hs : IsCompact s)
    (b : ∀ a ∈ s, ∀ t, MeasurableSet t → t ⊆ s →
      v t ≤ (K t).diag (err y x a)) :
    v s ≤ 0 := by
  obtain ⟨m,hm,k⟩ := h
  have lim : Tendsto (fun ε : ℝ => ε * m s) (𝓝[>] 0) (𝓝 0) := by
    have lim : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using lim.mul_const (m s)
  apply ge_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin] with ε (he : 0 < ε)
  have hg : FA (fun t => ε * m t) := ⟨fun h h' d => by rw [hm.union h h' d, mul_add]⟩
  apply hv.bound_compact hg hs (fun i => {w | ‖w.mark - i.val.mark‖^2 < ε})
  · intro i
    exact isOpen_lt (by fun_prop) continuous_const
  · intro i; simpa using he
  intro i t ht sub d
  exact (b i.val i.property t ht sub).trans
    (k i.val ε t ht (fun _ hw => le_of_lt (d hw)))

end Marginal
end OAI.NumberTheory.BSD.C07.Local
