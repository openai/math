module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.FiniteTestAPI
import OAI.NumberTheory.Langlands.Profile.Cell.CellOps

/-! Basic finite test operations, in particular subdivision of charges
over a list of requests with arbitrarily small errors. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Filter _root_.MeasureTheory TimeGroup
open scoped Topology ENNReal
open scoped NNReal Ac

namespace FiniteTest

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [Group G] [IsTopologicalGroup G] [CompactSpace G]
  {R : Arith} {P : PrimePlaces R} {A : R.Bundle}

lemma Request.coe_mass (i : Request G A) : (i.mass : ℝ) = i.f.mass := rfl

namespace Trial

variable (q r : Trial G A) (i : Request G A)

@[simp] lemma tilt_nil : tilt ([] : Trial G A) = [] := rfl
@[simp] lemma tilt_cons : tilt (i :: q) = (i.mass, i.target) :: q.tilt := rfl
@[simp] lemma tilt_append : tilt (q ++ r) = q.tilt ++ r.tilt := List.map_append

@[simp] lemma uses_tilt (p : A.Cut → Prop) : q.tilt.Uses p ↔ ∀ i ∈ q, p i.target := by
  simp [tilt, CutTilt.Uses]

lemma valid_iff {s : Sample P G} : q.Valid s ↔ q.tilt.Uses (s.Core A) :=
  (q.uses_tilt _).symm

@[simp] lemma error_nil (e : Request G A → ℝ) : error [] e = 0 := rfl
@[simp] lemma error_cons (e : Request G A → ℝ) :
    error (i :: q) e = i.mass * e i + q.error e := by simp [error]
@[simp] lemma error_append (e : Request G A → ℝ) :
    error (q ++ r) e = q.error e + r.error e := by simp [error]

lemma error_le (e : Request G A → ℝ) {c : ℝ} (h : ∀ i ∈ q, e i ≤ c) :
    q.error e ≤ q.tilt.weightSum * c := by
  induction q with
  | nil => simp
  | cons i q ih =>
    rw [error_cons, tilt_cons, CutTilt.weightSum_cons, add_mul]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (h i List.mem_cons_self) i.mass.coe_nonneg)
      (ih (fun j hj => h j (List.mem_cons_of_mem _ hj)))

@[simp] lemma squares_nil : squares ([] : Trial G A) = 0 := rfl

open Classical in
@[simp] lemma squares_cons :
    squares (i :: q) = (if i.target = ⊥ then 0 else (i.mass : ℝ)^2) + q.squares := by
  simp [squares]

@[simp] lemma squares_append :
    squares (q ++ r) = q.squares + r.squares := by simp [squares]

lemma squares_nonneg : 0 ≤ q.squares := by
  induction q with
  | nil => simp
  | cons i q ih =>
    rw [squares_cons]
    exact add_nonneg (by split <;> [exact le_rfl; exact sq_nonneg _]) ih

lemma squares_le {c : ℝ} (h : ∀ i ∈ q, (i.mass : ℝ) ≤ c) :
    q.squares ≤ q.tilt.weightSum * c := by
  induction q with
  | nil => simp
  | cons i q ih =>
    rw [squares_cons, tilt_cons, CutTilt.weightSum_cons, add_mul]
    refine add_le_add ?_ (ih (fun j hj => h j (List.mem_cons_of_mem _ hj)))
    rw [sq]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (h i List.mem_cons_self) i.mass.coe_nonneg)
    split
    · exact mul_self_nonneg _
    · exact le_rfl

end Trial

namespace Placement

omit [CompactSpace G]

variable (p p' : Placement G A) (i : Placed G A)

section
omit [Group G] [BorelSpace G] [IsTopologicalGroup G]

@[simp] lemma trial_nil : trial ([] : Placement G A) = [] := rfl

@[simp] lemma trial_cons : trial (i :: p) = i.toRequest :: p.trial := rfl

@[simp] lemma trial_append : trial (p ++ p') = p.trial ++ p'.trial := List.map_append

lemma forall_mem_trial (q : Request G A → Prop) :
    (∀ x ∈ p.trial, q x) ↔ ∀ x ∈ p, q x.toRequest := by simp [trial]

end

variable (k : KernelSource R G) (s : Sample P G) (v : ℝ)

@[simp] lemma cut_nil : cut ([] : Placement G A) k s v = ⊤ := rfl
@[simp] lemma cut_cons : cut (i :: p) k s v = i.cut k s v ⊓ p.cut k s v := rfl
@[simp] lemma cut_append : cut (p ++ p') k s v = p.cut k s v ⊓ p'.cut k s v := by
  induction p <;> simp [*, inf_assoc]

lemma le_cut (x : Sb (A.gen ⊗ₒ (k.T v).gen)) :
    x ≤ p.cut k s v ↔ ∀ i ∈ p, x ≤ i.cut k s v := by
  induction p <;> simp [*]

lemma cut_le {i : Placed G A} (h : i ∈ p) : p.cut k s v ≤ i.cut k s v :=
  (p.le_cut k s v _).mp le_rfl i h

end Placement

namespace Trial

/-- Subdivision of charges (with targets amongst the given ones). -/
structure Splits (q : Trial G A) (J : CutTilt A.Cut) : Prop where
  uses (p : A.Cut → Prop) (h : J.Uses p) : ∀ i ∈ q, p i.target
  sum (f : A.Cut → ℝ) :
    q.error (f ∘ Request.target) = (J.map fun t => t.1 * f t.2).sum

variable {q r : Trial G A} {J K : CutTilt A.Cut}

lemma Splits.append (hq : q.Splits J) (hr : r.Splits K) : Splits (q ++ r) (J ++ K) where
  uses p h := by
    simp only [List.mem_append, or_imp, forall_and]
    rw [CutTilt.uses_append] at h
    exact ⟨hq.uses _ h.1, hr.uses _ h.2⟩
  sum f := by rw [error_append, hq.sum, hr.sum, List.map_append, List.sum_append]

lemma Splits.valid {s : Sample P G} (hq : q.Splits J) (h : J.Uses (s.Core A)) : q.Valid s :=
  hq.uses _ h

lemma Splits.weight (hq : q.Splits J) : q.tilt.weightSum = J.weightSum := by
  simpa [tilt, CutTilt.weightSum, error, Function.comp_def] using hq.sum (fun _ => 1)

lemma Splits.charges_refMap {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
    (hq : q.Splits J) (f : A.Cut → L) :
    (q.tilt.refMap f).charges = (J.refMap f).charges := by
  ext x
  rw [CutTilt.charges_apply, CutTilt.charges_apply]
  have : (q.tilt.refMap f).charge x = (J.refMap f).charge x := by
    simpa [tilt, error, CutTilt.charge, CutTilt.refMap, Function.comp_def]
      using hq.sum (fun y => gap x (f y))
  rw [this]

lemma Splits.charges [Arith.Coherent R] (hq : q.Splits J) : q.tilt.charges = J.charges := by
  simpa using hq.charges_refMap id

lemma splits_replicate (n : ℕ) (i : Request G A) (t : ℝ≥0) (h : n * (i.mass : ℝ) = t) :
    Splits (List.replicate n i) [(t, i.target)] where
  uses p hp _ hi := by simpa [List.eq_of_mem_replicate hi] using hp _ List.mem_cons_self
  sum f := by simp [error, ← mul_assoc, h]

end Trial

/-- A request by an open-cell layer. -/
def Request.Layer (i : Request G A) : Prop :=
  ∃ (U : Profile.Cell G) (t : ℝ), IsOpen (U : Set (TimeGroup G)) ∧ 0 ≤ t ∧ i.f = U.layer t

omit [BorelSpace G] [Group G] [IsTopologicalGroup G] [CompactSpace G] in
lemma Request.Layer.lsc {i : Request G A} (h : i.Layer) : LowerSemicontinuous i.f := by
  obtain ⟨U,t,hU,_,he⟩ := h
  rw [he]
  exact U.lsc_layer hU t

namespace Small

variable [T2Space G] [SecondCountableTopology G]
  {e : Request G A → ℝ} {s : Sample P G} {J : CutTilt A.Cut}

lemma subdivide (he : Small s e) (hJ : J.Uses (s.Core A))
    {U : Set (Profile G)} (hU : U ∈ Profile.thin G) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : Trial G A, q.Splits J ∧ ∀ i ∈ q, i.Layer ∧ i.f ∈ U ∧ e i ≤ ε ∧ (i.mass : ℝ) ≤ ε := by
  induction J with
  | nil =>
    exact ⟨[], ⟨by simp, by simp⟩, by simp⟩
  | cons p J ih =>
    rw [CutTilt.uses_cons] at hJ
    obtain ⟨q, hq, hgood⟩ := ih hJ.2
    have hf : ∀ᶠ f in Profile.thin G, f ∈ U ∧ e ⟨p.2,f⟩ ≤ ε :=
      inter_mem hU ((he.small hJ.1).eventually (ge_mem_nhds hε))
    obtain ⟨V,t,n,ho,ht,hn,hm,hf,he⟩ := Profile.Cell.exists_repeat_layer hf hε p.1.coe_nonneg
    let i : Request G A := ⟨p.2, V.layer t⟩
    refine ⟨List.replicate n i ++ q, (Trial.splits_replicate n i p.1 hn).append hq, ?_⟩
    intro j hj
    rcases List.mem_append.mp hj with h|h
    · rw [List.eq_of_mem_replicate h]
      exact ⟨⟨V,t,ho,ht,rfl⟩,hf,he,hm⟩
    · exact hgood j h

/-- Subdivision making both errors arbitrarily small, in an arbitrary
thin regime, with open-cell layers. -/
lemma subdivide_small (he : Small s e) (hJ : J.Uses (s.Core A))
    {U : Set (Profile G)} (hU : U ∈ Profile.thin G) (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : Trial G A, q.Splits J ∧ q.error e ≤ ε ∧ C * √q.squares ≤ ε ∧
      ∀ i ∈ q, i.Layer ∧ i.f ∈ U := by
  have h : Tendsto (fun δ : ℝ => J.weightSum * δ) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using
      (show Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) from tendsto_id.mono_left nhdsWithin_le_nhds).const_mul J.weightSum
  have h' : Tendsto (fun δ => |C| * √(J.weightSum * δ)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero, Real.sqrt_zero] using h.sqrt.const_mul |C|
  obtain ⟨δ,hδ,he',hs'⟩ := (eventually_mem_nhdsWithin.and
    ((h.eventually (ge_mem_nhds hε)).and (h'.eventually (ge_mem_nhds hε)))).exists
  obtain ⟨q,hq,hgood⟩ := he.subdivide hJ hU (show 0 < δ from hδ)
  rw [← hq.weight] at he' hs'
  refine ⟨q,hq,(q.error_le _ fun i hi => (hgood i hi).2.2.1).trans he', ?_,
    fun i hi => ⟨(hgood i hi).1,(hgood i hi).2.1⟩⟩
  exact le_trans (mul_le_mul (le_abs_self _) (Real.sqrt_le_sqrt
    (q.squares_le fun i hi => (hgood i hi).2.2.2)) (Real.sqrt_nonneg _) (abs_nonneg _)) hs'

end Small

end FiniteTest
end OAI.NumberTheory.Langlands.ArithmeticIntersections
