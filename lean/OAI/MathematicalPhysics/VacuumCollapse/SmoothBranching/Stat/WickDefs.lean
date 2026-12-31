module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.PacketDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierTensorDefs
public import Mathlib.RingTheory.Polynomial.Hermite.Basic

import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Cost calculus for Wick tensors

This is the vocabulary for the Wick estimates (especially the open bounds of Rf3.2,
and of D5.1–2 in V). It distinguishes three kinds of ports.

* Observable spatial and noise ports that can be wired together.
* An auxiliary adaptive-parameter port; this is always oriented as an input.
* Spatial output after realization, at which we measure the result.

Free noise slots are **labeled**: no symmetrizing them in cost calculations. We use
Wick evaluation `wickEval` (and the short forms `wick1`, ..., `wick5`).
All randomness can be implemented by a single finite family of standard Gaussians
(finite internally); we'll work in a high-probability filter `gauss`.

Arrays `Arr` represent tensors. Slots can be on either side of an operator bound.
To discuss such orientations flexibly and compose bounds we define:

* `Mask I`: choice of outputs and inputs.
* `MaskBd`, `MaskOBd`: operator norm bounds in this orientation.
* `Fac`, `Open`: these bounds with an open adaptive-parameter slot.
* `OpenOp`: such a bound for a family of actual operators.
* `masked`: the corresponding tariff on fields.
* `Wire`: contraction pattern.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Micro Ultra

/-! ## Wick tensors -/

section
variable {K I E F : Type}

/-- Product Hermite polynomial, on labeled slots. -/
def wickWeight [Fintype K] {d : ℕ} (g : K → ℝ) (l : Fin d → K) : ℝ := by
  classical
  exact ∏ k : K,
    ((Polynomial.hermite ((Finset.univ.filter fun i => l i = k).card)).map
      (Int.castRingHom ℝ)).eval (g k)

def slots1 : K ≃ (Fin 1 → K) := (Equiv.funUnique (Fin 1) K).symm

def slotsCons {d : ℕ} (e : I ≃ (Fin d → K)) : K × I ≃ (Fin (d+1) → K) :=
  ((Equiv.refl K).prodCongr e).trans (Fin.consEquiv (fun _ => K))

def slots2 : (K × K) ≃ (Fin 2 → K) := slotsCons slots1
def slots3 : (K × K × K) ≃ (Fin 3 → K) := slotsCons slots2
def slots4 : (K × K × K × K) ≃ (Fin 4 → K) := slotsCons slots3
def slots5 : (K × K × K × K × K) ≃ (Fin 5 → K) := slotsCons slots4

variable [Fintype K] [Fintype I] [AddCommMonoid E] [Module ℝ E]

/-- Evaluate a tensor in Gaussian chaos of degree `d`. Each slot index ranges over
`K` (the index set of the noise); `I` labels the entries of the tensor. -/
def wickEval {d : ℕ} (e : I ≃ (Fin d → K)) (g : K → ℝ) : (I → E) →ₗ[ℝ] E where
  toFun f := ∑ i, wickWeight g (e i) • f i
  map_add' _ _ := by simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    change ∑ i, wickWeight g (e i) • c • f i = c • ∑ i, wickWeight g (e i) • f i
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ => smul_comm ..

abbrev wick1 (g : K → ℝ) : (K → E) →ₗ[ℝ] E := wickEval slots1 g
abbrev wick2 (g : K → ℝ) : (K × K → E) →ₗ[ℝ] E := wickEval slots2 g
abbrev wick3 (g : K → ℝ) : (K × K × K → E) →ₗ[ℝ] E := wickEval slots3 g
abbrev wick4 (g : K → ℝ) : (K × K × K × K → E) →ₗ[ℝ] E := wickEval slots4 g
abbrev wick5 (g : K → ℝ) : (K × K × K × K × K → E) →ₗ[ℝ] E := wickEval slots5 g

theorem wickEval_apply {d : ℕ} (e : I ≃ (Fin d → K)) (g : K → ℝ) (f : I → E) :
    wickEval e g f = ∑ i, wickWeight g (e i) • f i := rfl

theorem map_wickEval [AddCommMonoid F] [Module ℝ F]
    (L : E →ₗ[ℝ] F) {d : ℕ} (e : I ≃ (Fin d → K)) (g : K → ℝ) (f : I → E) :
    L (wickEval e g f) = wickEval e g (fun i => L (f i)) := by
  simp only [wickEval_apply, map_sum, map_smul]

attribute [irreducible] wickEval

end

/-! ## Masks -/

/-- A mask (orientation of tensor ports). Rows = outputs, columns = inputs.

An invariant way of specifying the partition of an index into row and column data
is the rectangular band operation combining row data from the first argument and
column data from the second. -/
structure Mask (I : Type) where
  mix : I → I → I
  self : ∀ i, mix i i = i
  law : ∀ i j k l, mix (mix i j) (mix k l) = mix i l

section
variable {I J K L M : Type}

@[ext] theorem Mask.ext {m n : Mask I} (h : ∀ i j, m.mix i j = n.mix i j) : m = n := by
  cases m
  cases n
  congr
  exact funext fun i => funext (h i)

instance [Subsingleton I] : Subsingleton (Mask I) :=
  ⟨fun _ _ => Mask.ext fun _ _ => Subsingleton.elim ..⟩

def Mask.prod (m : Mask I) (n : Mask J) : Mask (I × J) where
  mix i j := (m.mix i.1 j.1, n.mix i.2 j.2)
  self _ := Prod.ext (m.self _) (n.self _)
  law _ _ _ _ := Prod.ext (m.law ..) (n.law ..)

def Mask.flip (m : Mask I) : Mask I where
  mix i j := m.mix j i
  self := m.self
  law _ _ _ _ := m.law ..

def Mask.pull (m : Mask I) (e : J ≃ I) : Mask J where
  mix i j := e.symm (m.mix (e i) (e j))
  self i := by rw [m.self, Equiv.symm_apply_apply]
  law _ _ _ _ := by rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, m.law]

/-- Single port, `true` means output. E.g. the all-input orientation on any shape
of tensor is `mask false`. -/
def mask : Bool → Mask I
  | false => ⟨fun _ j => j, fun _ => rfl, fun _ _ _ _ => rfl⟩
  | true => ⟨fun i _ => i, fun _ => rfl, fun _ _ _ _ => rfl⟩

def mask2 (i j : Bool) : Mask (I × J) := (mask i).prod (mask j)
def mask3 (i j k : Bool) : Mask (I × J × K) := (mask i).prod (mask2 j k)
def mask4 (i j k l : Bool) : Mask (I × J × K × L) := (mask i).prod (mask3 j k l)
def mask5 (i j k l m : Bool) : Mask (I × J × K × L × M) :=
  (mask i).prod (mask4 j k l m)

/-- The equivalence `e` reshapes tensors into matrices with the outputs as the first
(row) coordinate. -/
def Mask.Splits (m : Mask I) (e : J × K ≃ I) : Prop :=
  m.pull e = mask2 true false

end

/-! ## Costs -/

section
variable {I P : Type}

/-- Operator norm bound after reshaping. -/
def MaskBd (m : Mask I) (f : Arr I) (c : ℝ) : Prop :=
  ∀ ⦃R C : Type⦄ (e : R × C ≃ I), m.Splits e →
    Bd 1 1 (liftK (fun r s => f (e (r,s)))) c

def maskGauge (m : Mask I) : Gauge (Arr I) where
  ball := MaskBd m

/-- Open parameter cost via Hilbert-space factorization.

Install an extra input port for the parameters, a unit-cost vector in which will
specialize our estimate for any one parameter. We ask for this on all finite sets of
parameters. -/
def Fac (m : Mask I) (f : P → Arr I) (c : ℝ) : Prop :=
  ∀ s : Finset P, ∃ (H : Type) (_ : Fintype H) (T : Arr (I × H)),
    MaskBd (m.prod (mask false)) T c ∧
    ∀ p ∈ s, ∃ x : Arr H, Ball 1 x 1 ∧ ∀ i, f p i = ∑ h, T (i,h) * x h

def facGauge (m : Mask I) : Gauge (P → Arr I) where
  ball := Fac m

/-- Cost of an operator family, with orientation in the direction of action on
column vectors if `rev = false`, and reversed otherwise. -/
def FacOp {J : Type} (rev : Bool) (T : P → Op I J) (c : ℝ) : Prop :=
  Fac (mask2 (!rev) rev) (fun p => vecOp (T p)) c ∧ ∀ p, Maps 1 1 (T p)

end

section
variable {I P X : Hy Type}

/-- Asymptotic operator bound. -/
def MaskOBd (b : Budget) (m : Family (Mask I)) (f : Family (Arr I)) (A : Hy ℝ) : Prop :=
  GBound b.Bound (maskGauge m) f A

/-- Asymptotic open bound. -/
def Open (b : Budget) (m : Family (Mask I)) (f : Family (P → Arr I)) (A : Hy ℝ) : Prop :=
  GBound b.Bound (facGauge m) f A

/-- The asymptotic version of `FacOp`. -/
def OpenOp (b : Budget) (rev : Bool) (T : Family (P → Op I X)) (A : Hy ℝ) : Prop :=
  Open b (mask2 (!rev) rev) (fun p => vecOp (T p)) A ∧ Ev (∀ p, Maps 1 1 (T p))

variable [Freq]

/-- Unit cost with one spatial port in orientation `x`.

This variant allows negligible errors measured entrywise in parameter `p` and slot index
`i`, in the ℓ² norm of the spatial port `X`, as in D5.1 ("Representations and negligible
error"). More precisely we ask that at every given precision (any inverse-polynomial-scale
tolerance), the family differs within that tolerance from one of unit open cost. -/
def ApproxOpen (b : Budget) (m : Family (Mask I)) (x : Bool)
    (f : Family (P × I → Arr X)) : Prop :=
  ∀ ε : Hy ℝ, Tame ε → ∃ g : Family (P → Arr (I × X)),
    Open b (m.prod (mask x)) g 1 ∧
    Ev (∀ p i, Ball 1 (f (p,i) - fun z => g p (i,z)) |ε|)

/-- The least tariff charging unit cost (or less) on the given families. -/
def Tariff.generated {b : Budget} (base : ∀ {X : Hy Type}, Family (I → Arr X) → Prop) :
    Tariff b I where
  Accept f :=
    ∀ t : Tariff b I, (∀ {Y : Hy Type} (g : Family (I → Arr Y)), base g → t.Accept g) →
      t.Accept f
  free h t _ := t.free h
  congr hf heq t ht := t.congr (hf t ht) heq
  map hf hT t ht := t.map (hf t ht) hT
  convex f s w hn hw h t ht := t.convex f s w hn hw fun j hj => h j hj t ht

/-- Open-parameter mask tariff. Use with `b ≤ subpow` (or as specified)
and testable index types. Then its acceptance predicate will be just `ApproxOpen`.

`P`: parameter slot; `I`: slot index (e.g., labels of noise slots); `x`: spatial orientation
(`true` output). For the **white** bound use `masked b (mask false) true`. -/
def masked (b : Budget) (m : Family (Mask I)) (x : Bool) : Tariff b (P × I) :=
  Tariff.generated (ApproxOpen b m x)

attribute [irreducible] masked

end

/-! ## Wiring -/

/-- Pattern for combining tensors on `I` and `J` into one on `K`, contracting an edge
with labels `C`. For instance, `I = L × C`, `J = R × C`, `K = L × R` and identity maps. -/
structure Wire (I J K C : Type) where
  L : Type
  R : Type
  left : L × C ≃ I
  right : R × C ≃ J
  both : L × R ≃ K

namespace Wire

variable {I J K C : Type}

def leftLabel (w : Wire I J K C) (k : K) (c : C) : I := w.left ((w.both.symm k).1,c)
def rightLabel (w : Wire I J K C) (k : K) (c : C) : J := w.right ((w.both.symm k).2,c)

/-- Compatibility with masks and existence of an acyclic orientation, with the two
tensors additionally connected to a vertex by spatial ports of orientations `x` and
`y` (at the tensor end; the vertex sees opposite orientations). -/
def Oriented (w : Wire I J K C) (a : Mask I) (b : Mask J) (r : Mask K)
    (x y : Bool) : Prop :=
  ∃ (l : Mask w.L) (t : Mask w.R) (send : Bool),
    a.pull w.left = l.prod (mask send) ∧
    b.pull w.right = t.prod (mask (!send)) ∧
    r.pull w.both = l.prod t ∧
    (x ≠ y → send = x)

/-- Execute the contraction, given the value for each pair of labels. -/
def run [Fintype C] {E : Type} [AddCommMonoid E]
    (w : Wire I J K C) (h : I → J → E) (k : K) : E :=
  ∑ c, h (w.leftLabel k c) (w.rightLabel k c)

end Wire

/-! ## High probability -/

open MeasureTheory Filter

/-- Standard normal measure. -/
def gaussOne : Measure ℝ :=
  volume.withDensity (fun x => ENNReal.ofReal
    ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (- (x^2) / 2)))

instance : IsProbabilityMeasure gaussOne := by
  have he : gaussOne = ProbabilityTheory.gaussianReal 0 1 := by
    rw [ProbabilityTheory.gaussianReal_of_var_ne_zero _ one_ne_zero]
    simp only [gaussOne, ProbabilityTheory.gaussianPDF_def, ProbabilityTheory.gaussianPDFReal,
      NNReal.coe_one, mul_one, sub_zero]
  rw [he]
  infer_instance

/-- Law of i.i.d. standard real Gaussians. -/
def gaussLaw (K : Type) [Fintype K] : Measure (K → ℝ) :=
  Measure.pi (fun _ => gaussOne)

instance (K : Type) [Fintype K] : IsProbabilityMeasure (gaussLaw K) := by
  unfold gaussLaw; infer_instance

section
variable {K : Type} [Fintype K] {D : ℝ}

/-- Failure probability at most `exp(-q max(1,D))`. -/
def GaussGood (D : ℝ) (q : ℕ) (S : Set (K → ℝ)) : Prop :=
  (gaussLaw K).real Sᶜ ≤ Real.exp (-((q : ℝ) * max 1 D))

theorem GaussGood.univ (q : ℕ) : GaussGood D q (Set.univ (α := K → ℝ)) := by
  rw [GaussGood, Set.compl_univ, measureReal_empty]
  exact (Real.exp_pos _).le

theorem GaussGood.nonempty {S : Set (K → ℝ)} (h : GaussGood D 1 S) : S.Nonempty := by
  by_contra! hempty
  have he : (gaussLaw K).real Set.univ = 1 := by simp
  rw [GaussGood, hempty, Set.compl_empty, he, Nat.cast_one, one_mul] at h
  exact not_le.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos
    (lt_of_lt_of_le one_pos (le_max_left ..)))) h

theorem GaussGood.inter {q : ℕ} {S T : Set (K → ℝ)}
    (h : GaussGood D (q+1) S) (g : GaussGood D (q+1) T) :
    GaussGood D q (S ∩ T) := by
  rw [GaussGood, Set.compl_inter]
  refine (measureReal_union_le _ _).trans ((add_le_add h g).trans ?_)
  have e : (2 : ℝ) ≤ Real.exp (max 1 D) := by
    rw [← one_add_one_eq_two]
    exact (add_le_add_left (le_max_left ..) _).trans (Real.add_one_le_exp _)
  rw [← two_mul]
  refine (mul_le_mul_of_nonneg_right e (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
    neg_add_rev, ← add_assoc, add_neg_cancel, zero_add]

end

section
variable {K : Hy Type} [∀ [UIdx], Fintype K] {D : Hy ℝ}

/-- High-probability filter for a given exponent budget.

For each standard tail parameter we ask for *some* internal event of the
corresponding high probability on which our claim holds. This lets us
state the claims with external estimates, e.g., up to a standard constant,
without asking for a uniform constant over all tail parameters. -/
def gauss (K : Hy Type) [∀ [UIdx], Fintype K] (D : Hy ℝ) :
    Filter (Family (K → ℝ)) where
  sets := {B | ∀ q : ℕ, ∃ S : Family (Set (K → ℝ)), Ev (GaussGood D q S) ∧
    ∀ g : Family (K → ℝ), Ev (g ∈ S) → @g ∈ B}
  univ_sets := fun q => ⟨Set.univ, .of_forall (.univ q), fun _ _ => Set.mem_univ _⟩
  sets_of_superset := fun h sub q => by
    obtain ⟨S, hS, hs⟩ := h q
    exact ⟨@S, hS, fun g hg => sub (hs @g hg)⟩
  inter_sets := fun h k q => by
    obtain ⟨S, hS, hs⟩ := h (q+1)
    obtain ⟨T, hT, ht⟩ := k (q+1)
    refine ⟨S ∩ T, ?_, fun g hg => ⟨hs @g ?_, ht @g ?_⟩⟩
    · filter_upwards [hS, hT] with _ h1 h2 using h1.inter h2
    · filter_upwards [hg] with _ hg using hg.1
    · filter_upwards [hg] with _ hg using hg.2

theorem eventually_gauss {B : Family (K → ℝ) → Prop} :
    (∀ᶠ g in gauss K D, B g) ↔
    ∀ q : ℕ, ∃ S : Family (Set (K → ℝ)), Ev (GaussGood D q S) ∧
      ∀ g : Family (K → ℝ), Ev (g ∈ S) → B g := Iff.rfl

instance : (gauss K D).NeBot := by
  rw [Filter.neBot_iff, ne_eq, ← Filter.empty_mem_iff_bot]
  intro h
  obtain ⟨S, hS, hs⟩ := h 1
  have hex : Ev (∃ g, g ∈ S) := by
    filter_upwards [hS] with _ h1 using h1.nonempty
  obtain ⟨g, hg⟩ := ev_exists'.mp hex
  exact hs g hg

private theorem good_diagonal {I : Type} [Fintype I] {d : ℝ}
    (n q : ℕ) (s : ℕ → Set (I → ℝ)) (h : ∀ i, GaussGood d (q+i+1) (s i)) :
    ∃ t : Set (I → ℝ), GaussGood d q t ∧ ∀ i < n, t ⊆ s i := by
  induction n generalizing q s with
  | zero => exact ⟨Set.univ, .univ _, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ n ih =>
    have h' (i) : GaussGood d (q+1+i+1) (s (i+1)) := by
      rw [show q+1+i+1 = q+(i+1)+1 by omega]
      exact h _
    obtain ⟨t, ht, sub⟩ := ih (q+1) (fun i => s (i+1)) h'
    refine ⟨s 0 ∩ t, (h 0).inter ht, ?_⟩
    rintro (_|i) hi _ hg
    · exact hg.1
    · exact sub i (Nat.lt_of_succ_lt_succ hi) hg.2

private theorem gauss_everywhere {B : Set (Family (K → ℝ))}
    (h : B ∈ gauss K D) (q : ℕ) :
    ∃ s : Family (Set (K → ℝ)), (∀ [UIdx], GaussGood D q s) ∧
      ∀ g : Family (K → ℝ), Ev (g ∈ s) → @g ∈ B := by
  classical
  obtain ⟨s, hs, h⟩ := h q
  refine ⟨if GaussGood D q s then s else Set.univ, ?_, ?_⟩
  · intro i
    change GaussGood D q (if GaussGood D q s then s else Set.univ)
    split
    · assumption
    · exact .univ _
  · intro g hg
    apply h
    filter_upwards [hs, hg] with _ h1 h2
    rwa [ite_eq_left h1] at h2

instance : CountableInterFilter (gauss K D) where
  countable_sInter_mem S hc h := by
    rcases Set.eq_empty_or_nonempty S with hS | hS
    · rw [hS, Set.sInter_empty]
      exact univ_mem
    obtain ⟨B, rfl⟩ := hc.exists_eq_range hS
    rw [Set.sInter_range]
    intro q
    -- Intersect the good events through an unlimited index. First ensure that their
    -- failure-bounds hold on every component, so they sum as required.
    choose s hs h using fun i => gauss_everywhere (h (B i) (Set.mem_range_self i)) (q+i+1)
    have ex : Ev (∃ t : Set (K → ℝ), GaussGood D q t ∧
        ∀ i < UIdx.index + 1, t ⊆ s i) :=
      .of_forall (good_diagonal _ _ (fun i => s i) (fun i => hs i))
    obtain ⟨t, ht⟩ := ev_exists'.mp ex
    refine ⟨t, ev_and.mp ht |>.1, fun g hg => Set.mem_iInter.mpr fun i => h i g ?_⟩
    filter_upwards [ht, ev_index i, hg] with _ ht hi hg
    exact ht.2 i (Nat.lt_succ_of_le hi) hg

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat
