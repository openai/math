module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bose
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.FrequencyDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.TF.TFKind

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H

open Flat Filter MeasureTheory
open scoped RealInnerProductSpace

/-!
Piecewise linear mask built out of clauses, each a nonempty list
of pairs. The profile is the minimum of clause profiles.

A proper mask has a distinguished minimal clause at zero, called the
test. We permit ties there provided affine pairs attaining them are
identical to the dominant pair in each row clause they tie with. (So
a tent scaled to size zero is still proper.)

Sign convention: in the test we tap the target plus the sum of the
row variables. Thus tents yield positive translation.
-/

@[ext]
structure Clause (E : Type) where
  head : Pair E
  tail : List (Pair E)

@[ext]
structure Mask (E I : Type) where
  test : Clause E
  row : I → Clause E

variable {E F I K R Λ P : Type}

/-- Domination near zero -/
def Pair.Beats (b a : Pair E) : Prop := a.2 < b.2 ∨ a = b

namespace Clause

def single (a : Pair E) : Clause E := ⟨a,[]⟩

@[simp] lemma single_head (a : Pair E) : (single a).head = a := rfl
@[simp] lemma single_tail (a : Pair E) : (single a).tail = [] := rfl

variable (c : Clause E)

def pairs : List (Pair E) := c.head :: c.tail

@[simp] lemma single_pairs (a : Pair E) : (single a).pairs = [a] := rfl
@[simp] lemma mem_pairs (a) : a ∈ c.pairs ↔ a = c.head ∨ a ∈ c.tail := List.mem_cons

open Classical in
def set : Finset (Pair E) := c.pairs.toFinset

@[simp] lemma mem_set (a) : a ∈ c.set ↔ a ∈ c.pairs := by classical simp [set]
lemma nonempty : c.set.Nonempty := ⟨c.head,by simp⟩

def Proper : Prop := ∀ a ∈ c.tail, c.head.Beats a

@[simp] lemma proper_single (a : Pair E) : (single a).Proper := by simp [Proper]

def map (f : Pair E → Pair F) (c : Clause E) : Clause F :=
  ⟨f c.head,c.tail.map f⟩

@[simp] lemma map_head (f : Pair E → Pair F) : (c.map f).head = f c.head := rfl
@[simp] lemma map_tail (f : Pair E → Pair F) : (c.map f).tail = c.tail.map f := rfl
@[simp] lemma map_pairs (f : Pair E → Pair F) : (c.map f).pairs = c.pairs.map f := rfl
@[simp] lemma map_single (f : Pair E → Pair F) (a) : map f (single a) = single (f a) := rfl

def Interp [PseudoMetricSpace E] (u : ℝ) (a b c : Clause E) : Prop :=
  Pair.Interp u a.head b.head c.head ∧ Zip3 (Pair.Interp u) a.tail b.tail c.tail

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def profile (q : E) : ℝ := c.set.sup' c.nonempty (fun a => a.eval q)

lemma profile_le (q) (x) : c.profile q ≤ x ↔ ∀ a ∈ c.pairs, a.eval q ≤ x := by
  simp only [profile,Finset.sup'_le_iff,mem_set]

lemma le_profile (q) (x) : x ≤ c.profile q ↔ ∃ a ∈ c.pairs, x ≤ a.eval q := by
  simp only [profile,Finset.le_sup'_iff,mem_set]

lemma head_le (q) : c.head.eval q ≤ c.profile q :=
  (le_profile ..).mpr ⟨_,by simp,le_rfl⟩

lemma exists_profile (q) : ∃ a ∈ c.pairs, c.profile q = a.eval q := by
  simpa only [profile,mem_set] using Finset.exists_mem_eq_sup' c.nonempty (fun a => a.eval q)

@[simp] lemma single_profile (a : Pair E) (q) : (single a).profile q = a.eval q := by
  obtain ⟨b,h,e⟩ := (single a).exists_profile q
  simpa [show b = a by simpa using h] using e

@[fun_prop] lemma continuous_profile : Continuous c.profile :=
  Continuous.finset_sup'_apply _ (fun _ _ => Pair.continuous_eval _)

lemma Proper.profile_zero {c : Clause E} (h : c.Proper) : c.profile 0 = c.head.2 := by
  rw [←Pair.eval_zero]
  refine le_antisymm ((profile_le ..).mpr (fun a ha => ?_)) (c.head_le _)
  rcases (mem_pairs ..).mp ha with rfl|ha
  · exact le_rfl
  rcases h a ha with h|rfl
  · simpa using h.le
  exact le_rfl

end Clause

namespace Mask

def map (f : Pair E → Pair F) (M : Mask E I) : Mask F I :=
  ⟨M.test.map f, fun i => (M.row i).map f⟩

variable (M : Mask E I)

@[simp] lemma map_test (f : Pair E → Pair F) : (map f M).test = M.test.map f := rfl
@[simp] lemma map_row (f : Pair E → Pair F) (i) : (map f M).row i = (M.row i).map f := rfl

/-- Proper for pricing rules -/
structure Proper : Prop where
  row (i) : (M.row i).Proper
  beats (i) : ∀ a ∈ M.test.pairs, (M.row i).head.Beats a

def Interp [PseudoMetricSpace E] (u : ℝ) (a b c : Mask E I) : Prop :=
  Clause.Interp u a.test b.test c.test ∧ ∀ i, Clause.Interp u (a.row i) (b.row i) (c.row i)

def clause : Option I → Clause E
  | none => M.test
  | some i => M.row i

@[simp] lemma clause_none : M.clause none = M.test := rfl
@[simp] lemma clause_some (i) : M.clause (some i) = M.row i := rfl
@[simp] lemma map_clause (f : Pair E → Pair F) (i) :
    (map f M).clause i = (M.clause i).map f := by cases i <;> rfl

section
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype I]

def profile (q : E) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun i => (M.clause i).profile q

lemma le_profile (q) (x) : x ≤ M.profile q ↔ ∀ i, x ≤ (M.clause i).profile q := by
  simp only [profile,Finset.le_inf'_iff,Finset.mem_univ,true_implies]

lemma le_profile' (q) (x) :
    x ≤ M.profile q ↔ x ≤ M.test.profile q ∧ ∀ i, x ≤ (M.row i).profile q := by
  simp [le_profile, Option.forall]

lemma profile_le (q) (x) : M.profile q ≤ x ↔ ∃ i, (M.clause i).profile q ≤ x := by
  simp only [profile,Finset.inf'_le_iff,Finset.mem_univ,true_and]

lemma le_clause (q) (i) : M.profile q ≤ (M.clause i).profile q :=
  (le_profile ..).mp le_rfl _

lemma le_test (q) : M.profile q ≤ M.test.profile q := M.le_clause q none

lemma le_row (q) (i) : M.profile q ≤ (M.row i).profile q := M.le_clause q (some i)

@[fun_prop] lemma continuous_profile : Continuous M.profile :=
  Continuous.finset_inf'_apply _ (fun i _ => (M.clause i).continuous_profile)

lemma Proper.profile_zero {M : Mask E I} (h : M.Proper) :
    M.profile 0 = M.test.profile 0 := by
  refine le_antisymm (M.le_test _) ((le_profile' ..).mpr ⟨le_rfl,fun i => ?_⟩)
  rw [(h.row i).profile_zero]
  refine (Clause.profile_le ..).mpr (fun a ha => ?_)
  rw [Pair.eval_zero]
  rcases h.beats i a ha with h|rfl
  · exact h.le
  exact le_rfl

/-- Integrand of baseline -/
def beta (q : E) : ℝ :=
  (M.test.profile q - M.profile q) +
  ∑ i, ((M.row i).profile q - (M.row i).head.eval q)

lemma beta_nonneg (q) : 0 ≤ M.beta q :=
  add_nonneg (sub_nonneg.mpr (M.le_test _))
    (Finset.sum_nonneg fun i _ => sub_nonneg.mpr ((M.row i).head_le _))

@[fun_prop] lemma continuous_beta : Continuous M.beta := by unfold beta; fun_prop

def base [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (t : ℝ) (M : Mask E I) : ℝ :=
  ∫ q, M.beta q ∂nu t

end

section
variable [CommSemiring K] [Fintype I]

/-- Tested signal -/
def tested (r : I → R) (z : Signal R K Λ) : Signal R K Λ :=
  z + ∑ i, Signal.X (r i)

/-- Pairs for row variables -/
def loc (f : E → P) (i : I) : Pair P := (M.row i).head.mapX f

/-- Extra taps of the mask when applied to a signal, using designated row variables.
Does *not* include taps at row pairs. -/
def taps (f : E → P) (r : I → R) (z : Signal R K Λ) : Bose P R K Λ :=
  M.test.pairs.map (fun a => (tested r z,a.mapX f)) ++
  Finset.univ.toList.flatMap (fun i =>
    (M.row i).tail.map (fun a => (Signal.X (r i),a.mapX f)))

/-- Raw factor on a symbol -/
def raw (t : ℝ) (M : Mask E I) (f : E → P) (z : Λ → K) : Factor P K Λ :=
  Bose.fac t (M.loc f) (M.taps f id (Signal.C z))

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Normalized factor on a symbol -/
def fac (t : ℝ) (M : Mask E I) (f : E → P) (z : Λ → K) : Factor P K Λ :=
  M.raw t f z * Factor.cash (-M.base t)

/-- Shift by a position -/
def shift (M : Mask E I) (d : E) : Mask E I :=
  M.map (Pair.mapX (· + d))

end

/-- Earlier profile available from this factor -/
inductive Avail [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Field K] (p : TF P K) (t : ℝ) (f : E → P)
    (A : Factor P K Λ) (z : Λ → K) : (E → ℝ) → Prop
  | held (a : Pair E) (h : A.Holds (f a.1) z) (hz : ∀ l, p.logVal (z l) ≤ ↑(-a.2 / t)) :
      Avail p t f A z a.eval
  | mask {J : Type} [Fintype J] {N : Mask E J}
      (h : N.Proper) (hd : N.fac t f z ∣ A) :
      Avail p t f A z N.profile

/-! ### Tent -/

/-- Two singleton clauses -/
def tent (a b : Pair E) : Mask E Unit := ⟨.single a,fun _ => .single b⟩

variable (a b : Pair E)

@[simp] lemma tent_test : (tent a b).test = Clause.single a := rfl
@[simp] lemma tent_row (i) : (tent a b).row i = Clause.single b := rfl
@[simp] lemma map_tent (f : Pair E → Pair F) :
    map f (tent a b) = tent (f a) (f b) := rfl

@[simp] lemma tent_proper : (tent a b).Proper ↔ b.Beats a := by
  constructor
  · intro h; exact h.beats () a (by simp)
  · intro h; exact ⟨by simp,by simpa⟩

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

@[simp] lemma tent_profile (q) : (tent a b).profile q = min (a.eval q) (b.eval q) :=
  eq_of_forall_le_iff fun _ => by simp [le_profile']

@[simp] lemma tent_beta (q) : (tent a b).beta q = (a.eval q - b.eval q)⁺ := by
  simp [beta, posPart_def]; grind

lemma base_tent [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (t) :
    (tent a b).base t = ∫ q, (a.eval q - b.eval q)⁺ ∂nu t := by simp [base]

end Mask
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
