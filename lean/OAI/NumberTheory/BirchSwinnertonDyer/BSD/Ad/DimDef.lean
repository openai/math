module

public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Algebra.Order.Module.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Topology.Algebra.Group.ContinuousDiv
public import Mathlib.Tactic.Linarith


public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology

namespace BSD.Ad

variable {I : Type*}

namespace Dim

variable (u : Ultrafilter I)

private def nulls : Submodule ℝ (I → ℝ) where
  carrier := { f | Tendsto f u (𝓝 0) }
  zero_mem' := tendsto_const_nhds
  add_mem' := by
    intro f g hf hg
    simpa only [add_zero] using! Tendsto.add hf hg
  smul_mem' := by
    intro t f hf
    simpa only [mul_zero] using! Tendsto.const_mul t hf

private def consts : Submodule ℝ (I → ℝ) where
  carrier := { f | ∃ t, f = fun _ => t }
  zero_mem' := ⟨0, rfl⟩
  add_mem' := by
    rintro _ _ ⟨s, rfl⟩ ⟨t, rfl⟩
    exact ⟨s+t, rfl⟩
  smul_mem' := by
    rintro t _ ⟨s, rfl⟩
    exact ⟨t*s, rfl⟩

private lemma exists_reps :
    ∃ p, consts ≤ p ∧ IsCompl p (nulls u) := by
  refine Disjoint.exists_isCompl <| Submodule.disjoint_def.mpr ?_
  rintro _ ⟨s, rfl⟩ h
  obtain rfl : s = 0 := tendsto_nhds_unique tendsto_const_nhds h
  rfl

private def reps := (exists_reps u).choose
private lemma consts_le : consts ≤ reps u := (exists_reps u).choose_spec.1
private lemma compl : IsCompl (reps u) (nulls u) := (exists_reps u).choose_spec.2

end Dim

/-- Dimension value group (growth up to additive vanishing families). -/
def Dim (u : Ultrafilter I) : Type _ := Dim.reps u

namespace Dim

variable (u : Ultrafilter I)

@[no_expose] instance : AddCommGroup (Dim u) := inferInstanceAs (AddCommGroup (reps u))
@[no_expose] instance : Module ℝ (Dim u) := inferInstanceAs (Module ℝ (reps u))

/-- Use `(↑s : Dim u)`, or `Dim.ofReal u s`. -/
def ofReal (s : ℝ) : Dim u := ⟨fun _ => s, consts_le u ⟨s, rfl⟩⟩

instance : Coe ℝ (Dim u) := ⟨ofReal u⟩

private def proj : (I → ℝ) →ₗ[ℝ] (reps u) := Submodule.projectionOnto _ _ (compl u)

/-- Class of a real family. -/
def mk (f : I → ℝ) : Dim u := proj u f

variable {u}

def atPoint (x : Dim u) : I → ℝ := x.1

@[simp] lemma mk_atPoint (x : Dim u) : mk u x.atPoint = x :=
  Submodule.projectionOnto_apply_left (compl u) x

section cast

variable (u)

@[simp] lemma ofReal_zero : ofReal u 0 = 0 := by rfl
@[simp] lemma ofReal_add (s t) : ofReal u (s+t) = ↑s + ↑t := by rfl
@[simp] lemma ofReal_neg (s) : ofReal u (-s) = -↑s := by rfl
@[simp] lemma ofReal_sub (s t) : ofReal u (s-t) = ↑s - ↑t := by rfl

/-- Symmetric in s,t, so not simp. -/
lemma ofReal_mul (s t) : ofReal u (s*t) = s • ofReal u t := by rfl

instance : AddCommGroupWithOne (Dim u) where
  one := ofReal u 1
  natCast n := ofReal u n
  intCast i := ofReal u i
  natCast_zero := (congrArg _ Nat.cast_zero).trans (ofReal_zero u)
  natCast_succ n := (congrArg _ (Nat.cast_succ n)).trans (ofReal_add u _ _)
  intCast_ofNat n := congrArg _ (Int.cast_natCast n)
  intCast_negSucc n := (congrArg _ (Int.cast_negSucc n)).trans (ofReal_neg u _)

@[simp] lemma ofReal_one : ofReal u 1 = 1 := rfl
@[simp] lemma ofReal_natCast (n : ℕ) : ofReal u n = n := rfl
@[simp] lemma ofReal_intCast (n : ℤ) : ofReal u n = n := rfl
@[simp] lemma ofReal_ofNat (n : ℕ) [n.AtLeastTwo] : ofReal u ofNat(n) = ofNat(n) := rfl

end cast

section atPoint

variable (x y : Dim u) (i : I)

@[simp] lemma atPoint_ofReal (u : Ultrafilter I) (s : ℝ) : atPoint (ofReal u s) i = s := by rfl
@[simp] lemma atPoint_add : (x + y).atPoint i = x.atPoint i + y.atPoint i := by rfl
@[simp] lemma atPoint_neg : (-x).atPoint i = -x.atPoint i := by rfl
@[simp] lemma atPoint_sub : (x - y).atPoint i = x.atPoint i - y.atPoint i := by rfl
@[simp] lemma atPoint_smul (s : ℝ) : (s • x).atPoint i = s * x.atPoint i := by rfl

@[simp] lemma atPoint_nsmul (n : ℕ) : (n • x).atPoint i = n * x.atPoint i := by
  rw [← Nat.cast_smul_eq_nsmul ℝ, atPoint_smul]

@[simp] lemma atPoint_zsmul (n : ℤ) : (n • x).atPoint i = n * x.atPoint i := by
  rw [← Int.cast_smul_eq_zsmul ℝ, atPoint_smul]

variable (u)

@[simp] lemma atPoint_zero : (0 : Dim u).atPoint i = 0 := by rfl
@[simp] lemma atPoint_one : (1 : Dim u).atPoint i = 1 := by rfl

@[simp] lemma atPoint_natCast (n : ℕ) : (n : Dim u).atPoint i = n := by rfl
@[simp] lemma atPoint_intCast (n : ℤ) : (n : Dim u).atPoint i = n := by rfl
@[simp] lemma atPoint_ofNat (n : ℕ) [n.AtLeastTwo] :
    (ofNat(n) : Dim u).atPoint i = ofNat(n) := by rfl

end atPoint

section mk

variable (u)

@[simp] lemma mk_const (s : ℝ) : mk u (fun _ => s) = ofReal u s :=
  mk_atPoint (ofReal u s)

lemma mk_add (f g) : mk u (fun i => f i + g i) = mk u f + mk u g :=
  (proj u).map_add f g

lemma mk_sub (f g) : mk u (fun i => f i - g i) = mk u f - mk u g :=
  map_sub (proj u) f g

lemma mk_neg (f) : mk u (fun i => -f i) = -mk u f :=
  map_neg (proj u) f

lemma mk_smul (s : ℝ) (f) : mk u (fun i => s * f i) = s • mk u f :=
  (proj u).map_smul s f

variable {u} {f g : I → ℝ}

lemma mk_eq_zero : mk u f = 0 ↔ Tendsto f u (𝓝 0) :=
  Submodule.projectionOnto_apply_eq_zero_iff (compl u)

lemma mk_eq : mk u f = mk u g ↔ Tendsto (fun i => f i - g i) u (𝓝 0) := by
  rw [← mk_eq_zero, mk_sub, sub_eq_zero]

lemma mk_eq_ofReal {s : ℝ} : mk u f = ofReal u s ↔ Tendsto f u (𝓝 s) := by
  rw [← mk_const, mk_eq, tendsto_sub_nhds_zero_iff]

lemma mk_congr (h : ∀ᶠ i in u, f i = g i) : mk u f = mk u g := by
  refine mk_eq.mpr (tendsto_const_nhds.congr' ?_)
  filter_upwards [h] with i hi
  simp [hi]

end mk

variable {x y : Dim u}

lemma eq_iff : x = y ↔ ∀ᶠ i in u, x.atPoint i = y.atPoint i := by
  constructor
  · rintro rfl; simp
  · intro h
    simpa using mk_congr h

instance : LinearOrder (Dim u) where
  le x y := ∀ᶠ i in u, x.atPoint i ≤ y.atPoint i
  le_refl x := Eventually.of_forall fun _ => le_rfl
  le_trans _ _ _ h k := (Eventually.and h k).mono fun _ hh => le_trans hh.1 hh.2
  le_antisymm _ _ h k := eq_iff.mpr <| (Eventually.and h k).mono fun _ hh => le_antisymm hh.1 hh.2
  le_total x y := by
    apply Ultrafilter.eventually_or.mp
    exact Eventually.of_forall fun i => le_total _ _
  toDecidableLE := Classical.decRel _

lemma le_iff : x ≤ y ↔ ∀ᶠ i in u, x.atPoint i ≤ y.atPoint i := Iff.rfl

lemma lt_iff : x < y ↔ ∀ᶠ i in u, x.atPoint i < y.atPoint i := by
  rw [← not_le, le_iff, ← Ultrafilter.eventually_not]
  simp only [not_le]

instance : IsOrderedAddMonoid (Dim u) where
  add_le_add_left _ _ h _ := le_iff.mpr <| (le_iff.mp h).mono fun _ hi =>
    add_le_add_left hi _

instance : IsStrictOrderedModule ℝ (Dim u) where
  smul_lt_smul_of_pos_left _ ha _ _ h := lt_iff.mpr <| (lt_iff.mp h).mono fun _ hi =>
    mul_lt_mul_of_pos_left hi ha
  smul_lt_smul_of_pos_right _ hx _ _ h := lt_iff.mpr <| (lt_iff.mp hx).mono fun _ hi =>
    mul_lt_mul_of_pos_right h hi

@[simp] lemma ofReal_le {s t : ℝ} : ofReal u s ≤ ↑t ↔ s ≤ t := by
  simp [le_iff]

@[simp] lemma ofReal_lt {s t : ℝ} : ofReal u s < ↑t ↔ s < t := by
  simp [lt_iff]

@[simp] lemma ofReal_eq {s t : ℝ} : ofReal u s = ↑t ↔ s = t := by
  simp [eq_iff]

@[simp] lemma ofReal_nonneg {s} : 0 ≤ ofReal u s ↔ 0 ≤ s := ofReal_le (s := 0)

@[simp] lemma ofReal_pos {s} : 0 < ofReal u s ↔ 0 < s := ofReal_lt (s := 0)

instance : ZeroLEOneClass (Dim u) := ⟨ofReal_nonneg.mpr zero_le_one⟩

instance : Nontrivial (Dim u) := ⟨0, 1, (ofReal_pos.mpr zero_lt_one).ne⟩

end Dim
end BSD.Ad

end OAI.NumberTheory.BirchSwinnertonDyer
