module

public import OAI.AlgebraicGeometry.Resolution.Graded.MarkedAlgebra.Basic

/-!
# Homogeneous ideal generators and their values

The value of a nonempty finite generating set is the maximum of its log valuations.
Products of generating sets add these values and unions take their maximum.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Resolution.Graded

open OAI.RingTheory

universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {s : MarkedAlgebra k K}

/-- A finite list of homogeneous ideal generators. -/
structure HomogeneousGenerators (s : MarkedAlgebra k K) where
  elems : Finset K
  nonempty : elems.Nonempty
  ne_zero : ∀ {f}, f ∈ elems → f ≠ 0
  mem : ∀ {f}, f ∈ elems → f ∈ s.A
  homogeneous : ∀ {f}, f ∈ elems → s.weight.Homogeneous f

namespace HomogeneousGenerators

variable (b : HomogeneousGenerators s) (v : K → ValueField)

/-- Maximum over a list. -/
def max : ValueField :=
  b.elems.sup' b.nonempty v

/-- Value of a list at `x`. -/
def value (x : s.CenteredValuation) : ValueField :=
  b.max x.valuation.value

lemma le_max {f : K} (hf : f ∈ b.elems) : v f ≤ b.max v :=
  Finset.le_sup' v hf

lemma max_le {a : ValueField} (h : ∀ f ∈ b.elems, v f ≤ a) : b.max v ≤ a :=
  Finset.sup'_le _ v h

lemma exists_eq_max : ∃ f ∈ b.elems, v f = b.max v := by
  obtain ⟨f, hf, h⟩ := Finset.exists_mem_eq_sup' b.nonempty v
  exact ⟨f, hf, h.symm⟩

lemma max_const {a : ValueField} (h : ∀ f ∈ b.elems, v f = a) : b.max v = a := by
  obtain ⟨f, hf, he⟩ := b.exists_eq_max v
  exact he.symm.trans (h f hf)

lemma value_nonpos (x : s.CenteredValuation) : b.value x ≤ 0 := by
  rw [value]
  exact b.max_le _ fun _ hf => x.nonpos (b.mem hf)

/-- The marked generators of the boundary ideal. -/
def boundary (s : MarkedAlgebra k K) : HomogeneousGenerators s where
  elems := s.mark
  nonempty := s.mark_nonempty
  ne_zero := s.mark_ne_zero
  mem := s.mark_mem
  homogeneous := s.mark_homogeneous

lemma value_boundary (s : MarkedAlgebra k K) (x : s.CenteredValuation) :
    (boundary s).value x = -x.depth :=
  (neg_neg _).symm

/-! ## Basic operations on generating sets -/

open scoped Classical

def single (t : K) (hn : t ≠ 0) (ht : t ∈ s.A) (hh : s.weight.Homogeneous t) :
    HomogeneousGenerators s where
  elems := {t}
  nonempty := Finset.singleton_nonempty t
  ne_zero := by simpa only [Finset.mem_singleton, forall_eq] using hn
  mem := by simpa only [Finset.mem_singleton, forall_eq] using ht
  homogeneous := by simpa only [Finset.mem_singleton, forall_eq] using hh

lemma max_single {t : K} {hn : t ≠ 0} {ht : t ∈ s.A} {hh : s.weight.Homogeneous t}
    (v : K → ValueField) :
    (single t hn ht hh).max v = v t :=
  Finset.sup'_singleton v

variable (b d : HomogeneousGenerators s)

def product : HomogeneousGenerators s where
  elems := Finset.image₂ (· * ·) b.elems d.elems
  nonempty := b.nonempty.image₂ d.nonempty
  ne_zero := by
    rw [Finset.forall_mem_image₂]
    exact fun _ ht _ hu => mul_ne_zero (b.ne_zero ht) (d.ne_zero hu)
  mem := by
    rw [Finset.forall_mem_image₂]
    exact fun _ ht _ hu => s.A.mul_mem (b.mem ht) (d.mem hu)
  homogeneous := by
    rw [Finset.forall_mem_image₂]
    exact fun _ ht _ hu => (b.homogeneous ht).mul (d.homogeneous hu)

lemma max_product {v : K → ValueField} (hv : ∀ {t r}, t ≠ 0 → r ≠ 0 → v (t * r) = v t + v r) :
    (b.product d).max v = b.max v + d.max v := by
  apply le_antisymm
  · apply max_le
    intro p hp
    obtain ⟨t, ht, r, hr, rfl⟩ := Finset.mem_image₂.mp hp
    rw [hv (b.ne_zero ht) (d.ne_zero hr)]
    exact add_le_add (b.le_max v ht) (d.le_max v hr)
  · obtain ⟨t, ht, ht'⟩ := b.exists_eq_max v
    obtain ⟨r, hr, hr'⟩ := d.exists_eq_max v
    rw [← ht', ← hr', ← hv (b.ne_zero ht) (d.ne_zero hr)]
    exact le_max _ _ (Finset.mem_image₂_of_mem ht hr)

def union : HomogeneousGenerators s where
  elems := b.elems ∪ d.elems
  nonempty := b.nonempty.inl
  ne_zero h := (Finset.mem_union.mp h).elim b.ne_zero d.ne_zero
  mem h := (Finset.mem_union.mp h).elim b.mem d.mem
  homogeneous h := (Finset.mem_union.mp h).elim b.homogeneous d.homogeneous

lemma max_union (v : K → ValueField) :
    (b.union d).max v = b.max v ⊔ d.max v :=
  Finset.sup'_union b.nonempty d.nonempty v

/-- Larger real offset dominates list values, since they are infinitesimal. -/
lemma offset_le {a e : ℝ} (hae : a < e) (x : s.CenteredValuation) :
    algebraMap ℝ ValueField a + b.value x ≤ algebraMap ℝ ValueField e + d.value x := by
  obtain ⟨r, -, he⟩ := d.exists_eq_max x.valuation.value
  have h := (abs_lt.mp (x.infinitesimal r (e - a) (sub_pos.mpr hae))).1
  rw [map_sub, neg_sub, he] at h
  exact (add_le_of_nonpos_right (b.value_nonpos x)).trans (sub_le_iff_le_add'.mp h.le)

end HomogeneousGenerators

end OAI.AlgebraicGeometry.Resolution.Graded
