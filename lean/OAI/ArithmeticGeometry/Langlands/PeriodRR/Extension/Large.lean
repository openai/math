module

public import OAI.ArithmeticGeometry.Langlands.PeriodRR.PairBasic
public import Mathlib.Algebra.Group.Pi.Basic

/-!
# A counting device for Riemann–Roch via residue measurements

Inside tuples over a large extension field (`PeriodRR.Extension`), we
measure invariant subgroups by how many successive residues can be
prescribed on them. A residue measurement (`Test`) having even one
value outside the base residue field (i.e. being `Wild`) allows all
values (up to integer multiples), via the symmetry in the large
extension. This leads to an elementary proof that imposing one residue
constraint can cost at most one in this measure.

The lift obstruction means that a wild test has nontrivial kernel.
In this way, even in the case of as many constraints as size, we'll
end up with something nonzero.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.PeriodRR

namespace Extension

variable {K : Type} [Field K] {P : Pair K} (E : Extension P)
variable {ι : Type}

/-- Coordinatewise action. -/
def act (i : E.I) (x : ι → E.L) : ι → E.L := fun j => (E.action i).fieldMap (x j)

/-- Invariant subgroup. -/
structure Stable (U : Set (ι → E.L)) : Prop where
  zero : 0 ∈ U
  sub : ∀ {x y}, x ∈ U → y ∈ U → x - y ∈ U
  act : ∀ i {x}, x ∈ U → E.act i x ∈ U

/-- An additive equivariant test on elements of our groups.
We'll take residues of values under these. -/
structure Test (ι : Type) where
  val : (ι → E.L) → E.L
  sub (x y) : val (x - y) = val x - val y
  act (i x) : val (E.act i x) = (E.action i).fieldMap (val x)

variable {E} {U V : Set (ι → E.L)}

theorem Stable.mult (h : E.Stable U) {x} (hx : x ∈ U) (n : ℕ) : n • x ∈ U := by
  induction n with
  | zero => rw [zero_smul]; exact h.zero
  | succ n ih =>
    have := h.sub ih (h.sub h.zero hx)
    rwa [zero_sub, sub_neg_eq_add, ← succ_nsmul] at this

namespace Test

theorem zero (f : E.Test ι) : f.val 0 = 0 := by
  simpa only [sub_self] using f.sub 0 0

theorem mult (f : E.Test ι) (x) (n : ℕ) : f.val (n • x) = n * f.val x := by
  rw [← nsmul_eq_mul]
  exact map_nsmul (AddMonoidHom.ofMapSub _ f.sub) n x

/-- Kernel at residue level. -/
def ker (f : E.Test ι) : Set (ι → E.L) := {x | E.Q.HasRes (f.val x) 0}

theorem mem_ker {f : E.Test ι} {x} : x ∈ f.ker ↔ E.Q.HasRes (f.val x) 0 := Iff.rfl

/-- Integral on our subgroup. -/
def IntOn (f : E.Test ι) (U : Set (ι → E.L)) := ∀ x ∈ U, f.val x ∈ E.Q.O

/-- The test achieves a residue outside the base. -/
def Wild (f : E.Test ι) (U : Set (ι → E.L)) :=
  ∃ x ∈ U, ∃ a, E.Q.HasRes (f.val x) a ∧ ¬ E.Old a

theorem Wild.mono {f : E.Test ι} (h : f.Wild U) (hu : U ⊆ V) : f.Wild V := by
  obtain ⟨x, hx, hr⟩ := h
  exact ⟨x, hu hx, hr⟩

variable {f g : E.Test ι}

theorem diff {x a b} (hx : E.Q.HasRes (f.val x) a)
    {i} (hi : (E.action i).residue a = a + b) :
    E.Q.HasRes (f.val (E.act i x - x)) b := by
  rw [f.sub, f.act]
  have := (hx.map (E.action i)).sub hx
  rwa [hi, add_sub_cancel_left] at this

theorem ker_stable (f : E.Test ι) : E.Stable f.ker where
  zero := by rw [mem_ker, f.zero]; exact .zero E.Q
  sub hx hy := by
    rw [mem_ker, f.sub]
    simpa only [sub_self] using (mem_ker.mp hx).sub (mem_ker.mp hy)
  act i _ hx := by
    rw [mem_ker, f.act]
    simpa only [map_zero] using (mem_ker.mp hx).map (E.action i)

/-- Can prescribe every residue up to multiple. -/
theorem Wild.realize (h : f.Wild U) (hu : E.Stable U) (b : E.Q.k) :
    ∃ x ∈ U, ∃ n : ℕ, n ≠ 0 ∧ E.Q.HasRes (f.val x) (n * b) := by
  obtain ⟨x, hx, a, hr, ha⟩ := h
  obtain ⟨i, n, hn, hi⟩ := E.move a ha b
  exact ⟨_, hu.sub (hu.act i hx) hx, n, hn, diff hr hi⟩

/-- A wild test achieves a nonzero value of residue zero,
by the obstruction to lifting residues equivariantly. -/
theorem Wild.nonzero (h : f.Wild U) (hu : E.Stable U) :
    ∃ x ∈ U ∩ f.ker, f.val x ≠ 0 := by
  obtain ⟨a, obs⟩ := E.obstruction
  obtain ⟨x, hx, n, hn, hr⟩ := h.realize hu a
  have hn' : (n : E.Q.k) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hr' := ((Pair.HasRes.cast E.Q n).inv hn').mul hr
  rw [inv_mul_cancel_left₀ hn'] at hr'
  obtain ⟨i, hi, hi'⟩ := obs _ hr'.eq
  refine ⟨_, ⟨hu.sub (hu.act i hx) hx, diff hr ?_⟩, ?_⟩
  · rw [map_mul, map_natCast, hi, add_zero]
  · rw [f.sub, f.act]
    refine sub_ne_zero.mpr fun hh => hi' ?_
    change (E.action i).fieldMap ((n : E.L)⁻¹ * f.val x) = _
    rw [map_mul, map_inv₀, map_natCast, hh]

/-- A non-wild constraint does not impair a wild test. -/
theorem Wild.tame (h : f.Wild U) (hu : E.Stable U)
    (hint : g.IntOn U) (ht : ¬ g.Wild U) :
    f.Wild (U ∩ g.ker) := by
  obtain ⟨x, hx, a, hr, ha⟩ := h
  obtain ⟨i, n, hn, hi⟩ := E.move a ha a
  obtain ⟨b, hb⟩ := Pair.hasRes (hint x hx)
  have hb' : E.Old b := by
    by_contra hh
    exact ht ⟨x, hx, b, hb, hh⟩
  exact ⟨_, ⟨hu.sub (hu.act i hx) hx, diff hb (by rw [hb'.fixed, add_zero])⟩, _,
    diff hr hi, fun h => ha (h.cast_cancel hn)⟩

end Test

theorem Stable.inter (hu : E.Stable U) (hv : E.Stable V) : E.Stable (U ∩ V) where
  zero := ⟨hu.zero, hv.zero⟩
  sub hx hy := ⟨hu.sub hx.1 hy.1, hv.sub hx.2 hy.2⟩
  act i _ hx := ⟨hu.act i hx.1, hv.act i hx.2⟩

variable {f g : E.Test ι}

/-- Independence criterion: if the constraint remains wild even inside
the kernel of the test, one can still use that test after imposing
the constraint. -/
theorem Test.Wild.indep (h : f.Wild U) (hu : E.Stable U)
    (hint : g.IntOn U) (hw : g.Wild (U ∩ f.ker)) :
    f.Wild (U ∩ g.ker) := by
  obtain ⟨x, hx, a, hr, ha⟩ := h
  obtain ⟨b, hb⟩ := Pair.hasRes (hint x hx)
  obtain ⟨y, ⟨hy, hy'⟩, n, hn, hry⟩ := hw.realize (hu.inter f.ker_stable) b
  have hc := Pair.HasRes.cast E.Q n
  refine ⟨_, ⟨hu.sub (hu.mult hx n) hy, ?_⟩, n * a, ?_, fun h => ha (h.cast_cancel hn)⟩
  · rw [mem_ker, g.sub, g.mult]
    simpa only [sub_self] using (hc.mul hb).sub hry
  · rw [f.sub, f.mult]
    simpa only [sub_zero] using (hc.mul hr).sub (mem_ker.mp hy')

/-- At least this many layers (successive wild residue measurements). -/
inductive Large (E : Extension P) {ι : Type} : ℕ → Set (ι → E.L) → Prop
  | zero {U : Set (ι → E.L)} : E.Large 0 U
  | succ {n : ℕ} {U : Set (ι → E.L)} (f : E.Test ι) : f.Wild U → E.Large n (U ∩ f.ker) → E.Large (n+1) U

namespace Large

variable {n : ℕ}

theorem mono (h : E.Large n U) (h' : U ⊆ V) : E.Large n V := by
  induction h generalizing V with
  | zero => exact .zero
  | succ f hw _ ih =>
    exact .succ f (hw.mono h') (ih (fun _ hx => ⟨h' hx.1, hx.2⟩))

theorem nonzero (h : E.Large (n+1) U) : ∃ x ∈ U, x ≠ 0 := by
  cases h
  rename_i f hw _
  obtain ⟨x, hx, a, hr, ha⟩ := hw
  refine ⟨x, hx, ?_⟩
  rintro rfl
  rw [f.zero] at hr
  exact ha ⟨0, by rw [map_zero, hr.unique (.zero E.Q)]⟩

theorem tame (h : E.Large n U) (hu : E.Stable U) (hint : g.IntOn U)
    (ht : ¬ g.Wild U) : E.Large n (U ∩ g.ker) := by
  induction h with
  | zero => exact .zero
  | succ f hw _ ih =>
    refine .succ f (hw.tame hu hint ht) ?_
    rw [Set.inter_right_comm]
    exact ih (hu.inter f.ker_stable) (fun x hx => hint x hx.1)
      (fun h => ht (h.mono Set.inter_subset_left))

/-- Constraint lemma: imposing one residue equation costs at most one. -/
theorem constrain (h : E.Large (n+1) U) (hu : E.Stable U) (hint : g.IntOn U) :
    E.Large n (U ∩ g.ker) := by
  induction n generalizing U with
  | zero => exact .zero
  | succ n ih =>
    cases h
    rename_i f hw h'
    have hu' := hu.inter f.ker_stable
    have hi : g.IntOn (U ∩ f.ker) := fun x hx => hint x hx.1
    by_cases hw' : g.Wild (U ∩ f.ker)
    · refine .succ f (hw.indep hu hint hw') ?_
      rw [Set.inter_right_comm]
      exact ih h' hu' hi
    · exact (h'.tame hu' hi hw').mono (fun _ hx => ⟨hx.1.1, hx.2⟩)

/-- Even when `n = 0`, a nonzero element remains. -/
theorem constrain_nonzero (h : E.Large (n+1) U) (hu : E.Stable U) (hint : g.IntOn U) :
    ∃ x ∈ U ∩ g.ker, x ≠ 0 := by
  by_cases hw : g.Wild U
  · obtain ⟨x, hx, hn⟩ := hw.nonzero hu
    exact ⟨x, hx, fun h => hn (h ▸ g.zero)⟩
  · exact (h.tame hu hint hw).nonzero

end Large
end Extension

end OAI.ArithmeticGeometry.Langlands.PeriodRR
