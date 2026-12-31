module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.DigitCutData.BasicProfile

/-!
# Basic guard, copying, bit and transport lemmas
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

open DigitRing
open scoped ENNReal RealInnerProductSpace

namespace PolyGuard

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma affine (v : E) (b : ℝ) : PolyGuard (fun q => ⟪v,q⟫ + b) :=
  ⟨{(v,b)}, Finset.singleton_nonempty _, fun _ => (Finset.sup'_singleton ..).symm⟩

lemma linear (v : E) : PolyGuard (fun q => ⟪v,q⟫) := by
  simpa only [add_zero] using affine v 0

lemma sup {f g : E → ℝ} (hf : PolyGuard f) (hg : PolyGuard g) :
    PolyGuard (fun q => max (f q) (g q)) := by
  classical
  obtain ⟨s,hs,he⟩ := hf
  obtain ⟨t,ht,hg⟩ := hg
  exact ⟨s ∪ t, hs.mono Finset.subset_union_left, fun q => by dsimp only; rw [he,hg,Finset.sup'_union hs ht]⟩

end PolyGuard

namespace DigitCutData

variable {p : ℕ} [Fact p.Prime] {A : Type 1} [NormedCommRing A]
  [NormedAlgebra (Cp p) A] [NormPowClass A] [NormOneClass A]
  [CompleteSpace A] [IsUltrametricDist A]
variable {E : Type} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable (S : DigitCutData p E A)
local notation "R" => DigitRing p A
local notation "P" => S.digitCuts

section Guard
variable [S.GuardLaw]

/-- Control by profile guards. Does not require f continuous. -/
lemma profile_guard {k : ℕ} {x y : R} {f g : E → ℝ} (hg : PolyGuard g)
    (h : ∀ q z, f (q+z) ≤ f q + g z)
    (hx : ∀ q, ENNReal.ofReal (f q) ≤ S.digitProfile k x q)
    (hy : ∀ q, ENNReal.ofReal (g q) ≤ S.digitProfile k y q)
    (q : E) :
    ENNReal.ofReal (f q) ≤ S.digitProfile k (x*y) q := by
  refine S.guard_mul hg (fun z => ?_) (fun z =>
    (ENNReal.ofReal_le_ofReal (min_le_right ..)).trans (hy z))
  have hle : f q - g (q-z) ≤ f z :=
    sub_le_iff_le_add.mpr <| by simpa using h z (q-z)
  exact (ENNReal.ofReal_le_ofReal hle).trans (hx z)

lemma profile_affine_mul {k : ℕ} {x y : R} {v : E} {b d : ℝ}
    (hx : ∀ q, ENNReal.ofReal (⟪v,q⟫ + b) ≤ S.digitProfile k x q)
    (hy : ∀ q, ENNReal.ofReal (⟪v,q⟫ + d) ≤ S.digitProfile k y q)
    (q : E) :
    ENNReal.ofReal (⟪v,q⟫ + (b+d)) ≤ S.digitProfile k (x*y) q := by
  refine S.guard_mul (.affine v d) (fun z => ?_) (fun z =>
    (ENNReal.ofReal_le_ofReal (min_le_right ..)).trans (hy z))
  rw [inner_sub_right,
    show ⟪v,q⟫ + (b+d) - (⟪v,q⟫ - ⟪v,z⟫ + d) = ⟪v,z⟫ + b by abel]
  exact hx z

variable [S.CutsLaws] [DigitRing.Laws p A]

/-- Elements meeting a linear profile bound form a subalgebra. -/
def digitBound (k : ℕ) (v : E) : Subalgebra (AinfC p) R where
  carrier := {x | ∀ q, ENNReal.ofReal ⟪v,q⟫ ≤ S.digitProfile k x q}
  add_mem' hx hy q := (le_min (hx q) (hy q)).trans (S.digitProfile_add ..)
  mul_mem' hx hy := S.profile_guard (.linear v)
    (fun _ _ => (inner_add_right ..).le) hx hy
  algebraMap_mem' r q := by
    by_cases h : q = 0
    · simp [h]
    · rw [S.digitProfile_scalar k r h]; exact le_top

lemma mem_digitBound (k : ℕ) (v : E) (x : R) :
    x ∈ S.digitBound k v ↔ ∀ q, ENNReal.ofReal ⟪v,q⟫ ≤ S.digitProfile k x q :=
  Iff.rfl

end Guard

section Half

variable [S.CutsLaws] [DigitRing.Laws p A]

lemma digitOn_iff (c : Cell E) (x : R) :
    (P).On c x ↔ ∀ i : ℤ, (S.cuts).On (c.dilate ((p : ℝ)^i)) (ghost i x) := by
  constructor
  · intro hx i; rw [CellCuts.On, ← ghost_proj, hx.proj_eq]
  · intro hx; exact ghost_ext fun i => by rw [ghost_proj, (hx i).proj_eq]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma dilate_half (v : E) {r d : ℝ} (hr : r ≠ 0) (hd : 0 < d) :
    (Cell.halfCell v r hr).dilate d = Cell.halfCell v (d*r) (mul_ne_zero hd.ne' hr) := by
  ext
  rw [Cell.mem_dilate, Cell.mem_halfCell, real_inner_smul_right, inv_mul_lt_iff₀ hd,
    Cell.mem_halfCell]

end Half
end DigitCutData

namespace Spectrum

variable {p : ℕ} [Fact p.Prime] {N L : Type} {holds : Book N → Set L → Prop}
  (S : Spectrum p holds)
variable {t : ℝ} (a : Apt N)
local notation "R" => DigitRing p (S.A t)
local notation "P" => S.digitCuts t a

lemma bit_isIdempotentElem {u : Set L} (h : holds (0,t) u) :
    IsIdempotentElem (S.bit t u) := by
  simpa only [Set.inter_self, IsIdempotentElem] using (S.bit_inter h h).symm

section Bits

variable [DigitRing.Laws p (S.A t)]

lemma ghost_digitBit (i : ℤ) {u : Set L} (h : holds (0,t) u) :
    ghost i (S.digitBit t u) = S.bit t u :=
  ghost_idem i (S.bit_isIdempotentElem h)

lemma theta_digitBit {u : Set L} (h : holds (0,t) u) :
    theta (S.digitBit t u) = S.bit t u := by
  rw [← ghost_zero, S.ghost_digitBit _ h]

lemma phi_digitBit (i : ℤ) {u : Set L} (h : holds (0,t) u) :
    (phi ^ i) (S.digitBit t u) = S.digitBit t u :=
  phi_zpow_idem i (S.bit_isIdempotentElem h)

lemma digitBit_isIdempotentElem {u : Set L} (h : holds (0,t) u) :
    IsIdempotentElem (S.digitBit t u) :=
  isIdempotentElem_idem (S.bit_isIdempotentElem h)

@[simp] lemma digitBit_empty : S.digitBit t ∅ = 0 := by
  rw [digitBit, S.bit_empty, idem_zero]

@[simp] lemma digitBit_univ : S.digitBit t Set.univ = 1 := by
  rw [digitBit, S.bit_univ, idem_one]

lemma digitBit_compl {u : Set L} (h : holds (0,t) u) :
    S.digitBit t (uᶜ) = 1 - S.digitBit t u := by
  apply ghost_ext
  intro i
  rw [map_sub, map_one, S.ghost_digitBit _ h, digitBit, S.bit_compl h,
    ghost_idem _ (S.bit_isIdempotentElem h).one_sub]

lemma digitBit_inter {u w : Set L} (h : holds (0,t) u) (hw : holds (0,t) w) :
    S.digitBit t (u ∩ w) = S.digitBit t u * S.digitBit t w := by
  apply ghost_ext
  intro i
  rw [map_mul, S.ghost_digitBit _ h, S.ghost_digitBit _ hw, digitBit, S.bit_inter h hw,
    ghost_idem _ ((S.bit_isIdempotentElem h).mul (S.bit_isIdempotentElem hw))]

lemma profile_digitBit [S.CopyLaw] {a : Apt N} [(S.cutData t a).IdemLaw] {u : Set L} (h : holds (0,t) u)
    {v : Plane} (hv : holds (a.atTime t v) u)
    (k : ℕ) (q : Plane) :
    ENNReal.ofReal ⟪v,q⟫ ≤ S.digitProfile a k (S.digitBit t u) q :=
  (S.cutData t a).profile_of_idem (S.digitBit_isIdempotentElem h) ((S.digit_copy a v h).mp hv) k q

end Bits

section Transport

variable {s : ℝ}

lemma digitRel_zero : S.digitRel (s := s) (t := t) a 0 0 := by
  intro i c _
  simpa using S.rel_scalar s t 0

lemma digitRel.add {S : Spectrum p holds} {a : Apt N}
    {x x' : DigitRing p (S.A s)} {y y' : DigitRing p (S.A t)}
    (h : S.digitRel a x y) (h' : S.digitRel a x' y') :
    S.digitRel a (x+x') (y+y') := by
  intro i c hc
  simp only [map_add]
  exact S.rel_add (h i c hc) (h' i c hc)

lemma digitRel_sum {ι : Type*} (u : Finset ι)
    {x : ι → DigitRing p (S.A s)} {y : ι → DigitRing p (S.A t)}
    (h : ∀ i ∈ u, S.digitRel a (x i) (y i)) :
    S.digitRel a (∑ i ∈ u, x i) (∑ i ∈ u, y i) := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using S.digitRel_zero a
  | @insert i u hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma digitRel.smul {S : Spectrum p holds} [DigitRing.Laws p (S.A s)] [DigitRing.Laws p (S.A t)]
    {a : Apt N} {x : DigitRing p (S.A s)} {y : DigitRing p (S.A t)}
    (h : S.digitRel a x y) (r : AinfC p) :
    S.digitRel a (r • x) (r • y) := by
  intro i c hc
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_mul (ghost i),
    ghost_algebraMap, ghost_algebraMap, ← Algebra.smul_def, ← Algebra.smul_def,
    S.proj_smul, S.proj_smul, Algebra.smul_def, Algebra.smul_def]
  exact S.rel_mul (S.rel_scalar ..) (h i c hc)

lemma digitRel_bit [DigitRing.Laws p (S.A s)] [DigitRing.Laws p (S.A t)]
    {u : Set L} (hs : holds (0,s) u) (ht : holds (0,t) u) :
    S.digitRel a (S.digitBit s u) (S.digitBit t u) := by
  intro i c hc
  rw [S.ghost_digitBit _ hs, S.ghost_digitBit _ ht]
  exact S.rel_bit hs ht a hc

end Transport

section Half

lemma digit_half_iff {a b : Apt N} {v w : Plane} {r : ℝ} (hr : r ≠ 0)
    [(S.cutData t a).CutsLaws] [(S.cutData t b).CutsLaws] [DigitRing.Laws p (S.A t)]
    (h : a.site v = b.site w) (x : R) :
    (S.digitCuts t a).On (Cell.halfCell v r hr) x ↔
      (S.digitCuts t b).On (Cell.halfCell w r hr) x := by
  rw [(S.cutData t a).digitOn_iff, (S.cutData t b).digitOn_iff]
  refine forall_congr' fun i => ?_
  have hd : 0 < (p : ℝ)^i := zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) i
  rw [DigitCutData.dilate_half _ hr hd, DigitCutData.dilate_half _ hr hd]
  exact S.half_iff h _

end Half

end Spectrum
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
