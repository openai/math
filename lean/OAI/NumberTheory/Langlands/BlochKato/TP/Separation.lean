module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Aperture
public import OAI.NumberTheory.Langlands.BlochKato.TP.Spectrum.Trunc
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Separation by switched columns

TP Y7. The switching data are expressed just in terms of the truncated
budget. To detect orthogonality of slices we also use the full ring.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

variable {R U d α : Type} [CommRing R] [AddCommGroup U] [Lattice U]
variable (B : Budget R U) [Fintype d] [Fintype α]

namespace Budget

/-- Transport a budget to the through-one ring. -/
def inside : Budget B.Trunc U where
  toSpectrum := B.onTrunc
  box p := (B.box p).comap B.truncVal
  box_inf p q := by rw [B.box_inf]; rfl
  one_mem := B.one_mem
  cut_mem a h := B.cut_mem a h
  mul_mem h k := B.cut_mem 1 (B.mul_mem h k)

/-- The positive slice orthogonality used in binning. -/
def Orth (J : Band) : Prop :=
  ∀ ⦃x y : R⦄, B.Below 2 x → B.Below 2 y → (∃ b, x ∈ B.box b) → (∃ b, y ∈ B.box b) →
    x * y = 0 → B.slice J x * B.slice J y = 0

def bank : AddSubgroup R where
  carrier := {x | ∃ b, x ∈ B.box b}
  zero_mem' := ⟨0, zero_mem _⟩
  add_mem' := by
    rintro x y ⟨b, hx⟩ ⟨c, hy⟩
    exact ⟨b ⊔ c, add_mem (B.box_mono le_sup_left hx) (B.box_mono le_sup_right hy)⟩
  neg_mem' := by
    rintro x ⟨b, hx⟩
    exact ⟨b, neg_mem hx⟩

end Budget

namespace Y
open Matrix

/-- Spectral fragments forming a finite label partition, at fee zero. -/
structure Panel (e : α → R) : Prop where
  complete : ∑ i, e i = 1
  idem (i) : e i * e i = e i
  orth {i j} : i ≠ j → e i * e j = 0
  paid (i) : e i ∈ B.box 0

/-- Columns per fragment compatible with the cap matrix p. -/
structure Lenses (e : α → R) (p : Matrix d d R)
    (s : α → d → R) (f : α → U) : Prop where
  tall (i) : Tall B (s i) (f i)
  sees (i) : Sees p (e i) (s i)
  fix (i) : p *ᵥ (e i • s i) = e i • s i

/-- The switched column of cells in a. -/
def switch (e : α → R) (s : α → d → R) (a : Finset α) : d → R :=
  ∑ i ∈ a, e i • s i

variable {B} {e : α → R} {p : Matrix d d R} {s : α → d → R} {f : α → U}
variable {a : Finset α} {b : U}

theorem Lenses.paid (h : Lenses B e p s f) (he : Panel B e)
    (fee : ∀ i ∈ a, f i ≤ b) (j : d) :
    switch e s a j ∈ B.box b := by
  rw [switch, Finset.sum_apply]
  refine sum_mem fun i hi => B.box_mono (fee i hi) ?_
  change e i * s i j ∈ _
  simpa only [zero_add] using B.mul_mem (he.paid i) ((h.tall i).paid j)

omit [Fintype α] in
theorem Lenses.fixed (h : Lenses B e p s f) (a : Finset α) :
    p *ᵥ switch e s a = switch e s a := by
  simp only [switch, mulVec_sum, h.fix]

omit [Fintype d] in
theorem Panel.switch_mul (he : Panel B e) (s : α → d → R) {i : α} (hi : i ∈ a) :
    e i • switch e s a = e i • s i := by
  rw [switch, Finset.smul_sum, Finset.sum_eq_single_of_mem i hi]
  · rw [smul_smul, he.idem]
  · intro j _ ne
    rw [smul_smul, he.orth ne.symm, zero_smul]

def Paired (B : Budget R U) (c : d → R) (x : R) : Prop :=
  ∃ r, c ⬝ᵥ r = x ∧ ∀ i, r i ∈ B.bank

theorem Lenses.paired (h : Lenses B e p s f) (he : Panel B e) (a : Finset α) :
    Paired B (switch e s a) (∑ i ∈ a, e i) := by
  have aux (i : α) : ∃ r, s i ⬝ᵥ r = 1 ∧ ∀ j, r j ∈ B.bank := by
    obtain ⟨_, _, _, ⟨r, hr, rp⟩, _⟩ := (h.tall i).pair
    exact ⟨r, hr, fun j => ⟨_, rp j⟩⟩
  choose r hr rp using aux
  refine ⟨switch e r a, ?_, ?_⟩
  · conv_lhs => rhs; rw [switch]
    rw [dotProduct_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [dotProduct_smul, ← smul_dotProduct, he.switch_mul _ hi, smul_dotProduct, hr, smul_eq_mul,
      mul_one]

  · intro j
    rw [switch, Finset.sum_apply]
    refine sum_mem fun i _ => ?_
    obtain ⟨b, hb⟩ := rp i j
    exact ⟨_, B.mul_mem (he.paid i) hb⟩

variable {J : Band}

/-- Lift the scalar to the full ring, preserving its low part, such that
anything annihilating the low column annihilates also that lift. -/
private theorem Paired.extract {c : d → B.Trunc} {x : B.Trunc}
    (h : Paired B.inside c x)
    (fee : ∀ i, c i ∈ B.inside.box b)
    (half : J.hi ≤ 1 / 2) :
    ∃ y : R, B.Below 2 y ∧ y ∈ B.bank ∧ B.slice J y = B.slice J x.val ∧
      ∀ z, (∀ i, z * (low B.inside c i).val = 0) → z * y = 0 := by
  obtain ⟨r, rfl, hr⟩ := h
  let A i := (low B.inside c i).val
  refine ⟨∑ i, A i * (r i).val, ?_, ?_, ?_, ?_⟩
  · rw [Spectrum.Below, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simpa only [one_add_one_eq_two] using
      ((low B.inside c i).below.mul (r i).below).eq
  · refine sum_mem fun i _ => ?_
    have ha : A i ∈ B.box b := B.inside.cut_mem _ (fee i)
    obtain ⟨_, hb⟩ := hr i
    exact ⟨_, B.mul_mem ha hb⟩

  · change _ = B.slice J (B.truncVal (∑ i, c i * r i))
    rw [map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have eq (s) (hs : s ≤ 1 / 2) :
        B.cut s (A i * (r i).val) = B.cut s (B.truncVal (c i * r i)) := by
      have eq₀ : B.cut s (A i) = B.cut s (c i).val := B.cut_cut_left hs _
      rw [← B.cut_cut_mul, eq₀, B.cut_cut_mul, Spectrum.truncVal_apply,
        Spectrum.Trunc.val_mul, B.cut_cut_left (hs.trans (by norm_num))]
    rw [B.slice_apply, B.slice_apply, eq _ half, eq _ (J.lo_le_hi.trans half)]
  · intro z hz
    rw [Finset.mul_sum]
    exact Finset.sum_eq_zero fun i _ => by
      rw [← mul_assoc, show z * A i = 0 from hz i, zero_mul]

theorem Paired.slice_zero {c c' : d → B.Trunc} {x x' : B.Trunc} {b' : U}
    (h : Paired B.inside c x) (h' : Paired B.inside c' x')
    (fee : ∀ i, c i ∈ B.inside.box b) (fee' : ∀ i, c' i ∈ B.inside.box b')
    (orth : B.Orth J) (half : J.hi ≤ 1 / 2)
    (zero : ∀ i j, low B.inside c i * low B.inside c' j = 0) :
    B.slice J x.val * B.slice J x'.val = 0 := by
  obtain ⟨u, u2, ub, ueq, uz⟩ := h.extract fee half
  obtain ⟨v, v2, vb, veq, vz⟩ := h'.extract fee' half
  rw [← ueq, ← veq]
  apply orth u2 v2 ub vb
  rw [mul_comm]
  apply uz
  intro i
  rw [mul_comm]
  apply vz
  intro j
  have b1 : B.Below (1 / 2) (low B.inside c i).val := B.below_cut _ _
  have b2 : B.Below (1 / 2) (low B.inside c' j).val := B.below_cut _ _
  have b := b1.mul b2
  rw [add_halves] at b
  rw [← b.eq, ← Spectrum.Trunc.val_mul, zero, Spectrum.Trunc.val_zero]

variable [IsOrderedAddMonoid U]

/-- One side of a bin separation test, i.e. `a` the bin and `other` all
sufficiently higher (resp. lower) bins. -/
def Screens (B : Budget R U) (d : Type) [Fintype d] (e : α → R)
    (a : Finset α) (other : α → Prop) : Prop :=
  ∃ (b : U) (c : d → R), (∀ j, c j ∈ B.box b) ∧
    Paired B c (∑ i ∈ a, e i) ∧ ∀ i, other i → ∀ j, e i * low B c j = 0

theorem Lenses.screens (h : Lenses B e p s f) (he : Panel B e)
    {other : α → Prop} {g : U} {δ : ℝ}
    (high : ∀ i j, p i j - B.cut δ (p i j) ∈ B.box g)
    (fee : ∀ i ∈ a, f i ≤ b)
    (gap : ∀ j, B.cut (1 / 2 + δ) (switch e s a j) = B.cut (1 / 2) (switch e s a j))
    (neg : ∀ i, other i → B.box (b - f i) = ⊥)
    (conflict : ∀ i, other i → B.box (f i + (g ⊓ 0 + b)) = ⊥) :
    Screens B d e a other := by
  have hclear : Clear B p (switch e s a) b δ := ⟨h.paid he fee, h.fixed a, gap⟩
  exact ⟨_, _, hclear.paid, h.paired he a, fun i hi =>
    hclear.zero high (h.tall i) (he.paid i) (h.sees i) (neg i hi) (conflict i hi)⟩

omit [IsOrderedAddMonoid U] in
/-- The positive slices of the two bin bits multiply to zero. -/
theorem Screens.slice_zero {e : α → B.Trunc} (he : Panel B.inside e)
    (orth : B.Orth J) (half : J.hi ≤ 1 / 2)
    {a' : Finset α} {other other' : α → Prop}
    (h : Screens B.inside d e a other) (h' : Screens B.inside d e a' other')
    (cover : ∀ i, other i ∨ other' i) :
    B.slice J (∑ i ∈ a, e i).val * B.slice J (∑ i ∈ a', e i).val = 0 := by
  obtain ⟨_, c, fee, pair, hz⟩ := h
  obtain ⟨_, c', fee', pair', hz'⟩ := h'
  apply pair.slice_zero pair' fee fee' orth half
  intro j k
  rw [← one_mul (low B.inside c j * low B.inside c' k), ← he.complete, Finset.sum_mul]
  apply Finset.sum_eq_zero
  intro i _
  rcases cover i with hi | hi
  · rw [← mul_assoc, hz i hi, zero_mul]
  · rw [mul_left_comm, hz' i hi, mul_zero]

end Y

end OAI.NumberTheory.Langlands.BlochKato.TP
