module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed.Literal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.Length

/-!
# Chordal geometry and test lattices
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed

open BSD BSD.Common.Hodge BSD.P3

variable {p : Nat.Primes}

local notation "P" => Center (Cp p)
local notation "B" => Ball (Cp p)
local notation "K" => Cp p

namespace Grove

def bracket (a b : P) : K :=
  a.vector.1 * b.vector.2 - a.vector.2 * b.vector.1

theorem chord_eq (a b : P) : chord p a b = valp p (bracket a b) := rfl

theorem primitive (a : P) :
    0 ≤ valp p a.vector.1 ∧ 0 ≤ valp p a.vector.2 ∧
      (a.vector.1 = 1 ∨ a.vector.2 = 1) := by
  unfold Center.vector vec
  split <;> simp [valp_nonneg, a.integral]

end Grove

open Grove

theorem chord_self (a : P) : chord p a a = ⊤ := by
  simp [chord_eq, bracket, mul_comm]

theorem chord_comm (a b : P) : chord p a b = chord p b a := by
  rw [chord_eq, chord_eq, show bracket a b = -bracket b a by unfold bracket; ring]
  exact AddValuation.map_neg ..

theorem chord_nonneg (a b : P) : 0 ≤ chord p a b := by
  rw [chord_eq, bracket]
  refine le_trans (le_min ?_ ?_) (AddValuation.map_sub ..)
  · rw [AddValuation.map_mul]
    exact add_nonneg (primitive a).1 (primitive b).2.1
  · rw [AddValuation.map_mul]
    exact add_nonneg (primitive a).2.1 (primitive b).1

theorem chord_min (a b c : P) :
    min (chord p a b) (chord p b c) ≤ chord p a c := by
  suffices ∃ x y : K, 0 ≤ valp p x ∧ 0 ≤ valp p y ∧
      bracket a c = bracket a b * x + bracket b c * y by
    obtain ⟨x, y, hx, hy, e⟩ := this
    rw [chord_eq, chord_eq, chord_eq, e]
    refine le_trans ?_ (AddValuation.map_add ..)
    rw [AddValuation.map_mul, AddValuation.map_mul]
    exact min_le_min (le_add_of_nonneg_right hx) (le_add_of_nonneg_right hy)
  rcases (primitive b).2.2 with h|h
  · refine ⟨_, _, (primitive c).1, (primitive a).1, ?_⟩
    unfold bracket; rw [h]; ring
  · refine ⟨_, _, (primitive c).2.1, (primitive a).2.1, ?_⟩
    unfold bracket; rw [h]; ring

theorem chord_same {a b : P} (h : a.rev = b.rev) :
    chord p a b = valp p (a.z - b.z) := by
  rw [chord_eq]
  unfold bracket Center.vector vec
  rw [h]
  split
  · simp only [one_mul, mul_one]
    rw [← neg_sub a.z, AddValuation.map_neg]
  · simp

theorem chord_flip (a : P) : chord p a (.zero (!a.rev)) = 0 := by
  rw [chord_eq]
  cases a with | mk rev _ _ => cases rev <;> simp [bracket, Center.vector, vec, Center.zero]

theorem chord_inverse (a : P) (h : ‖a.z‖ = 1) :
    chord p a ⟨!a.rev, a.z⁻¹, by simp [h]⟩ = ⊤ := by
  have h' : a.z ≠ 0 := norm_ne_zero_iff.mp (by rw [h]; simp)
  rw [chord_eq]
  unfold bracket Center.vector vec
  cases a.rev <;> simp [h']

private theorem of_cap (x : ℝ) (y : WithTop ℝ) :
    ↑((min (↑x) y).untopD 0) = min (↑x) y := by
  cases y with
  | top => simp
  | coe t => rw [← WithTop.coe_min]; rfl

theorem coe_contact (a b : B) :
    (contact p a b : WithTop ℝ) =
      min ↑(min a.depth b.depth) (chord p a.center b.center) := of_cap ..

theorem le_contact {a b : B} {x : ℝ} :
    x ≤ contact p a b ↔
      (x ≤ a.depth ∧ x ≤ b.depth) ∧ ↑x ≤ chord p a.center b.center := by
  rw [← WithTop.coe_le_coe, coe_contact, le_min_iff, WithTop.coe_le_coe, le_min_iff]

theorem contact_nonneg (a b : B) : 0 ≤ contact p a b :=
  le_contact.mpr ⟨⟨a.nonneg, b.nonneg⟩, chord_nonneg ..⟩

theorem contact_left (a b : B) : contact p a b ≤ a.depth :=
  (le_contact.mp le_rfl).1.1

theorem contact_right (a b : B) : contact p a b ≤ b.depth :=
  (le_contact.mp le_rfl).1.2

theorem contact_comm (a b : B) : contact p a b = contact p b a := by
  unfold contact
  rw [min_comm a.depth, chord_comm]

theorem contact_self (a : B) : contact p a a = a.depth := by
  apply WithTop.coe_injective
  rw [coe_contact, chord_self]; simp

/-- Valuation contributed on the disc by a homogeneous linear factor. -/
def gain (c : P) (a : B) : ℝ :=
  (min (↑a.depth) (chord p c a.center)).untopD 0

theorem coe_gain (c : P) (a : B) :
    (gain c a : WithTop ℝ) = min ↑a.depth (chord p c a.center) := of_cap ..

theorem le_gain {c : P} {a : B} {x : ℝ} :
    x ≤ gain c a ↔ x ≤ a.depth ∧ ↑x ≤ chord p c a.center := by
  rw [← WithTop.coe_le_coe, coe_gain, le_min_iff, WithTop.coe_le_coe]

theorem gain_nonneg (c : P) (a : B) : 0 ≤ gain c a :=
  le_gain.mpr ⟨a.nonneg, chord_nonneg ..⟩

theorem gain_le (c : P) (a : B) : gain c a ≤ a.depth :=
  (le_gain.mp le_rfl).1

theorem gain_self (a : B) : gain a.center a = a.depth := by
  apply WithTop.coe_injective
  rw [coe_gain, chord_self]; simp

theorem gain_unit (c : P) : gain c .unit = 0 :=
  (gain_le c .unit).antisymm (gain_nonneg c .unit)

theorem Grove.valp_prod {I : Type} (s : Finset I) (f : I → K) :
    valp p (∏ i ∈ s, f i) = ∑ i ∈ s, valp p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i _ hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, AddValuation.map_mul, ih]

open Polynomial in
private theorem fresh_affine {I : Type} [Fintype I] [Nonempty I] (c : I → K)
    (hc : ∀ i, ‖c i‖ ≤ 1) : ∃ z : K, ‖z‖ ≤ 1 ∧ ∀ i, valp p (z - c i) = 0 := by
  let f := ∏ i, (X - C (c i))
  have deg : 0 < f.natDegree := by
    rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]
    simpa using Fintype.card_pos (α := I)
  have h : 0 < (f - 1).degree := by
    rwa [← natDegree_pos_iff_degree_pos,
      natDegree_sub_eq_left_of_natDegree_lt (by rwa [natDegree_one])]
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root _ h.ne'
  have hz' : ∏ i, (z - c i) = 1 := by
    simpa [IsRoot, f, eval_prod, sub_eq_zero] using hz
  have e : ∑ i, valp p (z - c i) = 0 := by
    rw [← valp_prod, hz']; simp
  replace hc : ∀ i, 0 ≤ valp p (c i) := fun i => (valp_nonneg p).mpr (hc i)
  have hz0 : 0 ≤ valp p z := by
    by_contra! hn
    have hl i : valp p (z - c i) < 0 := by
      rwa [AddValuation.map_sub_eq_of_lt_left _ (hn.trans_le (hc i))]
    obtain ⟨i⟩ := ‹Nonempty I›
    exact (hl i).ne ((Finset.sum_eq_zero_iff_of_nonpos (fun j _ => (hl j).le)).mp e i
      (Finset.mem_univ _))
  refine ⟨z, (valp_nonneg p).mp hz0, fun i => ?_⟩
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
    (le_min hz0 (hc j)).trans (AddValuation.map_sub ..))).mp e i (Finset.mem_univ _)

private theorem avoid (a : P) : ∃ c : K, ‖c‖ ≤ 1 ∧
    ∀ z (hz : ‖z‖ ≤ 1), valp p (z - c) = 0 → chord p ⟨false, z, hz⟩ a = 0 := by
  by_cases h : a.rev = false
  · exact ⟨a.z, a.integral, fun _ _ e => (chord_same h.symm).trans e⟩
  have hr : a.rev = true := by simpa using h
  suffices ∃ b : P, 0 < chord p a b ∧ (b.rev = false ∨ b = .zero true) by
    obtain ⟨b, hc, hb⟩ := this
    refine ⟨b.z, b.integral, fun z hz e => ?_⟩
    let x : P := ⟨false, z, hz⟩
    have e' : chord p x b = 0 := by
      rcases hb with hb | rfl
      · exact (chord_same hb.symm).trans e
      · exact chord_flip x
    have h' := chord_min x a b
    rw [e', min_le_iff] at h'
    exact le_antisymm (h'.resolve_right hc.not_ge) (chord_nonneg ..)
  rcases a.integral.eq_or_lt with h'|h'
  · exact ⟨_, (chord_inverse a h').symm ▸ (WithTop.coe_lt_top (0 : ℝ)), Or.inl (by simp [hr])⟩
  · refine ⟨.zero true, ?_, Or.inr rfl⟩
    rw [chord_same hr]
    simpa [Center.zero, valp_pos]

/-- A choice of point "at infinity" reducing away from any finite list of centers. -/
theorem fresh_center {I : Type} [Finite I] (c : I → P) :
    ∃ z, ∀ i, chord p z (c i) = 0 := by
  cases isEmpty_or_nonempty I
  · exact ⟨.zero false, fun i => isEmptyElim i⟩
  let _ := Fintype.ofFinite I
  choose x hx g using fun i => avoid (c i)
  obtain ⟨z, hz, v⟩ := fresh_affine x hx
  exact ⟨_, fun i => g i z hz (v i)⟩

/-! ## Test lattices -/

variable (p) {I : Type} (n : I → ℕ)

abbrev ArrayPoly := Box n → K
abbrev Lat := Submodule (LocalInt K) (ArrayPoly p n)

def ballLat (b : ℝ) : Lat p n :=
  Submodule.pi Set.univ (fun _ => Jump.valModule p K b)

variable {p n} {f : ArrayPoly p n} {b : ℝ}

theorem mem_ballLat :
    f ∈ ballLat p n b ↔ ∀ j, ↑b ≤ valp p (f j) :=
  ⟨fun h j => h j trivial, fun h j _ => h j⟩

theorem mem_ballLat_zero :
    f ∈ ballLat p n 0 ↔ ∀ j, ‖f j‖ ≤ 1 := by
  simp [mem_ballLat, valp_nonneg]

theorem ballLat_anti : Antitone (ballLat p n) := fun _ _ h _ hf =>
  mem_ballLat.mpr fun j => (WithTop.coe_le_coe.mpr h).trans (mem_ballLat.mp hf j)

variable [Fintype I]

def Grove.execute (q : I → K × K) : ArrayPoly p n →ₗ[K] K where
  toFun := eval q
  map_add' _ _ := by simp [eval, add_mul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [eval, mul_assoc, Finset.mul_sum]

/-- Evaluation test on the product of balls, in homogeneous coordinates.
This does not include integrality. -/
def testLat (n : I → ℕ) (C : I → B) (b : ℝ) : Lat p n where
  carrier := {f | ∀ z : I → K, (∀ i, z i ∈ (C i).disc p) →
    execute (fun i => vec (C i).center.rev (z i)) f ∈ Jump.valModule p K b}
  zero_mem' z _ := by simp
  add_mem' hf hg z hz := by
    rw [map_add]
    exact Submodule.add_mem _ (hf z hz) (hg z hz)
  smul_mem' x _ hf z hz := by
    rw [LinearMap.map_smul_of_tower]
    exact Submodule.smul_mem _ _ (hf z hz)

variable {C : I → Ball (Cp p)}

theorem mem_testLat :
    f ∈ testLat n C b ↔ OnProduct p C b f := Iff.rfl

theorem testLat_anti : Antitone (testLat n C) :=
  fun _ _ h _ hf z hz => Jump.valModule_anti p h (hf z hz)

theorem smul_testLat {t : ℝ} {r : K} (hr : ↑t ≤ valp p r) (hf : f ∈ testLat n C b) :
    r • f ∈ testLat n C (t+b) := by
  intro z hz
  rw [map_smul, smul_eq_mul, Jump.mem_valModule, AddValuation.map_mul, WithTop.coe_add]
  exact add_le_add hr (hf z hz)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed
