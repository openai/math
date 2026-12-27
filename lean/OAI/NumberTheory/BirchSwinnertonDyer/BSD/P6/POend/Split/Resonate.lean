module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.POend.Strum
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.POend.Twang.Twang

/-!
# Reciprocal costs in many dimensions

For the marker, on the middle coordinates minus the isolated axis:
choose a column close to the least cost. Then get rows representing
all coordinate functionals mod two with reciprocal cost. Work with
the lattice upstairs (additive subgroup of frame space, containing
the kernel).
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.POend
open Matrix Filter
open scoped Matrix.Norms.Operator

variable {ι : Type} [Fintype ι] [DecidableEq ι]

namespace Split

variable (t : Split ι) (g : Matrix ι ι ℂ) (v : t.V)

def Sounds (x : t.V → ℤ) (z : ι → ℂ) : Prop :=
  Faces t.K (t.target x) (g *ᵥ z)

def mute : Submodule ℝ (ι → ℂ) :=
  ((subspace t.K).comap g.mulVecLin).restrictScalars ℝ

def strings : AddSubgroup (ι → ℂ) where
  carrier := {z | ∃ x, x v = 0 ∧ t.Sounds g x z}
  zero_mem' := ⟨0, rfl, fun i _ ↦ by simp [target_cast]⟩
  add_mem' := by
    rintro z z' ⟨x, hx, h⟩ ⟨x', hx', h'⟩
    exact ⟨x+x', by simp [hx, hx'], fun i hi ↦ by simp [mulVec_add, h hi, h' hi, target_cast]⟩
  neg_mem' := by
    rintro z ⟨x, hx, h⟩
    exact ⟨-x, by simp [hx], fun i hi ↦ by simp [mulVec_neg, h hi, target_cast]⟩

lemma incl : (t.mute g).toAddSubgroup ≤ t.strings g v := by
  intro z hz
  change On t.K (g *ᵥ z) at hz
  exact ⟨0, rfl, fun i hi ↦ by simp [hz hi, target_cast]⟩

variable {t g v} {x : t.V → ℤ} {z : ι → ℂ}

lemma Sounds.read (s : t.Sounds g x z) (i : t.V) : (g *ᵥ z) i = x i := by
  rw [s (t.not_in_K i), target, embed_apply_self]

lemma Sounds.mute_iff (s : t.Sounds g x z) : z ∈ t.mute g ↔ x = 0 := by
  change On t.K (g *ᵥ z) ↔ _
  constructor
  · intro h
    funext i
    have e := h (t.not_in_K i)
    rw [s.read] at e
    simpa using e
  · rintro rfl i hi
    simp [s hi, target_cast]

lemma Sounds.lower (s : t.Sounds g x z) (h : z ∉ t.mute g) :
    1 ≤ ‖g‖ * ‖z‖ := by
  rw [s.mute_iff] at h
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  refine le_trans ?_ ((norm_le_pi_norm _ i.val).trans (linfty_opNorm_mulVec ..))
  rw [s.read, Complex.norm_intCast]
  exact_mod_cast (show (1:ℤ) ≤ |x i| from Int.add_one_le_iff.mpr (abs_pos.mpr hi))

lemma Sounds.cost (s : t.Sounds g x z) (hg : IsUnit g.det) :
    t.Cost .lower g x ‖z‖ :=
  ⟨_, s, by rw [Side.reader, mulVec_mulVec, nonsing_inv_mul _ hg, one_mulVec]⟩

lemma Sounds.half (s : t.Sounds g x z)
    {y : t.V → ℤ} (two : x = y+y) :
    t.Sounds g y ((2 : ℂ)⁻¹ • z) := by
  intro i hi
  rw [mulVec_smul, Pi.smul_apply, s hi, target_cast, target_cast, two, map_add, Pi.add_apply,
      Int.cast_add, smul_eq_mul]
  ring

def Clear (t : Split ι) (g : Matrix ι ι ℂ) (v : t.V) (r : ℝ) : Prop :=
  ∀ z ∈ t.strings g v, z ∉ t.mute g → r ≤ ‖z‖

lemma Sounds.primitive (s : t.Sounds g x z) (x0 : x v = 0) (h : z ∉ t.mute g)
    {r : ℝ} (c : t.Clear g v r) (hz : ‖z‖ < 2*r) :
    ∃ i, ¬ 2 ∣ x i := by
  by_contra! even
  choose y hy using even
  have e : x = y+y := funext fun i ↦ (hy i).trans (two_mul _)
  have hy0 : y v = 0 := by simpa using (hy v).symm.trans x0
  have sf := s.half e
  have yn : y ≠ 0 := by
    rw [s.mute_iff, e] at h
    intro he
    exact h (by rw [he, add_zero])
  have := c _ ⟨_, hy0, sf⟩ (mt sf.mute_iff.mp yn)
  rw [norm_smul, norm_inv, Complex.norm_ofNat] at this
  linarith

variable (hg : IsUnit g.det)
include hg

lemma basis_sound (i : t.V) :
    t.Sounds g (Pi.single i 1) (g⁻¹ *ᵥ Pi.single i.val 1) := by
  intro _ _
  rw [mulVec_mulVec, mul_nonsing_inv _ hg, one_mulVec, target_single, Int.cast_one]

lemma basis_string (i : t.V) (hi : i ≠ v) :
    (g⁻¹ *ᵥ Pi.single i.val 1) ∈ t.strings g v :=
  ⟨_, Pi.single_eq_of_ne hi.symm _, basis_sound hg i⟩

lemma pluck {i : t.V} (hi : i ≠ v)
    {M : ℝ} (hM : 0 < M) (bg : ‖g‖ ≤ M) (bi : ‖g⁻¹‖ ≤ M) :
    ∃ r, 0 < r ∧ r ≤ M ∧ 1 ≤ r*M ∧ t.Clear g v r ∧
      ∃ x, x v = 0 ∧ (∃ k, ¬ 2 ∣ x k) ∧ t.Cost .lower g x (2*r) := by
  let S := {b | ∃ z ∈ t.strings g v, z ∉ t.mute g ∧ b = ‖z‖}
  have bs : ‖g⁻¹ *ᵥ Pi.single i.val 1‖ ∈ S := by
    refine ⟨_, basis_string hg i hi, ?_, rfl⟩
    rw [(basis_sound hg i).mute_iff]
    intro h
    simpa using congrFun h i
  have lb : ∀ b ∈ S, 1/M ≤ b := by
    rintro _ ⟨z, ⟨x, -, s⟩, hn, rfl⟩
    exact (div_le_iff₀' hM).mpr
      ((s.lower hn).trans (mul_le_mul_of_nonneg_right bg (norm_nonneg _)))
  have pos : 0 < 1/M := by positivity
  obtain ⟨r, hr, b, _, ⟨z, ⟨x, x0, s⟩, hn, rfl⟩, short⟩ := Twang.near S ⟨_, bs⟩ pos lb
  have c : t.Clear g v r := fun z hz hn ↦ b _ ⟨z, hz, hn, rfl⟩
  have hz : ‖z‖ < 2*r := by linarith
  refine ⟨r, pos.trans_le hr, (b _ bs).trans ((linfty_opNorm_mulVec ..).trans ?_),
    (div_le_iff₀ hM).mp hr, c, x, x0, s.primitive x0 hn c hz, (s.cost hg).mono hz.le⟩
  rwa [Pi.norm_single, norm_one, mul_one]

lemma resonate {r : ℝ} (hr : 0 < r) (c : t.Clear g v r)
    (l : Isolated v.val g) (m : Mirror g) (j : t.V) :
    ∃ y, y v = 0 ∧ (∀ i, i ≠ v → 2 ∣ y i - (Pi.single j 1 : t.V → ℤ) i) ∧
      t.Cost .upper g y (5^(Module.finrank ℝ (ι → ℂ)) / r) := by
  let h := ((LinearMap.proj j.val).comp g.mulVecLin).toContinuousLinearMap
  let a : (ι → ℂ) →L[ℝ] ℝ := Complex.reCLM.comp (h.restrictScalars ℝ)
  have van (z) (hz : z ∈ t.mute g) : a z = 0 := by
    change On t.K (g *ᵥ z) at hz
    change ((g *ᵥ z) j).re = 0
    rw [hz (t.not_in_K j), Complex.zero_re]
  obtain ⟨f, b, mute, read⟩ := Twang.match_mod_two _ _ (t.incl g v) hr c a van
  let w := fun i ↦ if i = v.val then 0 else realRow g f i
  have off : Off t.K w := by
    intro i hi
    have hz : (g⁻¹ *ᵥ Pi.single i 1) ∈ t.mute g := by
      change On _ (g *ᵥ _)
      rw [mulVec_mulVec, mul_nonsing_inv _ hg, one_mulVec]
      exact single_on hi
    simp only [w, realRow, mute _ hz, Complex.ofReal_zero, ite_self]
  have co (i : t.V) : ∃ u : ℤ, w i = u ∧
      (i ≠ v → 2 ∣ u - (Pi.single j 1 : t.V → ℤ) i) := by
    by_cases e : i = v
    · subst i; exact ⟨0, by simp [w], by simp⟩
    have ai : a (g⁻¹ *ᵥ Pi.single i.val 1) =
        ((Pi.single j 1 : t.V → ℤ) i : ℝ) := by
      change ((g *ᵥ _) j).re = _
      rw [(basis_sound hg i).read]
      by_cases e : j = i
      · simp [e]
      · simp [e, Ne.symm e]
    obtain ⟨k, hk⟩ := read _ (basis_string hg i e)
    refine ⟨_ + 2*k, ?_, fun _ ↦ by rw [add_sub_cancel_left]; exact dvd_mul_right ..⟩
    unfold w realRow
    rw [_root_.ite_eq_right (mt Subtype.ext e), hk, ai]
    push_cast
    rfl
  choose y eq parity using co
  exact ⟨y, by simpa [w] using (eq v).symm, parity, w, (t.faces_upper ..).mpr ⟨off, funext eq⟩,
    (l.mask _).trans ((m.cost hg f).trans ((le_div_iff₀ hr).mpr b))⟩

public lemma resonate_all {i : t.V} (hi : i ≠ v)
    (l : Isolated v.val g) (m : Mirror g)
    {M : ℝ} (hM : 0 < M) (bg : ‖g‖ ≤ M) (bi : ‖g⁻¹‖ ≤ M) :
    ∃ r, 0 < r ∧ r ≤ M ∧ 1 ≤ r*M ∧
      (∃ x, x v = 0 ∧ (∃ k, ¬ 2 ∣ x k) ∧ t.Cost .lower g x (2*r)) ∧
      ∀ j, ∃ y, y v = 0 ∧ (∀ i, i ≠ v → 2 ∣ y i - (Pi.single j 1 : t.V → ℤ) i) ∧
        t.Cost .upper g y (5^(Module.finrank ℝ (ι → ℂ)) / r) := by
  obtain ⟨r, p, r₁, r₂, c, x⟩ := pluck hg hi hM bg bi
  exact ⟨r, p, r₁, r₂, x, resonate hg p c l m⟩

end Split

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.POend
