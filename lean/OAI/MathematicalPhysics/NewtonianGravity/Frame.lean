module

public import OAI.MathematicalPhysics.NewtonianGravity.NBodyDefs
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import OAI.MathematicalPhysics.NewtonianGravity.Mass.Center

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity

open scoped RealInnerProductSpace
open ContinuousLinearMap

variable {ι : Type} [Fintype ι]

/-- An orthonormal frame for the laboratory or centered configuration space
with mass metric. `pos` gives the positions in original variables;
`embed` subtracts the center of mass first if necessary. -/
structure Frame (m : Mass ι) (d : ℕ) (E : Type)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  positive : m.Pos
  centered : Bool
  pos : E →L[ℝ] Config ι d
  embed : Config ι d →L[ℝ] E
  cm_pos : centered → ∀ x, m.cm (pos x) = 0
  embed_pos (x) : embed (pos x) = x
  pos_embed (q) : pos (embed q) = if centered then m.central q else q
  inner_embed_left (q x) : ⟪embed q, x⟫ = m.pairing q (pos x)

/-- Laboratory mass coordinates. -/
abbrev Lab (ι : Type) (d : ℕ) := PiLp 2 (fun _ : ι => V d)

namespace Frame

section Lab

variable (m : Mass ι) (d : ℕ) (hm : m.Pos)

/-- Laboratory frame with `xᵢ = √mᵢ • qᵢ`. -/
@[no_expose] def lab (hm : m.Pos) : Frame m d (Lab ι d) where
  positive := hm
  centered := false
  pos := pi fun i => (√(m i))⁻¹ • PiLp.proj 2 (fun _ => V d) i
  embed := (PiLp.continuousLinearEquiv 2 ℝ _).symm.toContinuousLinearMap.comp
    (pi fun i => √(m i) • proj i)
  cm_pos h := (Bool.false_ne_true h).elim
  embed_pos x := by
    exact PiLp.ext fun i => smul_inv_smul₀ (Real.sqrt_pos_of_pos (hm i)).ne' (x i)
  pos_embed q := by
    exact funext fun i => inv_smul_smul₀ (Real.sqrt_pos_of_pos (hm i)).ne' (q i)
  inner_embed_left q x := by
    rw [PiLp.inner_apply, m.pairing_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    change ⟪√(m i) • q i, x i⟫ = m i * ⟪q i, (√(m i))⁻¹ • x i⟫
    rw [real_inner_smul_left, inner_smul_right, ← mul_assoc, ← div_eq_mul_inv, Real.div_sqrt]

@[simp] theorem lab_centered : (lab m d hm).centered = false := by rfl

theorem lab_pos_apply (x : Lab ι d) (i : ι) :
    (lab m d hm).pos x i = (√(m i))⁻¹ • x i := by rfl

theorem lab_embed_apply (q : Config ι d) (i : ι) :
    (lab m d hm).embed q i = √(m i) • q i := by rfl

end Lab

variable {m : Mass ι} {d : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (F : Frame m d E)

private theorem central_fixed {q : Config ι d} (h : m.cm q = 0) : m.central q = q :=
  funext fun i => show q i - m.cm q = q i from h ▸ sub_zero _

theorem pos_embed_fixed (q : Config ι d) (h : F.centered → m.cm q = 0) :
    F.pos (F.embed q) = q := by
  rw [F.pos_embed]
  split
  · exact central_fixed (h ‹_›)
  · rfl

theorem pos_injective : Function.Injective F.pos :=
  Function.LeftInverse.injective F.embed_pos

theorem pairing_pos (x y : E) : m.pairing (F.pos x) (F.pos y) = ⟪x, y⟫ := by
  rw [← F.inner_embed_left, F.embed_pos]

section Center

/-- Centered subspace in mass coordinates. -/
def centeredSpace : Submodule ℝ E :=
  LinearMap.ker (m.cm.comp F.pos).toLinearMap

private theorem central_good (hm : m.Pos) (q : Config ι d) : m.cm (m.central q) = 0 := by
  rw [Mass.center_apply]
  exact smul_eq_zero_of_right _ (hm.sum_rel _ q)

private theorem pairing_fixed (hm : m.Pos) (q : Config ι d) {p : Config ι d} (hp : m.cm p = 0) :
    m.pairing (m.central q) p = m.pairing q p := by
  change m.pairing (q - fun _ => m.cm q) p = _
  rw [map_sub, sub_apply]
  refine sub_eq_self.mpr ?_
  rw [m.pairing_apply]
  simp only [← inner_smul_right, ← inner_sum, ← hm.smul_center, hp, smul_zero, inner_zero_right]

private theorem embed_mem (q : Config ι d) :
    F.embed (m.central q) ∈ F.centeredSpace := by
  have h := central_good F.positive q
  change m.cm (F.pos (F.embed _)) = 0
  rw [F.pos_embed_fixed _ (fun _ => h)]
  exact h

/-- A centered frame by restriction, e.g., `(Frame.lab m d hm).center`. -/
@[no_expose] def center : Frame m d F.centeredSpace where
  positive := F.positive
  centered := true
  pos := F.pos.comp F.centeredSpace.subtypeL
  embed := (F.embed.comp m.central).codRestrict _ F.embed_mem
  cm_pos _ x := x.property
  embed_pos x := by
    apply Subtype.ext
    change F.embed (m.central (F.pos x)) = _
    rw [central_fixed (show m.cm (F.pos x) = 0 from x.property), F.embed_pos]
  pos_embed q := F.pos_embed_fixed _ (fun _ => central_good F.positive q)
  inner_embed_left q x :=
    (F.inner_embed_left _ _).trans (pairing_fixed F.positive q x.property)

@[simp] theorem center_centered : F.center.centered = true := by rfl

theorem center_pos (x) : F.center.pos x = F.pos x := by rfl

theorem center_embed (q) : (F.center.embed q : E) = F.embed (m.central q) := by rfl

end Center

/-! ## Pair difference geometry -/

/-- Pair difference in physical coordinates. -/
@[no_expose] def diff (i j : ι) : E →L[ℝ] V d :=
  ((proj i : Config ι d →L[ℝ] V d) - proj j).comp F.pos

theorem diff_apply (i j : ι) (x) : F.diff i j x = F.pos x i - F.pos x j := by rfl

theorem diff_embed (i j : ι) (q) : F.diff i j (F.embed q) = q i - q j := by
  rw [F.diff_apply, F.pos_embed]
  split
  · exact sub_sub_sub_cancel_right _ _ _
  · rfl

section Adjoint

private def kick [DecidableEq ι] (m : Mass ι) (i : ι) (y : V d) : Config ι d :=
  Pi.single i ((m i)⁻¹ • y)

private theorem kick_cm [DecidableEq ι] (hm : m.Pos) (i : ι) (y : V d) :
    m.cm (kick m i y) = m.total⁻¹ • y := by
  rw [kick, Mass.center_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [Pi.single_eq_same, smul_inv_smul₀ (hm i).ne']
  · intro j _ h
    rw [Pi.single_eq_of_ne h, smul_zero]

private theorem kick_pairing [DecidableEq ι] (hm : m.Pos) (i : ι) (y : V d) (q) :
    m.pairing (kick m i y) q = ⟪y, q i⟫ := by
  rw [kick, m.pairing_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [Pi.single_eq_same, ← real_inner_smul_left, smul_inv_smul₀ (hm i).ne']
  · intro j _ h
    rw [Pi.single_eq_of_ne h, inner_zero_left, mul_zero]

variable [FiniteDimensional ℝ E]

private theorem diff_adjoint [DecidableEq ι] (i j : ι) (y : V d) :
    adjoint (F.diff i j) y = F.embed (kick m i y - kick m j y) := by
  refine ext_inner_right ℝ fun x => ?_
  rw [adjoint_inner_left, F.diff_apply, inner_sub_right, F.inner_embed_left, map_sub, sub_apply,
    kick_pairing F.positive, kick_pairing F.positive]

theorem diff_adjoint_cm (i j : ι) (y : V d) : m.cm (F.pos (adjoint (F.diff i j) y)) = 0 := by
  classical
  have h : m.cm (kick m i y - kick m j y) = 0 := by
    rw [map_sub, kick_cm F.positive, kick_cm F.positive, sub_self]
  rw [F.diff_adjoint, F.pos_embed_fixed _ (fun _ => h)]
  exact h

theorem diff_square {i j : ι} (h : i ≠ j) (y : V d) :
    F.diff i j (adjoint (F.diff i j) y) = ((m i)⁻¹ + (m j)⁻¹) • y := by
  classical
  rw [F.diff_adjoint, F.diff_embed]
  simp only [Pi.sub_apply, kick, Pi.single_eq_same, Pi.single_eq_of_ne h,
    Pi.single_eq_of_ne h.symm, sub_zero, zero_sub, sub_neg_eq_add, add_smul]

end Adjoint

/-- Length scale for the pair map, inverse square root of the reduced mass. -/
def pairScale (_F : Frame m d E) (i j : ι) : ℝ :=
  √((m i)⁻¹ + (m j)⁻¹)

/-- Coisometric normalization of `diff` (for distinct labels). -/
def pairMap (i j : ι) : E →L[ℝ] V d :=
  (F.pairScale i j)⁻¹ • F.diff i j

theorem pairMap_apply (i j : ι) (x) :
    F.pairMap i j x = (F.pairScale i j)⁻¹ • F.diff i j x := rfl

private theorem inv_mass_pos (F : Frame m d E) (i j : ι) : 0 < (m i)⁻¹ + (m j)⁻¹ :=
  add_pos (inv_pos.mpr (F.positive i)) (inv_pos.mpr (F.positive j))

theorem pairScale_pos (i j : ι) : 0 < F.pairScale i j :=
  Real.sqrt_pos_of_pos (F.inv_mass_pos i j)

variable [FiniteDimensional ℝ E]

theorem pairMap_adjoint (i j : ι) (y : V d) :
    adjoint (F.pairMap i j) y = (F.pairScale i j)⁻¹ • adjoint (F.diff i j) y := by
  refine ext_inner_right ℝ fun x => ?_
  rw [adjoint_inner_left, F.pairMap_apply, inner_smul_right, real_inner_smul_left,
    adjoint_inner_left]

theorem pairMap_square {i j : ι} (h : i ≠ j) (y : V d) :
    F.pairMap i j (adjoint (F.pairMap i j) y) = y := by
  rw [F.pairMap_adjoint, F.pairMap_apply, map_smul, F.diff_square h, smul_smul, ← mul_inv]
  have hr : F.pairScale i j * F.pairScale i j = _ :=
    Real.mul_self_sqrt (F.inv_mass_pos i j).le
  rw [hr, inv_smul_smul₀ (F.inv_mass_pos i j).ne']

include F in
theorem nontrivial (hι : 2 ≤ Fintype.card ι) (hd : 0 < d) : Nontrivial E := by
  have : NeZero d := ⟨hd.ne'⟩
  obtain ⟨i, j, h⟩ := Fintype.one_lt_card_iff.mp hι
  exact Function.Surjective.nontrivial (f := F.pairMap i j) fun y => ⟨_, F.pairMap_square h y⟩

end Frame

end OAI.MathematicalPhysics.NewtonianGravity
