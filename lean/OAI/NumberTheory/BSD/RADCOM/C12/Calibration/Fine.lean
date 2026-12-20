module

public import OAI.NumberTheory.BSD.RADCOM.C12.FrameSet
public import OAI.NumberTheory.BSD.RADCOM.QMat.Borel

/-!
# Fine values

After splitting the cocycle each row has a rotation into one common
frame. Definitions related to these fine readings.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C12.FrameSet

open scoped Quaternion

variable {a : ℕ} {I : Type} [Fintype I] (S : FrameSet a I)

/-- The space of fine values. -/
abbrev Fine := S.Val × Rot a

def frame (l : S.Fine) : QMat (Fin a) I :=
  l.2.val * l.1.val

lemma bijective_frame (l : S.Fine) : Function.Bijective (S.frame l).vec := by
  have h : ⇑(S.frame l).vec = (QMat.unitaryCol l.2) ∘ (l.1.val.vec) :=
    funext fun x => QMat.mul_vec _ _ x
  rw [h]
  exact (QMat.unitaryCol l.2).bijective.comp (S.bijective l.1.property)

def read (z : ℍ) (l : S.Fine) : (I → ℝ) →ₗ[ℝ] QCol (Fin a) where
  toFun x := (S.frame l).vec x * QMat.scalar z
  map_add' x y := by rw [map_add, QMat.add_mul]
  map_smul' c x := by rw [map_smul, QMat.smul_mul]; rfl

lemma read_apply (z : ℍ) (l : S.Fine) (x : I → ℝ) :
    S.read z l x = (S.frame l).vec x * QMat.scalar z := rfl

lemma read_apply' (z : ℍ) (l : S.Fine) (x : I → ℝ) :
    S.read z l x = l.2.val * (l.1.val.vec x * QMat.scalar z) := by
  rw [read_apply, frame, QMat.mul_vec, QMat.mul_assoc]

lemma read_one (l : S.Fine) (x : I → ℝ) :
    S.read 1 l x = (S.frame l).vec x := by
  rw [read_apply, QMat.scalar_one, QMat.mul_one]

lemma read_smul (r : ℝ) (z : ℍ) (l : S.Fine) (x : I → ℝ) :
    S.read (r • z) l x = r • S.read z l x := by
  rw [read_apply, QMat.scalar_smul, QMat.mul_smul, read_apply]

lemma norm_read (z : ℍ) (l : S.Fine) (x : I → ℝ) :
    ‖S.read z l x‖ = ‖l.1.val.vec x‖ * ‖z‖ := by
  rw [read_apply', QMat.norm_unitary_mul, QMat.norm_mul_scalar]

lemma read_surjective {z : ℍ} (hz : z ≠ 0) (l : S.Fine) :
    Function.Surjective (S.read z l) := by
  intro y
  obtain ⟨x, hx⟩ := (S.bijective_frame l).2 (y * QMat.scalar z⁻¹)
  refine ⟨x, ?_⟩
  rw [read_apply, hx, QMat.mul_assoc, ← QMat.scalar_mul,
    inv_mul_cancel₀ hz, QMat.scalar_one, QMat.mul_one]

def rough (p : S.Fine × S.Fine) : S.PairVal :=
  ((p.1.1, p.2.1), p.1.2⁻¹ * p.2.2)

lemma continuous_rough : Continuous S.rough :=
  (continuous_fst.fst.prodMk continuous_snd.fst).prodMk
    (continuous_fst.snd.inv.mul continuous_snd.snd)

lemma measurable_rough : Measurable S.rough := S.continuous_rough.measurable


lemma surjective_rough : Function.Surjective S.rough :=
  fun p => ⟨((p.1.1,1),(p.1.2,p.2)), by simp [rough]⟩

lemma norm_pairRead_rough (z w : ℍ) (l k : S.Fine) (x y : I → ℝ) :
    ‖S.pairRead z w (S.rough (l,k)) x y‖ = ‖S.read z l x + S.read w k y‖ := by
  rw [← QMat.norm_unitary_mul l.2, pairRead, QMat.mul_add, read_apply', read_apply',
    ← QMat.mul_assoc _ (S.rough _).2.val]
  rw [show l.2.val * (S.rough (l,k)).2.val = k.2.val from
    congrArg Subtype.val (mul_inv_cancel_left l.2 k.2)]
  rfl

variable {T : Type*} [TopologicalSpace T]

lemma continuous_frame : Continuous S.frame :=
  continuous_snd.subtype_val.qmat_mul continuous_fst.subtype_val

lemma continuous_vec {l : T → S.Val} {x : T → I → ℝ}
    (hl : Continuous l) (hx : Continuous x) :
    Continuous (fun t => (l t).val.vec (x t)) :=
  hl.subtype_val.qmat_mul (QMat.realCol.continuous_of_finiteDimensional.comp hx)

lemma continuous_read {l : T → S.Fine} {z : T → ℍ} {x : T → I → ℝ}
    (hz : Continuous z) (hl : Continuous l) (hx : Continuous x) :
    Continuous (fun t => S.read (z t) (l t) (x t)) :=
  ((S.continuous_frame.comp hl).qmat_mul
    (QMat.realCol.continuous_of_finiteDimensional.comp hx)).qmat_mul
    (QMat.continuous_scalar.comp hz)

lemma continuous_pairRead {p : T → S.PairVal} (z w : ℍ) {x y : T → I → ℝ}
    (hp : Continuous p) (hx : Continuous x) (hy : Continuous y) :
    Continuous (fun t => S.pairRead z w (p t) (x t) (y t)) :=
  ((S.continuous_vec hp.fst.fst hx).qmat_mul continuous_const).add
    (hp.snd.subtype_val.qmat_mul
      ((S.continuous_vec hp.fst.snd hy).qmat_mul continuous_const))

lemma pairRead_smul (z w : ℍ) (p : S.PairVal) (r : ℝ) (x y : I → ℝ) :
    S.pairRead z w p (r • x) (r • y) = r • S.pairRead z w p x y := by
  simp only [pairRead, map_smul, QMat.smul_mul, QMat.mul_smul, smul_add]

structure Bounds (A B : ℝ) : Prop where
  pos : 0 < A
  pos' : 0 < B
  upper (z l x) : ‖S.read z l x‖ ≤ A * (‖z‖ * ‖x‖)
  lower (z l x) : ‖z‖ * ‖x‖ ≤ B * ‖S.read z l x‖

lemma exists_bounds : ∃ A B, S.Bounds A B := by
  have cp : IsCompact ((Set.univ : Set S.Val) ×ˢ Metric.sphere (0 : I → ℝ) 1) :=
    isCompact_univ.prod (isCompact_sphere ..)
  have hc := S.continuous_vec continuous_fst continuous_snd
  obtain ⟨a', ha'⟩ := cp.exists_bound_of_continuousOn hc.continuousOn
  obtain ⟨b, hb0, hb⟩ := cp.exists_forall_le' hc.norm.continuousOn (a := 0) (by
    rintro ⟨l,x⟩ ⟨-,hx⟩
    refine norm_pos_iff.mpr fun e => ?_
    have he : x = 0 := (S.bijective l.property).1 (e.trans (map_zero _).symm)
    simp [he] at hx)
  have both (l : S.Val) (x : I → ℝ) :
      ‖l.val.vec x‖ ≤ max a' 1 * ‖x‖ ∧ ‖x‖ ≤ b⁻¹ * ‖l.val.vec x‖ := by
    rcases eq_or_ne x 0 with rfl|hx
    · simp
    have hx' := norm_pos_iff.mpr hx
    have hx'' : ‖x‖⁻¹ • x ∈ Metric.sphere 0 1 := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
        inv_mul_cancel₀ hx'.ne']
    have hi := (ha' (l,_) ⟨Set.mem_univ _,hx''⟩).trans (le_max_left _ 1)
    have lo := hb (l,_) ⟨Set.mem_univ _,hx''⟩
    simp only [map_smul, norm_smul, norm_inv, norm_norm] at hi lo
    rw [mul_comm, ← inv_mul_le_iff₀ hx']
    refine ⟨hi,?_⟩
    rwa [le_inv_mul_iff₀ hb0, mul_comm, ← le_inv_mul_iff₀ hx']
  refine ⟨_, _, lt_of_lt_of_le zero_lt_one (le_max_right a' _), inv_pos.mpr hb0, ?_, ?_⟩
  · intro z l x
    rw [norm_read, mul_comm ‖z‖, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (both l.1 x).1 (norm_nonneg _)
  · intro z l x
    rw [norm_read, mul_comm ‖z‖, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (both l.1 x).2 (norm_nonneg _)

end OAI.NumberTheory.BSD.RADCOM.C12.FrameSet
