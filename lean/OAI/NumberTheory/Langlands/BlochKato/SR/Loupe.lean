module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Study.Tracks
import OAI.NumberTheory.Langlands.BlochKato.HS.TraceBasic
import OAI.NumberTheory.Langlands.BlochKato.HS.BoxEnergy.BoxComplete
import Mathlib.Analysis.InnerProductSpace.Dual

/-! # The microscopic response -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Filter Skew
open Ink (Mat)
open scoped Topology RealInnerProductSpace _root_.Matrix.Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {R : Spectrum ι} {S : Study R}

namespace Shot

variable {K : ℝ} (z : Shot R K)

lemma above_eq (x) :
    HS.above z.p.D.d 0 z.t z.t x = z.Λ^2 * z.surplus x := by
  rw [HS.above,sub_zero,← surplus_eq]
  rfl

lemma cont_surplus : Continuous z.surplus := by
  have e : z.surplus = fun x => HS.above z.p.D.d 0 z.t z.t x / z.Λ^2 := by
    funext x
    rw [above_eq,mul_div_cancel_left₀ _ (pow_ne_zero _ z.Λpos.ne')]
  rw [e]
  exact (HS.continuous_above _ 0 z.ht z.ht).div_const _

lemma box : HS.BoxEnergy Set.univ z.W (fun x e => z.surplus x ≤ e) := by
  intro n v L s e c full contr ps edges tube pc faces
  apply le_of_mul_le_mul_left _ (pow_pos z.Λpos 2)
  rw [Finset.mul_sum,mul_left_comm (z.Λ^2) (s^2),mul_left_comm (z.Λ^2) 2]
  simp_rw [← mul_pow]
  refine z.stable.pays z.ht z.ht v L s _ (fun i => z.Λ * c i) full contr ps edges ?_
    (fun i => mul_nonneg z.Λpos.le (pc i)) ?_
  · obtain ⟨ε,he,h⟩ := tube
    refine ⟨ε,he,fun p hp x hx => ?_⟩
    dsimp only
    rw [above_eq]
    exact mul_le_mul_of_nonneg_left (h p hp x hx) (sq_nonneg _)
  · intro i hi p hp
    have ci : c i ≠ 0 := right_ne_zero_of_mul hi
    change _ ≤ L (z.w (z.st _).z - z.w (z.st _).z) i
    rw [w_eq,map_smul]
    exact mul_le_mul_of_nonneg_left (faces i ci p hp) z.Λpos.le

end Shot

namespace Spectrum
variable (R)

/-- Vectors not detected by tile tests. -/
def mute : Submodule ℝ R.M.Space where
  carrier := {w | ∀ f, R.Tile f → ⟪R.M.vec f,w⟫ = 0}
  zero_mem' _ _ := by simp
  add_mem' a b := fun f h => by rw [inner_add_right,a _ h,b _ h,add_zero]
  smul_mem' c _ a := fun f h => by rw [inner_smul_right,a _ h,mul_zero]

abbrev audible := (mute R)ᗮ

lemma Tile.audible {f} (hf : R.Tile f) : R.M.vec f ∈ R.audible :=
  fun _ hx => (real_inner_comm ..).trans (hx f hf)

lemma audible_ext {w v} (a : w ∈ R.audible) (b : v ∈ R.audible)
    (h : ∀ f, R.Tile f → ⟪R.M.vec f,w⟫ = ⟪R.M.vec f,v⟫) : w = v := by
  have m : w-v ∈ R.mute := fun f hf => by rw [inner_sub_right,h f hf,sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp ((R.audible.sub_mem a b) _ m))

end Spectrum

namespace Study.Scope

variable (p : Scope S)

/-- Through the microscope. -/
def glass (n) (x : S.Site n) :=
  (S.scale n)⁻¹ • ((S.z n).W x - (S.z n).W (p.axis n 0))

lemma glass_sub (n) (x y : S.Site n) :
    p.glass n x - p.glass n y =
      (S.scale n)⁻¹ • ((S.z n).W x - (S.z n).W y) := by
  rw [glass,glass,← smul_sub,sub_sub_sub_cancel_right]

lemma dark (n) : p.glass n (p.axis n 0) = 0 := by simp [glass]

variable [Nonempty ι]
variable {p} {x y : ∀ n, S.Site n} {X Y : Mat ι}

lemma Tracks.lip (h : p.Tracks x X) (k : p.Tracks y Y) :
    Upper S.l (fun n => dist (p.glass n (x n)) (p.glass n (y n)))
      (dist X Y * √(2*(p.energy+1))) := by
  apply (Upper.lim ((h.sep k).mul_const _)).cover
  filter_upwards [h.segment k (lt_add_one _)] with n a
  have e := HS.BoxEnergy.dist_sq (S.z n).box (S.z n).cont_surplus (Set.mem_univ _) (Set.mem_univ _) a
  have := S.pos n
  rw [dist_eq_norm_sub,glass_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),
    ← dist_eq_norm_sub,div_mul_eq_mul_div,inv_mul_eq_div,
    div_le_div_iff_of_pos_right (S.pos n)]
  have := p.nn
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  exact e

variable (p)

lemma registers (X) :
    ∃ w ∈ R.audible, ∀ v ∈ R.audible, Tendsto (fun n => ⟪v,p.glass n (p.axis n X)⟫)
      S.l (𝓝 ⟪v,w⟫) := by
  let f n := p.glass n (p.axis n X)
  obtain ⟨C,b⟩ : ∃ C, ∀ᶠ n in S.l, ‖f n‖ ≤ C := by
    have h := (p.tracks X).lip (p.tracks 0)
    simp only [dark, dist_zero_right] at h
    exact ⟨_,h _ (lt_add_one _)⟩
  have a (v : R.audible) :
      ∃ l ∈ Set.Icc (-(C*‖v‖)) (C*‖v‖), Tendsto (fun n => ⟪v.val,f n⟫) S.l (𝓝 l) := by
    apply S.compact isCompact_Icc
    filter_upwards [b] with n bn
    apply abs_le.mp
    rw [mul_comm C]
    exact (abs_real_inner_le_norm ..).trans (mul_le_mul_of_nonneg_left bn (norm_nonneg _))
  choose l bl hl using a
  let m : R.audible →ₗ[ℝ] ℝ :=
    { toFun := l
      map_add' := fun v w => tendsto_nhds_unique (hl _) (by
        simpa only [Submodule.coe_add,inner_add_left] using (hl v).add (hl w))
      map_smul' := fun t v => tendsto_nhds_unique (hl _) (by
        simpa only [Submodule.coe_smul_of_tower, real_inner_smul_left, RingHom.id_apply,
          smul_eq_mul] using (hl v).const_mul t) }
  let L := m.mkContinuous C (fun v => abs_le.mpr (bl v))
  let w := (InnerProductSpace.toDual ℝ R.audible).symm L
  refine ⟨w,w.property,fun v hv => ?_⟩
  have e : ⟪v,w.val⟫ = l ⟨v,hv⟩ := by
    rw [real_inner_comm]
    exact InnerProductSpace.toDual_symm_apply (x := (⟨v,hv⟩ : R.audible)) (y := L)
  rw [e]
  exact hl _

def read (X) := (p.registers X).choose

lemma heard (X) : p.read X ∈ R.audible := (p.registers X).choose_spec.1

variable {p}

lemma Tracks.listen (h : p.Tracks x X) {v} (hv : v ∈ R.audible) :
    Tendsto (fun n => ⟪v,p.glass n (x n)⟫) S.l (𝓝 ⟪v,p.read X⟫) := by
  have k := h.lip (p.tracks X)
  rw [dist_self,zero_mul] at k
  have g : Tendsto (fun n => ⟪v,p.glass n (x n)⟫ - ⟪v,p.glass n (p.axis n X)⟫)
      S.l (𝓝 0) := by
    have b := k.scale (norm_nonneg v)
    rw [mul_zero] at b
    apply Upper.abs_zero
    apply b.cover
    filter_upwards with n
    rw [← inner_sub_right,dist_eq_norm_sub]
    exact abs_real_inner_le_norm ..
  simpa [read] using g.add ((p.registers X).choose_spec.2 _ hv)

lemma read_zero : p.read 0 = 0 := by
  apply R.audible_ext (p.heard 0) (R.audible.zero_mem)
  intro f hf
  apply tendsto_nhds_unique ((p.tracks 0).listen (hf.audible R))
  simp [dark]

end Study.Scope
end OAI.NumberTheory.Langlands.BlochKato.SR
