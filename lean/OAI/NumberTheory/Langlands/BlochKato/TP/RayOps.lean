module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Rays
public import OAI.NumberTheory.Langlands.BlochKato.TP.Shift

/-! # Ray and ribbon operations -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP

variable {R : Type} [CommRing R] {A : Spectrum R}
variable {U : Type} [AddCommGroup U] [Module ℝ U]
variable {I J : Band} {s d e : U} {x y : R}

theorem packet_reflect_smul [Preorder U] [PosSMulMono ℝ U] : PosSMulReflectLE ℝ U where
  le_of_smul_le_smul_left := by
    intro _ hr _ _ h
    have := smul_le_smul_of_nonneg_left h (inv_pos.mpr hr).le
    rwa [inv_smul_smul₀ hr.ne', inv_smul_smul₀ hr.ne'] at this

namespace Layer

variable [PartialOrder U] (L : Layer A U)

theorem ribbon_zero (I : Band) (s : U) : L.ribbon I s 0 = L.ray I s := by
  simp only [ribbon, ray, add_zero]

theorem ribbon_zero_left (I : Band) (d : U) : L.ribbon I 0 d = L.level I d := by
  simp only [ribbon, smul_zero, zero_add, family_const]

theorem ray_zero (I : Band) : L.ray I 0 = L.level I 0 := by
  rw [← ribbon_zero, ribbon_zero_left]

variable [PosSMulMono ℝ U]

theorem ray_mono (h : I ≤ J) (hle : d ≤ e) :
    L.ray I d ≤ L.ray J e :=
  L.family_mono h fun _ hr =>
    smul_le_smul_of_nonneg_left hle (I.lo_nonneg.trans hr.1)

variable [IsOrderedAddMonoid U]

theorem ribbon_mono {t : U} (h : I ≤ J) (hst : s ≤ t) (hle : d ≤ e) :
    L.ribbon I s d ≤ L.ribbon J t e :=
  L.family_mono h fun _ hr =>
    add_le_add (smul_le_smul_of_nonneg_left hst (I.lo_nonneg.trans hr.1)) hle

theorem Closed.ray {L : Layer A U} (h : L.Closed) (he : 0 ≤ e)
    (hx : ∀ ε : ℝ, 0 < ε → x ∈ L.ray I (d + ε • e)) : x ∈ L.ray I d := by
  apply h.family (smul_nonneg I.hi_pos.le he)
  intro ε hε
  refine L.family_mono le_rfl (fun r hr => ?_) (hx ε hε)
  rw [smul_add, smul_comm r ε]
  exact add_le_add le_rfl (smul_le_smul_of_nonneg_left (smul_le_smul_of_nonneg_right hr.2 he) hε.le)

end Layer

namespace Budget

variable [Lattice U] (B : Budget R U)

theorem ribbon_zero (I : Band) (s : U) : B.ribbon I s 0 = B.ray I s :=
  B.layer.ribbon_zero I s

theorem ribbon_zero_left (I : Band) (d : U) : B.ribbon I 0 d = B.wire I d :=
  B.layer.ribbon_zero_left I d

theorem ray_zero (I : Band) : B.ray I 0 = B.wire I 0 :=
  B.layer.ray_zero I

theorem one_mem_ray (a : ℝ) (ha : 0 < a) (d : U) : (1 : R) ∈ B.ray (.upto a ha) d :=
  B.static_mem_family B.static_one (by rw [zero_smul]; exact B.one_mem) a ha

variable [PosSMulMono ℝ U]

theorem ray_mono (h : I ≤ J) (hle : d ≤ e) : B.ray I d ≤ B.ray J e :=
  B.layer.ray_mono h hle

theorem smul_inf {r : ℝ} (hr : 0 ≤ r) (d e : U) : r • (d ⊓ e) = r • d ⊓ r • e := by
  rcases hr.eq_or_lt with rfl|hr
  · simp
  have : PosSMulReflectLE ℝ U := packet_reflect_smul
  exact (OrderIso.smulRight hr).map_inf d e

variable [IsOrderedAddMonoid U]

theorem ray_inf (hc : B.Closed) (I : Band) (d e : U) :
    B.ray I (d ⊓ e) = B.ray I d ⊓ B.ray I e :=
  (B.layer.family_congr (fun _ hr => smul_inf (I.lo_nonneg.trans hr.1) d e)).trans
    (family_inf hc (I.lip_smul d) (I.lip_smul e))

theorem ribbon_inf (hc : B.Closed) (I : Band) (s d e : U) :
    B.ribbon I s (d ⊓ e) = B.ribbon I s d ⊓ B.ribbon I s e := by
  simp only [← B.shift_wire hc, wire_inf]

theorem mul_mem_ray (hc : B.Closed) (hx : x ∈ B.ray I d) (hy : y ∈ B.ray J d) :
    x * y ∈ B.ray (I + J) d :=
  mul_mem_family hc (I.lip_smul d) (J.lip_smul d)
    (fun _ _ _ _ => (add_smul ..).ge) hx hy

theorem ribbon_mono {t : U} (h : I ≤ J) (hst : s ≤ t) (hle : d ≤ e) :
    B.ribbon I s d ≤ B.ribbon J t e :=
  B.layer.ribbon_mono h hst hle

omit [PosSMulMono ℝ U] in
theorem static_mul_mem_ribbon (hx : B.Static x) (hx' : x ∈ B.box d)
    (hy : y ∈ B.ribbon I s e) : x * y ∈ B.ribbon I s (d + e) := by
  have := static_mul_mem_family hx hx' hy
  exact B.layer.family_mono le_rfl (fun _ _ => (add_left_comm _ _ _).le) this

theorem Luminous.shimmers {B : Budget R U} (h : B.Luminous) : B.Shimmers := by
  intro d x hx
  refine ⟨(2 : ℝ) • |d|, h (B.layer.level_le_family (fun r hr => ?_) hx)⟩
  rw [smul_smul]
  exact (le_abs_self d).trans (by
    simpa only [one_smul] using smul_le_smul_of_nonneg_right (show 1 ≤ r * 2 from
      (div_le_iff₀ zero_lt_two).mp hr.1) (abs_nonneg d))

theorem Shimmers.ray {B : Budget R U} (h : B.Shimmers) (hx : x ∈ B.ray .high d) :
    ∃ (e : U) (y : B.Trunc), IsIdempotentElem y ∧
      y.val ∈ B.ray .unit e ∧ B.slice .high y.val = x := by
  obtain ⟨c,hc⟩ := (Band.high.lip_smul d).exists_bound
  exact h (B.layer.family_le_level hc hx)

theorem shift_ribbon (hc : B.Closed) (t : U) (I : Band) (s d : U) :
    (B.shift hc t).ribbon I s d = B.ribbon I (t + s) d :=
  (B.shift_family hc t (I.lip_affine ..)).trans
    (B.layer.family_congr (fun _ _ => by rw [smul_add, add_assoc]))

theorem shift_ray (hc : B.Closed) (t : U) (I : Band) (d : U) :
    (B.shift hc t).ray I d = B.ray I (t + d) := by
  rw [← ribbon_zero, shift_ribbon, ribbon_zero]

theorem luminous_shift (hc : B.Closed) (h : B.Luminous) (t : U) :
    (B.shift hc t).Luminous := by
  intro d x hx
  rw [shift_ray] at hx
  rw [shift_ray]
  exact h hx

end Budget
end OAI.NumberTheory.Langlands.BlochKato.TP
