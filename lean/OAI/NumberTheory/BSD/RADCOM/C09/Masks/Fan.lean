module

public import OAI.NumberTheory.BSD.RADCOM.C09.Masks.Reel
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.IntMul
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.IntervalIntegral
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Semi
import OAI.NumberTheory.BSD.RADCOM.Pressure.CapMap

/-! # Star algebra with mesh cells

We want to compute the rank of the augmented trial (one constraint
per mesh cell) in terms of pressure. Here we fit it into the general
star comparison, using both the original leaves and all the cell tapes.
To implement the target of a mesh cell we quotient by that target
via an integral arrow. Then:
- The kernel cut is the soft-hard domain up to a swap.
- The diagonal cut is the augmented trial.
- The star meets the hypotheses for comparison (both regular and clear
  versions).
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C09.Masks
open Sheet Ob Arr Cut OAI.NumberTheory.HeckeWeil.AR
open scoped Classical

variable {W : Coh} {G : QGroup} {L : Weaver W G} {I J : Type}
variable [W.Core] {R : Rotor W G} {T : Kernel W G} {n : ℕ}

namespace Reel
variable (a : Reel R T n) [Finite I] (v : Venue L I)

def profiles : I ⊕ Spot n → Profile G := Sum.elim v.p a.profile

omit [W.Core] [Finite I] in
lemma profiles_lsc : ∀ i, (a.profiles v i).Lsc
  | .inl i => v.lsc i
  | .inr i => a.lsc i

def net (M : W.G.Cut) (E : Spot n → W.G.Cut) : KNet W G (I ⊕ Spot n) where
  obj := a.obj * v.obj
  mask := host a.obj * M
  tape := Sum.elim v.c.slot a.tape
  side := Sum.elim (fun i => v.rem i * a.obj)
    (fun i => a.rest i * W.post v.obj (E i))
  arrow := Sum.elim (fun _ => (W.η.ob a.obj).swap (W.η.ob v.obj))
    (fun i => (W.η.ob a.obj).id * (W.η.ob v.obj).proj (E i))

variable [L.Ready] {M : W.G.Cut} {E : Spot n → W.G.Cut}

lemma net_input (hL : L.Normal R) (hx : W.Bundle v.X)
    (hm : W.Reg v.obj M) (he : ∀ i, W.Reg v.obj (E i)) :
    (a.net v M E).Input R := by
  have A := a.neutral.bundle
  have tape : ∀ i, ((a.net v M E).tape i).Input R
    | .inl i => (v.c.normal hL i).toInput
    | .inr i => (a.normal i).toInput
  refine ⟨⟨A.reg_full.mul hm, fun i => (tape i).toBasic, ?_, ?_⟩, tape⟩
  · rintro (i | i)
    · exact (v.bundle_rem hx i).mul A
    · exact (a.neutral_rest i).bundle.mul (he i).bundle_post
  · rintro (i | i) <;> simp only [net, Sum.elim_inl, Sum.elim_inr, ← mul_assoc]
    · rw [← v.peel i]
      exact (W.isom_swap A hm.bundle).toIntegral
    · rw [← a.peel i]
      exact (W.integral_id A).mul (he i).integral_proj

lemma net_clear (hx : W.Neutral v.X)
    (hm : W.Clear v.obj M) (he : ∀ i, W.Clear v.obj (E i)) :
    (a.net v M E).Clear where
  mask := a.neutral.clear_full.mul hm
  side
    | .inl i => (v.neutral_rem hx i).mul a.neutral
    | .inr i => (a.neutral_rest i).mul (he i).neutral_post

omit [W.Core] in
private lemma comap_proj {A B : W.G.Ob} {X Y}
    (hx : X ≤ A.full) (hy : Y ≤ B.full) :
    (A.id * B.proj Y).comap (X * (B.quot Y).full) = A.cross B X Y := by
  simpa only [tgt_proj, src_proj, ker_proj hy] using (B.epi_proj Y).comap_id_mul_cyl hx

lemma net_kernel (hm : M ≤ host v.obj) (he : ∀ i, W.Reg v.obj (E i)) (z) :
    (a.net v M E).kernel (a.profiles v) z =
      ((W.η.ob a.obj).swap (W.η.ob v.obj)).comap
        (SoftHard.hard v.obj E a.tile (a.kernel z) (v.domain M z)) := by
  unfold KNet.kernel SoftHard.hard
  rw [meets_sum]
  change _ = (_ : W.G.Arr).comap (meets (v.domain M z * host a.obj)
    (fun i => W.cyl v.obj a.obj (E i) (a.slab z i)))
  rw [comap_meets, comap_swap_mul le_rfl (v.domain_le hm z), v.domain_meets hm,
    mul_meets_cut le_rfl hm (v.ray_le z)]
  simp only [net, profiles, Sum.elim_inl, Sum.elim_inr]
  congr 1
  · congr 1
    funext i
    rw [gen_mul, full_mul, ← mul_assoc]
    exact comap_swap_mul le_rfl (v.ray_le z i)
  · funext i
    rw [gen_mul, full_mul, ← mul_assoc, Coh.cyl,
      comap_swap_cross (a.slab_le z i) (he i).le,
      (he i).eta_post]
    exact comap_proj (a.slab_le z i) (he i).le

lemma cap_net (hm : W.Reg v.obj M) (he : ∀ i, W.Reg v.obj (E i)) (z) (q t : ℝ) :
    W.capAt q (a.net v M E).obj ((a.net v M E).kernel (a.profiles v) z) t =
      W.capAt q (v.obj * a.obj)
        (SoftHard.hard v.obj E a.tile (a.kernel z) (v.domain M z)) t := by
  rw [a.net_kernel v hm.le he]
  unfold Coh.capAt
  congr 1
  exact (W.isom_swap a.neutral.bundle hm.bundle).cap_comap _ _

omit [W.Core] in
private lemma swap_bigger {A B H : W.G.Ob} (h : H.Apart A) :
    H.id * A.swap B = A.swap (H * B) := by
  rwₒ [swap_mul_right, h.symm.swap, ← id_mul, h.symm.commute.eq,
    mul_assoc, comp_id]

lemma net_diag [C08.AlgebraTheory] (he : ∀ i, W.Reg v.obj (E i)) :
    (a.net v M E).diag T (host T.obj) (a.profiles v) = a.augmented v M E := by
  unfold KNet.diag augmented
  rw [meets_sum]
  simp only [net, profiles, Sum.elim_inl, Sum.elim_inr]
  congr 1
  · congr 1
    · rw [a.thick_obj, host_mul, mul_assoc]
    funext i
    rw [gen_mul, full_mul, ← mul_assoc, a.beam_thick v,
        swap_bigger a.gen_sep]
    exact comap_swap_mul le_rfl ((v.beam_le a.center.toBasic i).trans_eq (full_mul ..).symm)
  · funext i
    rw [gen_mul, full_mul, ← mul_assoc, ← mul_assoc, ← id_mul,
        ← gen_mul, ← a.thick_obj, (he i).eta_post]
    exact comap_proj (a.edge_le i) (he i).le

end Reel
end OAI.NumberTheory.BSD.RADCOM.C09.Masks
