module

public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.RFTransferDisk

/-!
# Bundles and equivariance

`PBun.mat_*` and `PBun.cmat_*` for the transitions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open SmoothBranching
open scoped Extensions.Matrix
open Set SmoothBranching.Micro SmoothBranching.Ultra Pack
open scoped Topology Matrix Matrix.Norms.Elementwise ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

variable {Y : Mfd 3} [Pack Y]

variable {i j k : Disk Y} {x : V 3} {r s : ℝ}
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ∞ω}
variable {A : E → Matrix J I ℂ}

lemma cd_cmatrix_iff :
    ContDiff ℝ n A ↔ ∀ i j, ContDiff ℝ n fun x => A x i j :=
  contDiff_pi.trans (forall_congr' fun _ => contDiff_pi)

lemma cd_cmulVec {b : E → Arr I} (ha : ContDiff ℝ n A) (hb : ContDiff ℝ n b) :
    ContDiff ℝ n (fun x => A x *ᵥ b x) :=
  contDiff_pi.mpr fun i => ContDiff.sum fun j _ =>
    (cd_cmatrix_iff.mp ha i j).mul (contDiff_pi.mp hb j)

end

namespace PBun
open SmoothBranching.Extensions

variable (F : PBun Y I)

lemma mat_self [DecidableEq I] (hx : x ∈ orbit i 0.9) :
    F.mat i i x = 1 := by
  obtain ⟨n, hn⟩ := hx
  rw [← F.per i i x n, F.self hn]

lemma mat_swap (h : Overlap i j 0.9 x) :
    (F.mat i j x)ᵀ = F.mat j i (move i j x) := by
  obtain ⟨n, hi, hj, _⟩ := h.lift (by norm_num)
  have e := F.swap hi hj
  rwa [move_grid, F.per i j, F.per j i] at e

lemma mat_chain (h : Overlap i j 0.9 x) (g : Overlap i k 0.9 x) :
    F.mat i j x * F.mat j k (move i j x) = F.mat i k x := by
  obtain ⟨n, hi, hj, _⟩ := h.lift (by norm_num)
  have e := F.chain hi hj (((overlap_grid n).mpr g).disk₂ (by norm_num) hi)
  rwa [move_grid, F.per i j, F.per j k, F.per i k] at e

lemma mat_orth [DecidableEq I] (h : Overlap i j 0.9 x) :
    F.mat i j x * (F.mat i j x)ᵀ = 1 := by
  rw [F.mat_swap h, F.mat_chain h (overlap_self h.1), F.mat_self h.1]

lemma cmat_apply (i j : Disk Y) (x a b) :
    F.cmat i j x a b = (F.mat i j x a b : ℂ) := rfl

lemma cmat_cd (i j) : ContDiff ℝ ∞ (F.cmat i j) :=
  cd_cmatrix_iff.mpr fun a b =>
    Complex.ofRealCLM.contDiff.comp ((F.cd i j).matrix_elem a b)

lemma cmat_per (i j) : TPer (F.cmat i j) := by
  intro x n
  rw [cmat, cmat, F.per i j]

lemma cmat_self [DecidableEq I] (hx : x ∈ orbit i 0.9) :
    F.cmat i i x = 1 := by
  rw [cmat, F.mat_self hx]
  exact Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one

lemma cmat_conjTranspose (i j : Disk Y) (x) :
    (F.cmat i j x)ᴴ = (F.cmat i j x)ᵀ := by
  ext
  simp [cmat_apply]

lemma cmat_swap (h : Overlap i j 0.9 x) :
    (F.cmat i j x)ᴴ = F.cmat j i (move i j x) := by
  rw [cmat_conjTranspose, cmat, cmat, ← F.mat_swap h]
  rfl

lemma cmat_chain (h : Overlap i j 0.9 x) (g : Overlap i k 0.9 x) :
    F.cmat i j x * F.cmat j k (move i j x) = F.cmat i k x := by
  rw [cmat, cmat, cmat, ← F.mat_chain h g]
  exact (Matrix.map_mul (f := Complex.ofRealHom)).symm

lemma trivial_mat [DecidableEq I] (i j : Disk Y) (x) :
    (trivial Y I).mat i j x = 1 := by
  dsimp only [trivial]
  congr!

lemma trivial_cmat [DecidableEq I] (i j : Disk Y) (x) :
    (trivial Y I).cmat i j x = 1 := by
  rw [cmat, trivial_mat]
  exact Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one

end PBun

variable {F : PBun Y I} {G : PBun Y J} {H : PBun Y K}
variable {f g : V 3 → Arr I} {a : V 3 → Matrix J I ℂ}
variable {c : MSym 3 I J} {d : MSym 3 J K}

namespace PBun.Coh

lemma mono (hf : F.Coh r f) (hs : s ≤ r) : F.Coh s f :=
  fun _ _ _ h => hf (h.mono hs)

lemma congr (hf : F.Coh r f) (he : ∀ i : Disk Y, EqOn f g (orbit i r)) :
    F.Coh r g := by
  intro i j x h
  rw [← he i h.1, ← he j h.2, hf h]

lemma aligned (hf : F.Coh r f) (ha : Aligned r F G a) :
    G.Coh r (fun x => a x *ᵥ f x) := by
  intro i j x h
  dsimp only
  rw [Matrix.mulVec_mulVec, ha h, ← Matrix.mulVec_mulVec, hf h]

end PBun.Coh

namespace Aligned

lemma mono (ha : Aligned r F G a) (hs : s ≤ r) : Aligned s F G a :=
  fun _ _ _ h => ha (h.mono hs)

lemma synced (ha : Aligned r F G a) : Synced r F G (fun z => a z.1) :=
  fun _ _ _ h _ => ha h

end Aligned

namespace Synced

lemma mono (hc : Synced r F G c) (hs : s ≤ r) : Synced s F G c :=
  fun _ _ _ h => hc (h.mono hs)

lemma mul (hd : Synced r G H d) (hc : Synced r F G c) :
    Synced r F H (fun z => d z * c z) := by
  intro i j z h hz
  dsimp only
  rw [← Matrix.mul_assoc, hd h hz, Matrix.mul_assoc, hc h hz, Matrix.mul_assoc]

lemma conjTranspose (hc : Synced r F G c) (hr : r ≤ 0.9) :
    Synced r G F (fun z => (c z)ᴴ) := by
  intro i j z h hz
  have e := congrArg Matrix.conjTranspose
    (hc (z := jumpP i j z) h.rev (jumpP_ne i j hz))
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, jumpP_fst,
    F.cmat_swap (h.rev.mono hr), G.cmat_swap (h.rev.mono hr), move_inv, jumpP_inv] at e
  exact e.symm

end Synced

end
end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam
