module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Scri.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.PolarVec
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Basic calculus at null infinity

Section of `projects`, regularity in the interior, and smooth assembly
of the generators on the face.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Scri

set_option autoImplicit false

noncomputable section
open SmoothBranching SmoothBranching.Extensions
open scoped Extensions.Matrix

open _root_.Set
open scoped Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

open _root_.Filter
open scoped _root_.ContDiff Topology

variable {M k l : ℕ} {a : ℝ × V 3 × ℝ} {z : V 4} {g f : V 4 → Mat 4 4} {j : ℕ∞ω}
  {J : Set ℝ}

lemma ne_of_unit {n : V 3} (h : rad n = 1) : n ≠ 0 :=
  rad_pos_iff.mp (h.symm ▸ zero_lt_one)

@[simp] lemma projects_zero (M : ℕ) (a : ℝ × V 3 × ℝ) : projects M a 0 = a.1 := rfl

lemma x_projects (ha : OK M a) : x (projects M a) = a.2.2 ^ M :=
  x_polar a.1 ha.2 (rad_dir ha.1)

lemma ang_projects (ha : OK M a) : ang (projects M a) = dir a.2.1 :=
  ang_polar a.1 ha.2 (rad_dir ha.1)

lemma OK.x_lt (ha : OK M a) : x (projects M a) < 2 :=
  (x_projects ha).trans_lt ha.2

lemma isOpen_OK (M : ℕ) : IsOpen {a | OK M a} :=
  (isOpen_ne_fun continuous_snd.fst continuous_const).inter
    (isOpen_lt (continuous_snd.snd.pow M) continuous_const)

lemma contDiffAt_projects (ha : OK M a) : ContDiffAt ℝ j (projects M) a :=
  contDiffAt_polar contDiffAt_fst (contDiffAt_snd.snd.pow M)
    ((contDiffAt_dir ha.1).comp a contDiffAt_snd.fst)

/-- Continuous choice of power coordinates, smooth in the interior. -/
def raises (M : ℕ) (z : V 4) : ℝ × V 3 × ℝ :=
  (z 0, ang z, x z ^ (M : ℝ)⁻¹)

lemma projects_raises (hM : 0 < M) (hz : 0 ≤ x z) (hz' : x z < 2) :
    projects M (raises M z) = z := by
  simp only [projects, raises, Real.rpow_inv_natCast_pow hz hM.ne', dir_eq (rad_ang hz'),
    polar_repr]

lemma ok_raises (hM : 0 < M) (hz : 0 ≤ x z) (hz' : x z < 2) :
    OK M (raises M z) :=
  ⟨ne_of_unit (rad_ang hz'), (Real.rpow_inv_natCast_pow hz hM.ne').trans_lt hz'⟩

lemma continuousAt_raises (M : ℕ) (hz : x z < 2) : ContinuousAt (raises M) z :=
  (continuous_apply _).continuousAt.prodMk
    ((contDiffAt_ang (k := 0) hz).continuousAt.prodMk
      (continuous_x.continuousAt.rpow_const (.inr (inv_nonneg.mpr (Nat.cast_nonneg _)))))

lemma contDiffAt_raises (M : ℕ) (hz : 0 < x z) (hz' : x z < 2) :
    ContDiffAt ℝ j (raises M) z :=
  (contDiffAt_apply ..).prodMk
    ((contDiffAt_ang hz').prodMk ((contDiffAt_x hz').rpow contDiffAt_const hz.ne'))

lemma Co.interior (h : Co k M g z) (hM : 0 < M) (hz : 0 < x z) (hz' : x z < 2) :
    ContDiffAt ℝ k (gw g) z :=
  ((h.power _ (ok_raises hM hz.le hz') (projects_raises hM hz.le hz')).comp z
    (contDiffAt_raises M hz hz')).congr_of_eventuallyEq
      ((continuous_x.continuousAt.eventually (Ioo_mem_nhds hz hz')).mono fun _ hw =>
        congrArg (gw g) (projects_raises hM hw.1.le hw.2).symm)

lemma Co.of_smooth (M : ℕ) (h : ContDiffAt ℝ ((k : ℕ∞ω) + 1) g z) :
    Co k M g z :=
  let h' : ContDiffAt ℝ k (gw g) z :=
    (h.of_le le_self_add).prodMk (h.fderiv_right le_rfl)
  ⟨h.of_le le_add_self, fun a ha e => (e.symm ▸ h').comp a (contDiffAt_projects ha)⟩

lemma Co.mono (h : Co k M g z) (hl : l ≤ k) : Co l M g z :=
  ⟨h.base, fun _ ha e => (h.power _ ha e).of_le (by exact_mod_cast hl)⟩

lemma gw_congr (h : g =ᶠ[𝓝 z] f) : gw g =ᶠ[𝓝 z] gw f :=
  h.prodMk h.fderiv

lemma Co.congr (h : Co k M g z) (hf : f =ᶠ[𝓝 z] g) : Co k M f z :=
  ⟨h.base.congr_of_eventuallyEq hf, fun _ ha e =>
    (h.power _ ha e).congr_of_eventuallyEq ((gw_congr hf).comp_tendsto
      (e ▸ (contDiffAt_projects (j := 0) ha).continuousAt))⟩

lemma Air.mono (h : Air k M g J) (hl : 1 ≤ l) (hl' : l ≤ k) : Air l M g J :=
  { h with
    order := hl
    smooth ht hz := (h.smooth ht hz).mono hl' }

lemma Air.restrict {I : Set ℝ} (h : Air k M g J) (hI : I.OrdConnected) (hi : I ⊆ J) :
    Air k M g I :=
  ⟨h.order, h.pos, h.even, hI, fun hz => h.smooth (hi hz), fun hz => h.det (hi hz),
    fun hz => h.forward (hi hz), fun hz => h.null (hi hz)⟩

/-! ## Boundary assembly -/

variable {p : ℝ × V 3} {A : Mat 4 4}

/-- Identify the boundary with a time product sphere. -/
def face (p : ℝ × V 3) : V 4 := polar p.1 0 (dir p.2)

@[simp] lemma face_zero (p : ℝ × V 3) : face p 0 = p.1 := rfl

lemma x_face (hp : p.2 ≠ 0) : x (face p) = 0 :=
  x_polar p.1 zero_lt_two (rad_dir hp)

lemma ang_face (hp : p.2 ≠ 0) : ang (face p) = dir p.2 :=
  ang_polar p.1 zero_lt_two (rad_dir hp)

lemma contDiffAt_face (hp : p.2 ≠ 0) : ContDiffAt ℝ j face p :=
  contDiffAt_polar contDiffAt_fst contDiffAt_const ((contDiffAt_dir hp).comp p contDiffAt_snd)

lemma projects_face (hM : 0 < M) (p : ℝ × V 3) :
    projects M (p.1, p.2, 0) = face p :=
  congrArg (fun r => polar p.1 r (dir p.2)) (zero_pow hM.ne')

lemma ok_face (hM : 0 < M) (hp : p.2 ≠ 0) : OK M (p.1, p.2, 0) :=
  ⟨hp, (zero_pow hM.ne').trans_lt zero_lt_two⟩

lemma Co.face_c (h : Co k M g (face p)) (hM : 0 < M) (hp : p.2 ≠ 0) :
    ContDiffAt ℝ k (gw g ∘ face) p := by
  have hs := h.power _ (ok_face hM hp) (projects_face hM p)
  rw [← show (projects M ∘ fun p : ℝ × V 3 => (p.1, p.2, 0)) = face
    from funext (projects_face hM)]
  rw [← Function.comp_assoc]
  exact hs.comp p (contDiffAt_fst.prodMk (contDiffAt_snd.prodMk contDiffAt_const))

lemma Air.face_c (h : Air k M g J) (ht : p.1 ∈ J) (hp : p.2 ≠ 0) :
    ContDiffAt ℝ k (gw g ∘ face) p :=
  (h.smooth ht (x_face hp)).face_c h.pos hp

def normalMap (q : V 4 × Mat 4 4) : V 4 := normal (fun _ => q.2) q.1
def genMap (q : V 4 × Mat 4 4) : V 4 := gen (fun _ => q.2) q.1
def windMap (q : (ℝ × V 3) × Mat 4 4) : V 3 := wind (fun _ => q.2) q.1

lemma contDiffAt_normalMap (hz : x z < 2) (hA : A.det ≠ 0) :
    ContDiffAt ℝ j normalMap (z, A) :=
  (contDiffAt_snd.matrix_inv hA).matrix_mulVec (contDiffAt_pi.mpr fun i =>
    ((contDiffAt_x hz).pd i le_rfl).comp (z, A) contDiffAt_fst)

lemma contDiffAt_genMap (hz : x z < 2) (hA : A.det ≠ 0)
    (h : normalMap (z, A) 0 ≠ 0) :
    ContDiffAt ℝ j genMap (z, A) :=
  let hn := contDiffAt_normalMap (j := j) hz hA
  ((contDiffAt_pi.mp hn 0).inv h).smul hn

lemma contDiffAt_windMap (hp : p.2 ≠ 0) (hA : A.det ≠ 0)
    (h : normalMap (face p, A) 0 ≠ 0) :
    ContDiffAt ℝ j windMap (p, A) :=
  let hz := (x_face hp).trans_lt zero_lt_two
  let hf := (contDiffAt_face (j := j) hp).comp (p, A) contDiffAt_fst
  ((contDiffAt_rad hp).comp (p, A) contDiffAt_fst.snd).smul
    ((((contDiffAt_ang hz).fderiv_right le_rfl).comp (p, A) hf).clm_apply
      ((contDiffAt_genMap hz hA h).comp (p, A) (hf.prodMk contDiffAt_snd)))

lemma Air.windMap_c (h : Air k M g J) (ht : p.1 ∈ J) (hp : p.2 ≠ 0) :
    ContDiffAt ℝ j windMap (p, g (face p)) :=
  contDiffAt_windMap hp (h.det ht (x_face hp)) (h.forward ht (x_face hp)).ne'

lemma Air.wind_c (h : Air k M g J) (ht : p.1 ∈ J) (hp : p.2 ≠ 0) :
    ContDiffAt ℝ k (wind g) p :=
  (h.windMap_c ht hp).comp (f := fun q => (q, g (face q))) p (contDiffAt_id.prodMk (h.face_c ht hp).fst)

lemma normal_congr (h : g z = f z) : normal g z = normal f z := by unfold normal; rw [h]

lemma gen_congr (h : g z = f z) : gen g z = gen f z := by unfold gen; rw [normal_congr h]

lemma wind_congr (h : g (face p) = f (face p)) : wind g p = wind f p :=
  congrArg (fun A => windMap (p, A)) h

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Scri
