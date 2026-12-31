module

public import OAI.MathematicalPhysics.NewtonianGravity.NBodyDefs
public import OAI.MathematicalPhysics.NewtonianGravity.NC.Transport
public import OAI.MathematicalPhysics.NewtonianGravity.FastCoord
public import OAI.MathematicalPhysics.NewtonianGravity.JacobiDefs
import OAI.MathematicalPhysics.NewtonianGravity.JacobiBasic
import OAI.MathematicalPhysics.NewtonianGravity.NBodyBasic
import OAI.MathematicalPhysics.NewtonianGravity.NCBasic
import OAI.MathematicalPhysics.NewtonianGravity.NC.Elementary

public section

namespace OAI.MathematicalPhysics.NewtonianGravity.NC

open scoped FastNormed FastBox FastBoxCLM FastCoord

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Coord E] {x : E}
variable {d : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]
variable {m : E → Mass ι} {q : E → Config ι d} {z : E → Phase ι d} {t : E → ℝ}

namespace NCAt

/-! ## Mass-weighted coordinates -/

@[nc] lemma mass_weight (hm : NCAt m x) (s : Finset ι) :
    NCAt (fun x => (m x).weight s) x := by unfold Mass.weight; nc

@[nc] lemma mass_total (hm : NCAt m x) :
    NCAt (fun x => (m x).total) x := hm.mass_weight _

@[nc] lemma mass_center (hm : NCAt m x) (s : Finset ι) (h : s.Nonempty → (m x).weight s ≠ 0) :
    NCAt (fun x => (m x).center (d := d) s) x := by
  unfold Mass.center
  rcases Finset.eq_empty_or_nonempty s with rfl | hs
  · simp only [Mass.weight, Finset.sum_empty, inv_zero]; nc
  · nc; exact h hs

@[nc] lemma mass_cm (hm : NCAt m x) (h : (m x).total ≠ 0) :
    NCAt (fun x => (m x).cm (d := d)) x := hm.mass_center _ (fun _ => h)

@[nc] lemma mass_com (hm : NCAt m x) (h : 0 < (m x).total) :
    NCAt (fun x => (m x).com (d := d)) x := by
  unfold Mass.com; nc; exact h.ne'

@[nc] lemma mass_central (hm : NCAt m x) (h : (m x).total ≠ 0) :
    NCAt (fun x => (m x).central (d := d)) x := by unfold Mass.central; nc

@[nc] lemma mass_centralPhase (hm : NCAt m x) (h : (m x).total ≠ 0) :
    NCAt (fun x => (m x).centralPhase (d := d)) x := by unfold Mass.centralPhase; nc

@[nc] lemma mass_form {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [Coord F]
    {b : E → V d →L[ℝ] V d →L[ℝ] F} (hm : NCAt m x) (hb : NCAt b x) :
    NCAt (fun x => (m x).form (b x)) x := by
  refine NCAt.clm fun u hu => NCAt.clm fun v hv => ?_
  simp only [Mass.form_apply]
  nc

@[nc] lemma mass_pairing (hm : NCAt m x) :
    NCAt (fun x => (m x).pairing (d := d)) x := by unfold Mass.pairing; nc

@[nc] lemma mass_inertia (hm : NCAt m x) (hq : NCAt q x) :
    NCAt (fun x => (m x).inertia (q x)) x := by unfold Mass.inertia; nc

@[nc] lemma mass_K (hm : NCAt m x) (hq : NCAt q x) :
    NCAt (fun x => (m x).K (q x)) x := by unfold Mass.K; nc

@[nc] lemma mass_J (hm : NCAt m x) (hz : NCAt z x) :
    NCAt (fun x => (m x).J (z x)) x := by unfold Mass.J; nc

@[nc] lemma mass_radius (hm : NCAt m x) (hq : NCAt q x) (h : 0 < (m x).inertia (q x)) :
    NCAt (fun x => (m x).radius (q x)) x := by unfold Mass.radius; nc; exact h.ne'

@[nc] lemma mass_radSpeed (hm : NCAt m x) (hz : NCAt z x) (h : 0 < (m x).inertia (z x).1) :
    NCAt (fun x => (m x).radSpeed (z x)) x := by
  unfold Mass.radSpeed; nc; exact (Real.sqrt_pos.mpr h).ne'

/-! ## Ordinary dynamics -/

@[nc] lemma grav {f : E → V d} (hf : NCAt f x) (h : f x ≠ 0) :
    NCAt (fun x => grav (f x)) x := by
  unfold OAI.MathematicalPhysics.NewtonianGravity.grav; nc; exact pow_ne_zero _ (norm_ne_zero_iff.mpr h)

@[nc] lemma mass_U (hm : NCAt m x) (hq : NCAt q x) (h : q x ∈ regularConfig) :
    NCAt (fun x => (m x).U (q x)) x := by
  unfold Mass.U
  refine div_const ?_ (by nc)
  refine sum fun i _ => sum fun j _ => ?_
  by_cases hij : i = j
  · simp only [hij, sub_self, norm_zero, div_zero]; nc
  · have ne := sub_ne_zero.mpr (mem_regularConfig.mp h hij)
    nc; exact norm_ne_zero_iff.mpr ne

@[nc] lemma mass_H (hm : NCAt m x) (hz : NCAt z x) (h : z x ∈ ordinary) :
    NCAt (fun x => (m x).H (z x)) x := by unfold Mass.H; nc; exact h

@[nc] lemma mass_accel (hm : NCAt m x) (hq : NCAt q x) (h : q x ∈ regularConfig) :
    NCAt (fun x => (m x).accel (q x)) x := by
  refine pi fun i => sum fun j _ => smul (hm.apply j) ?_
  by_cases hij : j = i
  · simp only [hij, sub_self, OAI.MathematicalPhysics.NewtonianGravity.grav, smul_zero]; nc
  · nc; exact sub_ne_zero.mpr (mem_regularConfig.mp h hij)

@[nc] lemma mass_vec (hm : NCAt m x) (hz : NCAt z x) (h : z x ∈ ordinary) :
    NCAt (fun x => ((m x).vf d).vec (z x)) x :=
  hz.snd.pair (hm.mass_accel hz.fst h)

/-! ## Symmetries -/

@[nc] lemma galilean {w : E → V d × V d} (hw : NCAt w x) (hz : NCAt z x) :
    NCAt (fun x => galilean (w x) (z x)) x :=
      by unfold OAI.MathematicalPhysics.NewtonianGravity.galilean; nc

@[nc] lemma similarity (ht : NCAt t x) (h : t x ≠ 0) :
    NCAt (fun x => similarity (ι := ι) (d := d) (t x)) x :=
      by unfold OAI.MathematicalPhysics.NewtonianGravity.similarity; nc

@[nc] lemma rotateConfig {r : E → V d →L[ℝ] V d} (hr : NCAt r x) :
    NCAt (fun x => rotateConfig (ι := ι) (r x)) x :=
      by unfold OAI.MathematicalPhysics.NewtonianGravity.rotateConfig; nc

@[nc] lemma rotatePhase {r : E → V d →L[ℝ] V d} (hr : NCAt r x) :
    NCAt (fun x => rotatePhase (ι := ι) (r x)) x :=
      by unfold OAI.MathematicalPhysics.NewtonianGravity.rotatePhase; nc

@[nc] lemma mass_relabel (hm : NCAt m x) (e : ι ≃ κ) :
    NCAt (fun x => (m x).relabel e) x := by unfold Mass.relabel; nc

end NCAt

@[nc] lemma ncConst_reversePhase :
    NCConst (reversePhase (ι := ι) (d := d)) := by unfold reversePhase; nc

@[nc] lemma ncConst_relabelConfig (e : ι ≃ κ) :
    NCConst (relabelConfig (d := d) e) := by
  apply NCAt.of_const (x := (0 : ℝ)); unfold relabelConfig; nc

@[nc] lemma ncConst_relabelPhase (e : ι ≃ κ) :
    NCConst (relabelPhase (d := d) e) := by
  apply NCAt.of_const (x := (0 : ℝ)); unfold relabelPhase; nc

end OAI.MathematicalPhysics.NewtonianGravity.NC

/-! ## Jacobi coordinates -/

namespace OAI.MathematicalPhysics.NewtonianGravity

open scoped FastNormed FastBox FastBoxCLM FastCoord
open NC

namespace Mode

variable {ι : Type} (a : Mode ι) {m : Mass ι} (hm : m.Pos) [Fintype ι]
include hm

lemma ncAt_red : NCAt a.red m := by
  unfold red
  have h := (add_pos (hm.weight_pos a.left_nonempty) (hm.weight_pos a.right_nonempty)).ne'
  nc

lemma ncAt_coeff : NCAt a.coeff m := by
  apply NCAt.pi; intro i
  have hl := (hm.weight_pos a.left_nonempty).ne'
  have hr := (hm.weight_pos a.right_nonempty).ne'
  have hs := (a.red_pos hm).ne'
  have h := a.ncAt_red hm
  unfold coeff
  split_ifs <;> nc

lemma ncAt_disp (d : ℕ) : NCAt (a.disp (d := d)) m := by
  unfold disp
  have h : ∀ s : Finset ι, s.Nonempty → m.weight s ≠ 0 := fun _ hs => (hm.weight_pos hs).ne'
  nc <;> exact h _

lemma ncAt_read (d : ℕ) : NCAt (a.read (d := d)) m := by
  exact ((a.ncAt_red hm).sqrt (a.red_pos hm).ne').smul (a.ncAt_disp hm d)

lemma ncAt_write (d : ℕ) : NCAt (a.write (d := d)) m := by
  unfold write
  nc [a.ncAt_coeff hm]

lemma ncAt_readPair (d : ℕ) : NCAt (a.readPair (d := d)) m :=
  (a.ncAt_read hm d).clm_prodMap (a.ncAt_read hm d)

lemma ncAt_writePair (d : ℕ) : NCAt (a.writePair (d := d)) m :=
  (a.ncAt_write hm d).clm_prodMap (a.ncAt_write hm d)

end Mode

namespace Jacobi

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
variable (j : Jacobi ι κ) {m : Mass ι} (hm : m.Pos)
include hm

lemma ncAt_read (d : ℕ) : NCAt (j.read (d := d)) m := by
  unfold read
  apply NCAt.clm_pi
  exact NCAt.pi fun k => (j.mode k).ncAt_readPair hm d

lemma ncAt_write (d : ℕ) : NCAt (j.write (d := d)) m := by
  have h := fun k => (j.mode k).ncAt_writePair hm d
  unfold write
  nc

end Jacobi

end OAI.MathematicalPhysics.NewtonianGravity
