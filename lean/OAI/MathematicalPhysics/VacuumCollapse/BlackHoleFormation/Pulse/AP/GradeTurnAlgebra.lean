module
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Grade.Algebra
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.GradeTurnBasic
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SpinBasic

/-! # Pointwise spin weights -/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP

set_option autoImplicit false

noncomputable section

open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed ComplexConjugate

namespace Grade

@[expose] public section

/-- Grading for spin rotations. -/
def turn {d : ℂ} (hd : d ≠ 0) : Grade where
  z := rot d
  bar := -AddMonoidHom.id _
  invol := fun k => neg_neg k
  compatible k := by
    change _ = _ ^ (-k)
    rw [map_zpow₀, conj_rot, inv_zpow, zpow_neg]
  bar_real hz := (rot_ne_zero hd hz).elim
  d := 0
  bar_d := rfl
  h := -1

variable {d : ℂ} (hd : d ≠ 0)

lemma turn_idx : (turn hd).idx = wt := rfl

lemma turn_weyl (j : ℕ) : (turn hd).weyl j = j - 2 := by
  change (_ - 1 : ℤ) * 0 + (3 - j) * (-1) + 1 = _
  omega

lemma turn_rel (s : State) : (turn hd).Rel s (s.turn d) := by
  have hz : (turn hd).z ≠ 0 := rot_ne_zero hd
  exact {
    a i := .of_eq hz (s.turn_a d i)
    b i := .of_eq hz (s.turn_b d i)
    c i := .of_eq hz (s.turn_c d i)
    t i := .of_eq hz (s.turn_t d i)
    q i := .of_eq hz (s.turn_q d i)
    ψ j := by rw [turn_weyl]; exact .of_eq hz (s.turn_ψ d j)
  }

end
end Grade

public section
namespace State
variable {d : ℂ} (hd : d ≠ 0) (s : State) (e w l : ℝ) (n : ℕ) (i j : Fin 4)
include hd

lemma turn_det : (s.turn d).det w = s.det w :=
  (Grade.turn_rel hd s).det (.same ..)

lemma turn_good : (s.turn d).Good w l ↔ s.Good w l := by
  rw [Good, Good, turn_det hd]

lemma turn_x :
    (s.turn d).x w i = rot d ^ (0 + wt i) * s.x w i :=
  ((Grade.turn_rel hd s).x (.same _ w) i).eq

lemma turn_k :
    (s.turn d).k w i = rot d ^ (0 + wt i) * s.k w i :=
  ((Grade.turn_rel hd s).k (.same _ w) i).eq

lemma turn_z :
    (s.turn d).z w i = rot d ^ (1 + wt i) * s.z w i :=
  ((Grade.turn_rel hd s).z (.same _ w) i).eq

lemma turn_zbar :
    rc ((s.turn d).z w) i = rot d ^ (-1 + wt i) * rc (s.z w) i :=
  ((Grade.turn_rel hd s).zbar (.same _ w) i).eq

lemma turn_Z :
    (s.turn d).Z w i = rot d ^ (-1 - wt i) * s.Z w i :=
  ((Grade.turn_rel hd s).Z (.same _ w) i).eq

lemma turn_Zbar :
    rc ((s.turn d).Z w) i = rot d ^ (1 - wt i) * rc (s.Z w) i :=
  ((Grade.turn_rel hd s).Zbar (.same _ w) i).eq

lemma turn_Y :
    (s.turn d).Y w l i = rot d ^ (0 - wt i) * s.Y w l i :=
  ((Grade.turn_rel hd s).Y (.same _ w) l i).eq

lemma turn_metric :
    (s.turn d).metric w l i j = rot d ^ (wt i + wt j) * s.metric w l i j := by
  have h := ((Grade.turn_rel hd s).metric (.same _ w) l i j)
  rw [show -(Grade.turn hd).h - _ = 0 from rfl, zero_add] at h
  exact h.eq

lemma turn_chi :
    (s.turn d).chi w l n i j = rot d ^ ((n : ℤ) - 1 + wt i + wt j) * s.chi w l n i j := by
  have h := ((Grade.turn_rel hd s).chi (.same _ w) l n i j)
  rw [Grade.turn_weyl, show (Grade.turn hd).h = -1 from rfl,
    show (Grade.turn hd).bar (-1) = 1 from rfl,
    show ((n+1 : ℕ) : ℤ) - 2 - (-1) - 1 = (n : ℤ) - 1 by omega] at h
  exact h.eq

lemma turn_nabLow :
    (s.turn d).nabLow w n i = rot d ^ ((n : ℤ) - 2 + wt i) * s.nabLow w n i := by
  have h := ((Grade.turn_rel hd s).nabLow (.same _ w) n i)
  rw [Grade.turn_weyl] at h
  exact h.eq

lemma turn_fa :
    (s.turn d).fa e w l i j = rot d ^ (0 + wt i + wt j) * s.fa e w l i j :=
  ((Grade.turn_rel hd s).fa (.same _ w) l i j (.same _ ((e : ℂ) ^ 2 / 2))).eq

lemma turn_fb :
    (s.turn d).fb w l i j = rot d ^ (1 + wt i + wt j) * s.fb w l i j :=
  ((Grade.turn_rel hd s).fb (.same _ w) l i j).eq

lemma turn_fc :
    (s.turn d).fc w l i j = rot d ^ (-1 + wt i + wt j) * s.fc w l i j :=
  ((Grade.turn_rel hd s).fc (.same _ w) l i j).eq

lemma turn_fy :
    (s.turn d).fy l i j = rot d ^ (0 + wt i + wt j) * s.fy l i j :=
  ((Grade.turn_rel hd s).fy l i j).eq

lemma turn_ft :
    (s.turn d).ft w l i j = rot d ^ (1 + wt i + wt j) * s.ft w l i j :=
  ((Grade.turn_rel hd s).ft (.same _ w) l i j).eq

lemma turn_fq :
    (s.turn d).fq w l i j = rot d ^ (0 + wt i + wt j) * s.fq w l i j :=
  ((Grade.turn_rel hd s).fq (.same _ w) l i j).eq

end State
end

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP
