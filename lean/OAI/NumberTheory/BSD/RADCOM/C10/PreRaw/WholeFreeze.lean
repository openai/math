module
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Sorted
import OAI.NumberTheory.BSD.RADCOM.Pressure.Optimizer
import OAI.NumberTheory.BSD.RADCOM.Pressure.Objective
public import OAI.NumberTheory.BSD.RADCOM.C10.PreRaw.Selectors
public import OAI.NumberTheory.BSD.RADCOM.C10.PreRaw.Pressure
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Basic
import OAI.NumberTheory.BSD.RADCOM.C10.Slots.ReadingAPI

/-!
# Vertical spectator on slot wholes

We prepare the transfer of spectator stability to intervals slicing
the whole. The strip formula follows by testing quadratically on left
vectors (with the right probe zero), then pairing.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Chart
open Sheet OAI.NumberTheory.HeckeWeil.AR

theorem Boxed.strips_zero {G : Sheet} [G.Length] [G.Tensor] [G.Rectangle]
    {S T R : Shell G} {d : Chart S ℝ} {e : Chart T ℝ} {f : Chart R ℝ} {P : S.Box T R}
    (h : d.Boxed e f P) {A B a₁ a₂ b₁ b₂}
    (la : a₁ ≤ a₂) (lb : b₁ ≤ b₂)
    (ha : d.Reg A a₁) (ha' : d.Reg A a₂) (hb : e.Reg B b₁) (hb' : e.Reg B b₂)
    (z : e.deg B b₁ = 0) (z' : e.deg B b₂ = 0) :
    f.deg (P.box A B) (a₁*b₂ ⊔ a₂*b₁) =
      d.deg A a₂ * len b₁ + d.deg A a₁ * (len b₂ - len b₁) := by
  have s := h.strips ha ha' la hb hb' lb
  rw [h.deg_mul ha hb, h.deg_mul ha hb', h.deg_mul ha' hb, z, z'] at s
  rw [eq_sub_iff_add_eq'.mpr s]
  ring

end OAI.NumberTheory.BSD.RADCOM.Chart

namespace OAI.NumberTheory.BSD.RADCOM.C10.Engine
open Sheet Diag OAI.NumberTheory.HeckeWeil.AR C11 Word Cfg
open scoped Quaternion

set_option linter.unusedSectionVars false

variable [UPTheory] [Pack.Theory.{1}] [Coh.ChartTheory]
namespace Letter
variable {E : Engine} (L : Letter E)
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable [Nonempty I] [Nonempty J] [Nonempty K]
variable [DecidableEq I] [DecidableEq J] [DecidableEq K]

open scoped RealInnerProductSpace
open Transfer

abbrev host (I : Type) [Fintype I] := E.S.host (I × L.C)

abbrev reading (I : Type) [Fintype I] := E.S.read (L.tile I)

abbrev wt (y : E.Φ.Link) (Y : HMat (I × L.σ)) :=
  ((L.reading I y).v Y).shift (-⟪L.center I,Y⟫)

private abbrev Q (I : Type) [Fintype I] (y) (a) :=
  (L.reading I y).q a - len a • L.center I

private theorem pair (y) (Y : HMat (I × L.σ)) (a) :
    (L.wt y Y).deg a = ⟪L.Q I y a, Y⟫ := by
  change ⟪(L.reading ..).q _,_⟫ + _ = _
  rw [Q,inner_sub_left,real_inner_smul_left]
  ring

private abbrev ob (y : E.Φ.Link) (x : QCol (I × L.σ)) :=
  E.whole y (L.configs (L.hm x)) (L.shifts (L.hm x))

private theorem ob_deg (y) (x : QCol (I × L.σ)) :
    (E.D.D (L.ob y x)).Same (((L.reading I y).h x).shift (-(L.center I).quad x)) := by
  unfold ob hm
  rw [configs_H,shifts_H,combine_separate]
  exact E.whole_h ..

section
variable {y : E.Φ.Link} {a} (h : (L.reading I y).OK a)
include h

private theorem ob_reg (x : QCol (I × L.σ)) : E.D.chart.Reg (L.ob y x) a :=
  ((L.ob_deg y x).iff _).mpr (h.reg x)

private theorem ob_quad (x) :
    E.D.chart.deg (L.ob y x) a = (L.Q I y a).quad x := by
  refine ((L.ob_deg y x).eq (L.ob_reg h x)).trans ?_
  rw [Deg.deg_shift,Q,HMat.sub_quad,HMat.smul_quad]
  change ((E.S.read ..).h _).deg _ + _ = ((E.S.read ..).q _).quad _ - _
  rw [(E.law.read _ _).quadratic h x]
  ring

private theorem ob_zero :
    E.D.chart.deg (L.ob y (0 : QCol (I × L.σ))) a = 0 := by
  rw [L.ob_quad h,HMat.quad_zero]

end

theorem reading_law (y) : (L.reading I y).Law (L.host I y).full :=
  E.law.read ..

variable (e : J ⊕ K ≃ I)

abbrev peel (y z : E.Φ.Link) := E.S.M.peel (L.split e) y.tgt z.tgt

private theorem ob_peel (y z) (x : QCol (I × L.σ)) :
    E.D.chart.Isom (L.ob (y*z) x)
      (E.D.shellBox.box (L.ob y (L.left e * x)) (L.ob z (L.right e * x))) (L.peel e y z) := by
  unfold ob
  rw [L.shifts_split e,hm_left,hm_right]
  exact E.peel (L.split e) y z (L.configs (L.hm x)) _ _

theorem wt_weak (y) {Y : HMat (I × L.σ)} (h : 0 ≤ Y) : (L.wt y Y).Weak := by
  have d := E.weak_v (L.tile I) y h
  have k : (L.wt y Y).RelativeLaw := d.relativeLaw.shift _
  have z : (L.wt y Y).deg ⊥ = 0 := by
    rw [wt,Deg.deg_shift,show len (⊥ : E.D.G.Cut) = 0 by simp,mul_zero,add_zero]
    exact d.deg_bot
  exact ⟨⟨k.sup,k.inf,d.bot,z,k.supermod⟩,k.usc,k.bdd,k.host⟩

section
variable {y z : E.Φ.Link}

private theorem rect {a b} (ha : (L.reading J y).OK a) (hb : (L.reading K z).OK b) :
    (L.reading I (y*z)).OK ((L.peel e y z).comap (a*b)) where
  visible := E.law.vis_peel (L.split e) ha.visible hb.visible
  reg x := ((L.ob_deg (y*z) x).iff _).mp
    ((L.ob_peel e y z x).comap (Coh.chart_law _) ((Coh.chart_monoidal _).reg_mul
      (L.ob_reg ha _) (L.ob_reg hb _)))

private theorem strips {a a' b b'} (la : a ≤ a') (lb : b ≤ b')
    (ha : (L.reading J y).OK a) (ha' : (L.reading J y).OK a')
    (hb : (L.reading K z).OK b) (hb' : (L.reading K z).OK b')
    (Y : HMat (J × L.σ)) :
    (L.reading I (y*z)).OK (strip (L.peel e y z) a' b b' a) ∧
    (L.wt (y*z) (Y.pull (L.left e))).deg (strip (L.peel e y z) a' b b' a) =
      (L.wt y Y).deg a' * len b + (L.wt y Y).deg a * (len b' - len b) := by
  have ok : (L.reading I (y*z)).OK (strip (L.peel e y z) a' b b' a) := by
    rw [strip,(L.ob_peel e y z 0).iso.epi.comap_sup]
    exact (L.reading_law _).ok_sup (L.rect e ha hb') (L.rect e ha' hb)
  refine ⟨ok,?_⟩
  have q :
      (L.Q I (y*z) (strip (L.peel e y z) a' b b' a)).push (L.left e) =
        len b • L.Q J y a' + (len b' - len b) • L.Q J y a := by
    refine HMat.eq_of_quad fun x => ?_
    rw [HMat.push_quad,HMat.add_quad,HMat.smul_quad,HMat.smul_quad,
      ← L.ob_quad ok, ← L.ob_quad ha, ← L.ob_quad ha']
    have p := L.ob_peel e y z ((L.left e).adj * x)
    rw [in_left,in_right] at p
    have h := Coh.chart_law E.D
    have m := (Coh.chart_monoidal E.D).toBoxed
    rw [strip,p.deg_comap h (h.sup (m.reg_mul (L.ob_reg ha x) (L.ob_reg hb' 0))
      (m.reg_mul (L.ob_reg ha' x) (L.ob_reg hb 0))),
      m.strips_zero la lb (L.ob_reg ha x) (L.ob_reg ha' x) (L.ob_reg hb 0) (L.ob_reg hb' 0)
        (L.ob_zero hb) (L.ob_zero hb')]
    ring
  rw [pair,pair,pair,real_inner_comm,HMat.inner_pull,q,real_inner_comm,
    inner_add_left,real_inner_smul_left,real_inner_smul_left]
  ring

end

theorem wholeFreeze (y z : E.Φ.Link) {Y : HMat (J × L.σ)} (hY : 0 ≤ Y) :
    Freezes (L.host J y) (L.host K z) (L.host I (y*z)) (L.peel e y z)
      (L.wt y Y) (L.reading K z).OK (L.wt (y*z) (Y.pull (L.left e))) where
  peel := ⟨E.S.M.src_peel (L.split e) _ _, E.S.M.tgt_peel (L.split e) _ _⟩
  iso := (L.ob_peel e y z 0).iso
  left := L.wt_weak y hY
  left_top := (L.reading_law y).ok_host
  left_le := (L.reading_law y).ok_le
  right_bot := (L.reading_law z).ok_bot
  right_top := (L.reading_law z).ok_host
  right_le := (L.reading_law z).ok_le
  joint := L.wt_weak _ (HMat.pull_nonneg hY _)
  joint_top := (L.reading_law _).ok_host
  joint_le := (L.reading_law _).ok_le
  rect ha hb := by
    have k := L.strips e le_rfl le_rfl ha ha hb hb Y
    rw [strip,sup_idem,sub_self,mul_zero,add_zero] at k
    exact k
  strips a b c d g h := L.strips e a b c d g h Y
  pressure hp hv t := by
    rw [wt,wt,Deg.P_shift,Deg.P_shift,center_pair, ← HMat.push_adj]
    exact E.law.stable z (L.split e) (L.tile J) (L.tile I) (L.leftIdx e)
      (fun _ => rfl) hY hp (fun i => Reading.OK.visible (hv i)) _

end Letter
end OAI.NumberTheory.BSD.RADCOM.C10.Engine
