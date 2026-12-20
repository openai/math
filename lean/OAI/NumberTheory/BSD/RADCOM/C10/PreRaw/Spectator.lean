module
public import OAI.NumberTheory.BSD.RADCOM.C10.PreRaw.TestFreeze
public import OAI.NumberTheory.BSD.RADCOM.C10.PreRaw.Law
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.PressureStack
import OAI.NumberTheory.BSD.RADCOM.Pressure.Optimizer

/-!
# Vertical spectator law

A second application of interval transfer, on the word columns.
-/

public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Chart
open Sheet OAI.NumberTheory.HeckeWeil.AR C10.Transfer

variable [IntervalTheorems]
variable {G : Sheet} [G.Ab] [G.Tensor] [G.Rectangle] [G.Length] [G.Biexact]
  [G.ProductLength] [G.Complete] {S T R : Shell G}

/-- Cylindrical stability for calls on intervals follows from
cylindrical stability for pressures (on wholes). -/
theorem Boxed.cyl_of_pressure {d : Chart S ℝ} {e : Chart T ℝ}
    {f : Chart R ℝ} {P : S.Box T R} (h : d.Boxed e f P)
    (hd : d.Law) (he : e.Law) (hf : f.Law)
    (wd : d.Weak) (wf : f.Weak)
    (z : ∀ {B u}, e.Reg B u → e.deg B u = 0)
    (hp : ∀ {A B}, S.Ok A → T.Ok B → ∀ {n : Type} [Fintype n] {p : Pens n G.Cut},
      p.Nonneg → (∀ i, d.Reg A (p.tgt i)) → ∀ t,
      (f.D (P.box A B)).P (p.map (· * (T.η B).full)) t = (d.D A).P p t * (T.η B).rk) :
    d.Cyl e f P := by
  intro A B a a' b b' ha ha' la hb hb' lb t
  have l := hd.ok ha
  have r := he.ok hb
  have k := P.ok l r
  let X := R.η (P.box A B)
  have cid {x} (hx : f.Reg (P.box A B) x) : X.id.comap x = x := by
    rw [Ob.comap_id]; exact inf_eq_left.mpr (hf.le hx)
  have freeze : Freezes (S.η A) (T.η B) X X.id
      (d.D A) (e.Reg B) (f.D (P.box A B)) := {
    peel := ⟨Ob.src_id _, (X.tgt_id).trans (P.eta_box _ _)⟩
    iso := X.iso_id
    left := wd l
    left_top := hd.full l
    left_le := hd.le
    right_bot := he.bot r
    right_top := he.full r
    right_le := he.le
    joint := wf k
    joint_top := hf.full k
    joint_le := hf.le
    rect hx hy := by
      rw [cid (h.reg_mul hx hy)]
      exact ⟨h.reg_mul hx hy, (h.deg_mul hx hy).trans (by rw [z hy,mul_zero,add_zero])⟩
    strips lx ly hx hx' hy hy' := by
      have reg := hf.sup (h.reg_mul hx hy') (h.reg_mul hx' hy)
      rw [strip,cid reg]
      exact ⟨reg, h.strips_zero lx ly hx hx' hy hy' (z hy) (z hy')⟩
    pressure {_} _ {p} nn reg t := by
      have m : p.map (fun u => X.id.comap (u * (T.η B).full)) = p.map (· * (T.η B).full) :=
        Pens.ext rfl (funext fun i => cid (h.reg_mul (reg i) (he.full r)))
      rw [m]
      exact hp l r nn reg t }
  have reg := hf.sup (h.reg_mul ha hb') (h.reg_mul ha' hb)
  have le : a*b' ⊔ a'*b ≤ a'*b' := sup_le (mul_le_mul_left la _) (mul_le_mul_right lb _)
  have inside := IntervalTheorems.freezesInside freeze la lb ha ha' hb hb'
    Pens.empty_nonneg (by simp) (by simp) (-t)
  rw [Pens.map_empty,strip,cid reg,cid (h.reg_mul ha' hb'),
    (wf k).feasible.PBetween_empty reg le, (wd l).feasible.PBetween_empty ha la,
    neg_neg] at inside
  exact inside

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

variable [Transfer.IntervalTheorems]

theorem quad_test (A : (L.W I).Col) (x) :
    (L.quadD A x).Same (L.testD A x.cov) :=
  ⟨fun _ => Iff.rfl, fun _ => (HMat.inner_cov _ x).symm⟩

theorem zero (A : (L.W I).Col) (u) : (L.quadD A 0).deg u = 0 :=
  HMat.quad_zero _

theorem quad_chart_law (x : QCol (I × L.σ)) :
    (L.quat.probe x).Law :=
  L.law.law (separate x)

theorem quad_chart_weak (x : QCol (I × L.σ)) :
    (L.quat.probe x).Weak :=
  fun A _ => L.quad_weak A x

variable (e : J ⊕ K ≃ I) (x : QCol (I × L.σ))

theorem boxed_quad :
    (L.quat.probe (L.left e * x)).Boxed (L.quat.probe (L.right e * x))
      (L.quat.probe x) (L.X.wordBox e) := by
  have h := L.law.boxed' e (separate x) (L.X.wordSplit_iso e)
  rw [← L.separate_left, ← L.separate_right] at h
  exact h

private theorem cyl (z : L.right e * x = 0) :
    (L.quat.probe (L.left e * x)).Cyl (L.quat.probe (L.right e * x))
      (L.quat.probe x) (L.X.wordBox e) := by
  refine (L.boxed_quad e x).cyl_of_pressure (L.quad_chart_law _) (L.quad_chart_law _)
    (L.quad_chart_law _) (L.quad_chart_weak _) (L.quad_chart_weak _) ?_ ?_
  · intro B u _
    rw [z]
    exact L.zero B u
  intro A B _ _ n _ p nn hp t
  have cv : (L.left e * x).cov.pull (L.left e) = x.cov := by
    rw [← HMat.push_adj, ← QMat.cov_mul]
    exact congrArg QMat.cov (L.ext_lr e (L.in_left e _) ((L.in_right e _).trans z.symm))
  change (L.quadD (L.joint e A B) x).P _ _ = (L.quadD A _).P _ _ * _
  rw [(L.quad_test (L.joint e A B) x).P_eq, ← cv, (L.quad_test A _).P_eq]
  exact L.test_freeze e A B (L.left e * x).cov_nonneg nn hp t

theorem spectator : L.quat.words.Spectator where
  zero := fun {_} _ _ _ {A u} _ => L.zero A u
  cyl' e p i z := by
    have hl := L.separate_left e (combine p)
    have hr := L.separate_right e (combine p)
    rw [separate_combine] at hl hr
    rw [z] at hr
    rw [← hl, ← hr]
    have zr := congrArg combine hr
    change (L.quat.probe (L.left e * combine p)).Cyl
      (L.quat.probe (L.right e * combine p)) (L.quat.probe (combine p)) (L.X.wordBox e)
    exact L.cyl e (combine p) zr

end Letter
end OAI.NumberTheory.BSD.RADCOM.C10.Engine
