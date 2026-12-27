module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.VK.Scale
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Package
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Rules

/-!
# Kähler identities

We compute adjoints by conjugating through the sl₂ Weyl element.
Then we set up twisted operators, and prove the curvature identity.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.VK

open Module (End)
open Complex (I)
open scoped ComplexConjugate

variable {X : Type} [TopologicalSpace X] {C : Scene X}

@[expose] def volume (C : Scene X) : C.dR →ₗ[ℂ] ℂ :=
  C.integral.comp C.dRVal.toLinearMap

lemma volume_tau (a : C.dR) :
    volume C (C.tau a) = conj (volume C a) := by
  change C.integral (C.tau a).val = _
  refine (C.orientation.integral_congr ?_).trans (C.orientation.integral_bar a.val)
  intro x
  rw [C.tau_apply,Stage.bar_apply, Turn.tau_apply, ← Blade.pull_part,
    ← Blade.bar_part, ← Turn.tau_apply, Stage.dim,
    Turn.tau_both _ (Turn.top_both _ (Blade.deg_part ..)),
    sub_self,zpow_zero,one_smul]

lemma stokes {a : C.dR} (ha : Test a) :
    volume C (C.dRDel a) = 0 ∧ volume C (C.dRDelbar a) = 0 := by
  have d {x : C.dR} (hx : Test x) : volume C (C.dR.d x) = 0 := C.integral_d hx.on
  have h := volume_tau (C.dR.d (C.tau (C.dR.odd a)))
  rw [d ha.odd.tau,map_zero,C.dR_split,map_add,C.tau_del,C.tau_delbar,C.tau_tau,C.dR.odd_odd,
    map_add,map_smul,map_smul,neg_smul,← sub_eq_add_neg,← smul_sub] at h
  replace h := sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_left Complex.I_ne_zero)
  rw [h, and_self]
  have z := d ha
  rw [C.dR_split,map_add,h,← two_mul] at z
  exact (mul_eq_zero.mp z).resolve_left two_ne_zero

section
variable (g : Kahler C) {u v : C.dR}

@[expose] def lowering (g : Kahler C) (z : ℂ) (G : End ℂ C.dR) :=
  z • (g.lam * G - G * g.lam)

lemma short_lowering (z) {G : End ℂ C.dR} (h : Short G) :
    Short (lowering g z G) :=
  ((g.short_lam.mul h).sub (h.mul g.short_lam)).smul z

private lemma shift (F G : End ℂ C.dR) (z : ℂ) (hz : conj z * z = 1)
    (hs : Short F)
    (hd : ∀ k a, C.dR.Deg k a → C.dR.Deg (k+1) (F a))
    (hc : g.L * F = F * g.L)
    (hm : ∀ a b, F (a*b) = F a * b + C.dR.odd a * F b)
    (hi : ∀ a, Test a → volume C (F a) = 0)
    (ht : ∀ a, C.tau (G a) = z • F (C.tau a))
    (h : Test u ∨ Test v) :
    g.ip (F u).val v.val = g.ip u.val (lowering g (-z) G v).val := by
  rw [ip_through, ip_through]
  have e := hi (C.dR.odd (C.rev u) * g.W (C.tau v)) (h.elim
    (fun hu ↦ (C.short_rev.test hu).odd.mul _)
    (fun hv ↦ (g.short_W.test hv.tau).mul' _))
  rw [hm, ← C.rev_shift F hd,C.dR.odd_odd,g.move_through F hs hd hc G z hz ht,
    mul_neg, ← sub_eq_add_neg,map_sub] at e
  exact sub_eq_zero.mp e

lemma ip_del (h : Test u ∨ Test v) :
    g.ip (C.dRDel u).val v.val = g.ip u.val (lowering g I C.dRDelbar v).val := by
  rw [shift g _ C.dRDelbar (-I) (by simp) C.short_del (fun _ _ ↦ C.dR_deg_del)
    g.L_del C.dRDel_mul (fun _ ha ↦ (stokes ha).1) C.tau_delbar h, neg_neg]

lemma ip_delbar (h : Test u ∨ Test v) :
    g.ip (C.dRDelbar u).val v.val = g.ip u.val (lowering g (-I) C.dRDel v).val :=
  shift g _ _ I (by simp) C.short_delbar (fun _ _ ↦ C.dR_deg_delbar)
    g.L_delbar C.dRDelbar_mul (fun _ ha ↦ (stokes ha).2) C.tau_del h

end

namespace Scalar
variable (w : Scalar C.toStage)

lemma lam_act (g : Kahler C) (a) :
    g.lam (w.act a) = w.act (g.lam a) := by
  apply C.dR_ext; funext x; rw [g.lam_apply,w.act_apply,map_smul,w.act_apply,g.lam_apply]

lemma both : C.dRBi.Both 0 0 w.form :=
  C.dR_both_iff.mpr (C.both_fn _)

lemma left_act (p a) :
    C.dRL.part p (w.act a) = w.act (C.dRL.part p a) := by
  apply C.dR_ext; funext x
  simp only [Scene.dRL_val,Scene.left_apply,w.act_apply,map_smul]

lemma right_act (p a) :
    C.dRR.part p (w.act a) = w.act (C.dRR.part p a) := by
  apply C.dR_ext; funext x
  simp only [Scene.dRR_val,Scene.right_apply,w.act_apply,map_smul]

lemma del : C.dRDel w.form = C.dRL.part 1 (C.dR.d w.form) :=
  C.dR_ext (C.del_fn _)

lemma delbar : C.dRDelbar w.form = C.dRR.part 1 (C.dR.d w.form) :=
  C.dR_ext (C.delbar_fn _)

lemma del_exp : C.dRDel w.exp.form = w.exp.act (C.dRDel w.form) := by
  rw [del,d_exp,left_act,del]

lemma delbar_exp : C.dRDelbar w.exp.form = w.exp.act (C.dRDelbar w.form) := by
  rw [delbar,d_exp,right_act,delbar]

lemma del_act (a) :
    C.dRDel (w.act a) = C.dRDel w.form * a + w.act (C.dRDel a) := by
  rw [act_def,C.dRDel_mul,w.odd,act_def]

lemma delbar_act (a) :
    C.dRDelbar (w.act a) = C.dRDelbar w.form * a + w.act (C.dRDelbar a) := by
  rw [act_def,C.dRDelbar_mul,w.odd,act_def]

end Scalar
namespace Scale
variable (s : Scale C)

/-- Twisted ∂. -/
def conn : End ℂ C.dR := C.dRDel - LinearMap.mulLeft ℂ (C.dRDel s.wt.c.form)

lemma conn_eq (a) :
    s.conn a = C.dRDel a - C.dRDel s.wt.c.form * a := by rfl

lemma m_conn (a) : s.m (s.conn a) = C.dRDel (s.m a) := by
  rw [m,mass,Weight.exp_c,Scalar.del_act, Scalar.del_exp,
    Weight.form_neg,map_neg,← Scalar.act_mul,← map_add,
    neg_mul,neg_add_eq_sub,conn_eq]

lemma short_conn : Short s.conn := C.short_del.sub (.mulLeft _)

lemma sq_conn : s.conn * s.conn = 0 := by
  ext a : 1
  apply s.m_injective
  simp [m_conn]

lemma conn_act (w : Scalar C.toStage) (a) :
    s.conn (w.act a) = C.dRDel w.form * a + w.act (s.conn a) := by
  rw [conn_eq,w.del_act,w.mul_act,conn_eq,map_sub,add_sub_assoc]

lemma conn_part (i a) :
    s.conn (C.dR.part i a) = C.dR.part (i+1) (s.conn a) := by
  apply s.m_injective
  rw [m_conn]
  simp only [m,← Scalar.part_act]
  rw [C.dRDel_part,← m, m_conn]

lemma conn_left (i a) :
    s.conn (C.dRL.part i a) = C.dRL.part (i+1) (s.conn a) := by
  apply s.m_injective
  rw [m_conn]
  simp only [m,← Scalar.left_act]
  rw [C.dRDel_dRL, ← m, m_conn]

@[expose] def astar := lowering s.g I C.dRDelbar
@[expose] def bstar := lowering s.g (-I) s.conn
@[expose] def dirac : End ℂ C.dR := C.dRDelbar + s.bstar
@[expose] def lap := ac C.dRDelbar s.bstar

lemma astar_eq (a) :
    s.astar a = I • (s.g.lam (C.dRDelbar a) - C.dRDelbar (s.g.lam a)) := rfl

lemma bstar_eq (a) :
    s.bstar a = (-I) • (s.g.lam (s.conn a) - s.conn (s.g.lam a)) := rfl

lemma dirac_eq (a) : s.dirac a = C.dRDelbar a + s.bstar a := rfl

lemma lap_eq (a) :
    s.lap a = C.dRDelbar (s.bstar a) + s.bstar (C.dRDelbar a) := rfl

lemma short_astar : Short s.astar := short_lowering _ _ C.short_delbar
lemma short_bstar : Short s.bstar := short_lowering _ _ s.short_conn
lemma short_dirac : Short s.dirac := C.short_delbar.add s.short_bstar

lemma m_lam (a) : s.m (s.g.lam a) = s.g.lam (s.m a) :=
  (s.mass.c.lam_act s.g a).symm

lemma m_bstar (a) : s.m (s.bstar a) = lowering s.g (-I) C.dRDel (s.m a) := by
  rw [bstar_eq,map_smul,map_sub,m_lam,m_conn,m_conn,m_lam]
  rfl

lemma duoA : Duo (tests C.toStage) s.p s.conn s.astar where
  toIP := s.inner
  sq_d := s.sq_conn
  sq_δ := sq_smul (s.g.comm_sq _ C.short_delbar
    (fun _ _ ↦ C.dR_deg_delbar) s.g.L_delbar (LinearMap.ext C.dRDelbar_sq)) _
  mem_d _ := s.short_conn.test
  mem_δ _ := s.short_astar.test
  adj _ _ h := by
    rw [p_left,m_conn,p_left]
    exact ip_del s.g (h.imp s.short_m.test id)

lemma duo : Duo (tests C.toStage) s.p C.dRDelbar s.bstar where
  toIP := s.inner
  sq_d := LinearMap.ext C.dRDelbar_sq
  sq_δ := by
    ext a : 1; apply s.m_injective
    rw [Module.End.mul_apply,m_bstar,m_bstar,LinearMap.zero_apply,map_zero]
    exact DFunLike.congr_fun (sq_smul (s.g.comm_sq _ C.short_del
      (fun _ _ ↦ C.dR_deg_del) s.g.L_del (LinearMap.ext C.dRDel_sq)) (-I)) _
  mem_d _ := C.short_delbar.test
  mem_δ _ := s.short_bstar.test
  adj _ _ h := by
    rw [p_right,p_right,m_bstar]
    exact ip_delbar s.g (h.imp id s.short_m.test)

lemma sq : s.dirac * s.dirac = s.lap := s.duo.sq

lemma bstar_part (i a) :
    s.bstar (C.dR.part i a) = C.dR.part (i-1) (s.bstar a) := by
  rw [bstar_eq,conn_part,s.g.lam_part,s.g.lam_part,conn_part, bstar_eq,
    show i+1-2=i-1 by omega,show i-2+1=i-1 by omega, C.dR.part_smul,map_sub]

lemma bstar_left (i a) :
    s.bstar (C.dRL.part i a) = C.dRL.part i (s.bstar a) := by
  rw [bstar_eq,conn_left,s.g.lam_dRL,s.g.lam_dRL,conn_left,bstar_eq,
    add_sub_cancel_right, sub_add_cancel,map_smul,map_sub]

lemma lap_part (i a) :
    s.lap (C.dR.part i a) = C.dR.part i (s.lap a) := by
  simp [lap_eq,bstar_part,C.dRDelbar_part]

lemma lap_left (i a) :
    s.lap (C.dRL.part i a) = C.dRL.part i (s.lap a) := by
  simp [lap_eq,bstar_left,C.dRDelbar_dRL]

lemma lap_delbar (a) : s.lap (C.dRDelbar a) = C.dRDelbar (s.lap a) :=
  (DFunLike.congr_fun (comm_ac_left s.duo.sq_d s.bstar) a).symm

lemma curve (a) :
    ac s.conn C.dRDelbar a = C.dRDel (C.dRDelbar s.wt.c.form) * a := by
  change s.conn (C.dRDelbar a) + C.dRDelbar (s.conn a) = _
  rw [conn_eq,conn_eq,map_sub,C.dRDelbar_mul,
    (C.dR_deg_del s.wt.c.deg).odd,C.dRDelbar_dRDel,C.dRDelbar_dRDel]
  simp
  abel

lemma curved {k : ℂ}
    (h : I • C.dRDel (C.dRDelbar s.wt.c.form) = k • s.g.form) :
    s.lap = ac s.conn s.astar + k • s.g.level := by
  have e : I • ac s.conn C.dRDelbar = k • s.g.L := by
    ext a : 1; rw [LinearMap.smul_apply,curve,← smul_mul_assoc,h,
      smul_mul_assoc,LinearMap.smul_apply,s.g.L_def]
  unfold lap bstar astar lowering
  rw [bkn,e,smul_mul_assoc,mul_smul_comm,← s.g.triple.ef,smul_sub k]

section Flat
variable (h : s.wt = 0)
include h

lemma conn_zero : s.conn = C.dRDel := by
  ext a : 1
  rw [conn_eq,h,Weight.form_zero,map_zero,zero_mul,sub_zero]

lemma flat : s.lap = ac C.dRDel s.astar := by
  rw [s.curved (k := 0) (by simp [h,Weight.form_zero]),
    s.conn_zero h,zero_smul,add_zero]

lemma lap_del (a) : s.lap (C.dRDel a) = C.dRDel (s.lap a) := by
  rw [s.flat h]
  exact (DFunLike.congr_fun (comm_ac_left (LinearMap.ext C.dRDel_sq) s.astar) a).symm

lemma lap_d (a) : s.lap (C.dR.d a) = C.dR.d (s.lap a) := by
  rw [C.dR_split,map_add,s.lap_del h,s.lap_delbar,C.dR_split]

lemma flat_d (a) : s.lap a = C.dR.d (s.bstar a) + s.bstar (C.dR.d a) := by
  rw [C.dR_split,C.dR_split, lap, bstar, s.conn_zero h]
  exact DFunLike.congr_fun (flat_ac (LinearMap.ext C.dRDel_sq) C.dRDelbar s.g.lam).symm a

lemma bar_bstar (a) : C.dRBar (s.bstar a) = s.astar (C.dRBar a) := by
  rw [bstar_eq,s.conn_zero h,C.dRBar_semilinear _ _,map_sub,
    s.g.bar_lam,astar_eq,← C.dRDelbar_bar,← C.dRDelbar_bar,s.g.bar_lam]
  simp

lemma lap_bar (a) : s.lap (C.dRBar a) = C.dRBar (s.lap a) := by
  rw [lap_eq s a,map_add,← C.dRDel_bar,s.bar_bstar h,s.bar_bstar h,
    ← C.dRDel_bar,s.flat h]
  rfl

lemma lap_L (a) : s.lap (s.g.L a) = s.g.L (s.lap a) := by
  rw [lap, bstar,s.conn_zero h]
  refine DFunLike.congr_fun
    (flat_L (f := s.g.lam) s.g.L_del s.g.L_delbar ?_ ?_).symm a
  · rw [s.g.triple.ef,s.g.comm_level _ C.short_del 1 (fun _ _ ↦ C.dR_deg_del),
      Int.cast_one,one_smul]
  · exact LinearMap.ext fun u ↦ neg_eq_iff_add_eq_zero.mp (C.dRDelbar_dRDel u).symm

lemma harmonic {a} (ha : Test a) : s.g.Harmonic a ↔ s.lap a = 0 := by
  have e : s.bstar a = 0 ↔ s.g.lam (C.dRDel a) = C.dRDel (s.g.lam a) := by
    simp [bstar_eq,s.conn_zero h, sub_eq_zero]
  rw [Kahler.Harmonic, ← e]
  refine ⟨?_, s.duo.harmonic ha⟩
  rintro ⟨h₁,h₂⟩
  simp [lap_eq,h₁,h₂]

lemma harmonic_closed {a} (ha : Test a) (e : s.lap a = 0) :
    C.dR.d a = 0 ∧ C.dRDelbar a = 0 := by
  have k : ac s.conn s.astar a = 0 := by rwa [s.conn_zero h, ← s.flat h]
  have ea := (s.duoA.harmonic ha k).1
  have eb := (s.duo.harmonic ha e).1
  exact ⟨by rw [C.dR_split,← s.conn_zero h,ea,eb,add_zero], eb⟩

end Flat

lemma p_part (i a b) : s.p (C.dR.part i a) b = s.p a (C.dR.part i b) := by
  rw [p_left,p_left,m,← Scalar.part_act]
  unfold Kahler.ip
  congr 1
  funext x
  rw [Kahler.pair_vol,Kahler.pair_vol]
  simp only [Kahler.h, Stage.dR_part_val,Stage.part_apply,Herm.h_part]

lemma p_leftPart (i a b) : s.p (C.dRL.part i a) b = s.p a (C.dRL.part i b) := by
  rw [p_left,p_left,m,← Scalar.left_act]
  unfold Kahler.ip
  congr 1
  funext x
  rw [Kahler.pair_vol,Kahler.pair_vol]
  simp only [Kahler.h,Scene.dRL_val,Scene.left_apply,Herm.h_left]

end Scale
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.VK
