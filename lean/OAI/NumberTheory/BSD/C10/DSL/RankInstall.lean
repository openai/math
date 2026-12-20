module
public import OAI.NumberTheory.BSD.C10.DSL.Covariance
public import OAI.NumberTheory.BSD.C10.DSL.Install
import OAI.NumberTheory.BSD.C10.Stage.Floor
import OAI.NumberTheory.BSD.C10.DSL.Spectator
import OAI.NumberTheory.BSD.Cat.Grid.CutFlat
import OAI.NumberTheory.BSD.C09.Quaternion.Det

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C10.PConfig.Install

open HeckeWeil.AR ShaFiniteness Stage Function
open scoped Transport.External

variable {p q : PConfig} (i : p.Install)
variable {X : QHerm p.A}

theorem exists_exit (hX : p.OK X) (h : (i.res X).PD) :
    ∃ x : Exit i.pack, x.aux = (i.res X).diag := by
  refine ⟨.ofAux _ _ ?_, rfl⟩
  intro j
  refine ⟨h.diag_pos j, ?_⟩
  have hl : i.res X ≤ QHerm.diagonal i.pack.auxDiag :=
    sub_le_self _ (QHerm.cong_nonneg hX.pd.nonneg _)
  exact (QHerm.diag_le hl j).trans_eq (congrFun (QHerm.diag_diagonal _) j)

variable (e : Engine)

/-- At critical residual the exit volume exactly cancels renormalization. -/
theorem vol_critical [e.Coherent] (x : Exit i.pack)
    (hx : i.res X = .diagonal x.aux) :
    (e.out x).lim.vol = (i.res X).det ^ e.a := by
  have hv : IsEmpty i.pack.Vert := ⟨fun v => Empty.elim v.1⟩
  have fits : x.Fits e.a := fun v => isEmptyElim v
  rw [e.out_lim_vol fits, hx, QHerm.det_diagonal]
  simp [Exit.weight, abs_of_pos (x.aux_pos _), Finset.prod_pow]
  rfl

variable [DSL] [e.Good] [e.N.CenterBasic]

theorem sec_post :
    (e.sec i.post.cfg).lim.vol =
      (e.sec p.cfg).lim.vol * (i.res p.floor).det ^ e.a := by
  rw [e.sec_aux p i.face ⟨fun v => Empty.elim v.1⟩]
  · rw [← Face.res_aux, i.face_res]
  · rw [← Face.res_aux, i.face_res]
    exact i.legal

theorem sec_lift (v : p.View q) (h : (i.res v.cov).PD) :
    (e.sec (i.lift v h).post.cfg).lim.vol =
      (e.sec q.cfg).lim.vol * (i.res v.cov).det ^ e.a := by
  rw [sec_post, i.lift_res_floor]

theorem exit_lift_critical (v : p.View q) (h : (i.res v.cov).PD)
    (x : Exit i.pack) (hx : i.res v.cov = .diagonal x.aux) :
    Bijective (e.exit (i.lift v h).face x).lim := by
  apply e.exit_critical q _ _ ⟨fun v => Empty.elim v.1⟩
  rw [← Face.res_aux, face_res, i.lift_res_floor]
  exact hx

variable {e} [e.N.SpreadBase] {E : e.P.External}

theorem rank_exitMap (hX : p.OK X) (h : (i.res X).PD) (x : Exit i.pack)
    (t : Formula e i.post.cfg E) :
    p.rank X (t.exitMap i.face x) =
      (i.res X).det ^ e.a * (i.post.rank (i.up X) t -
        i.post.rank (i.up X) (t ⊓ Formula.exitPull i.face x ⊥)) := by
  obtain ⟨⟨q,v,rfl⟩⟩ := hX.model
  apply mul_left_cancel₀ (e.sec_pos q).ne'
  rw [← p.len_eval, Formula.eval_exitMap (i.lift_sq v h), ← mul_assoc, ← i.sec_lift e v h,
    ← i.liftView_cov v h, mul_sub, ← i.post.len_eval, ← i.post.len_eval, Formula.eval_inf,
    Formula.eval_exitPull (i.lift_sq v h), Formula.eval_bot]
  simp only [extproj, Engine.pull_bot, Obj.Hom.len_map, gap_eq]

theorem rank_ker_eq_zero (hX : p.OK X) (x : Exit i.pack) (hx : i.res X = .diagonal x.aux) :
    i.post.rank (i.up X) (Formula.exitPull i.face x (⊥ : Formula e p.cfg E)) = 0 := by
  have h : (i.res X).PD := hx.symm ▸ QHerm.pd_diagonal x.aux_pos
  obtain ⟨⟨q,v,rfl⟩⟩ := hX.model
  rw [← i.liftView_cov v h, i.post.rank_cov, Formula.eval_exitPull (i.lift_sq v h), Formula.eval_bot]
  have inj := e.exitRLim_injective _ _ (i.exit_lift_critical e v h x hx).injective E.lim
  simp only [extproj, Engine.pull_bot, Obj.Hom.ker_eq_bot.mpr inj, len_bot, zero_div]

theorem rank_exitMap_critical (hX : p.OK X) (x : Exit i.pack) (hx : i.res X = .diagonal x.aux)
    (t : Formula e i.post.cfg E) :
    p.rank X (t.exitMap i.face x) = (i.res X).det ^ e.a * i.post.rank (i.up X) t := by
  have h : (i.res X).PD := hx.symm ▸ QHerm.pd_diagonal x.aux_pos
  rw [i.rank_exitMap hX h, sub_eq_self.mpr]
  exact le_antisymm ((i.post.rank_mono _ inf_le_right).trans_eq (i.rank_ker_eq_zero hX x hx))
    (i.post.rank_nonneg ..)

theorem rank_exitComap (hX : p.OK X) (h : (i.res X).PD) (x : Exit i.pack)
    (t : Formula e p.cfg (E ⊗ₓ e.out x)) :
    (i.res X).det ^ e.a * i.post.rank (i.up X) (t.exitComap i.face x) =
      (i.res X).det ^ e.a * E.lim.vol + p.rank X t -
        p.rank X (t ⊔ Formula.exitMap i.face x ⊤) := by
  obtain ⟨⟨q,v,rfl⟩⟩ := hX.model
  apply mul_left_cancel₀ (e.sec_pos q).ne'
  rw [mul_sub, mul_add, ← mul_assoc, ← mul_assoc, ← i.sec_lift e v h,
    ← i.liftView_cov v h, ← i.post.len_eval, ← p.len_eval, ← p.len_eval,
    Formula.eval_exitComap (i.lift_sq v h), Formula.eval_sup,
    Formula.eval_exitMap (i.lift_sq v h), Formula.eval_top]
  dsimp only [extproj]
  rw [eq_sub_iff_add_eq, sup_comm, ← TensorVol.vol_tens, ← Obj.len_top,
    ← (e.exitRLim (i.lift v h).face x E.lim).len_grade ⊤, top_inf_eq]

theorem rank_exitComap_critical (hX : p.OK X) (x : Exit i.pack) (hx : i.res X = .diagonal x.aux)
    (t : Formula e p.cfg (E ⊗ₓ e.out x)) :
    (i.res X).det ^ e.a * i.post.rank (i.up X) (t.exitComap i.face x) = p.rank X t := by
  have h : (i.res X).PD := hx.symm ▸ QHerm.pd_diagonal x.aux_pos
  have hr : p.rank X (t ⊔ Formula.exitMap i.face x ⊤) = (i.res X).det ^ e.a * E.lim.vol := by
    apply le_antisymm
    · refine (p.rank_le ..).trans_eq ?_
      dsimp only [extproj]
      rw [TensorVol.vol_tens, i.vol_critical e x hx, mul_comm]
    · refine le_trans ?_ (p.rank_mono _ le_sup_right)
      rw [i.rank_exitMap_critical hX x hx, rank_top]
  rw [i.rank_exitComap hX h, hr, add_sub_cancel_left]

theorem rank_exitPull_critical (hX : p.OK X) (x : Exit i.pack) (hx : i.res X = .diagonal x.aux)
    (t : Formula e p.cfg E) :
    i.post.rank (i.up X) (t.exitPull i.face x) = p.rank X t := by
  have h : (i.res X).PD := hx.symm ▸ QHerm.pd_diagonal x.aux_pos
  apply mul_left_cancel₀ (pow_pos h.det_pos e.a).ne'
  rw [Formula.exitPull, i.rank_exitComap_critical hX x hx, rank_cyl, i.vol_critical e x hx, mul_comm]

end OAI.NumberTheory.BSD.C10.PConfig.Install
