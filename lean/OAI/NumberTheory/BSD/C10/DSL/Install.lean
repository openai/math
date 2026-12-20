module
public import OAI.NumberTheory.BSD.C10.DSL.Tilt
public import OAI.NumberTheory.BSD.C10.DSL.Residual
import OAI.NumberTheory.BSD.C10.DSL.Floor
import OAI.NumberTheory.BSD.C09.Quaternion.Basic

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C10

open scoped Matrix Quaternion

theorem AuxList.install_iff (p : PConfig) (s : AuxList p.A) :
    (p.cfg.addAux s.aux s.emb).precision.PD ↔ (s.res p.floor).PD := by
  rw [Config.precision_addAux p.cfg s, PConfig.floor, s.pd_res_iff p.good.inv,
    p.good.inv_inv]

@[implicit_reducible] def AuxList.install (p : PConfig) (s : AuxList p.A)
    (h : (s.res p.floor).PD) : p.Install :=
  ⟨s, (s.install_iff p).mpr h⟩

@[simp] theorem AuxList.install_toAuxList (p : PConfig) (s : AuxList p.A)
    (h : (s.res p.floor).PD) : (s.install p h).toAuxList = s := rfl

theorem AuxList.installable (p : PConfig) (s : AuxList p.A)
    {X : QHerm p.A} (hX : p.OK X) (h : (s.res X).PD) :
    (s.res p.floor).PD :=
  s.pd_res_of_le (sub_nonneg.mp (QHerm.PD.nonneg hX)) h

namespace PConfig.Install

variable {p q r : PConfig}

@[ext] theorem ext {i j : p.Install} (h : i.toAuxList = j.toAuxList) : i = j := by
  cases i; cases j; cases h; rfl

variable (i : p.Install)

@[simp] theorem face_anc : i.face.anc = Function.Embedding.refl _ := rfl

theorem legal : (i.res p.floor).PD := (i.install_iff p).mp i.post_good

theorem floor_post : i.post.floor = i.up p.floor := by
  rw [i.up_eq_inv (X := p.floor) p.good.inv i.legal]
  change (p.cfg.addAux i.aux i.emb).precision⁻¹ =
    (p.cfg.precision⁻¹⁻¹ - i.D⁻¹.cong i.R)⁻¹
  rw [Config.precision_addAux p.cfg i.toAuxList, p.good.inv_inv]

theorem ok_up {X : QHerm p.A} (hX : p.OK X) (h : (i.res X).PD) :
    i.post.OK (i.up X) := by
  rw [OK, floor_post]
  exact i.pd_up_sub h hX

theorem down_floor_post : i.down i.post.floor = p.floor := by
  rw [floor_post]
  exact i.down_up (X := p.floor) p.good.inv i.legal

theorem ok_down {Y : QHerm i.post.A} (hY : i.post.OK Y) : p.OK (i.down Y) := by
  rw [OK, ← down_floor_post i]
  exact i.pd_down_sub (X := i.post.floor) i.post.good.inv.nonneg hY

section Lift
variable (v : p.View q) (h : (i.res v.cov).PD)

/-- Lift an installation through a view. -/
@[implicit_reducible] def lift (v : p.View q) (h : (i.res v.cov).PD) : q.Install :=
  (i.push q.A v.anc).install q (by rw [AuxList.res_push]; exact h)

theorem lift_toAuxList : (i.lift v h).toAuxList = i.push q.A v.anc := rfl

/-- Lifted view after installing. -/
def liftView (v : p.View q) (h : (i.res v.cov).PD) :
    i.post.View (i.lift v h).post :=
  ⟨v.hom.addAux i.aux i.emb, (v.hom.addAux_sq i.aux i.emb).split v.split⟩

theorem liftView_hom : (i.liftView v h).hom = v.hom.addAux i.aux i.emb := rfl

@[simp] theorem liftView_anc : (i.liftView v h).anc = v.anc := rfl

theorem lift_sq : i.face.Sq (i.lift v h).face v.hom (i.liftView v h).hom :=
  v.hom.addAux_sq i.aux i.emb

theorem lift_R : (i.lift v h).R = qpush v.anc * i.R :=
  i.push_R (B := q.A) v.anc

theorem lift_D : (i.lift v h).D = i.D := rfl

variable (Y : QHerm q.A)

theorem lift_res : (i.lift v h).res Y = i.res (Y.submatrix v.anc) :=
  i.res_push (B := q.A) v.anc Y

theorem lift_res_floor : (i.lift v h).res q.floor = i.res v.cov :=
  i.lift_res v h q.floor

theorem lift_up : ((i.lift v h).up Y).submatrix v.anc = i.up (Y.submatrix v.anc) :=
  i.up_push (B := q.A) v.anc Y

theorem lift_down : ((i.lift v h).down Y).submatrix v.anc = i.down (Y.submatrix v.anc) :=
  i.down_push (B := q.A) v.anc Y

theorem lift_tilt :
    (i.lift v h).tilt Y = (i.tilt (Y.submatrix v.anc)).cong (qpush v.anc) :=
  i.tilt_push (B := q.A) v.anc Y

theorem lift_jet :
    (qpush v.anc)ᴴ * (i.lift v h).jet Y =
      i.jet (Y.submatrix v.anc) * (qpush v.anc)ᴴ :=
  i.jet_push (B := q.A) v.anc Y

theorem lift_tilt_eval (x : QCol q.A) :
    ((i.lift v h).tilt Y).eval x =
      (i.tilt (Y.submatrix v.anc)).eval (x.submatrix v.anc id) :=
  i.tilt_push_eval (B := q.A) v.anc Y x

theorem lift_jet_mul {κ : Type*} (M : Matrix q.A κ ℍ) :
    ((i.lift v h).jet Y * M).submatrix v.anc id =
      i.jet (Y.submatrix v.anc) * M.submatrix v.anc id :=
  i.jet_push_mul (B := q.A) v.anc Y M

theorem liftView_cov : (i.liftView v h).cov = i.up v.cov := by
  rw [View.cov, liftView_anc, floor_post]
  exact i.lift_up v h q.floor

end Lift

/- We won't need explicit coherence for iterated lifting. If comparing
with direct lift, beware that readily definitionally-equal installations
via two lifts can still lead to expensive kernel checking; may be easier to
use the square lemmas on faces and compare residuals/updates. -/

section Emb

theorem extend_legal (w : p.Emb q) : (i.res w.view.cov).PD := by
  rw [View.cov, w.view_anc, Emb.floor_submatrix]
  exact i.legal

/-- Unrestricted lift along a separated embedding. -/
abbrev extend (w : p.Emb q) : q.Install :=
  i.lift w.view (i.extend_legal w)

/-- Lifted separated embedding. -/
def liftEmb (w : p.Emb q) : i.post.Emb (i.extend w).post :=
  ⟨w.hom.addAux i.aux i.emb, (w.hom.addAux_sq i.aux i.emb).separated w.sep⟩

variable (w : p.Emb q)

theorem liftEmb_hom : (i.liftEmb w).hom = w.hom.addAux i.aux i.emb := rfl

@[simp] theorem liftEmb_anc : (i.liftEmb w).anc = w.anc := rfl

theorem liftEmb_view : (i.liftEmb w).view = i.liftView w.view (i.extend_legal w) := rfl

theorem extend_sq : i.face.Sq (i.extend w).face w.hom (i.liftEmb w).hom :=
  w.hom.addAux_sq i.aux i.emb

end Emb

end PConfig.Install

end OAI.NumberTheory.BSD.C10
