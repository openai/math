module
public import OAI.NumberTheory.BSD.C10.DSL.Elimination
public import OAI.NumberTheory.BSD.C10.DSL.FormulaLaws
public import OAI.NumberTheory.BSD.C10.DSL.Rank
public import OAI.NumberTheory.BSD.C10.DSL.Sum
import OAI.NumberTheory.BSD.C10.Stage.Floor
import OAI.NumberTheory.BSD.C10.DSL.Spectator
import OAI.NumberTheory.BSD.Cat.Grid.CutFlat

@[expose] public noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Stage
open scoped Matrix.Norms.Frobenius
open scoped OAI.NumberTheory.ShaFiniteness.Stage.Transport.External

namespace OAI.NumberTheory.BSD.C10

class CovarianceLaws : Prop where
  /-- Every covariance (strictly above floor) admits a hidden realization. -/
  model {p : PConfig} {X : QHerm p.A} (h : p.OK X) :
    Nonempty (p.Model X)
  /-- Hidden ambiguity resolved: any model gives the same normalized ranks.
  This includes realized covariances on the boundary. -/
  rank_cov {e : Engine} [e.Good] [e.N.CenterBasic] [e.N.SpreadBase] {E : e.P.External}
      (p : PConfig) {q : PConfig} (v : p.View q) (t : Formula e p.cfg E) :
    p.rank v.cov t = len (t.eval v.hom).lim / (e.sec q.cfg).lim.vol
  rank_locallyLipschitzOn {e : Engine} [e.Good] [e.N.CenterBasic] [e.N.SpreadBase] {E : e.P.External}
      (p : PConfig) (t : Formula e p.cfg E) :
    LocallyLipschitzOn {X | p.OK X} (fun X => p.rank X t)
  rank_antitone {e : Engine} [e.Good] [e.N.CenterBasic] [e.N.SpreadBase] {E : e.P.External}
      (p : PConfig) (t : Formula e p.cfg E) {X Y : QHerm p.A} (hX : p.OK X) (h : X ≤ Y) :
    p.rank Y t ≤ p.rank X t

class DSL : Prop extends CovarianceLaws, EliminationLaws, FormulaLaws

theorem dsl [CovarianceLaws] [EliminationLaws] [FormulaLaws] : DSL := {}

namespace PConfig

export CovarianceLaws (rank_cov rank_locallyLipschitzOn rank_antitone)

namespace OK
export CovarianceLaws (model)
end OK

variable [DSL] {e : Engine} [e.Good] [e.N.CenterBasic] {E : e.P.External}
variable (p : PConfig) {q : PConfig} {X : QHerm p.A} {Y : QHerm q.A}

theorem rank_top (X : QHerm p.A) : p.rank X (⊤ : Formula e p.cfg E) = E.lim.vol :=
  p.rank_top_of_pos _ e.sec_pos

theorem rank_const (X : QHerm p.A) (u : E.Cut) :
    p.rank X (.const e _ u) = len u.lim :=
  p.rank_const_of_pos _ e.sec_pos u

variable [e.N.SpreadBase]

theorem len_eval (v : p.View q) (t : Formula e p.cfg E) :
    len (t.eval v.hom).lim = (e.sec q.cfg).lim.vol * p.rank v.cov t := by
  rw [rank_cov, mul_div_cancel₀ _ (e.sec_pos _).ne']

theorem rank_continuousOn (t : Formula e p.cfg E) :
    ContinuousOn (fun X => p.rank X t) {X | p.OK X} :=
  (p.rank_locallyLipschitzOn t).continuousOn

theorem rank_continuousAt (t : Formula e p.cfg E) (hX : p.OK X) :
    ContinuousAt (fun X => p.rank X t) X :=
  (p.rank_continuousOn t).continuousAt (p.isOpen_ok.mem_nhds hX)

variable {p}

theorem Model.len_eval (m : p.Model X) (t : Formula e p.cfg E) :
    len (t.eval m.view.hom).lim = (e.sec m.q.cfg).lim.vol * p.rank X t := by
  rw [p.len_eval, m.cov]

theorem View.rank_tr_model (v : p.View q) (h : Nonempty (q.Model Y)) (t : Formula e p.cfg E) :
    q.rank Y (t.tr v.hom) = p.rank (Y.submatrix v.anc) t := by
  obtain ⟨⟨m,w,rfl⟩⟩ := h
  rw [rank_cov, ← v.trans_cov, rank_cov]
  rfl

theorem View.rank_tr (v : p.View q) (h : q.OK Y) (t : Formula e p.cfg E) :
    q.rank Y (t.tr v.hom) = p.rank (Y.submatrix v.anc) t :=
  v.rank_tr_model h.model t

theorem Emb.rank_tr (v : p.Emb q) (h : q.OK Y) (t : Formula e p.cfg E) :
    q.rank Y (t.tr v.hom) = p.rank (Y.submatrix v.anc) t :=
  v.view.rank_tr h t

end PConfig

namespace Engine

variable (e : Engine) {E : e.P.External}
variable {c d d' z : Cfg} {r : Pack palette}

theorem sec_block (b : Block c d z) :
    (e.sec d).lim.vol = (e.sec c).lim.vol * (e.sec z).lim.vol :=
  (e.split b).lim.vol_eq.trans (TensorVol.vol_tens ..)

theorem len_eval_block [FormulaLaws] [e.Coherent] (b : Block d d' z)
    (t : Formula e c E) (g : c.Hom d) :
    len (t.eval (g.trans b.toHom)).lim =
      len (t.eval g).lim * (e.sec z).lim.vol := by
  have h := congrArg Transport.External.Cut.lim (t.eval_block g b)
  dsimp only [extproj] at h
  rw [← Obj.Hom.len_map_of_injective (e.splitR b E).lim.injective, h, Obj.Cut.len_tens_top]

variable [e.Good] [e.N.CenterBasic]
variable (p : PConfig) {q : PConfig}

theorem len_eval_face [DSL] [e.N.SpreadBase] (v : p.View q) {f : Face p.cfg d r} {f' : Face q.cfg d' r}
    {h} (sq : f.Sq f' v.hom h) (t : Formula e d E) :
    len (t.eval h).lim =
      (e.sec q.cfg).lim.vol * p.rank v.cov (t.exitMap f (.full e.a r)) := by
  rw [← p.len_eval, Formula.eval_exitMap sq]
  exact (Obj.Hom.len_map_of_injective
    (e.exitRLim_injective f' _ (e.full_lim_inj _) _) _).symm

theorem sec_vol_sq [EliminationLaws] (v : p.View q) {f : Face p.cfg d r} {f' : Face q.cfg d' r}
    {h} (sq : f.Sq f' v.hom h) :
    (e.sec d').lim.vol =
      (e.sec q.cfg).lim.vol * e.N.mixedV r.bg (f.res v.cov) := by
  rw [e.sec_elim q f', sq.res]
  rfl

variable [DSL] [e.N.SpreadBase]

/-- Transfer a factorization law (or any rank-ratio computation)
from a convenient realization. -/
theorem len_eval_transfer (v : p.View q)
    {f : Face p.cfg c r} {g : Face q.cfg d r}
    {i} (s : f.Sq g v.hom i)
    {q' : PConfig} (v' : p.View q')
    {g' : Face q'.cfg d' r} {i'} (s' : f.Sq g' v'.hom i')
    (hv : v.cov = v'.cov)
    (t : Formula e c E) (a : ℝ)
    (h : len (t.eval i').lim = (e.sec d').lim.vol * a) :
    len (t.eval i).lim = (e.sec d).lim.vol * a := by
  rw [e.len_eval_face p v' s', e.sec_vol_sq p v' s', mul_assoc] at h
  rw [e.len_eval_face p v s, e.sec_vol_sq p v s, mul_assoc, hv,
    mul_left_cancel₀ (e.sec_pos q').ne' h]

/-- Decouple with an actual splitting. -/
theorem len_eval_view_block (v : p.View q) (b : Block q.cfg d z)
    (t : Formula e p.cfg E) :
    len (t.eval (v.hom.trans b.toHom)).lim =
      (e.sec d).lim.vol * p.rank v.cov t := by
  rw [e.len_eval_block b, p.len_eval, e.sec_block b, mul_right_comm]

variable (q)

/-- Decouple when groups on one side of a block diagonal covariance
are queried; formulas on the other side have normalized rank unchanged. -/
theorem len_eval_split {X : QHerm p.A} {Y : QHerm q.A} {m : PConfig}
    (v : (p.sum q).View m) (hv : v.cov = X.block 0 Y)
    (t : Formula e p.cfg E) (f : Face m.cfg d r)
    (hg : ∃ (z : Cfg) (g : Face q.cfg z r), ∃ i, g.Sq f ((p.inr q).hom.trans v.hom) i) :
    len (t.eval (((p.inl q).hom.trans v.hom).trans f.toHom)).lim =
      (e.sec d).lim.vol * p.rank X t := by
  obtain ⟨z,g,i,hg⟩ := hg
  -- Use separate copies of m realizing each side, then their sum.
  let l := (p.inl q).view.trans v
  let r := (p.inr q).view.trans v
  have hl : l.cov = X := by
    rw [PConfig.View.trans_cov, hv]; rfl
  have hr : r.cov = Y := by
    rw [PConfig.View.trans_cov, hv]; rfl
  let w := l.sum r
  have hw : v.cov = w.cov := by
    rw [hv, PConfig.View.sum_cov, hl, hr]
  -- Factor the queried face through a square over the sum.
  obtain ⟨c,g₀,j,s⟩ := g.exists_push (p.inr q).hom
  obtain ⟨k,sk,_⟩ := s.triangle_left hg
  obtain ⟨d',f',k',sk'⟩ := g₀.exists_push w.hom
  rw [Config.Hom.trans_assoc, ← sk.comm, ← Config.Hom.trans_assoc, ← Formula.eval_tr]
  apply e.len_eval_transfer (p.sum q) v sk w sk' hw
  rw [Formula.eval_tr, Config.Hom.trans_assoc, sk'.comm, ← Config.Hom.trans_assoc]
  -- The query still involves only the second summand.
  let b := (m.cfg.sumBlock m.cfg).flip
  have s' : g.Sq f' (r.hom.trans b.toHom) (j.trans k') := s.trans sk'
  obtain ⟨h,sh,_⟩ := hg.triangle_left s'
  have split := sh.blockSquare_right
  change len (t.eval ((l.hom.trans b.rest).trans f'.toHom)).lim = _
  rw [Config.Hom.trans_assoc, split.cross, ← hl]
  exact e.len_eval_view_block p l sh.rightBlock.flip t

end Engine
end OAI.NumberTheory.BSD.C10
