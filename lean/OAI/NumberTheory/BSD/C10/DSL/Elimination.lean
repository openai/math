module
public import OAI.NumberTheory.BSD.C10.DSL.Residual
public import OAI.NumberTheory.BSD.C10.Sec.Ranks
import OAI.NumberTheory.BSD.C09.Spread.Properties
import OAI.NumberTheory.BSD.C09.Spread.Test
import OAI.NumberTheory.BSD.C09.Quaternion.Basic

@[expose] public noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Stage Function

namespace OAI.NumberTheory.BSD.C10

class EliminationLaws : Prop where
  sec_pos (e : Engine) [e.Good] [e.N.CenterBasic] (p : PConfig) :
    0 < (e.sec p.cfg).lim.vol

  sec_perm (e : Engine) [e.Good] [e.N.CenterBasic] (p : PConfig) :
    (e.sec p.cfg).lim.vol = p.cfg.spread.det ^ e.a

  sec_elim (e : Engine) [e.Good] [e.N.CenterBasic]
      (p : PConfig) {d : Cfg} {r : Pack palette} (f : Face p.cfg d r) :
    (e.sec d).lim.vol = (e.sec p.cfg).lim.vol * e.N.mixedV r.bg (f.res p.floor)

  ker_ord_elim (e : Engine) [e.Good] [e.N.CenterBasic]
      (p : PConfig) {d d' : Cfg} {r r' : Pack palette}
      (f : Face p.cfg d r) (g : Face d' d r') (i : r'.Hom r)
      (h : i.trans f.rest = g.rest)
      (x : Exit r') (v : r'.Vert) (hv : ∀ w, w = v) (ha : IsEmpty r'.aux.ix) :
    len (e.exit g x).lim.ker =
      (e.sec p.cfg).lim.vol * e.N.mixedV r.bg
        (f.res p.floor - .spike (.inl (i.vert v)) ((x.ord v).len / (e.a : ℝ)))

  ker_aux_elim (e : Engine) [e.Good] [e.N.CenterBasic]
      (p : PConfig) {d d' : Cfg} {r r' : Pack palette}
      (f : Face p.cfg d r) (g : Face d' d r') (i : r'.Hom r)
      (h : i.trans f.rest = g.rest)
      (x : Exit r') (j : r'.aux.ix) (hj : ∀ k, k = j) (hv : IsEmpty r'.Vert) :
    ∃ s ∈ Set.Icc (0:ℝ) 1, len (e.exit g x).lim.ker ≤
      (e.sec p.cfg).lim.vol *
        e.N.exitBound r.bg (f.res p.floor) (i.aux.emb j) (x.aux j) s

  exists_bijective (e : Engine) [e.Good] [e.N.CenterBasic]
      (p : PConfig) {d : Cfg} {r : Pack palette} (f : Face p.cfg d r)
      (hr : IsEmpty r.Vert) (h : (f.auxList.res p.floor).PD) :
    ∃ x : Exit r, Bijective (e.exit f x).lim

  exit_critical (e : Engine) [e.Good] [e.N.CenterBasic]
      (p : PConfig) {d : Cfg} {r : Pack palette} (f : Face p.cfg d r) (x : Exit r)
      (hr : IsEmpty r.Vert) (hx : f.auxList.res p.floor = .diagonal x.aux) :
    Bijective (e.exit f x).lim

namespace Engine

export EliminationLaws (sec_pos sec_perm sec_elim ker_ord_elim ker_aux_elim
  exists_bijective exit_critical)

variable [EliminationLaws] (e : Engine) [e.Good] [e.N.CenterBasic]
variable (p : PConfig) {d : Cfg} {r : Pack palette} (f : Face p.cfg d r)

theorem sec_aux (hr : IsEmpty r.Vert) (h : (f.auxList.res p.floor).PD) :
    (e.sec d).lim.vol = (e.sec p.cfg).lim.vol * (f.auxList.res p.floor).det ^ e.a := by
  rw [← f.res_aux] at h ⊢
  rw [e.sec_elim p f, e.N.mixedV_allSpread _ h]

theorem sec_ord (hr : IsEmpty r.aux.ix) :
    (e.sec d).lim.vol = (e.sec p.cfg).lim.vol *
      e.N.V r.bg ((f.res p.floor).submatrix Sum.inl) := by
  rw [e.sec_elim p f, e.N.mixedV_empty]

theorem ker_ord_one (x : Exit r) (v : r.Vert)
    (hv : ∀ w, w = v) (ha : IsEmpty r.aux.ix) :
    len (e.exit f x).lim.ker =
      (e.sec p.cfg).lim.vol * e.N.V r.bg
        ((f.res p.floor).submatrix Sum.inl - .spike v ((x.ord v).len / (e.a : ℝ))) := by
  rw [e.ker_ord_elim p f f r.id rfl x v hv ha, e.N.mixedV_empty, QHerm.submatrix_sub,
    Pack.Hom.id_vert, Embedding.refl_apply, QHerm.submatrix_spike _ _ Sum.inl_injective]

end Engine
end OAI.NumberTheory.BSD.C10
