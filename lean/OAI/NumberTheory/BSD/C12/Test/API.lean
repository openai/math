module
public import OAI.NumberTheory.BSD.FParts
public import OAI.NumberTheory.BSD.C12.Test.Defs
public import OAI.NumberTheory.BSD.Cat.Pairing
public import OAI.NumberTheory.BSD.C12.Test.Read
public import OAI.NumberTheory.BSD.C12.Test.Pos

import OAI.NumberTheory.BSD.C06.Poly.Calc
import OAI.NumberTheory.BSD.C12.QBasis
import OAI.NumberTheory.BSD.AG.Widths.Cross
import OAI.NumberTheory.BSD.AG.Widths.Add

/-!
# Quaternionic probes: basic API for volume

Use `hp.api` for `hp : P.Good k`. See below for available lemmas expressed
as fields or theorems of `Rules`. Other lemmas (substitution, ultralimit, etc.) have
separate interface files.

Here, "regular" means the two hypotheses we invariably need on a LexMod
when testing it: linear and good somewhere.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage
open OAI.NumberTheory.RankCircuits.EC

namespace OAI.NumberTheory.BSD
open EP

open scoped Quaternion

namespace Probes

variable {E : Geo} {C : Stage} [C.Tensor]

local notation "M" => (fun s => LexMod (widthChart E s) C)

structure Rules (P : Probes E C) (k : C.KLin Kalg) : Prop where
  -- Probe laws
  good : P.Good k
  vol_diag (t) {a b : ℚ} (h : 0 < a + b) :
    ((P.one t).eval (t.diag a b)).vol = a + b

  -- Products of probes
  regular_many {T} (hT : Bunch T) : (P.many k T).Regular k
  good_many_proj {T} (hT : Bunch T) {r : ℚ} (hr : 0 < r) :
    (P.many k T).Good ((r:ℝ) • projW (axes T))
  many_union {T U} (h : Bunch (T ∪ U)) (d : Disjoint T U) :
    Nonempty (LexMod.IsBox₂ (P.many k T) (P.many k U) (P.many k (T ∪ U)))
  many_singleton (t) : Nonempty ((P.one t).Iso (axes_singleton t ▸ P.many k {t}))
  many_two {t u : Test} (d : Disjoint t.scope u.scope) :
    Nonempty (LexMod.IsBox₂ (P.one t) (P.one u) (P.many k {t,u}))
  qt : QT (P.tau k)

  -- Extended family
  xp_ok {s} {F : M s} (hF : F.Regular k) : XP (P.tau k) s (P.xp k F)
  xp_empty {s} {F : M s} (hF : F.Regular k) : P.xp k F ∅ = F.volEuler
  xp_singleton {s} {F : M s} (hF : F.Regular k) {t} (ht : Disjoint s t.scope) :
    P.xp k F {t} = P.read F t
  xp_pair {s v w} {F : M s} (hF : F.Regular k) {G : M v} {L : M w} {t u : Test}
    (e : LexMod.IsBox₂ F (P.one t) G) (e' : LexMod.IsBox₂ G (P.one u) L)
    (h : FParts₂ s t.scope v) (h' : FParts₂ v u.scope w) :
    P.xp k F {t,u} = L.volEuler
  xp_nonneg {s} {F : M s} (lin : F.IsLinear k.toScalars) {W} (hF : F.Good W)
    {T} (hT : OK Set.univ s T) : (P.xp k F T).Nonneg W

  -- Convenient direct API, some redundant for users who don't need full XP
  reads {s} {F : M s} (hF : F.Regular k) (W) :
    ReadsOn s s (P.read F) W (P.H F W)
  H_re {s} {F : M s} (hF : F.Regular k) {W : Width} (hW : W.In s)
    {c} {x y} (hx : RealRowIn s c x) (hy : RealRowIn s c y) :
    2 * (P.H F W x.toQ y.toQ).re = F.volEuler.grad W (crossW x y)
  H_pos {s} {F : M s} (lin : F.IsLinear k.toScalars) {W} (hF : F.Good W) :
    (P.H F W).Pos
  H_box_left {s t u} {F : M s} {G : M t} {R : M u}
    (e : LexMod.IsBox₂ F G R) (part : FParts₂ s t u) (hF : F.Regular k) (hG : G.Regular k)
    {W V : Width} (hW : W.In s) (hV : V.In t) {i j} (hi : i ∈ s) (hj : j ∈ s) :
    (P.H R (W+V)).entry i j = G.volEuler V • (P.H F W).entry i j
  H_box_right {s t u} {F : M s} {G : M t} {R : M u}
    (e : LexMod.IsBox₂ F G R) (part : FParts₂ s t u) (hF : F.Regular k) (hG : G.Regular k)
    {W V : Width} (hW : W.In s) (hV : V.In t) {i j} (hi : i ∈ t) (hj : j ∈ t) :
    (P.H R (W+V)).entry i j = F.volEuler W • (P.H G V).entry i j

  -- Transport
  good_of_link {D : Stage} [D.Tensor] [D.TensorVol] [D.TensorFlat]
    {f : AddFun C D} [f.Exact] [f.Monoidal]
    {l : D.KLin Kalg} {Q : Probes E D} (e : P.Link f Q)
    (lin : f.Linear k.toScalars l.toScalars)
    (vol : ∀ X, (f.obj X).vol = X.vol) :
    Q.Good l
  H_pairing {D : Stage} [D.Tensor] [D.TensorVol] [D.TensorFlat]
    {f g : AddFun C D} [f.LExact] [g.LExact]
    {l : D.KLin Kalg} {Q : Probes E D}
    (hQ : Q.Good l)
    {s} {F : M s} {G : LexMod (widthChart E s) D}
    (hF : F.Regular k) (hG : G.Regular l)
    (pair : AddFun.Pairing f f g)
    (lP : P.Link g Q) (lF : LexMod.Link f F G)
    {c : ℝ} (vol : ∀ X, (f.obj X).vol = c * X.vol) (W) :
    Q.H G W = c • P.H F W
  H_iso {s} {F G : M s} (e : F.Iso G) (hF : F.Regular k) :
    P.H F = P.H G
  H_tensLeft {s} {F : M s} (hF : F.Regular k) (X : C.Obj) (W)
    [C.TensorFlat] :
    P.H (F.push X.tensLeft) W = X.vol • P.H F W

  H_tensRight {s} {F : M s} (hF : F.Regular k) (X : C.Obj) (W)
    [C.TensorFlat] :
    P.H (F.push X.tensRight) W = X.vol • P.H F W

class API : Prop where
  rules {E : Geo} {C : Stage} [C.Tensor] [C.TensorFlat] [C.TensorVol]
    {P : Probes E C} {k : C.KLin Kalg} : P.Good k → P.Rules k

theorem Good.api [C.TensorFlat] [C.TensorVol] [API]
    {P : Probes E C} {k : C.KLin Kalg} : P.Good k → P.Rules k :=
  API.rules

namespace Rules

variable {P : Probes E C} {k : C.KLin Kalg} {s : Scope}
  {F : LexMod (widthChart E s) C}
  (hp : P.Rules k)
include hp

theorem regular_one (t) : (P.one t).Regular k := hp.good.regular t

theorem H_eq (hF : F.Regular k) : P.H F = EP.H s (P.xp k F) := by
  funext W
  symm
  exact ((hp.reads hF W).congr (fun t d => (hp.xp_singleton hF d).symm)).readH_eq

theorem H_diag (hF : F.Regular k) {W : Width} (hW : W.In s)
    {c} {x} (hx : RealRowIn s c x) :
    (P.H F W).diag x.toQ = F.volEuler.grad W (FMat.outer x) := by
  apply mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
  rw [QPair.diag, hp.H_re hF hW hx hx, crossW_self, two_smul, map_add, two_mul]

theorem H_diag_entry (hF : F.Regular k) {W : Width} (hW : W.In s)
    {i} (hi : i ∈ s) (di : i.div = true) :
    (P.H F W).entry i i = (F.volEuler.grad W i.sq : ℍ) := by
  rw [QPair.entry, (P.H F W).self_eq_diag, ← i.toQ_row,
    hp.H_diag hF hW (RealRowIn.axis hi rfl di)]

theorem volEuler_add_smul_sq (hF : F.Regular k) {W : Width} (hW : W.In s)
    {i} (hi : i ∈ s) (di : i.div = true) (r : ℝ) :
    F.volEuler (W + r • i.sq) = F.volEuler W + r * (P.H F W).diag i.qrow := by
  rw [← i.toQ_row, hp.H_diag hF hW (RealRowIn.axis hi rfl di)]
  exact F.volEuler.add_smul_outer i.sqRow W r

open scoped ComplexOrder in
theorem H_exact_zero (lin : F.IsLinear k.toScalars) (ex : F.Exact)
    {W} (hW : GoodWidthIn s W) : P.H F W = 0 := by
  have hr : F.Regular k := ⟨lin, ex.hasGood⟩
  have pos := hp.H_pos lin (ex.good hW)
  apply pos.eq_zero
  intro i
  by_cases hi : i ∈ s.filter fun i => i.div = true
  · rw [Finset.mem_filter] at hi
    by_contra hne
    have hd := (pos i.qrow).lt_of_ne' hne
    obtain ⟨n, hn⟩ := exists_nat_gt (F.volEuler W / (P.H F W).diag i.qrow)
    rw [div_lt_iff₀ hd] at hn
    have hw : GoodWidthIn s (W + (-(n:ℝ)) • i.sq) := by
      rw [neg_smul, Nat.cast_smul_eq_nsmul]
      exact hW.add (((GoodWidthIn.sq hi.1 hi.2).nsmul n).neg)
    have xp := hp.xp_nonneg lin (ex.good hw) OK.empty RealWidth.zero le_rfl
    rw [hp.xp_empty hr, add_zero, hp.volEuler_add_smul_sq hr hW.2 hi.1 hi.2,
      neg_mul, ← sub_eq_add_neg, sub_nonneg] at xp
    exact hn.not_ge xp
  · simpa only [QPair.diag, QPair.entry, Quaternion.re_zero] using
      congrArg (fun q : ℍ => q.re) ((hp.reads hr W).supp hi i)

private theorem H_one_ab (t) :
    (P.H (P.one t) 0).entry t.a t.b = star (t.q : ℍ) := by
  apply qb_re_ext
  intro k
  obtain ⟨u,d,ca,cb,q⟩ := fresh t.a.color t.b.color (UQuat.mk _ (qb.norm_eq_one k)) t.scope
  rw [show qb k = _ from ((congrArg UQuat.val q).trans (UQuat.coe_mk ..)).symm]
  apply mul_left_cancel₀ (by norm_num : (-2:ℝ) ≠ 0)
  rw [(hp.reads (hp.regular_one t) 0).entry
      (Finset.mem_filter.mpr ⟨t.a_mem,t.div_a⟩)
      (Finset.mem_filter.mpr ⟨t.b_mem,t.div_b⟩) u d ca cb, FMat.In.zero.restrict_eq]
  have cyc := (hp.good.cycle₂ t u d).aligned ca.symm cb.symm
  have symm : u.op t.a.row t.b.row = t.op u.a.row u.b.row := by
    rw [Test.op, Test.op, e_comm t.a.row, e_comm u.b.row]
  have e : ((u.q : ℍ) * star (t.q : ℍ)).re = (star (u.q : ℍ) * t.q).re := by
    rw [qre_mul_comm (star _)]
    simpa only [star_mul, star_star] using Quaternion.re_star ((t.q : ℍ) * star (u.q : ℍ))
  rw [symm, e]
  exact cyc

theorem H_one (t) (a b : ℝ) :
    let g := P.H (P.one t) (t.diag a b)
    g.entry t.a t.a = 1 ∧ g.entry t.b t.b = 1 ∧ g.entry t.a t.b = star (t.q : ℍ) := by
  have hr := hp.regular_one t
  have hw : (t.diag a b).In t.scope :=
    ((FMat.In.sq t.a_mem).smul a).add ((FMat.In.sq t.b_mem).smul b)
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · have h := hp.volEuler_add_smul_sq hr hw t.a_mem t.div_a 1
    have e : t.diag a b + (1:ℝ) • t.a.sq = t.diag (a+1) b := by
      rw [Test.diag, Test.diag, add_smul, Axis.sq, add_right_comm]
    rw [e, (hp.good.single t).diag, (hp.good.single t).diag, one_mul] at h
    have h1 : (P.H (P.one t) (t.diag a b)).diag t.a.qrow = 1 := by linarith only [h]
    rw [QPair.entry, (P.H _ _).self_eq_diag, h1, Quaternion.coe_one]
  · have h := hp.volEuler_add_smul_sq hr hw t.b_mem t.div_b 1
    have e : t.diag a b + (1:ℝ) • t.b.sq = t.diag a (b+1) := by
      rw [Test.diag, Test.diag, add_smul, Axis.sq, add_assoc]
    rw [e, (hp.good.single t).diag, (hp.good.single t).diag, one_mul] at h
    have h1 : (P.H (P.one t) (t.diag a b)).diag t.b.qrow = 1 := by linarith only [h]
    rw [QPair.entry, (P.H _ _).self_eq_diag, h1, Quaternion.coe_one]
  · rw [← hp.H_one_ab t, show t.diag a b = 0 + a • t.a.sq + b • t.b.sq by rw [zero_add]; rfl,
      (hp.reads hr _).add_sq_entry_right (hp.reads hr _), (hp.reads hr 0).add_sq_entry (hp.reads hr _)]

-- Rotation
theorem good_rotate (q) : (P.rotate q).Good k := hp.good.rotate q

theorem H_rotate [C.TensorFlat] [C.TensorVol] [API]
    (hF : F.Regular k) (q W i j) :
    ((P.rotate q).H F W).entry i j =
      (phase q i.color : ℍ) * (P.H F W).entry i j * star (phase q j.color : ℍ) :=
  (hp.reads hF W).rotate_entry ((hp.good_rotate q).api.reads hF W) (fun _ _ => rfl) i j

section
variable {D : Stage} [D.Tensor] [D.TensorFlat] [D.TensorVol]
    {f : AddFun C D} [f.Monoidal]
    {l : D.KLin Kalg}

theorem good_push [f.Exact]
    (lin : f.Linear k.toScalars l.toScalars)
    (vol : ∀ X, (f.obj X).vol = X.vol) :
    (P.push f).Good l :=
  hp.good_of_link (P.pushLink f) lin vol

theorem H_link [f.LExact] {Q : Probes E D} (hQ : Q.Good l)
    {G : LexMod (widthChart E s) D}
    (hF : F.Regular k) (hG : G.Regular l)
    (lP : P.Link f Q) (lF : LexMod.Link f F G)
    (vol : ∀ X, (f.obj X).vol = X.vol) : Q.H G = P.H F := by
  funext W
  simpa only [one_smul] using hp.H_pairing (c := 1) hQ hF hG f.pairing lP lF
    (fun X => (vol X).trans (one_mul _).symm) W
end

end Rules
end Probes
end OAI.NumberTheory.BSD
