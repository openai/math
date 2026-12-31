module

public import OAI.NumberTheory.Langlands.GridAPI

/-!
# Reserves from centered estimates, before identifying the degrees

This file: book and slicing.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Spring

open Filter Topology
open scoped NNReal ENNReal

structure Weight where
  a : ℝ
  b : ℝ
  ha : 0 < a
  hb : 0 < b

def det (p q : Weight) := p.a * q.b - p.b * q.a

abbrev Weight.an (p : Weight) : ℝ≥0 := ⟨p.a,p.ha.le⟩
abbrev Weight.bn (p : Weight) : ℝ≥0 := ⟨p.b,p.hb.le⟩

structure Book (L : Type) [CompleteLattice L] [Ranked L] where
  h : Degree L
  v : Degree L
  B : Weight → Degree L
  R : L → Prop
  c : L → L → ℝ

variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]

namespace Book
variable (T : Book L)

structure Strong : Prop where
  bot : T.R ⊥
  top : T.R ⊤
  hor {x} : T.R x → T.h.Regular x
  ver {x} : T.R x → T.v.Regular x
  reg (p x) : (T.B p).Regular x ↔ T.R x
  price (p) {x} : T.R x →
    (T.B p x).toReal = p.a * (T.h x).toReal + p.b * (T.v x).toReal
  split {x y z} : T.R x → T.R y → T.R z → x ≤ y → y ≤ z →
    T.c x z ≤ T.c x y + T.c y z
  center {x y} (le : x ≤ y) (hx : T.R x) (hy : T.R y) (p : Weight) (z : ℝ) :
    4 * p.a * p.b * T.c x y +
      2 * z * (p.a * ((T.h y).toReal - (T.h x).toReal) -
        p.b * ((T.v y).toReal - (T.v x).toReal)) -
      z ^ 2 * (rk y - rk x) ≤ ((T.B p).sliceEnergy le).toReal

def slice {x y : L} (le : x ≤ y) : Book (RankIcc le) where
  h := T.h.slice' le
  v := T.v.slice' le
  B p := (T.B p).slice' le
  R z := T.R z.val
  c u z := T.c u.val z.val

end Book

namespace Book.Strong

variable {T : Book L} (h : T.Strong)
include h
variable [Degree.EnergyAPI.{0}]


omit [Degree.EnergyAPI.{0}] in
lemma regular (p) {x} (hx : T.R x) : (T.B p).Regular x := (h.reg p x).mpr hx

lemma hl : T.h.hn.L2 := (h.hor h.bot).hn_l2
lemma vl : T.v.hn.L2 := (h.ver h.bot).hn_l2
lemma bl (p) : (T.B p).hn.L2 := (h.regular p h.bot).hn_l2

omit h [Degree.EnergyAPI.{0}] in
private lemma sub {x y : L} (le : x ≤ y) {D : Degree L}
    (dx : D.Regular x) (dy : D.Regular y)
    {u : RankIcc le} (du : D.Regular u.val) :
    (D.slice' le u).toReal = (D u.val).toReal - (D x).toReal := by
  rw [D.slice'_apply dx.finite dy.finite,
    ← EReal.coe_toReal (D.ne_top _) du.finite, ← EReal.coe_toReal (D.ne_top _) dx.finite,
    ← EReal.coe_sub]
  simp only [EReal.toReal_coe]

lemma slice {x y} (le : x ≤ y) (hx : T.R x) (hy : T.R y) :
    (T.slice le).Strong where
  bot := hx
  top := hy
  hor hz := (T.h.ef.regular_slice le (h.hor hx) (h.hor hy) _).mpr (h.hor hz)
  ver hz := (T.v.ef.regular_slice le (h.ver hx) (h.ver hy) _).mpr (h.ver hz)
  reg p z :=
    ((T.B p).ef.regular_slice le (h.regular p hx) (h.regular p hy) z).trans (h.reg _ _)
  price p {u} hu := by
    change T.R u.val at hu
    dsimp only [Book.slice]
    rw [sub le (h.regular p hx) (h.regular p hy) (h.regular p hu),
      sub le (h.hor hx) (h.hor hy) (h.hor hu),
      sub le (h.ver hx) (h.ver hy) (h.ver hu),
      h.price p hu, h.price p hx]
    ring
  split hu hv hw k l := h.split hu hv hw k l
  center {u v} k hu hv p z := by
    dsimp only [Book.slice] at hu hv ⊢
    rw [sub le (h.hor hx) (h.hor hy) (h.hor hv),
      sub le (h.hor hx) (h.hor hy) (h.hor hu),
      sub le (h.ver hx) (h.ver hy) (h.ver hv),
      sub le (h.ver hx) (h.ver hy) (h.ver hu),
      (T.B p).ef.slice_sliceEnergy le (h.regular p hx).finite (h.regular p hy).finite,
      RankIcc.rk_eq, RankIcc.rk_eq,
      sub_sub_sub_cancel_right,sub_sub_sub_cancel_right,sub_sub_sub_cancel_right]
    exact h.center k hu hv p z

lemma chain {n} (C : FlagChain L n) (hc : ∀ k, T.R (C.cut k)) :
    T.c ⊥ ⊤ ≤ ∑ i, T.c (C.lo i) (C.hi i) := by
  let p : Weight := ⟨1,1,by norm_num,by norm_num⟩
  have h0 := h.center le_rfl h.bot h.bot p 0
  rw [(T.B p).ef.sliceEnergy_self (h.regular p h.bot).finite] at h0
  norm_num [p] at h0
  calc
    _ ≤ T.c ⊥ ⊤ - T.c ⊥ ⊥ := by linarith
    _ = _ := (C.sum_sub _).symm
    _ ≤ _ := Finset.sum_le_sum fun i _ => sub_le_iff_le_add'.mpr
      (h.split h.bot (hc _) (hc _) bot_le (C.le i))

lemma center_resid {x y} (le : x ≤ y) (hx : T.R x) (hy : T.R y) (p : Weight) (q : ℝ) :
    4 * p.b * (p.a * T.c x y - q * (T.v.slice' le).total) ≤
      ((T.B p).slice' le + Degree.flat (-q)).energy.toReal := by
  obtain k := h.center le hx hy p q
  obtain rx := h.regular p hx
  obtain ry := h.regular p hy
  rw [(T.B p).sliceEnergy_eq _ rx.finite ry.finite] at k
  rw [((Degree.ef _).add_flat _ (rx.hn_slice ry le)).2,
    Degree.total_slice' _ _ rx.finite ry.finite,
    Degree.total_slice' _ _ (h.ver hx).finite (h.ver hy).finite,
    h.price p hx, h.price p hy,
    RankIcc.rk_eq, RankIcc.val_top]
  linarith only [k]

end Book.Strong

end OAI.NumberTheory.Langlands.BlochKato.Spring
