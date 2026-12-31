module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Model.Piece
public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Recover
import OAI.NumberTheory.Langlands.Degree.HN

/-!
# Unary denominator pieces and the Hilbert function
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Section.Fam

open Filter Topology
open scoped ENNReal
open ENNReal (ofReal)

variable {D : DivSys} {F : Fam D} {i : Bool} {M : F.Model}
variable {x y : F.Generic}

namespace Model

/-- The unary denominator piece length at top T, using the unary saturations. -/
def unaryPiece (M : F.Model) (i : Bool) (T : F.Model) (x y : F.Generic) (a) :=
  let X := F.singleRep i T.val x
  let Y := F.singleRep i T.val y
  F.len i a (Y ⊓ F.bd (M.val ⊔ X)) X

/-- Literal one-variable Hilbert function. -/
def unaryHilb (M : F.Model) (i : Bool) (x y : F.Generic) (a) :=
  ⨆ (p : D.pr) (_ : Pole i p) (_ : M ≤ F.line p.val),
    M.unaryPiece i (F.line p.val) x y a

variable [F.Sound] [BasicAPI] [AxisAPI] [RRAPI]
variable (n : F.NullityFacts) (m : M.OneDim i)
  (hx : F.ClearCut i x) (hy : F.ClearCut i y)
variable {T : F.Model} (t : T.OneDim i) (h : M ≤ T)

include n hx hy t h in
lemma unaryPiece_eq (a) :
    M.unaryPiece i T x y a = M.piece T x y (wp i a 1) := by
  unfold unaryPiece
  rw [t.singleRep_eq (hx.balanced n t), t.singleRep_eq (hy.balanced n t)]
  have v := (le_def ..).mp (inflate_le h x)
  dsimp only
  rw [← val_inflate, piece, inf_comm (T.val ⊓ _), ← inf_assoc, inf_eq_left.mpr v]

namespace OneDim
include n m hx

include t in
lemma inflated : (M.inflate T x).OneDim i :=
  (m.straight.sup (t.straight_prefix (hx.balanced n t))).oneDim
    (m.broad.mono le_sup_left)

include hy in
lemma unaryHilb_le (a b) :
    ofReal b * M.unaryHilb i x y a ≤ M.hilb x y (wp i a b) := by
  unfold unaryHilb
  simp only [ENNReal.mul_iSup, iSup_le_iff]
  intro p k l
  have u := m.inflated n hx k.oneDim
  have g := u.straight_prefix (hy.balanced n u)
  have f := k.oneDim.straight_prefix (hx.balanced n k.oneDim)
  rw [unaryPiece_eq n hx hy k.oneDim l]
  refine le_trans ?_ (piece_le l ..)
  exact (g.scale_gap f a b).ge

/-- On a sufficiently large unary line top, prefix length is close to
its affine prediction (after cutting, a fixed-family asymptotic). -/
private lemma roomy (a) {ε : ℝ} (e : 0 < ε) :
    ∃ p : D.pr, Pole i p ∧ M ≤ F.line p.val ∧
      (F.len i a ((F.line p.val).val ⊓ F.rep x) ⊥).toReal <
      ((F.line p.val).charge i x).toReal + a * rk x + ε := by
  have fm := F.free_oneDim i
  let X := F.free.val ⊓ F.rep x
  let c := (F.free.axis i x).toReal
  have l := (hx.single n).intercept n fm
  have e' : F.free.axis i x < ↑(c + ε) :=
    (EReal.coe_toReal ((F.free.axis i).ne_top _) hx.finite).symm.trans_lt
      (EReal.coe_lt_coe_iff.mpr (lt_add_of_pos_right _ e))
  obtain ⟨A,large⟩ := eventually_atTop.1 (l.eventually (gt_mem_nhds e'))
  obtain ⟨q,k,-,u⟩ := m.bounds
  obtain ⟨p,hp,f,d⟩ := k.large (A - a)
  refine ⟨p,hp,u.trans (F.line_mono f), ?_⟩
  let d' := D.deg p i
  have s :
      ((F.line p.val).charge i x).toReal = c + d' * rk x := by
    rw [hx.charge n,
      show F.line p.val = twist p.val F.free by rw [free,F.basic.twist_line,add_zero],
      F.ax.axis_twist, ← EReal.coe_toReal ((F.free.axis i).ne_top _) hx.finite,
      ← EReal.coe_add, EReal.toReal_coe]
  have less := large (a+d') (by linarith)
  rw [fm.singleRep_eq (hx.balanced n fm)] at less
  change (F.len i (a+d') X ⊥ : EReal) - ↑(rk x * (a+d')) < ↑(c + ε) at less
  rw [← EReal.coe_ennreal_toReal
    ((F.free.small.mono (show X ≤ _ from inf_le_left)).finite ..).ne,
    ← EReal.coe_sub, EReal.coe_lt_coe_iff] at less
  have w : F.cut (-p) X = (F.line p.val).val ⊓ F.rep x := by
    unfold X
    rw [OrderIso.map_inf, val_free, cut_scalar, add_zero, F.basic.cut_rep]; rfl
  rw [← w, ← (F.cut (-p)).map_bot, F.len_cut (by simp [hp.off]), s,
    Submodule.coe_neg, map_neg, Pi.neg_apply, sub_neg_eq_add]
  change (F.len i (a+d') X ⊥).toReal < _
  linarith only [less]

include hy

lemma unaryHilb_test {z} (hz : F.ClearCut i z) (xz : x ≤ z) (zy : z ≤ y) (a) :
    ofReal (M.chargesOn x z i + a * (rk z - rk x)) ≤ M.unaryHilb i x y a := by
  let v := M.chargesOn x z i + a * (rk z - rk x)
  change ofReal v ≤ _
  apply le_of_tendsto (ENNReal.continuous_ofReal.continuousWithinAt (x := v) (s := Set.Iio v))
  filter_upwards [self_mem_nhdsWithin] with u (e : u < v)
  obtain ⟨p,g,h,r⟩ := m.roomy n hx a (sub_pos.mpr e)
  let A := F.line p.val
  let B := M.inflate A x
  let w := wp i a 1
  unfold unaryHilb
  refine le_iSup_of_le p (le_iSup_of_le g (le_iSup_of_le h ?_))
  rw [unaryPiece_eq n hx hy g.oneDim h]
  have k : M.piece A x z w ≤ M.piece A x y w :=
    (F.ell w).mono_left (inf_le_inf le_rfl (F.rep_mono zy))
  refine le_trans (ENNReal.ofReal_le_of_le_toReal ?_) k
  have m' : B.OneDim i := m.inflated n hx g.oneDim
  have l := m'.affine (hz.balanced n m') a 1
  rw [max_eq_left zero_le_one, one_mul] at l
  change _ ≤ (F.ell w (B.val ⊓ F.rep z) ⊥).toReal at l
  change M ≤ A at h
  unfold B at l
  rw [← piece_add h xz w, ENNReal.toReal_add (piece_finite h ..).ne
    ((A.small.mono inf_le_left).finite ..).ne] at l
  have s : (B.charge i z).toReal - (A.charge i x).toReal = M.chargesOn x z i := by
    rw [← charge_full h]
    exact congrFun (chargesOn_inflate h xz (hx.good n) (hz.good n)) i
  change (F.ell w (A.val ⊓ F.rep x) ⊥).toReal <
    (A.charge i x).toReal + a * rk x + (v-u) at r
  unfold v at r
  linarith only [r, s, l]


lemma winner (le : x ≤ y) (a) :
    let d := (M.axis i).slice' le
    let z := (d.hn.ge (-a)).val
    F.ClearCut i z ∧ d.profit (-a) = M.chargesOn x z i + a * (rk z - rk x) := by
  intro d z
  have p := d.net_hn_ge (-a)
  have k := (M.axis i).slice'_apply (hx.finite_at M) (hy.finite_at M) (d.hn.ge (-a))
  change d _ = M.axis i z - _ at k
  rw [Degree.net, k, RankIcc.rk_eq, neg_mul, EReal.coe_neg, sub_eq_add_neg _ (-_), neg_neg] at p
  have hz : F.ClearCut i z := by
    refine ⟨n.slice_hn m.clean le hx.thin hy.thin (hx.finite_at M) (hy.finite_at M) _,
      (M.axis_finite_iff_free ..).mp ?_⟩
    intro e
    rw [e, EReal.bot_sub, EReal.bot_add] at p
    exact EReal.coe_ne_bot _ p.symm
  refine ⟨hz, ?_⟩
  rw [chargesOn, ← EReal.coe_eq_coe_iff, EReal.coe_add, EReal.coe_sub,
    F.ax.good_charge _ _ (hz.good n), F.ax.good_charge _ _ (hx.good n),
    hz.charge n, hx.charge n]
  exact p.symm

omit m in
lemma dominates (le : x ≤ y) (a) {z} (xz : x ≤ z) (zy : z ≤ y) (hz : F.Good z) :
    M.chargesOn x z i + a * (rk z - rk x) ≤ ((M.axis i).slice' le).profit (-a) := by
  rw [chargesOn, ← EReal.coe_le_coe_iff, EReal.coe_add, EReal.coe_sub,
    F.ax.good_charge _ _ hz, F.ax.good_charge _ _ (hx.good n), hx.charge n]
  refine le_trans ?_ (Degree.net_le_profit _ _ ⟨z,xz,zy⟩)
  rw [Degree.net, Degree.slice'_apply _ (hx.finite_at M) (hy.finite_at M),
    RankIcc.rk_eq, neg_mul, EReal.coe_neg, sub_eq_add_neg _ (-_), neg_neg]
  exact add_le_add (add_le_add (F.ax.charge_le_axis _ _ hz.1) le_rfl) le_rfl

private lemma upper_hilb (le : x ≤ y) (a b) :
    M.hilb x y (wp i a b) ≤ ofReal b * ofReal (((M.axis i).slice' le).profit (-a)) := by
  refine (m.upper (hx.balanced n m) (hy.balanced n m) le a b _
    (fun _ => dominates n hx hy le a)).trans ?_
  rw [ENNReal.ofReal_mul (le_max_right ..), ENNReal.ofReal_max, ENNReal.ofReal_zero,
    max_eq_left (show 0 ≤ ofReal b from bot_le)]

lemma unaryHilb_eq (le : x ≤ y) (a) :
    M.unaryHilb i x y a = ofReal (((M.axis i).slice' le).profit (-a)) := by
  apply le_antisymm
  · simpa using (m.unaryHilb_le n hx hy a 1).trans (m.upper_hilb n hx hy le a 1)
  · let z := ((M.axis i).slice' le).hn.ge (-a)
    rw [(m.winner n hx hy le a).2]
    exact m.unaryHilb_test n hx hy (m.winner n hx hy le a).1 z.lower z.upper a

lemma hilb_eq (le : x ≤ y) (a b) :
    M.hilb x y (wp i a b) = ofReal b * M.unaryHilb i x y a :=
  le_antisymm (by rw [m.unaryHilb_eq n hx hy le]; exact m.upper_hilb n hx hy le a b)
    (m.unaryHilb_le n hx hy a b)

end OneDim
end Model

end OAI.NumberTheory.Langlands.BlochKato.Section.Fam
