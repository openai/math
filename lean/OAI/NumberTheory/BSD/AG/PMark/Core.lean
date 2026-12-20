module

public import OAI.NumberTheory.BSD.AG.PMark.Defs
public import OAI.NumberTheory.BSD.AG.Marks.API
public import OAI.NumberTheory.BSD.AG.Marks.Bridge
public import OAI.NumberTheory.BSD.AG.Grade.API
public import OAI.NumberTheory.BSD.AG.Metric.PointAPI
public import OAI.NumberTheory.BSD.AG.Deck.API
import OAI.NumberTheory.BSD.AG.Marks.Dictionary
import OAI.NumberTheory.BSD.AG.Widths.Row
import OAI.NumberTheory.BSD.AG.FMat.Vec
import OAI.NumberTheory.BSD.AG.Stage.SubCoord
import OAI.NumberTheory.ShaFiniteness.Green.Defined

/-!
# Finite packet markers: core API proof

-/

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BSD.AG.PMark

open RankCircuits.EC (Geo Pt)
open Curve FMat

attribute [-instance] IntermediateField.instModuleSubtypeMem
  IntermediateField.instSMulSubtypeMem Subsemiring.instModuleSubtypeMem


/-! ## Basic formulas -/

variable {E : Geo} {i j : Axis} {c : Color} {v : MarkRow} {P Q : Pt} {n m : ℕ} {t : Bool}

private abbrev idx (c : Color) : Axis := ⟨c, false, 0⟩

private def move (i : Axis) (P : Pt) : Axis → Pt := Function.update 0 i (-P)

private theorem move_order (i : Axis) (P : Pt) : addOrderOf P • move i P = 0 := by
  funext j
  by_cases h : j = i
  · simp [h, move, addOrderOf_nsmul_eq_zero]
  · simp [h, move]

private theorem finite' (hn : pmarkPeriod P ∣ n) (h : n ≠ 0) : IsOfFinAddOrder P :=
  isOfFinAddOrder_of_pmarkPeriod hn (Nat.pos_of_ne_zero h)

private theorem width (i : Axis) (hP : IsOfFinAddOrder P) (hn : pmarkPeriod P ∣ n) :
    DeckWidth (addOrderOf P) (n • i.sq) :=
  .axis (addOrderOf_pos_iff.mpr hP).ne' ((dvd_mul_left _ _).trans hn) _

private def seed (E : Geo) (i : Axis) (P : Pt) (n : ℕ) : MarkVal :=
  deck E (n • i.sq) (move i P) (markZ E i ^ n)

private theorem pullWidth (i : Axis) (v : MarkRow) (n : ℕ) :
    pullW (rowAt i v) (n • i.sq) = n • outer v := by
  rw [pullW_smul, Axis.sq, pullW_outer, Axis.row_vecMul, rf_rowAt]

private theorem idx_rat (hv : RatRow c v) : RatBlock (rowAt (idx c) v) :=
  hv.rowAt rfl

private theorem idx_sub (hv : AGRow t c v) : AGSubst t false (rowAt (idx c) v) :=
  hv.rowAt rfl rfl

private theorem packet_width (i : Axis) (hn : pmarkPeriod P ∣ n) :
    AGWidth false (n • i.sq) := i.agRow.pmark_width hn

private theorem pull (P : Pt) (n : ℕ) {A : Width} (hv : RatRow c v) (hA : RatBlock A) :
    pullM A (pmark E c v P n) = pmark E c (vecMul v A) P n := by
  rcases eq_or_ne n 0 with rfl|hn
  · simp
  rw [pmark_base E _ _ _ hn, pmark_base E _ _ _ hn,
    pullM_pullM (idx_rat hv) hA, rowAt_mul]

private theorem via_seed [DeckAPI] (hP : IsOfFinAddOrder P) (n : ℕ) :
    pmark E c v P n = pullM (rowAt (idx c) v) (seed E (idx c) P n) := by
  rcases eq_or_ne n 0 with rfl|hn
  · rw [pmark_zero, seed, pow_zero, zero_smul,
      deck_one (addOrderOf_pos_iff.mpr hP).ne' (move_order ..) E, map_one]
  exact pmark_base E c v P hn

private theorem mz [MarkAPI] (E : Geo) (i : Axis) (n : ℕ) :
    markZ E i ^ n ∈ sections E false (n • i.sq) :=
  pow_mem_sections (markZ_mem ..) _

section
variable [DeckAPI] [MarkAPI]

omit [MarkAPI] in
private theorem seed_mem (E : Geo) (i : Axis) (hP : IsOfFinAddOrder P)
    (hn : pmarkPeriod P ∣ n) :
    seed E i P n ∈ sections E false (n • i.sq) :=
  deck_mem (width i hP hn) (move_order ..) E _

private theorem mem (E : Geo) (hv : AGRow t c v) (hn : pmarkPeriod P ∣ n) :
    pmark E c v P n ∈ sections E t (n • outer v) := by
  rcases eq_or_ne n 0 with rfl|hz
  · rw [zero_smul, pmark_zero]
    exact one_mem_sections ..
  have hp := finite' hn hz
  rw [via_seed hp, ← pullWidth (idx c)]
  exact pullM_mem (idx_sub hv) (packet_width _ hn).pullOK (seed_mem _ _ hp hn)

private theorem add (hn : pmarkPeriod P ∣ n) (hm : pmarkPeriod P ∣ m) :
    pmark E c v P (n+m) = pmark E c v P n * pmark E c v P m := by
  rcases eq_or_ne n 0 with rfl|hz
  · simp
  have hp := finite' hn hz
  rw [via_seed hp, via_seed hp, via_seed hp, seed, add_smul, pow_add,
    deck_mul (width _ hp hn) (width _ hp hm) (move_order ..) (mz ..) (mz ..), map_mul]
  rfl

private theorem origin (hv : RatRow c v) :
    pmark E c v 0 n = rowZ E c v ^ n := by
  rw [via_seed (P := 0) (by simp), seed]
  rw [show move (idx c) 0 = 0 by simp [move],
    deck_zero ((idx c).rawWidth.nsmul n) (mz ..), map_pow,
    pullM_markZ E (idx_rat hv), rf_rowAt]

end

/-! ## Substitution and inversion -/

private theorem pt_neg (E : Geo) (P : Pt) :
    ofPtAt E ShaFiniteness.alg (-P) = -ofPtAt E ShaFiniteness.alg P := by
  by_cases h : P ∈ ShaFiniteness.Defined E ShaFiniteness.alg
  · rw [ofPtAt_def ((ShaFiniteness.Defined E _).neg_mem h), ofPtAt_def h, ← map_neg]
    rfl
  · simp [ofPtAt, h]

private theorem move_eval (i : Axis) (P : Pt) : move i P i = -P := by simp [move]

private theorem axis_support (i : Axis) : i.row.support ⊆ ({i} : Scope) := by simp [Axis.row]

section
variable [DeckAPI] [MarkAPI]

omit [MarkAPI] in
private theorem commute {V : Width} {k : ℕ} {T T' : Axis → Pt} {s : MarkVal} {A : Width}
    {I J : Scope}
    (hv : DeckWidth k V) (hj : V.In J) (ht : k • T = 0) (ht' : k • T' = 0)
    (hs : s ∈ sections E false V)
    (ha : AGSubst false false A) (hi : A.Cols I) (hc : SimpleCols false A)
    (h :
      (stage.shift E ShaFiniteness.alg J T').comp (stage.sub E Kalg.I false I false J A) =
      (stage.sub E Kalg.I false I false J A).comp (stage.shift E ShaFiniteness.alg I T)) :
    pullM A (deck E V T' s) = deck E (pullW A V) T (pullM A s) := by
  obtain ⟨hk,W,hw,rfl⟩ := hv
  rw [pullM_deck hw (DeckWidth.recover_in hk hj) hk ht ht' hs ha hi hc.pullOK h, pullW_smul]

private theorem substitute_seed (hv : AGRow false c v) (hj : v.support ⊆ ({j} : Scope))
    (hp : PureRow false v)
    (hP : IsOfFinAddOrder P) (hn : pmarkPeriod P ∣ n)
    (hQ : addOrderOf P • move j Q = 0)
    (h : ∀ {R : LR} (x : stage E Kalg false {j} R),
      stage.row E Kalg.I false {j} c v x +
        (Curve (c.geo E)).map x.1 (ofPtAt _ ShaFiniteness.alg (-P)) =
      stage.row E Kalg.I false {j} c v (stage.shift E ShaFiniteness.alg {j} (move j Q) x)) :
    pmark E c v P n =
      deck E (n • outer v) (move j Q) (rowZ E c v ^ n) := by
  rw [via_seed hP, seed, commute (width _ hP hn)
    (((In.outer (axis_support (idx c))).smul n)) hQ (move_order ..)
    (mz ..) (idx_sub hv) (.rowAt hj) (hp.rowAt _)]
  · rw [pullWidth, map_pow, pullM_markZ E (idx_rat hv.toRatRow), rf_rowAt]
  · apply Hom.ext
    intro R x
    rw [Hom.comp_apply, Hom.comp_apply]
    refine stage.ext_false rfl ?_
    intro k hk
    obtain rfl := Finset.mem_singleton.mp hk
    rw [stage.coord_shift _ _ _ _ hk, stage.coord_sub (idx_sub hv) hk,
      stage.coord_sub (idx_sub hv) hk, move_eval, rf_rowAt]
    exact h x

private theorem axis (i : Axis) (hP : IsOfFinAddOrder P) (hn : pmarkPeriod P ∣ n) :
    pmark E i.color i.row P n = seed E i P n := by
  apply substitute_seed i.agRow (axis_support i) i.pureRow hP hn (move_order ..)
  intro R x
  rw [stage.row_axis, stage.coord_shift _ _ _ _ (Finset.mem_singleton_self i), move_eval]

private theorem neg_axis (i : Axis) (hn : pmarkPeriod P ∣ n) :
    pmark E i.color (-i.row) (-P) n = pmark E i.color i.row P n := by
  rcases eq_or_ne n 0 with rfl|hz
  · simp
  have hP := finite' hn hz
  have hn' : pmarkPeriod (-P) ∣ n := by rwa [pmarkPeriod_neg]
  have he := even_iff_two_dvd.mpr ((two_dvd_pmarkPeriod _).trans hn)
  have hp : PureRow false (-i.row) := by
    intro j hd hc
    simpa using i.pureRow hd hc
  rw [substitute_seed i.agRow.neg (by simp) hp (finite' hn' hz) hn'
    (j := i) (Q := P) (by rw [addOrderOf_neg, move_order])]
  · rw [outer_neg, rowZ_neg E (i.agRow (t := false)).toRatRow, he.neg_pow, axis i hP hn]
    rfl
  · intro R x
    rw [stage.row_neg i.agRow, stage.row_axis, Hom.neg_apply, Hom.neg_apply,
      stage.coord_shift _ _ _ _ (Finset.mem_singleton_self i), move_eval,
      pt_neg _ (-P), Space.map_neg, neg_add]

private theorem neg (hv : RatRow c v) (hn : pmarkPeriod P ∣ n) :
    pmark E c (-v) (-P) n = pmark E c v P n := by
  have h := congrArg (pullM (rowAt (idx c) v)) (neg_axis (E := E) (idx c) hn)
  have hi := ((idx c).agRow (t := false)).toRatRow
  rw [pull _ _ hi.neg (idx_rat hv), pull _ _ hi (idx_rat hv),
    neg_vecMul, Axis.row_vecMul, rf_rowAt] at h
  exact h

private theorem eq_seed (hi : i.color = c) (hv : RatRow c v)
    (hP : IsOfFinAddOrder P) (hn : pmarkPeriod P ∣ n) :
    pmark E c v P n = pullM (rowAt i v) (seed E i P n) := by
  rw [← axis i hP hn, pull _ _ (i.agRow (t := false)).toRatRow (hv.rowAt hi),
    Axis.row_vecMul, rf_rowAt, hi]

end

/-! ## Decoding -/

variable {J : Scope}

private def Model (L : Line (stage E Kalg t J)) (s : MarkVal)
    (x : Hom (stage E Kalg t J) (Curve (c.geo E))) (n : ℕ) : Prop :=
  ∃ u : Line.Iso (n • (θ _).pull x) L,
    decode L s = u.val * x.val (Z _) ^ n

section
variable [EncodeAPI]
variable {L L' : Line (stage E Kalg t J)} {s : MarkVal}
  {x : Hom (stage E Kalg t J) (Curve (c.geo E))}

private theorem Model.change (h : Model L s x n) (hr : stage.Rel L L') : Model L' s x n := by
  obtain ⟨u,hu⟩ := h
  exact ⟨u.trans hr.iso, by rw [decode_ratio hr, hu, ← mul_assoc]; rfl⟩

private theorem Model.pull {b : Bool} {I : Scope}
    {f : Hom (stage E Kalg b I) (stage E Kalg t J)} {A : Width}
    (h : Model L s x n) (hs : s ∈ realized L) (hf : EncodePull f A) :
    Model (L.pull f) (pullM A s) (x.comp f) n := by
  obtain ⟨u,hu⟩ := h
  unfold Model
  rw [hf.decode_pull hs, hu, map_mul, map_pow, Line.pull_comp, ← Line.nsmul_pull]
  exact ⟨u.pull f, rfl⟩

private theorem model_one : Model 0 1 x 0 := by
  unfold Model
  rw [zero_smul, pow_zero, decode_one]
  exact ⟨Line.Iso.refl _, by simp⟩

end

private abbrev ax (E : Geo) (i : Axis) := stage.coord E Kalg false {i} i
private abbrev shifted (E : Geo) (i : Axis) (P : Pt) :=
  (ax E i).comp (stage.shift E ShaFiniteness.alg {i} (move i P))
private abbrev line (E : Geo) (i : Axis) := (θ _).pull (ax E i)

private theorem line_width [stage.GradeAPI] (E : Geo) (i : Axis) :
    HasWidth (line E i) i.sq :=
  .coord E false (Finset.mem_singleton_self i)

private theorem shifted_comp (hv : AGRow t c v) :
    (shifted E (idx c) P).comp
        (stage.sub E Kalg.I t J false {idx c} (rowAt (idx c) v)) =
      pmarkRow E t J c v P := by
  apply Hom.ext
  intro R x
  rw [shifted, ax, Hom.comp_apply, Hom.comp_apply,
    stage.coord_shift _ _ _ _ (Finset.mem_singleton_self _),
    stage.coord_sub (idx_sub hv) (Finset.mem_singleton_self _), rf_rowAt, move_eval,
    pt_neg, Space.map_neg, ← sub_eq_add_neg]
  rfl

section
variable [DeckAPI] [MarkAPI] [EncodeAPI] [stage.GradeAPI] [ThetaAPI]

private theorem model_seed (E : Geo) (i : Axis) (hP : IsOfFinAddOrder P)
    (hn : pmarkPeriod P ∣ n) :
    Model (n • line E i) (seed E i P n) (shifted E i P) n := by
  have hl := line_width E i
  obtain ⟨u,hu⟩ := exists_decode_deck (width i hP hn) (move_order ..)
    (hl.nsmul n).scope (hl.nsmul n).rel
  specialize hu (markZ E i ^ n)
  rw [decode_pow (hl.mem_realized (markZ_mem ..)),
    decode_markZ E false (Finset.mem_singleton_self _),
    map_pow (stage.shift E ShaFiniteness.alg {i} (move i P)).val] at hu
  unfold Model shifted
  rw [Line.pull_comp, ← Line.nsmul_pull]
  exact ⟨u, hu⟩

private theorem model_pmark (hv : AGRow t c v) (hn : pmarkPeriod P ∣ n)
    (hj : v.support ⊆ J)
    {L : Line (stage E Kalg t J)}
    (hl : stage.Rel L (stage.line E Kalg.I t J (n • outer v))) :
    Model L (pmark E c v P n) (pmarkRow E t J c v P) n := by
  rcases eq_or_ne n 0 with rfl|hz
  · rw [pmark_zero]
    rw [zero_smul] at hl
    exact model_one.change (HasWidth.zero.rel.trans hl.symm)
  have hp := finite' hn hz
  have hw := (line_width E (idx c)).nsmul n
  have ha := idx_sub hv
  have hw' := hw.pull ha (.rowAt hj) (packet_width _ hn).pullOK
  rw [pullWidth] at hw'
  rw [via_seed hp, ← shifted_comp hv]
  exact ((model_seed E _ hp hn).pull
    (hw.mem_realized (seed_mem E _ hp hn)) (.sub E _ ha (.rowAt hj))).change
    (hw'.rel.trans hl.symm)

end

/-! ## No common base points -/

private theorem Model.zero_of [CoordAPI]
    {L : Line (stage E Kalg t J)} {s : MarkVal} {p : MarkPoint}
    {x : Hom (stage E Kalg t J) (Curve (c.geo E))}
    (h : Model L s x n) (hs : s ∈ realized L) (hz : s p = 0) :
    x (p.eval E t J) = 0 := by
  obtain ⟨u,hu⟩ := h
  rw [← encode_decode hs, hu, encode_apply, Val.mul_apply, Val.pow_apply,
    (factor E t J p L).toMul.isUnit.mul_right_eq_zero] at hz
  have hz' := (u.isUnit.map (Val.eval (p.eval E t J))).mul_right_eq_zero.mp hz
  exact Z_eq_zero.mp (eq_zero_of_pow_eq_zero (R := Kalg) hz')

private theorem defined (E : Geo) (h : IsOfFinAddOrder P) :
    P ∈ ShaFiniteness.Defined E ShaFiniteness.alg :=
  haveI : NeZero (addOrderOf P) := ⟨(addOrderOf_pos_iff.mpr h).ne'⟩
  ShaFiniteness.grid_algebraic E (addOrderOf P)
    (RankCircuits.EC.mem_grid.mpr (addOrderOf_nsmul_eq_zero P))

variable [DeckAPI] [MarkAPI] [EncodeAPI] [stage.GradeAPI] [ThetaAPI] [CoordAPI]

private theorem zero_seed (hP : IsOfFinAddOrder P) (hn : pmarkPeriod P ∣ n)
    {p : MarkPoint} (hz : seed E i P n p = 0) :
    ax E i (p.eval E false {i}) = ofPtAt _ ShaFiniteness.alg P := by
  have h := (model_seed E i hP hn).zero_of
    (((line_width E i).nsmul n).mem_realized (seed_mem E i hP hn)) hz
  rw [shifted, ax, Hom.comp_apply, stage.coord_shift _ _ _ _ (Finset.mem_singleton_self i),
    move_eval, MarkPoint.eval_base, Space.map_id, pt_neg, ← sub_eq_add_neg] at h
  exact sub_eq_zero.mp h

variable [PtAPI]

private theorem no_base (hn : pmarkPeriod P ∣ n) (hm : pmarkPeriod Q ∣ m) (hne : P ≠ Q) :
    NoBase (pmark E c v P n) (pmark E c v Q m) := by
  rcases eq_or_ne n 0 with rfl|hz
  · rw [pmark_zero]; exact fun _ => .inl one_ne_zero
  rcases eq_or_ne m 0 with rfl|hz'
  · rw [pmark_zero]; exact fun _ => .inr one_ne_zero
  have hp := finite' hn hz
  have hq := finite' hm hz'
  rw [via_seed hp, via_seed hq]
  apply NoBase.pullM
  intro p
  by_contra! h
  have e := (zero_seed hp hn h.1).symm.trans (zero_seed hq hm h.2)
  rw [ofPtAt_def (defined _ hp), ofPtAt_def (defined _ hq)] at e
  exact hne (congrArg Subtype.val ((ofDefined_bijective _ _).1 e))

public theorem core : PMarkAPI where
  pmark_mem E _ _ _ _ _ hv hn := mem E hv hn
  pmark_axis _ i _ _ hP hn := axis i hP hn
  pmark_add _ _ _ _ _ _ hn hm := add hn hm
  pmark_origin _ _ _ _ hv _ := origin hv
  pmark_neg _ _ _ _ _ hv hn := neg hv hn
  pullM_pmark _ _ _ P n _ hv ha := pull P n hv ha
  pmark_eq_deck _ _ _ _ _ _ hi hv hP hn := eq_seed hi hv hP hn
  pmark_noBase _ _ _ _ _ _ _ hn hm hne := no_base hn hm hne
  decode_pmark hv hn hj _ hl := model_pmark hv hn hj hl

end OAI.NumberTheory.BSD.AG.PMark
