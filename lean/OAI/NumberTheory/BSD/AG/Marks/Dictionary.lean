module

public import OAI.NumberTheory.BSD.AG.Marks.Bridge
public import OAI.NumberTheory.BSD.AG.Grade.API
import OAI.NumberTheory.BSD.AG.Widths.Pull
import OAI.NumberTheory.BSD.AG.Stage.SubCoord

/-!
# Width-tagged lines

The `HasWidth` predicate conveniently bundles:

* a rigidified identification of a line with a matrix line
* validity (`RawWidth`) and support (`FMat.In`) of the width

As a consequence one can identify the spaces

    realized L = sections E t W

via `HasWidth.realized_eq`. Arithmetic lemmas (`add`, `sub`, `nsmul`, etc.)
mean one can often show this for lines built from previously tagged ones
without manual use of line algebra.

For example, if `hL : HasWidth L U` and `hM : HasWidth M V`, then

    (hM.sub hL).realized_eq

says `realized (M-L) = sections E t (V-U)`.
-/

noncomputable section
set_option autoImplicit false

-- For performance of `Module Kalg` synthesis: trying restriction of
-- scalars from ℂ first can cause large failed searches.
attribute [-instance] IntermediateField.instModuleSubtypeMem
  IntermediateField.instSMulSubtypeMem Subsemiring.instModuleSubtypeMem

public section
namespace OAI.NumberTheory.BSD.AG

open RankCircuits.EC (Geo)

variable {E : Geo} {s t : Bool} {I J : Scope}
variable {L M N : Line (stage E Kalg t J)}
variable {f g : Val (stage E Kalg t J)}
variable {a b : MarkVal}

local notation "X" => stage E Kalg t J
local notation "ii" => Kalg.I


local notation "lw" => stage.line E ii t J

structure HasWidth (L : Line X) (W : Width) : Prop where
  raw : RawWidth t W
  scope : W.In J
  rel : stage.Rel L (lw W)

variable {U V W : Width}

namespace HasWidth

theorem line (E : Geo) (hw : RawWidth t W) (hj : W.In J) :
    HasWidth (stage.line E ii t J W) W :=
  ⟨hw, hj, .refl _⟩

theorem good (E : Geo) (hw : GoodWidthIn J W) :
    HasWidth (stage.line E ii true J W) W :=
  .line E hw.1.toRawWidth hw.2

theorem realized_eq [EncodeAPI] (h : HasWidth L W) :
    realized L = sections E t W :=
  realized_eq_sections h.raw h.scope h.rel

theorem encode_mem [EncodeAPI] (h : HasWidth L W) (hf : L.Section f) :
    encode L f ∈ sections E t W := by
  rw [← h.realized_eq]
  exact AG.encode_mem hf

theorem mem_realized [EncodeAPI] (h : HasWidth L W) (ha : a ∈ sections E t W) :
    a ∈ realized L := by
  rwa [h.realized_eq]

theorem related (h : HasWidth L W) (h' : HasWidth M W) : stage.Rel L M :=
  h.rel.trans h'.rel.symm

theorem of_rel (h : HasWidth M W) (hr : stage.Rel L M) : HasWidth L W :=
  ⟨h.raw, h.scope, hr.trans h.rel⟩

variable [stage.GradeAPI]

theorem zero : HasWidth (0 : Line X) 0 :=
  ⟨.zero, .zero, .of_eq (stage.line_zero ..).symm⟩

theorem add (h : HasWidth L U) (h' : HasWidth M V) : HasWidth (L + M) (U + V) :=
  ⟨h.raw.add h'.raw, h.scope.add h'.scope,
    (h.rel.add h'.rel).trans (stage.rel_line_add E ii J h.raw h'.raw).symm⟩

theorem neg (h : HasWidth L W) : HasWidth (-L) (-W) :=
  ⟨h.raw.neg, h.scope.neg,
    h.rel.neg.trans (stage.rel_line_neg E ii J h.raw).symm⟩

theorem sub (h : HasWidth L U) (h' : HasWidth M V) : HasWidth (L - M) (U - V) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact h.add h'.neg

theorem nsmul (h : HasWidth L W) (n : ℕ) : HasWidth (n • L) (n • W) := by
  induction n with
  | zero => rw [zero_smul, zero_smul]; exact zero
  | succ n ih => rw [succ_nsmul, succ_nsmul]; exact ih.add h

theorem zsmul (h : HasWidth L W) (n : ℤ) : HasWidth (n • L) (n • W) := by
  cases n with
  | ofNat n => simpa using h.nsmul n
  | negSucc n =>
    rw [negSucc_zsmul, negSucc_zsmul]
    exact (h.nsmul _).neg

theorem sum {ι : Type*} {u : Finset ι} {L : ι → Line X} {W : ι → Width}
    (h : ∀ i ∈ u, HasWidth (L i) (W i)) :
    HasWidth (∑ i ∈ u, L i) (∑ i ∈ u, W i) :=
  ⟨.sum (fun i hi => (h i hi).raw),
    .sum (fun i hi => (h i hi).scope),
    (stage.Rel.sum (fun i hi => (h i hi).rel)).trans
      (stage.rel_line_sum E ii J fun i hi => (h i hi).raw).symm⟩

theorem row (E : Geo) {c : Color} {x : MarkRow} (hx : AGRow t c x)
    (hj : x.support ⊆ J) (hp : PureRow t x) :
    HasWidth ((Curve.θ _).pull (stage.row E ii t J c x)) (FMat.outer x) :=
  ⟨hx.outer, .outer hj, (stage.rel_line_outer E ii J hx (.inl Kalg.I_sq) hp).symm⟩

theorem two_row (E : Geo) {c : Color} {x : MarkRow} (hx : AGRow t c x)
    (hj : x.support ⊆ J) :
    HasWidth (2 • (Curve.θ _).pull (stage.row E ii t J c x)) (2 • FMat.outer x) :=
  ⟨hx.outer.nsmul _, (FMat.In.outer hj).smul _,
    (stage.rel_line_two_outer E ii J hx (.inl Kalg.I_sq)).symm⟩

theorem coord (E : Geo) (t : Bool) {i : Axis} (hi : i ∈ J) :
    HasWidth ((Curve.θ _).pull (stage.coord E Kalg t J i)) i.sq :=
  ⟨i.rawWidth, .sq hi, .of_eq (stage.line_axis E ii t J i).symm⟩

theorem resize (h : HasWidth L W) (hi : W.In I) :
    HasWidth (L.pull (stage.resize E Kalg t I J)) W :=
  ⟨h.raw, hi,
    (h.rel.pull stage.resize_comp_origin).trans
      (.of_eq (stage.pull_line_resize E ii t I h.scope))⟩

theorem pull {A : Width} (h : HasWidth L W)
    (ha : AGSubst s t A) (hi : A.Cols I) (hp : PullOK s t A W) :
    HasWidth (L.pull (stage.sub E ii s I t J A)) (pullW A W) :=
  ⟨h.raw.pullW ha, hi.pullW,
    (h.rel.pull stage.sub_comp_origin).trans
      (stage.rel_pull_line_sub E ii I ha h.raw h.scope (.inl Kalg.I_sq) hp)⟩

end HasWidth

/-! ## Common matrix-line formulas -/

variable [EncodeAPI] [stage.GradeAPI]

theorem realized_line_sub (E : Geo)
    (hu : RawWidth t U) (hv : RawWidth t V) (hju : U.In J) (hjv : V.In J) :
    realized (stage.line E ii t J U - stage.line E ii t J V) =
      sections E t (U-V) :=
  ((HasWidth.line E hu hju).sub (HasWidth.line E hv hjv)).realized_eq

theorem realized_good_sub (E : Geo) (hu : GoodWidthIn J U) (hv : GoodWidthIn J V) :
    realized (stage.line E ii true J U - stage.line E ii true J V) = marks E (U-V) :=
  ((HasWidth.good E hu).sub (HasWidth.good E hv)).realized_eq

omit [stage.GradeAPI] in
theorem HasWidth.encode_in (h : HasWidth L W) (hi : W.In I) (hf : L.Section f) :
    MarkVal.In (encode L f) I := by
  obtain ⟨g, _, he⟩ := AG.mem_realized.mp
    ((HasWidth.line E h.raw hi).mem_realized (h.encode_mem hf))
  exact he ▸ AG.encode_in _ _

omit [stage.GradeAPI] in
theorem HasWidth.encode_resize (h : HasWidth L W) (hi : W.In I) (hf : L.Section f) :
    encode (L.pull (stage.resize E Kalg t I J)) ((stage.resize E Kalg t I J).val f) =
      encode L f :=
  (AG.encode_resize I L f).trans (h.encode_in hi hf).pullM_proj

theorem HasWidth.decode_resize (h : HasWidth L W) (hi : W.In I) (a : MarkVal) :
    decode (L.pull (stage.resize E Kalg t I J)) a =
      (stage.resize E Kalg t I J).val (decode L a) := by
  apply encode_inj (decode_section _ _) ((decode_section _ _).pull _)
  rw [h.encode_resize hi (decode_section _ _),
    encode_decode_project, encode_decode_project,
    (h.resize hi).realized_eq, h.realized_eq]

theorem encode_line_resize (hw : RawWidth t W) (hi : W.In I) (hj : W.In J)
    (hf : (lw W).Section f) :
    encode (stage.line E ii t I W) ((stage.resize E Kalg t I J).val f) =
      encode (lw W) f := by
  rw [← stage.pull_line_resize E ii t I hj]
  exact (HasWidth.line E hw hj).encode_resize hi hf

theorem decode_line_resize (E : Geo) (hw : RawWidth t W)
    (hi : W.In I) (hj : W.In J) (a : MarkVal) :
    decode (stage.line E ii t I W) a =
      (stage.resize E Kalg t I J).val (decode (stage.line E ii t J W) a) := by
  rw [← stage.pull_line_resize E ii t I hj]
  exact (HasWidth.line E hw hj).decode_resize hi a

variable [Curve.ThetaAPI]

omit [stage.GradeAPI] in
theorem decode_rowZ (E : Geo) {c : Color} {x : MarkRow}
    (hx : AGRow t c x) (hj : x.support ⊆ J) :
    decode ((Curve.θ _).pull (stage.row E ii t J c x)) (rowZ E c x) =
      (stage.row E ii t J c x).val (Curve.Z _) :=
  decode_eq_of_encode_eq (Curve.section_pull_Z _) (encode_rowZ E hx hj)

omit [stage.GradeAPI] in
theorem decode_markZ (E : Geo) (t : Bool) {i : Axis} (hi : i ∈ J) :
    decode ((Curve.θ _).pull (stage.coord E Kalg t J i)) (markZ E i) =
      (stage.coord E Kalg t J i).val (Curve.Z _) :=
  decode_eq_of_encode_eq (Curve.section_pull_Z _) (encode_markZ E t hi)

theorem decode_line_markZ (E : Geo) (t : Bool) {i : Axis} (hi : i ∈ J) :
    decode (stage.line E ii t J i.sq) (markZ E i) =
      (stage.coord E Kalg t J i).val (Curve.Z _) := by
  rw [stage.line_axis]
  exact decode_markZ E t hi

omit [stage.GradeAPI] in
theorem decode_rowX (E : Geo) {c : Color} {x : MarkRow}
    (hx : AGRow t c x) (hj : x.support ⊆ J) :
    decode (2 • (Curve.θ _).pull (stage.row E ii t J c x)) (rowX E c x) =
      (stage.row E ii t J c x).val (Curve.X _) :=
  decode_eq_of_encode_eq (Curve.section_pull_X _) (encode_rowX E hx hj)

omit [stage.GradeAPI] in
theorem decode_markX (E : Geo) (t : Bool) {i : Axis} (hi : i ∈ J) :
    decode (2 • (Curve.θ _).pull (stage.coord E Kalg t J i)) (markX E i) =
      (stage.coord E Kalg t J i).val (Curve.X _) :=
  decode_eq_of_encode_eq (Curve.section_pull_X _) (encode_markX E t hi)

theorem decode_line_markX (E : Geo) (t : Bool) {i : Axis} (hi : i ∈ J) :
    decode (stage.line E ii t J (2 • i.sq)) (markX E i) =
      (stage.coord E Kalg t J i).val (Curve.X _) := by
  rw [stage.line_axis_nsmul]
  exact decode_markX E t hi

omit [stage.GradeAPI] in
theorem decode_rowY (E : Geo) {c : Color} {x : MarkRow}
    (hx : AGRow t c x) (hj : x.support ⊆ J) :
    decode (3 • (Curve.θ _).pull (stage.row E ii t J c x)) (rowY E c x) =
      (stage.row E ii t J c x).val (Curve.Y _) :=
  decode_eq_of_encode_eq (Curve.section_pull_Y _) (encode_rowY E hx hj)

omit [stage.GradeAPI] in
theorem decode_markY (E : Geo) (t : Bool) {i : Axis} (hi : i ∈ J) :
    decode (3 • (Curve.θ _).pull (stage.coord E Kalg t J i)) (markY E i) =
      (stage.coord E Kalg t J i).val (Curve.Y _) :=
  decode_eq_of_encode_eq (Curve.section_pull_Y _) (encode_markY E t hi)

theorem decode_line_markY (E : Geo) (t : Bool) {i : Axis} (hi : i ∈ J) :
    decode (stage.line E ii t J (3 • i.sq)) (markY E i) =
      (stage.coord E Kalg t J i).val (Curve.Y _) := by
  rw [stage.line_axis_nsmul]
  exact decode_markY E t hi

end OAI.NumberTheory.BSD.AG
