module

public import OAI.NumberTheory.BSD.AG.Marks.Bridge
public import OAI.NumberTheory.BSD.AG.Stage.Geo
public import OAI.NumberTheory.BSD.AG.Grade.API
import OAI.NumberTheory.BSD.AG.Marks.Gauge
import OAI.NumberTheory.BSD.AG.Stage.SubComp
import OAI.NumberTheory.BSD.AG.Widths.Scale
import OAI.NumberTheory.BSD.AG.Widths.Level
import OAI.NumberTheory.BSD.AG.Stage.Split
import OAI.NumberTheory.BSD.AG.Stage.SubCoord
import OAI.NumberTheory.BSD.AG.Widths.Restrict
import OAI.NumberTheory.BSD.AG.FMat.Vec

/-!
# Proof of encoding interface

The evaluation of marker points surjects onto the k-points of any
stage: the marker point can use a relabelling as its coordinate
matrix, and even ordinary points have compatible divisions.

This, with the stage detection principle, gives injectivity on sections
and the basepoint-free dictionary.

We also prove substitution compatibility, including on explicit
row sections. With previously proved gauge identities and scope
independence this completes the encoding interface.
-/

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.AG.MarkConstruction

-- For performance of `Module Kalg` synthesis: trying restriction of
-- scalars from ℂ first can cause large failed searches.
attribute [-instance] IntermediateField.instModuleSubtypeMem
  IntermediateField.instSMulSubtypeMem Subsemiring.instModuleSubtypeMem
  IntermediateField.instMulActionSubtypeMem
  IntermediateField.instDistribMulActionSubtypeMem
  IntermediateField.instSMulWithZeroSubtypeMem
  IntermediateField.instMulActionWithZeroSubtypeMem
  IntermediateField.instAlgebraSubtypeMem

open RankCircuits.EC (Geo)

local notation "k" => Kalg
local notation "k'" => LR.of Kalg
local notation "ii" => Kalg.I

variable {E : Geo} {s t : Bool} {I J : Scope}

/-! ## Surjectivity on k-points -/

section

private theorem cell_surj [stage.GeoAPI] (E : Geo) :
    Function.Surjective fun b : cell E true k' => cell.evalQ E true 1 b := by
  let i : Axis := ⟨.E,true,0⟩
  intro z
  obtain ⟨x,hx⟩ := stage.proj_surjective E k {i} 1 k
    (stage.axis E k i (RingHom.id k, z))
  refine ⟨stage.get E k true {i} i x, ?_⟩
  change stage.coord E k true {i} i x = z
  rw [← stage.coord_proj_one, hx, stage.coord_axis]

private theorem lift_cell [stage.GeoAPI]
    (d : Bool) (a : cell E d k') :
    ∃ b : cell E true k', ∀ q : ℚ, (d = false → ∃ m : ℤ, q = m) →
      cell.evalQ E true q b = cell.evalQ E d q a := by
  cases d with
  | true => exact ⟨a, fun _ _ => rfl⟩
  | false =>
    obtain ⟨b,hb⟩ := cell_surj E (cell.evalQ E false 1 a)
    refine ⟨b, fun q hq => ?_⟩
    obtain ⟨m,rfl⟩ := hq rfl
    rw [cell.evalQ_intCast, cell.evalQ_intCast]
    exact congrArg (m • ·) hb

private theorem tags (J : Scope) : ∃ tag : Axis → ℝ, Set.InjOn tag J := by
  let e := Fintype.equivFin (↥J)
  refine ⟨fun i => if hi : i ∈ J then (e ⟨i,hi⟩).val else 0, ?_⟩
  intro i hi j hj h
  change i ∈ J at hi
  change j ∈ J at hj
  dsimp only at h
  rw [dite_eq_left hi, dite_eq_left hj] at h
  exact congrArg Subtype.val (e.injective (Fin.ext (Nat.cast_injective h)))

private theorem eval_onto [Curve.CoordAPI] [stage.GeoAPI]
    (x : stage E k t J k') (hx : x.1 = RingHom.id k) :
    ∃ p : MarkPoint, p.eval E t J = x := by
  -- Give each axis a divided replacement.
  obtain ⟨tag,hinj⟩ := tags J
  let f (i : Axis) : Axis := ⟨i.color,true,tag i⟩
  let I := J.image f
  have hdiv : AllDiv I := by
    intro i hi
    obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp hi
    rfl
  let e : ↥J ≃ ↥I := Equiv.ofBijective
    (fun i => ⟨f i.val, Finset.mem_image_of_mem f i.property⟩)
    ⟨fun i j h => Subtype.ext (hinj i.property j.property
        (congrArg (fun a => a.val.tag) h)), by
      rintro ⟨i,hi⟩
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
      exact ⟨⟨j,hj⟩,rfl⟩⟩
  let A := graphW J f
  have ha : AGSubst true t A := .graph (fun _ _ => rfl) (fun _ _ _ => rfl)
  have harow (i : Axis) (hi : i ∈ J) : A.rf i = (f i).row := by
    dsimp only [A]
    rw [← i.row_vecMul, i.row_vecMul_graph hi]
  -- Lift each cell, then place it at the replacement axis.
  choose b hb using fun i : ↥J => lift_cell (E := i.val.color.geo E) (mode t i.val) (x.2 i)
  let P (i : ↥I) := stage.Factor E true i.val k'
  let y : power E true I k' := Equiv.piCongrLeft P e b
  have hy (i : ↥J) : y (e i) = b i := Equiv.piCongrLeft_apply_apply P e b i
  -- Exhibit the marker point.
  refine ⟨⟨I, coords E I y, A, hdiv, ha.toRatBlock, graphW_cols ..⟩, ?_⟩
  have hc : site E I (coords E I y) = (RingHom.id k, y) :=
    Prod.ext rfl (Function.leftInverse_invFun (coords_injective E I) y)
  rw [MarkPoint.eval_def]
  change stage.sub E ii true I t J A (site E I (coords E I y)) = _
  rw [hc]
  refine stage.ext_adm hx.symm fun i hi q hq => ?_
  rw [stage.coordQ_sub ha hi hq, harow i hi]
  change stage.row E ii true I (f i).color _ _ = _
  rw [stage.row_rat_smul_axis, stage.coordQ_eq, stage.coordQ_eq, Hom.comp_apply,
    Hom.comp_apply, stage.get_apply _ (Finset.mem_image_of_mem f hi),
    stage.get_apply _ hi]
  change cell.evalQ (i.color.geo E) true q (y (e ⟨i,hi⟩)) = _
  rw [hy]
  exact hb ⟨i,hi⟩ q (fun h => hq ((mode_eq t i).symm.trans h))

end

/-! ## Substitution -/

section

variable [Curve.TurnAPI]

private theorem sub_comp {A : Width} (ha : AGSubst s t A) (hi : A.Cols I) (p : MarkPoint) :
    (stage.sub E ii s I t J A).comp (stage.sub E ii true p.scope s I p.coord) =
      stage.sub E ii true p.scope t J (A * p.coord) :=
  stage.sub_comp_sub ha (p.divided.agSubst p.rat p.cols) (.inl hi) (.inl Kalg.I_sq)

variable {A : Width}

private theorem eval_subst (E : Geo) (J : Scope)
    (ha : AGSubst s t A) (hi : A.Cols I) (p : MarkPoint) :
    (p.sub A).eval E t J = stage.sub E ii s I t J A (p.eval E s I) := by
  rw [MarkPoint.eval_def, MarkPoint.eval_def, MarkPoint.coord_sub ha.toRatBlock,
    MarkPoint.scope_sub, MarkPoint.code_sub, ← Hom.comp_apply, sub_comp ha hi p]

private theorem enc_sub (ha : AGSubst s t A) (hi : A.Cols I) :
    EncodePull (stage.sub E ii s I t J A) A := by
  intro L f
  funext p
  rw [encode_apply, pullM_apply, encode_apply, eval_subst E J ha hi, Hom.val_apply,
    factor_def, factor_def, ← Line.pull_comp, sub_comp ha hi p, MarkPoint.coord_sub ha.toRatBlock,
    MarkPoint.scope_sub, MarkPoint.code_sub]


private theorem enc_resize (E : Geo) (t : Bool) (I J : Scope) :
    EncodePull (stage.resize E k t I J) (projW I) := by
  rw [← stage.sub_projW_source (u := ii)]
  exact enc_sub .proj FMat.In.proj.2

private theorem enc_in (L : Line (stage E k t J)) (f : Val (stage E k t J)) :
    MarkVal.In (encode L f) J := by
  rw [← pullM_proj_eq_iff, ← enc_resize E t J J, stage.resize_self]
  rfl

private theorem enc_proj (E : Geo) (J : Scope) (d : ℕ+) :
    EncodePull (stage.proj E k J d) (lev J (d:ℚ)⁻¹) := by
  rw [← stage.sub_lev_inv (u := ii)]
  exact enc_sub (AGSubst.lev.mode le_rfl (by decide)) FMat.In.lev.2

private theorem enc_step (E : Geo) (J : Scope) (d : ℕ+) :
    EncodePull (stage.step E k J d) (lev J d) := by
  rw [← stage.sub_lev (u := ii)]
  exact enc_sub AGSubst.lev_natCast FMat.In.lev.2

/-! ## Unary pullbacks -/

private theorem enc_row (E : Geo) {c : Color} {x : MarkRow}
    (hx : AGRow t c x) (hj : x.support ⊆ J)
    (L : Line (Curve (c.geo E))) (f : Val (Curve (c.geo E))) :
    encode (L.pull (stage.row E ii t J c x)) ((stage.row E ii t J c x).val f) =
      onRow E c x L f := by
  let i : Axis := ⟨c,false,0⟩
  let B := FMat.rowAt i x
  have hb : AGSubst t false B := hx.rowAt rfl rfl
  have hcol : B.Cols J := .rowAt hj
  have eqn : (stage.coord E k false {i} i).comp (stage.sub E ii t J false {i} B) =
      stage.row E ii t J c x := by
    rw [stage.coord_comp_sub hb (Finset.mem_singleton_self i),
      show B.rf i = x from FMat.rf_rowAt ..]
  rw [← eqn, Line.pull_comp]
  exact enc_sub hb hcol _ ((stage.coord E k false {i} i).val f)

private theorem enc_rowZ (E : Geo) {c : Color} {x : MarkRow}
    (hx : AGRow t c x) (hj : x.support ⊆ J) :
    encode ((Curve.θ _).pull (stage.row E ii t J c x))
      ((stage.row E ii t J c x).val (Curve.Z _)) = rowZ E c x := by
  rw [enc_row E hx hj, rowZ_seed]

private theorem enc_rowX (E : Geo) {c : Color} {x : MarkRow}
    (hx : AGRow t c x) (hj : x.support ⊆ J) :
    encode (2 • (Curve.θ _).pull (stage.row E ii t J c x))
      ((stage.row E ii t J c x).val (Curve.X _)) = rowX E c x := by
  rw [← Line.nsmul_pull, enc_row E hx hj, rowX_seed]

private theorem enc_rowY (E : Geo) {c : Color} {x : MarkRow}
    (hx : AGRow t c x) (hj : x.support ⊆ J) :
    encode (3 • (Curve.θ _).pull (stage.row E ii t J c x))
      ((stage.row E ii t J c x).val (Curve.Y _)) = rowY E c x := by
  rw [← Line.nsmul_pull, enc_row E hx hj, rowY_seed]

end


/-! ## Detection -/

section

variable {L M : Line (stage E k t J)} {f g : Val (stage E k t J)}

private theorem enc_nz (p : MarkPoint) :
    encode L f p ≠ 0 ↔ f (p.eval E t J) ≠ 0 := by
  simp [encode_apply]

variable [Curve.CoordAPI] [stage.GeoAPI]

private theorem enc_inj (hf : L.Section f) (hg : L.Section g)
    (eqn : encode L f = encode L g) : f = g := by
  apply stage.section_ext hf hg
  intro x
  obtain ⟨p,hp⟩ := eval_onto (stage.kPoint E k t J x).x rfl
  rw [← hp]
  have h := congrFun eqn p
  rw [encode_apply, encode_apply] at h
  exact (Units.isUnit _).mul_right_inj.mp h

private theorem enc_cover (hf : L.Section f) (hg : M.Section g) :
    NoBase (encode L f) (encode M g) ↔
      ∀ ⦃R : LR⦄ (x : stage E k t J R), IsUnit (f x) ∨ IsUnit (g x) := by
  simp only [NoBase, enc_nz]
  constructor
  · intro h R x
    refine stage.pair_cover_of_kPoints hf hg ?_ ⟨R,x⟩
    intro y
    obtain ⟨p,hp⟩ := eval_onto (stage.kPoint E k t J y).x rfl
    rw [← hp]
    exact h p
  · exact fun h p => (h _).imp IsUnit.ne_zero IsUnit.ne_zero

end

/-! ## Interface -/

public theorem encodeAPI [Curve.CoordAPI] [Curve.TurnAPI] [stage.RegAPI]
    [stage.GeoAPI] [stage.GradeAPI] : EncodeAPI where
  eval_surj := eval_onto
  eval_zero := eval_origin
  eval_sub E {_ _ _} J {_} ha hi := eval_subst E J ha hi
  encode_apply_zero := enc_origin
  encode_in := enc_in
  encode_sub ha hi := enc_sub ha hi
  encode_resize I := enc_resize _ _ I _
  encode_proj d := enc_proj _ _ d
  encode_step d := enc_step _ _ d
  encode_ratio := enc_ratio
  encode_iso := enc_iso
  encode_inj := enc_inj
  noBase_encode := enc_cover
  realized_eq := realized_eq_of_rel
  realized_line := realized_matrix_line
  encode_rowZ E {_ _ _ _} hx hj := enc_rowZ E hx hj
  encode_markZ E t {J i} hi := by
    rw [← stage.row_axis (u := ii)]
    exact enc_rowZ E (t := t) i.agRow (Axis.support_row_subset hi)
  encode_rowX E {_ _ _ _} hx hj := enc_rowX E hx hj
  encode_markX E t {J i} hi := by
    rw [← stage.row_axis (u := ii)]
    exact enc_rowX E (t := t) i.agRow (Axis.support_row_subset hi)
  encode_rowY E {_ _ _ _} hx hj := enc_rowY E hx hj
  encode_markY E t {J i} hi := by
    rw [← stage.row_axis (u := ii)]
    exact enc_rowY E (t := t) i.agRow (Axis.support_row_subset hi)

end OAI.NumberTheory.BSD.AG.MarkConstruction
