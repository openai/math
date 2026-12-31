module

public import OAI.NumberTheory.Langlands.FormComplete
public import OAI.NumberTheory.Langlands.FundamentalCurve.AtlasAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.RenewalFixedAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.Chime.Realized
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval.Canonical
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval.Chip
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval.GenShort
public import OAI.NumberTheory.Langlands.BlochKato.TP.Mix
public import OAI.NumberTheory.Langlands.Base.StageCat
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval.Trip
public import OAI.NumberTheory.Langlands.BlochKato.TP.TapeDeck
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GenForm
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Map
import OAI.NumberTheory.Langlands.ED.Family

/-!
# The master stage and its generic action
-/

@[expose] public section

noncomputable section

/-!
## Glow: Lie stage of the evaluation construction
-/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval

open ED ArithmeticIntersections FundamentalCurve
open scoped Ac
variable [Division] {B : Base} [B.Valid] {T : Tower B} [T.Valid]
  {d : Type} [Fintype d] {q : LieQuotient T.K} {w : ℝ} {χ : Chime T.K d}

/-- Bundle up base tape, parade, realization of the markers at this Lie level,
and starting width. -/
structure Glow (q : LieQuotient T.K) (χ : Chime T.K d) (w : ℝ) where
  t : Tape B.P (1/50)
  l : t.Label q.G
  D : Parade B.P (1/50) q.G d
  v : (d → ℂ) →ₗ[ℂ] (T.motion q).height B.heightScalar true
  trip : Trip l (T.motion q) B.heightScalar D w
  real : D.Realizes l (T.motion q) B.heightScalar v
  uses : t.uses = Set.univ
  lesser : χ.Lesser q
  impl : (χ.push q).Implements ((T.motion q).heightRep B.heightScalar true) v

namespace Glow

variable (g : Glow q χ w)

abbrev Step := Ticket g.D w

/-- Deck at step i: tape of effective width `w + score i`. -/
@[instance_reducible] def deck (i : g.Step) : Deck q where
  L := 1/50
  tape := i.pennant.tape
  label := i.label
  w := i.width
  valid := (Tower.Level.isTape_lie _).mpr ⟨(g.trip.setup i).full,
    T.motion q, Tower.Valid.level q, T.proj_motion q, (g.trip.setup i).toPhase⟩
  mult := (g.trip.setup i).mult
  uses := (g.trip.obj i.val).uses.trans g.uses

abbrev root : g.Step := g.trip.start
abbrev master := g.deck g.root

lemma deck_pos (i : g.Step) : 0 < (g.deck i).w := i.pos

lemma width : g.master.w = w := g.trip.base

include g in
omit [T.Valid] in
lemma pos : 0 < w := g.trip.pos

end Glow
end OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval

/-!
## Ignition: Choosing a Glow
-/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval

open ED ArithmeticIntersections FundamentalCurve
open scoped Ac
variable [Division] {B : Base} [B.Valid] {T : Tower B} [T.Valid]
  {d : Type} [Fintype d] {q : LieQuotient T.K} {w : ℝ} {χ : Chime T.K d}

theorem glow [FixedAPI] [BaseFormCompleteAPI] [HaveAtlas] (hw : 0 < w) (hl : χ.Lesser q)
    (h : ∃ v, (χ.push q).Implements ((T.motion q).heightRep B.heightScalar true) v) :
    Nonempty (Glow q χ w) := by
  obtain ⟨A, _, _⟩ := HaveAtlas.valid T
  let l : A.tape.Label q.G := A.proj (.lie q)
  have hr : l.RunSetup (T.motion q) :=
    ⟨⟨A.phase q,A.full,A.mult⟩, inferInstance, inferInstance, B.formComplete⟩
  have hs : B.heightScalar.Valid := by
    change Scalar.Valid (R := B.R) B.integralUnit
    refine ⟨map_add _, fun x y => ?_, map_one _⟩
    rw [mul_comm x y,map_mul]
    rfl
  obtain ⟨v,hv⟩ := h
  obtain ⟨D,hD⟩ := (FixedAPI.claims B.exists_ec hr hs).parade v
  exact ⟨_,_,_,_,⟨hD.toValid,hr,hs,hw⟩,hD,A.uses,hl,hv⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval

/-!
## GlowWidth: Width bookkeeping
-/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval

open ED ArithmeticIntersections FundamentalCurve
open scoped Ac
variable [Division] {B : Base} [B.Valid] {T : Tower B} [T.Valid]
  {d : Type} [Fintype d] {q : LieQuotient T.K} {w : ℝ} {χ : Chime T.K d}

namespace Glow
variable (g : Glow q χ w)

omit [T.Valid] in
lemma shift_sq (v : Vect d) : g.D.shift (Width.sq v) = χ.weight v := by
  rw [g.real.shift_eq, score_sq,g.impl.wt_v,g.lesser.push_wt]
  rfl

include g in
omit [T.Valid] in
lemma weight_nonneg (v : Vect d) : 0 ≤ χ.weight v := by
  rw [← g.shift_sq,g.real.shift_eq,score_sq]
  exact sq_nonneg _

include g in
omit [T.Valid] in
lemma cost_nonneg (l : Lens (Vect d)) : 0 ≤ l.cost χ.weight :=
  mul_nonneg (by unfold Lens.width; split <;> norm_num) (g.weight_nonneg _)

omit [T.Valid] in
lemma shift_quad (v : Vect d) : g.D.shift (quad v) = 4 * χ.weight v := by
  rw [quad,g.trip.score.smul, g.shift_sq, Rat.smul_def]
  norm_num

omit [T.Valid] in
lemma shift_band (l : Lens (Vect d)) : g.D.shift (band l) = l.cost χ.weight := by
  rw [band,g.trip.score.smul, g.shift_sq, Rat.smul_def,Lens.cost]

lemma deck_change {i j : g.Step} {X : Width d} (h : j.val - i.val = X) :
    (g.deck j).w = (g.deck i).w + g.D.shift X := by
  change w + g.D.shift _ = w + g.D.shift _ + _
  rw [← h,g.trip.score.sub]; ring

lemma behind (i : g.Step) {X : Width d} (h : g.D.shift X < (g.deck i).w) :
    ∃ j : g.Step, i.val - j.val = X := by
  refine ⟨⟨i.val - X, ?_⟩, sub_sub_cancel _ _⟩
  change _ < w + g.D.shift _ at h
  change 0 < w + g.D.shift _
  rw [g.trip.score.sub,← add_sub_assoc]
  exact sub_pos.mpr h

lemma ahead (i : g.Step) {X : Width d} (h : 0 ≤ g.D.shift X) :
    ∃ j : g.Step, j.val - i.val = X := by
  obtain ⟨j,hj⟩ := g.behind i (X := -X) (by
    rw [g.trip.score.neg]
    exact (neg_nonpos.mpr h).trans_lt (g.deck_pos i))
  exact ⟨j,by rw [← neg_sub,hj,neg_neg]⟩

end Glow
end OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval

/-!
## BaseRay: Ray action in the generic fiber
-/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval

open ArithmeticGeometry.Langlands

open ED ArithmeticIntersections
open scoped Ac
variable {B : Base} [B.Valid]

/-- Local access to K0-Script scalars on the generic fibre. -/
@[instance_reducible] def scriptScalar (B : Base) [B.Valid] : Script.Scalar B.R.G :=
  B.stageCat.scalar

attribute [local instance] scriptScalar

lemma tensorScalar (B : Base) [B.Valid] : Script.TensorScalar B.R.G :=
  B.stageCat.ts

open Script.Scalar

lemma generic_smul (X : B.R.B) (a : K0) :
    B.R.gen.map ((Scalar.target B.scalar).scalar a X) = op _ a := by
  change (arre X).map _ (tScalar _ _) = tScalar (B.R.ηT.mapUnit (B.scalar a)) _
  rw [Arith.Bundle.map_eq_iff]
  erw [B.R.ηT.map_tScalar,tScalar_nat]

variable [Division] [TorsionData] [TorsionLaws] [Division.Laws] {d : Type} [Fintype d]
  {D : Set (Width d)} {A : Diagram d B.R.B}

lemma beam_scalar (ha : IsPencil (Scalar.target B.scalar) D A) (s : D) (c : K0) :
    ((beam ha).post B.R.gen).go s s (c • 1) = op _ c := by
  rw [Ray.post_go,beam,play_smul,Ray.one,Mor.seq_aid]
  exact generic_smul _ _

end OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval

/-!
## GlowRay: Generic action
-/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval

open ED ArithmeticIntersections FundamentalCurve
open scoped Ac
variable [Division] {B : Base} [B.Valid] {T : Tower B} [T.Valid]
  {d : Type} [Fintype d] {q : LieQuotient T.K} {w : ℝ} {χ : Chime T.K d}

namespace Glow
variable (g : Glow q χ w)

attribute [local instance] scriptScalar tensorScalar
variable [TorsionData] [TorsionLaws] [Division.Laws] [PencilExtension.{0}]

def ray : Ray (Subtype.val : g.Step → _) (fun i => (g.deck i).space) :=
  g.trip.ray

omit [Division.Laws] in
lemma radiant : g.ray.Radiant :=
  beam_radiant _ g.trip.scalar.effective g.trip.upper (gen_short _)

open ArithmeticGeometry.Langlands.Script.Scalar

omit [PencilExtension] in
lemma scalar (i : g.Step) (c : K0) :
    g.ray.go i i (c • 1) = op _ c :=
  beam_scalar _ _ _

end Glow
end OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval

/-!
## GlowPair: Paired action
-/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval

open ED ArithmeticIntersections FundamentalCurve
open scoped Ac
variable [Division] {B : Base} [B.Valid] {T : Tower B} [T.Valid]
  {d : Type} [Fintype d] {q : LieQuotient T.K} {w : ℝ} {χ : Chime T.K d}

namespace Glow
variable (g : Glow q χ w)

variable [TorsionData] [TorsionLaws] [Division.Laws] [PencilExtension.{0}]

omit [T.Valid] in
lemma exists_pair : ∃ c, Paired g.trip.penRay g.trip.penRay c :=
  ⟨_, duo_paired
    (isBox_tensor g.trip.scalar.effective B.heightScalar.preservesTensor g.trip.pen g.trip.pen)
    _ _⟩

def duet := g.exists_pair.choose

omit [T.Valid] in
lemma duet_ok : Paired g.trip.penRay g.trip.penRay g.duet :=
  g.exists_pair.choose_spec

abbrev square : g.Step × g.Step → B.R.G :=
  fun p => (g.deck p.1).space ⊗ₒ (g.deck p.2).space

def pair : Ray (blocks Subtype.val Subtype.val) g.square :=
  g.duet.post B.R.gen

lemma paired : Paired g.ray g.ray g.pair := by
  intro p q f k hf hk
  change B.R.gen.map _ = _
  rw [g.duet_ok _ _ hf hk, B.R.gen_map_tMap]
  rfl

end Glow
end OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval
