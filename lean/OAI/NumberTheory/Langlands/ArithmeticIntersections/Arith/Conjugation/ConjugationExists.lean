module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ConjugationOps
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Lift
import OAI.NumberTheory.Langlands.OpExact
import OAI.NumberTheory.Langlands.EquivExact
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormBip
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.ReversalDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReversalForm
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormTransport
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.SegmentBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SpecVisible
import OAI.NumberTheory.Langlands.AbelOp

/-!
# Conjugating a map, by lifting its action on forms
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Conjugation

open scoped Ac

variable {R : Arith} {S R' S' T T' : Arith}

variable (r : Reversal R R') (s : Reversal S S') (m : Map R S)

/-- Generic conjugate functor. -/
@[instance_reducible]
private def gen : TFun R'.G S'.G :=
  r.symm.genericT.op.seq (m.gT.op.seq s.genericT)

private theorem exact_gen : (gen r s m).toAF.Exact :=
  r.symm.anti.toOp.exact.seq ((m.g.exact_op.mpr m.exactG).seq s.anti.fromOp.exact)

private theorem rank_gen (X : R'.G) :
    S'.rank (gen r s m X) = R'.rank X :=
  (s.rank _).trans ((m.rank_eq _).trans (r.symm.rank _))

private theorem sub_gen {X : R'.G} (U : Sb X) :
    (gen r s m).sub U = s.cut (m.g.sub (r.symm.cut U)) := by
  rw [← U.range_incl, r.symm.cut_range, m.exactG.sub_ker, s.cut_ker,
    (exact_gen r s m).sub_range]
  rfl

private def send {X : R'.G} (L : Form X) : Form (s.g (m.g (r.symm.g X))) :=
  s.form (m.form (r.symm.form L))

private theorem integral {X Y : R'.G} {L : Form X} {M : Form Y}
    {f : Mor X Y} (h : L.Integral M f) :
    (send r s m L).Integral (send r s m M) ((gen r s m).map f) :=
  (s.integral_form ..).mpr (m.integral_form_map _ _ ((r.symm.integral_form ..).mpr h))

private def pair : Pairing R' S' (gen r s m).toAF := fun _ L M => M = send r s m L

private theorem additive : (pair r s m).Additive := by
  rintro X Y L _ M _ rfl rfl
  unfold pair
  erw [Form.reframe_eq_iff, Form.integral_from_bip_iff, Form.integral_to_bip_iff]
  simp only [IsoA.symm_hom, IsoA.symm_inv,
    AF.bipIso_inl_inv, AF.bipIso_inr_inv, AF.bipIso_hom_fst, AF.bipIso_hom_snd]
  exact ⟨⟨integral r s m (L.integral_inl M), integral r s m (L.integral_inr M)⟩,
    integral r s m (L.integral_fst M), integral r s m (L.integral_snd M)⟩

private theorem spans : (pair r s m).Spans :=
  fun {_} L => ⟨_, L, ⟨_, rfl⟩, .refl L⟩

private theorem monoidal : (pair r s m).Monoidal (gen r s m).monoidal where
  unit := by
    unfold pair send
    rw [r.symm.form_unit, m.form_reframe, m.form_unit, s.form_reframe,
      s.form_reframe, s.form_unit, ← Form.reframe_trans _ s.unit, ← Form.reframe_trans]
    rfl
  tensor := by
    rintro X Y L _ M _ rfl rfl
    unfold pair send
    rw [r.symm.form_tensor, m.form_reframe, m.form_tensor, s.form_reframe,
      s.form_reframe, s.form_tensor, ← Form.reframe_trans _ (s.mul _ _), ← Form.reframe_trans]
    rfl

private theorem d_sub (A : R.Bundle) {X : A.Cut} (hx : A.Rational X) :
    (m.bundle A).d (m.g.sub X) = A.d X := by
  rw [← m.subCmp_refl, m.dilates.d_subCmp _ _ _ hx, EReal.coe_one, one_mul]

private theorem sameDegree : (pair r s m).SameDegree := by
  rintro X L _ rfl
  induction L using Form.induction with
  | _ A =>
    intro U hU
    rw [Bundle.d_form, Bundle.d_ne_bot] at hU
    rw [sub_gen]
    change (send r s m A.form).d (s.cut (m.g.sub (r.symm.cut U))) = A.form.d U
    rw [send, r.symm.form_form, m.form_bundle, s.form_form, Bundle.d_form, Bundle.d_form,
      s.d_cut, d_sub _ _ ((r.symm.rational_cut A U).mpr hU), r.symm.d_cut,
      show (m.bundle (r.symm.bundle A)).deg = _ from (m.deg_eq _).trans (r.symm.deg_bundle A),
      EReal.coe_neg]
    change A.d U - (A.deg : EReal) + - -(A.deg : EReal) = _
    rw [neg_neg, EReal.sub_add_cancel]

private def cmp : TI (m.gT.op.seq s.genericT) (r.genericT.seq (gen r s m)) :=
  ((oppositeTI r.bounceTI).symm.post (m.gT.op.seq s.genericT)).copyEnds
    (TFun.id_seq (m.gT.op.seq s.genericT))
    (TFun.seq_assoc r.genericT r.symm.genericT.op (m.gT.op.seq s.genericT))

private theorem send_reversed (A : R.Bundle) :
    (s.bundle (m.bundle A)).form.reframe ((cmp r s m).app A.gen.op) =
      send r s m (r.bundle A).form := by
  change (s.bundle (m.bundle A)).form.reframe (s.g.iso (m.g.iso (r.bounce A.gen))).symm =
      send r s m (r.bundle A).form
  rw [send, ← r.form_form, r.symm_form_form, m.form_reframe, s.form_reframe,
    m.form_bundle, s.form_form]

/-- A map can be conjugated by a pair of reversals. -/
theorem conjugate [LiftAPI] :
    ∃ n : Map R' S', Nonempty (Conjugation r s m.toTMap n.toTMap) := by
  obtain ⟨n,hn⟩ := LiftAPI.map _ _
    (exact_gen r s m) (rank_gen r s m) (additive r s m) (sameDegree r s m)
    (spans r s m) (monoidal r s m)
  refine ⟨n.map, ⟨ofTI (cmp r s m) ?_⟩⟩
  intro A
  erw [Bundle.fits_iff_form, ← n.map.form_bundle]
  exact (send_reversed r s m A).trans (hn rfl).symm

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Conjugation
