module
public import OAI.NumberTheory.BSD.RADCOM.C02.Rays.Sketch
import OAI.NumberTheory.BSD.RADCOM.C02.Rays.Area

/-!
# Algebra of sketches, including the scalar shift model
-/

set_option autoImplicit false
@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Rays
open CT Dusk Fan Witt Filter MeasureTheory Set OAI.NumberTheory.RankCircuits.Momentum
open Tape (PosLat)
open OAI.NumberTheory.HeckeWeil Ent
open scoped RealInnerProductSpace

variable {p : Nat.Primes} {M : Tape.WeightPlan}

section Pieces

variable {G G' : Type} [AddCommGroup G] [AddCommGroup G']
variable (l : Piece p G) (k : Piece p G')

namespace Piece

/-- Product. -/
def prod : Piece p (G × G') :=
  l.comp (AddMonoidHom.fst G G') ++ k.comp (AddMonoidHom.snd G G')

lemma eval_prod (r : ℝ) : (l.prod k).eval r = (l.eval r).prod (k.eval r) := by
  rw [prod, Folio.eval_append, Folio.eval_comp, Folio.eval_comp]
  rfl

lemma raise_comp (f : G' →+ G) (ι : Tilt) :
    raise (l.comp f) ι = (l.raise ι).comp f := by
  simp only [raise, Folio.pull, Folio.comp, List.map_map]; rfl

variable [Density] [RowAPI] [Dusk.DigitAPI] [Finite G] [Finite G']
variable (D : TPM.Deck E) {l k} {C C' : ℝ} (ι : Tilt) (q : Base)

lemma Good.ticket_equiv (h : Good C l) (e : G' ≃+ G) :
    pre e (l.ticket D ι q) =
      ticket (l.comp e.toAddMonoidHom) D ι q := by
  have o : offset (l.comp e.toAddMonoidHom) = l.offset := by
    simp only [offset, ht, Folio.eval_comp, RowAPI.len_comp_equiv]
  rw [ticket, ticket, map_add, pre_cash, pre_ask _ _ _ _ (h.ok _),
    o, raise_comp, ask_comp]
  have a : stamp D.S p (D.frm.site q) id =
      stamp D.S p (D.frm.site q) (e.toAddMonoidHom ∘ id) :=
    stamp_congr _ _ _ fun _ _ => e.injective.eq_iff.symm
  rw [a, add_comm (stamp ..), (free_iff.mpr (stamp_le_ask ..)).eq]
  rfl

lemma Good.ticket_prod (h : Good C l) (j : Good C' k) :
    pre Prod.fst (l.ticket D ι q) + pre Prod.snd (k.ticket D ι q) =
      (l.prod k).ticket D ι q := by
  have o : (l.prod k).offset = l.offset + k.offset := by
    have eq : (l.prod k).ht = fun r => l.ht r + k.ht r := by
      funext r; rw [ht, eval_prod, RowAPI.len_prod]; rfl
    rw [offset, eq, integral_add h.ht_int j.ht_int, offset, offset]
    ring
  have r : (l.prod k).raise ι =
      (l.raise ι).comp (AddMonoidHom.fst G G') ++
      (k.raise ι).comp (AddMonoidHom.snd G G') := by
    rw [← raise_comp, ← raise_comp]
    exact List.map_append
  rw [ticket, ticket, ticket, map_add, map_add, pre_cash, pre_cash, add_add_add_comm, ← map_add,
    o, pre_ask _ _ _ _ (h.ok _), pre_ask _ _ _ _ (j.ok _), r]
  have a : Free (stamp D.S p (D.frm.site q) id)
      (ask D.frm q (id ∘ Prod.fst) (l.raise ι) + ask D.frm q (id ∘ Prod.snd) (k.raise ι)) :=
    free_iff.mpr ((stamp_le_add _ _ _ (fun _ _ => Prod.ext)).trans
      (add_le_add (stamp_le_ask ..) (stamp_le_ask ..)))
  rw [ask_append, ask_comp, ask_comp, add_add_add_comm (stamp ..), token_sq, add_comm (stamp ..)]
  exact congrArg (· + _) a.eq.symm

end Piece
end Pieces

section
variable [Density] [RowAPI] [Witt.DigitAPI] [Dusk.DigitAPI]
variable {D : TPM.Deck E} {G G' : Digit p M}

lemma Sketch.pull {a : G.Pos} {x} (h : Sketch D a x) (e : RIso G'.reg G.reg) :
    Sketch D (Digit.Pos.pull G' e.hom a) (x.act (labelsGate e.gate).symm) := by
  obtain ⟨l,f,C,u,v⟩ := h.has
  refine ⟨h.close.act _, fun n => (l n).comp (e.hom n), f, C, ⟨u.nn,u.loss,?_⟩, ?_⟩
  · filter_upwards [u.fits] with n w
    refine ⟨w.good.comp _, fun hr => ?_⟩
    rw [Folio.eval_comp, DigitAPI.val_pull]
    exact (w.trace hr).comp _
  · filter_upwards [u.fits,v] with n w b ι q
    rw [Vox.bill_act, b]
    exact w.good.ticket_equiv D ι q (e n)

lemma Sketch.product {a : G.Pos} {x} (h : Sketch D a x)
    {b : G'.Pos} {y} (j : Sketch D b y) :
    Sketch D (a.prod b) ((x.tensor y).act (joinGate G.reg G'.reg)) := by
  obtain ⟨l,e,C,u,v⟩ := h.has
  obtain ⟨k,f,C',w,z⟩ := j.has
  refine ⟨(h.close.tensor j.close).act _, fun n => (l n).prod (k n), fun n r => e n r + f n r,
    max C C', ⟨le_max_of_le_left u.nn, u.loss.add w.loss, ?_⟩, ?_⟩
  · filter_upwards [u.fits,w.fits,u.loss.ok,w.loss.ok] with n i j he hf
    refine ⟨?_, fun hr => ?_⟩
    · exact ((i.good.mono (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))).comp _).append
        ((j.good.mono (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))).comp _)
    · rw [Piece.eval_prod, Digit.Pos.prod, DigitAPI.val_sup, DigitAPI.val_pull, DigitAPI.val_pull]
      exact (((i.trace hr).mono (le_add_of_nonneg_right (hf.2 _ hr))).comp _).append
        (((j.trace hr).mono (le_add_of_nonneg_left (he.2 _ hr))).comp _)
  · filter_upwards [u.fits,w.fits,v,z] with n i j v z ι q
    rw [Vox.bill_act, Vox.bill_tensor, v, z]
    exact (pre_id _).trans (i.good.ticket_prod D ι q j.good)

end

/-- Uniform profile corresponding to a second stamp. -/
def rise (p : Nat.Primes) (s : ℝ) : ℝ → ℝ :=
  (dial p).indicator (fun r => s * r)

lemma rise_ctl (p : Nat.Primes) {s} (hs : 0 ≤ s) :
    Control p (s * p.val) (rise p s) where
  meas := (measurable_const.mul measurable_id').indicator measurableSet_Ico
  nonneg _ := indicator_nonneg (fun _ h => mul_nonneg hs (le_of_lt (dial_pos _ h))) _
  le r := by
    by_cases h : r ∈ dial p
    · rw [rise, indicator_of_mem h]
      exact mul_le_mul_of_nonneg_left h.2.le hs
    rw [rise, indicator_of_notMem h]
    positivity
  zero _ h := indicator_of_notMem h _

section
variable {G : Type} [AddCommGroup G]

namespace Piece
abbrev scalar (p : Nat.Primes) (G : Type) [AddCommGroup G] (s : ℝ) : Piece p G :=
  Folio.full p G (rise p s)

variable [RowAPI] [Finite G] (hG : Primary p G)
include hG

lemma offset_scalar {s} (hs : 0 ≤ s) :
    (scalar p G s).offset = recordShift G s := by
  have e : (scalar p G s).ht = fun r => weight p G * rise p s r := by
    funext r
    rw [ht, scalar, Folio.eval_full, RowAPI.len_full hG, max_eq_left ((rise_ctl p hs).nonneg _)]
  rw [offset, e, integral_const_mul, rise, integral_indicator measurableSet_Ico,
    integral_const_mul, dial_integral, mul_left_comm, weight,
    div_mul_cancel₀ _ (OAI.NumberTheory.RankCircuits.W.log_pos p).ne', recordShift, logCard, mul_comm]

lemma ticket_scalar [Density] [AskCopyAPI] [PayAPI] {s} (hs : 0 ≤ s)
    (D : TPM.Deck E) (ι : Tilt) (q : Base) :
    (scalar p G s).ticket D ι q = (Line.record p G s).bill D ι q := by
  have sh := shell p one_pos ι
  rw [Line.bill_record, ticket, offset_scalar hG hs,
    show D.a.site = D.frm.site from rfl,
    askCopy D.frm hG sh, add_sub_cancel_left]
  refine congrArg (· + _) (ask_eq _ _ _
    ((Good.full (rise_ctl p hs)).ok _) (.full (sh.arrow_ok _)) ?_)
  filter_upwards [ae_radius ι 1] with u ne
  rw [raise, scalar, Folio.eval_pull, Folio.eval_full, Folio.eval_full]
  by_cases h : radius ι u ∈ dial p
  · rw [arrow, indicator_of_mem (dial_mem_cone h ne), real_inner_smul_left,
      rise, indicator_of_mem h]
  have t : arrow (cone p 1 ι) (s • r ι) u ≤ 0 := by
    by_cases g : u ∈ cone p 1 ι
    · rw [arrow, indicator_of_mem g, real_inner_smul_left]
      refine mul_nonpos_of_nonneg_of_nonpos hs (le_of_not_gt fun hp => h ?_)
      rw [cone, mem_ofPred, abs_of_pos hp, mul_one] at g
      exact Ioo_subset_Ico_self g
    rw [arrow, indicator_of_notMem g]
  have aux (x) (hx : x ≤ 0) : (Witt.Rows.full p G x).ker = ⊤ := by
    apply Witt.Rows.ker_of_nonpos
    intro _ hz; obtain ⟨_,_,rfl⟩ := List.mem_map.mp hz; exact hx
  rw [rise, indicator_of_notMem h, aux _ le_rfl, aux _ t]

end Piece
end

variable [Density] [Witt.DigitAPI] [RowAPI] [AskCopyAPI] [PayAPI]

lemma sketch_scalar (D : TPM.Deck E) (G : Digit p M) {t} (ht : 0 ≤ t) :
    Sketch D (PosLat.shift (⊥ : G.Pos) t) (Vox.record p (labels G.reg) t) := by
  refine ⟨Vox.close_record _, fun n => Piece.scalar p _ (Tape.n n * t), _, t * p.val,
    ⟨by positivity, mesh_loss p ht, .of_forall fun n => ?_⟩,
    .of_forall fun n ι q => (Piece.ticket_scalar (G.primary n) (by positivity) D ι q).symm⟩
  refine ⟨.full ?_, fun hr => ?_⟩
  · rw [← mul_assoc]
    exact rise_ctl p (by positivity)
  rw [DigitAPI.val_shift _ ht, Digit.Pos.val_bot, Piece.scalar, Folio.eval_full, rise, indicator_of_mem hr]
  exact Trace.full (G.primary n) (DigitAPI.attain_depth ..) (mesh_loss_spec ht _ hr)

variable [Dusk.DigitAPI] [AskCostAPI] {D : TPM.Deck E}

lemma Sketch.echo {G : Digit p M} {a : G.Pos} {x} (h : Sketch D a x) : ∃ v, x.Echo D M N v := by
  have z := sketch_scalar D G (le_refl 0)
  refine ⟨_, h.close, ?_, (h.cross z).like .refl Vox.like_record_zero, ?_⟩
  · rw [← d2_self a]; exact h.cross h
  rw [show PosLat.d2 a (PosLat.shift ⊥ 0) = PosLat.d2 (PosLat.shift ⊥ 0) a by
    rw [PosLat.d2,PosLat.d2,add_comm]]
  exact (z.cross h).like Vox.like_record_zero .refl

lemma good_sketch (h : ∀ (G : Digit p M) (a : G.Pos), ∃ x, Sketch D a x) :
    (sketch D M p).Good D where
  has := h
  echo := Sketch.echo
  cross := Sketch.cross
  d2_self _ := d2_self
  scalar := sketch_scalar D
  product i j := Sketch.product i j
  pull := by intro G H e _ _ i; exact Sketch.pull i e

end OAI.NumberTheory.BSD.RADCOM.Rays
