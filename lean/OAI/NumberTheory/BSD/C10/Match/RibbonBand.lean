module
public import OAI.NumberTheory.BSD.C10.Match.BandOps
public import OAI.NumberTheory.BSD.C10.Match.Ribbons
public import OAI.NumberTheory.BSD.C10.Reactor.CubeAPI

/-!
# Bands at ribbon intervals

For a good profile, concentration on a pair interval implies
concentration for every ribbon. This reasoning is purely at
Z=0 in the variation parameters. It is crucial here we get the
right mean at **all** probes; no rank multiplicativity in variations
coupling different pairs is asserted.
-/

public noncomputable section
namespace OAI.NumberTheory.BSD.C10

open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj

namespace Span
variable {C : Stage} [C.Tensor] [C.TensorFlat] [C.TensorVol]
    {X Y Z : C.Obj} {ι κ : Type*}

theorem tens_clip [C.Strict] (a b : X.Cut) (c d : Y.Cut) :
    (clip a b).tens (clip c d) = clip (a.cross c) (b ⊗ₛ d) := by
  apply Span.ext
  · simp only [tens_lo, clip_lo, clip_hi, Cut.tens_inf_cross]
  · exact tens_hi _ _

variable [C.Full]

theorem tens_box (s : ι → Span X) (t : κ → Span Y) :
    (box s).tens (box t) =
      box (Sum.elim (fun i => (s i).cyl (.left X Y))
        (fun j => (t j).cyl (.right X Y))) := by
  rw [box_clip, box_clip, box_clip, tens_clip, Cut.tens_eq_inf, Cut.cross,
    ← Slot.left_cut, ← Slot.right_cut, ← Slot.left_cut, ← Slot.right_cut,
    Slot.cut_iSup, Slot.cut_iSup, Slot.cut_iInf, Slot.cut_iInf,
    iSup_sum, iInf_sum]
  rfl

end Span

variable {L M : Stage} [L.Tensor] [M.Tensor] [M.Full] [M.TensorVol]
    (c : Carrier L M) (op : c.Ops) {D E F : L.Obj}
    {P Q I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (pair : Span (c.cube (.of Bool) D))

include op

namespace Ribbon

theorem atom_interval [Slot.Core L] : (atom D).interval c pair = pair := by
  rw [interval, Span.box_one, slot, atom_sites,
    show (atom D).atPair default = Slot.id D from rfl, op.slot_id, Span.cyl_id]

variable [M.TensorFlat]

theorem Sends.interval {d : Ribbon D E P I} {d' : Ribbon D F Q J} {f e p}
    (h : d.Sends d' f e p) :
    (d.interval c pair).cyl (c.slot (.of I) (.of J) e.toEmbedding p) = d'.interval c pair := by
  rw [Ribbon.interval, Span.cyl_box]
  refine Span.box_congr f fun i => ?_
  rw [← Span.cyl_comp, slot, op.slot_comp, h.sites, h.atPair]
  rfl

theorem append_interval [Slot.Core L] (d : Ribbon D E P I) (d' : Ribbon D F Q J) :
    (d.append d').interval c pair =
      ((d.interval c pair).tens (d'.interval c pair)).map
        (c.block (.of I) (.of J) E F).hom := by
  unfold interval
  rw [Span.tens_box, ← Span.cyl_iso, Span.cyl_box]
  refine congrArg Span.box (funext ?_)
  rintro (i | i)
  · rw [Sum.elim_inl, ← Span.cyl_comp, ← Span.cyl_comp,
      ← op.slot_block_left, slot, slot, op.slot_comp]
    rfl
  · rw [Sum.elim_inr, ← Span.cyl_comp, ← Span.cyl_comp,
      ← op.slot_block_right, slot, slot, op.slot_comp]
    rfl

end Ribbon

variable {c} [L.Full] [L.TensorVol] [Slot.Core L] [M.TensorFlat] [c.Good]

namespace Carrier.Profile.Band

variable {π : c.Profile}
    (g : π.Good)

include g

omit [L.TensorVol] in
theorem slot {ix jx : Idx} [Nonempty ix] [Nonempty jx]
    {s : Span (c.cube ix E)} {q : QHerm ix} {w ε : ℝ}
    (h : π.Band ix s w q ε)
    (e : ix ≃ jx) (p : Slot E F) {r : QHerm jx}
    (hr : ∀ y, r.eval y = q.eval (y.submatrix e id)) :
    π.Band jx (E := F) (s.cyl (c.slot ix jx e.toEmbedding p)) (w * p.aux.vol) r ε := by
  have key :
      c.slot ix jx e.toEmbedding p =
        (c.slot ix jx e.toEmbedding (.iso p.fac)).comp
          (c.slot ix ix (.refl _) (.left E p.aux)) := by
    rw [op.slot_comp, Slot.iso_comp_left, Slot.of_fac]
    rfl
  rw [key, Span.cyl_comp, op.slot_braid, op.slot_boost, Span.cyl_comp,
    Span.cyl_iso, Span.cyl_iso]
  exact (h.boost g p.aux).braid g _ _ hr

variable {pair}
    {tiny ε : ℝ} {q : QHerm Bool}
    (h : π.Band (.of Bool) pair tiny q ε)
    (hD : D.vol = 1)
    [Fintype P] [DecidableEq P] [Nonempty I]

include h hD

theorem ribbon (d : Ribbon D E P I) :
    π.Band (.of I) (d.interval c pair)
      (tiny ^ Fintype.card P * E.vol) (d.mu q) ε := by
  refine d.build (fun {P I} _ _ _ _ _ {E} d => π.Band (.of I) (d.interval c pair)
    (tiny ^ Fintype.card P * E.vol) (d.mu q) ε) ?_ ?_ ?_
  · rw [Ribbon.atom_interval c op, hD, mul_one, Ribbon.atom_mu,
      Fintype.card_unit, pow_one]
    exact h
  · intros P Q I J _ _ _ _ _ _ _ _ _ _ E F d d' hd hd'
    rw [Ribbon.append_interval c op, Fintype.card_sum, pow_add, TensorVol.vol_tens,
      mul_mul_mul_comm]
    exact hd.block g hd' (d.append_mu d' q)
  · intros P Q I J _ _ _ _ _ _ _ _ _ _ E F d d' f e p hd hs
    rw [← hs.interval c op, p.vol, ← Fintype.card_congr f, ← mul_assoc]
    exact slot (ix := .of I) (jx := .of J) op g hd e p (hs.mu q)

theorem layout {R : Type} [Fintype R] (d : Layout D E R P I) :
    d.Bands π pair tiny q ε :=
  fun r => h.ribbon op g hD (d.ribbon r)

end Carrier.Profile.Band
end OAI.NumberTheory.BSD.C10
