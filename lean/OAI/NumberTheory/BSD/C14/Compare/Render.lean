module

public import OAI.NumberTheory.BSD.C14.Compare.Probe

import OAI.NumberTheory.BSD.C14.Register.Action
import OAI.NumberTheory.BSD.C14.Register.Laws
import OAI.NumberTheory.BSD.C14.Register.Coherence
import OAI.NumberTheory.BSD.C14.Dual.Tensor
import OAI.NumberTheory.BSD.C14.Dual.Strict
import OAI.NumberTheory.BSD.Cat.Neutral.Semistable
import OAI.NumberTheory.ShaFiniteness.Flags.CutAdd

/-!
# Rendering natural rules in the bank

Well-definedness via frame calculus (iso and inert spectator).
Also gate equivariance, monotonicity, cash action.

For external addition we even get rectangular domination without
complements. For a level U of an external neutral step, we can pass
from that register to the corresponding neutral quotient, so the
rule on the quotient (acting only on shifted original inputs) passes
back into the rule considering the external step. This forces the
rectangle inclusion. With a trace law, one can conclude exact external
addition.
-/

@[expose] public section

noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen


namespace OAI.NumberTheory.BSD.C14.Compare.Rule
open Frames

variable {A : AC} [A.Tensor] {w : Word A} {K : Frames w}

private lemma assoc_send
    {X Y Z : A.G.Obj} {d n m : Sites A}
    (e : K.Generic X d) (r : K.Generic Y n) (s : K.Generic Z m)
    (dn : Disjoint d n) (dm : Disjoint d m) (nm : Disjoint n m)
    (U) :
    (e.tens (r.tens s nm)
        (Finset.disjoint_union_right.mpr ⟨dn, dm⟩)).send U =
      ((e.tens r dn).tens s (Finset.disjoint_union_left.mpr ⟨dm, nm⟩)).send
        ((X.assoc Y Z).hom.dmap U) := by
  rw [e.tens_assoc, Generic.cast_send, Generic.pre_dmap]

variable {κ : Type*} {B N M : A.Bundle} {R : Rule B κ}
  {d n m W : Sites A} {f : κ → K.B.X}

variable (R) in
/-- Evaluate in the canonical spectator frame on a window W. -/
def render (e : K.Generic B.fiber d) (dis : Disjoint d W) (f : κ → K.B.X) : K.B.X :=
  (e.tens (K.frame W).toGeneric dis).lift (R _ ((K.frame W).inputs f))

namespace Law

variable (h : R.Law) (e : K.Generic B.fiber d)
include h

private theorem same (r : K.Frame N n) (dn : Disjoint d n)
    (hf : ∀ k, K.B.Step n (f k)) :
    R.render e dn f =
      (e.tens r.toGeneric dn).lift (R N (r.inputs f)) := by
  let s := K.frame n
  apply cut_ext
  intro t
  rw [render, Generic.cut_lift, Generic.cut_lift]
  have i :
      (((Iso.refl B.fiber).tens (r.toGeneric.iso s.toGeneric)).hom).dmap
        (cut (R _ (s.inputs f)) t) = cut (R N (r.inputs f)) t :=
    (h.probe t).inputs_iso r hf s
  rw [← i]
  have j := e.tens_pre_right s.toGeneric (r.toGeneric.iso s.toGeneric) dn
  rw [Generic.pre_iso] at j
  rw [j, Generic.pre_dmap]

private theorem larger (r : K.Frame N n) (s : K.Frame M m)
    (nm : Disjoint n m) (dis : Disjoint d (n ∪ m)) (hf : ∀ k, K.B.Step n (f k)) :
    R.render e dis f =
      (e.tens r.toGeneric (dis.mono_right Finset.subset_union_left)).lift (R N (r.inputs f)) := by
  obtain ⟨dn, dm⟩ := Finset.disjoint_union_right.mp dis
  rw [h.same e (r.tens s nm) dis fun k => (hf k).mono Finset.subset_union_left]
  apply cut_ext
  intro t
  have i :
      (B.fiber.assoc N.fiber M.fiber).hom.dmap (cut (R _ ((r.tens s nm).inputs f)) t) =
        cut (R N (r.inputs f)) t ⊗ᵈ ⊤ :=
    (h.probe t).inputs_tens r hf s nm
  rw [Generic.cut_lift, Generic.cut_lift, Frame.toGeneric_tens, assoc_send _ _ _ dn dm nm,
    i, Generic.tens_send_left]

variable (dis : Disjoint d W)

theorem render_eq (r : K.Frame N n) (hn : n ⊆ W)
    (hf : ∀ k, K.B.Step n (f k)) :
    R.render e dis f = (e.tens r.toGeneric (dis.mono_right hn)).lift (R N (r.inputs f)) := by
  obtain ⟨m, nm, eq⟩ : ∃ m, Disjoint n m ∧ n ∪ m = W :=
    ⟨_, Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hn⟩
  subst W
  exact h.larger e r (K.frame m) nm dis hf

theorem on (hn : n ⊆ W) (hf : ∀ k, K.B.Step n (f k)) :
    K.B.On (d ∪ n) (R.render e dis f) := by
  rw [h.render_eq e dis (K.frame n) hn hf]
  exact Generic.lift_on _ _

theorem mono {g : κ → K.B.X} (hf : ∀ k, K.B.Step W (f k))
    (hg : ∀ k, K.B.Step W (g k)) (hl : ∀ k, f k ≤ g k) :
    R.render e dis f ≤ R.render e dis g := by
  let r := K.frame W
  refine (e.tens r.toGeneric dis).lift_mono (le_iff_cut.mpr fun t => ?_)
  refine (h.probe t).mono (r.inputs_fit hf) (r.inputs_fit hg) fun k => ?_
  rw [← r.lift_le_lift, r.lift_inputs hf, r.lift_inputs hg]
  exact hl k

theorem cash (hf : ∀ k, K.B.Step W (f k)) (c : ℝ) :
    R.render e dis (fun k => Shift.shift (f k) c) = Shift.shift (R.render e dis f) c := by
  rw [render, render, Frame.inputs_shift _ hf, h.shift ((K.frame W).inputs_fit hf),
    Generic.lift_shift]

theorem act {g : Gate} {s : Finset ℕ}
    (hf : ∀ k, K.B.Step W (f k)) (hg : g.On s) (hs : bits s ⊆ W) :
    R.render e dis (fun k => K.B.act g (f k)) = K.B.act g (R.render e dis f) := by
  let r := K.frame W
  have host : Hosted W g := .of_on hg hs
  let i := r.op g host
  let j := (Iso.refl B.fiber).tens i.fiber
  let f' := fun k => K.B.act g (f k)
  have hf' (k) : K.B.Step W (f' k) := (hf k).act hg hs
  have hi : r.Handles g i.fiber := r.handles_op host
  have hj : (e.tens r.toGeneric dis).Handles g j := e.handles_op_right _ _ host
  apply cut_ext
  intro t
  have hp :
      j.hom.dmap (cut (R _ (r.inputs f')) t) = cut (R _ (r.inputs f)) t := by
    refine (h.probe t).iso (r.inputs_fit hf) (r.inputs_fit hf') i fun k u => ?_
    have hi' : cut (r.inputs f' k) u = i.fiber.hom.dcomap (cut (r.inputs f k) u) := by
      apply r.send_injective
      rw [hi.send, r.send_inputs hf', r.send_inputs hf, ← Bank.cut_act]
    rw [hi', i.fiber.dmap_dcomap]
  rw [render, render, Bank.cut_act, Generic.cut_lift, Generic.cut_lift, ← hj.send,
      ← hp, j.dcomap_dmap]

end Law

/-! ### External rectangle test -/

/-- A fresh frame, and integral arrow, for a nonempty neutral cut. -/
private lemma fresh (K : Frames w) {U : M.DCut}
    (hU : M.DClear U) (hu : U ≠ ⊥) (n : Sites A) :
    ∃ (D : A.Bundle) (p : Sites A), Nonempty (K.Frame D p) ∧ Disjoint n p ∧
      ∃ j : M ⟶ᵦ D, Function.Surjective j.fiber ∧ j.fiber.dmap ⊤ = U := by
  let D := M.quot _ hU.dgood
  have hD : 0 < D.rank := by
    rw [hU.dgood.rank_quot]
    exact lt_of_le_of_ne' (len_nonneg U) (len_eq_zero.not.mpr hu)
  let z : Register A := ⟨D, hU.clear.quot, hD⟩
  obtain ⟨i, hi⟩ := (n.image Addr.index).exists_notMem
  refine ⟨D, {.slot z i}, ⟨K.slot z i⟩, ?_, M.proj _ hU.dgood,
    (OrderDual.ofDual U).proj_surjective, ?_⟩
  · exact Finset.disjoint_singleton_right.mpr fun h => hi (Finset.mem_image_of_mem _ h)
  · rw [Hom.dmap_top]
    exact (OrderDual.ofDual U).drange_proj

/-- A rectangular inclusion passes to the output at a level. -/
private lemma rectangle {q : Probe B κ} (h : q.Law) (r : K.Frame N n)
    (hf : ∀ k, K.B.Step n (f k))
    {U : M.DCut} (hU : M.DClear U)
    {y} (hy : Fit (N ⊗ᵦ M) y)
    (rect : ∀ k t, cut (r.inputs f k) t ⊗ᵈ U ≤ cut (y k) t) :
    q N (r.inputs f) ⊗ᵈ U ≤ (B.fiber.assoc N.fiber M.fiber).hom.dmap (q _ y) := by
  by_cases hu : U = ⊥
  · rw [hu, DCut.tens_bot]
    exact bot_le
  obtain ⟨D, p, ⟨s⟩, d, j, surj, im⟩ := fresh K hU hu n
  have hx := (r.tens s d).inputs_fit (fun k => (hf k).mono Finset.subset_union_left)
  have pass :
      (B.fiber.id ⊗ₕ N.fiber.id ⊗ₕ j.fiber).dmap (q _ ((r.tens s d).inputs f)) ≤ q _ y := by
    refine h.pass hy hx (N.id.tens j) fun k t => ?_
    change (N.fiber.id ⊗ₕ j.fiber).dmap _ ≤ _
    rw [r.inputs_tens hf, Hom.dmap_tens_epi (fun x => ⟨x, rfl⟩) surj, Hom.id_dmap, im]
    exact rect k t
  refine le_trans ?_ (Hom.dmap_mono _ pass)
  rw [← Hom.comp_dmap, ← assoc_nat, Hom.comp_dmap, h.inputs_tens r hf,
    id_tens_id, Hom.dmap_tens_epi (fun x => ⟨x, rfl⟩) surj, Hom.id_dmap, im]

variable (h : R.Law) (e : K.Generic B.fiber d) (dis : Disjoint d W)
include h

theorem Law.rect (hn : n ⊆ W) (hm : m ⊆ W) (nm : Disjoint n m)
    (hf : ∀ k, K.B.Step n (f k))
    {z} (hz : K.B.Here m z) (h0 : z ∈ K.B.neutral)
    {g} (hg : ∀ k, K.B.Step (n ∪ m) (g k))
    (rect : ∀ k t, cut (f k) t ⊓ z ≤ cut (g k) t) (u : ℝ) :
    cut (R.render e dis f) u ⊓ z ≤ cut (R.render e dis g) u := by
  let r := K.frame n
  let s := K.frame m
  obtain ⟨U, rfl⟩ := s.exists_send hz
  have hU := (s.send_neutral U).mp h0
  have dn := dis.mono_right hn
  have dm := dis.mono_right hm
  rw [h.render_eq e dis r hn hf,
    h.render_eq e dis (r.tens s nm) (Finset.union_subset hn hm) hg,
    Generic.cut_lift, Generic.cut_lift,
    ← Generic.tens_send _ _ (Finset.disjoint_union_left.mpr ⟨dm, nm⟩),
    Frame.toGeneric_tens,
    assoc_send e _ _ dn dm nm, Generic.send_le_send]
  refine rectangle (h.probe u) r hf hU ((r.tens s nm).inputs_fit hg) fun k t => ?_
  rw [← (r.tens s nm).send_le_send, r.tens_send, r.send_inputs hf,
    (r.tens s nm).send_inputs hg]
  exact rect k t

/-- External addition, inequality. -/
theorem Law.add_le (hn : n ⊆ W) (hm : m ⊆ W) (nm : Disjoint n m)
    (hf : ∀ k, K.B.Step n (f k)) {b} (hb : K.B.Step m b) :
    cadd (R.render e dis f) b ≤ R.render e dis (fun k => cadd (f k) b) := by
  rw [le_iff_cut]
  intro u
  rw [cut_cadd]
  refine le_cut_of_forall_lt fun s hs => iInf₂_le_of_le s hs (iSup_le fun a => ?_)
  have hfW k := (hf k).mono hn
  have sh := h.cash e dis hfW (s-a)
  apply_fun (fun x => cut x s) at sh
  rw [cut_shift, sub_sub_cancel] at sh
  rw [← sh]
  refine h.rect e dis hn hm nm (fun k => (hf k).shift _) (hb.supp _) (hb.neutral _)
    (fun k => ((hf k).mono Finset.subset_union_left).cadd (hb.mono Finset.subset_union_right))
    (fun k t => ?_) s
  rw [cut_shift]
  simpa only [sub_add_cancel] using inf_le_cut_cadd (f k) b (t - (s - a)) (s - a)

end OAI.NumberTheory.BSD.C14.Compare.Rule
