module
public import OAI.NumberTheory.BSD.C10.Twins.Device.Board
public import OAI.NumberTheory.BSD.C10.Twins.Device.Mid.Spec
public import OAI.NumberTheory.BSD.C10.Twins.Device.ReachOuter
public import OAI.NumberTheory.BSD.C10.Twins.Device.MaskMap
public import OAI.NumberTheory.BSD.C12.Diag.Spec
import OAI.NumberTheory.BSD.C12.Diag.NeutralOps
import OAI.NumberTheory.BSD.C10.Twins.Device.ReachLocate
import OAI.NumberTheory.BSD.Cat.LinkCoherence

/-!
# Pulling back a ledger to a board

Image independence of readings; certificates up to good isomorphism.
In particular, although our neutral credit uses a particular realization
of the coefficient, we won't need that realization itself to come from the
old-stage index.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C10
open ShaFiniteness Stage Obj HeckeWeil.AR Filter Deck.Screen
open scoped Topology

variable {G : PhaseGroup} {A D : Deck G} {I : Type}

namespace Reach
variable {p : A.Plot D} {a a' : I → A.A.N.Obj}
variable (R : Reach p a) (S : Reach p a')
variable (K : Mask A a) (K' : Mask A a')

def up : Mask p.B R.b := K.map p.e R.e

theorem up_tens :
    (R.tens S).up (K.tens K') = (R.up K).tens (S.up K') :=
  Mask.ext fun i j => (K i j).map_tens ..

theorem up_copies (κ : Type) [Finite κ] :
    (R.copies κ).up (K.copies κ) = (R.up K).copies κ :=
  K.map_copies ..

theorem up_via {v u w} (h : R.Rel S v u w) :
    S.up (K.via v) = (R.up K).via u :=
  K.map_via _ _ _ h.e

theorem up_via' (v : ∀ i, a i ≅ₒ a' i) :
    (R.via v).up (K.via v) = R.up K := by
  rw [up_via _ _ _ (R.rel_via v), Mask.via_refl]

theorem up_blank : R.up (.blank _ _) = .blank _ _ := Mask.map_blank ..
variable {K}

theorem up_tr (h : K.Good) (z) : R.up (K.tr z) = (R.up K).tr z := h.map_tr ..

theorem good (h : K.Good) : (R.up K).Good := h.map _ _

theorem pure {f} (h : K.Pure f) : (R.up K).Pure f := h.map ..

theorem light {u} (h : K.Light u) : (R.up K).Light u where
  good := R.good h.good
  full := h.full.congr fun i => by rw [up, Mask.map_apply, Mold.len_map, (R.e _).vol]
  mom := h.mom.congr fun i => by rw [up, Mask.map_apply, Mold.mom_map]

end Reach

namespace Ledger
variable {p : A.Plot D} {s : D.Shop I}
variable (L : Ledger p.z s.toScreen) (b : s.Flashback p.story)

def board : Board A s b.PM where
  Reading K H l F := K.Good ∧ ∃ (R : Reach p _), L.Draw (R.up K) R.g (R.h H l) F
  Credit K H l r := K.Good ∧ (∃ t, r.Valid t) ∧ ∃ (R : Reach p _), ∃ r' t',
    L.Cert (R.up K) R.g (R.h H l) r' ∧ r'.Valid t' ∧ r'.GoodIso r (.refl _)

namespace Good

variable {L b} (q : L.Good)
include q
variable {a a' : I → A.A.N.Obj} {x x' : s.M.Obj} {y y' : s.B.G.Obj}
variable {H : b.PM.Link a x} {H' : b.PM.Link a' x'}
variable {l : s.look.Link x y} {l' : s.look.Link x' y'}
variable {K : Mask A a} {F : s.B.Form y}

theorem draw_reach_via (h : (L.board b).Reading K H l F)
    {v e f} (he : H.relIso H' v e) (hf : l.relIso l' e f) (S : Reach p a') :
    L.Draw (S.up (K.via v)) S.g (S.h H' l') (F.transport f) := by
  obtain ⟨-, R, h⟩ := h
  obtain ⟨_, w, hr⟩ := R.exists_rel S v
  rw [R.up_via _ _ hr]
  exact q.draw_via (v := w) h (fun i => (hr.g i).hom) (hr.outer he hf).hom

theorem draw_reach (h : (L.board b).Reading K H l F) (S : Reach p a) :
    L.Draw (S.up K) S.g (S.h H l) F := by
  simpa only [Mask.via_refl, AC.Form.transport_refl] using q.draw_reach_via h H.rel_refl l.rel_refl S

theorem low_pressure (h : (L.board b).Reading K H l F)
    (t) (P : Penalty x.Cut) (c : x.Cut → ∀ i, (a i).Cut) (hc : ∀ u, H.relCut (c u) u) :
    Tendsto (fun z : (_ : I) × ℕ => (K z.1 z.2).W t (P.push (fun u => c u z.1))) (plusJ s.u)
      (𝓝 (F.D.pressure t (P.push l.cut))) := by
  obtain ⟨-, R, h⟩ := h
  refine (q.pressure h t P (fun u i => (R.e i).cut (c u i)) l.cut
    (fun u => R.rel_d (hc u))).congr fun z => ?_
  rw [Reach.up, Mask.map_apply, ← P.push_push _ (R.e _).cut, Mold.W_map]

variable [DiagramAPI]

theorem low_blank (H : b.PM.Link a x) (f : Facet) :
    (L.board b).Credit (.blank A a) H (s.look.root x)
      ((s.neut f (s.old.obj x)).rebase (.refl _)) := by
  obtain ⟨R⟩ := (inferInstance : Nonempty (Reach p a))
  let m := b.sqm.bottom R.joint (s.old.root x) H
  have hh : R.h H (s.look.root x) = (s.clearLink m).fiber := by
    unfold Deck.Shop.look
    rw [AddFun.root_comp]
    exact (R.compat_n _ (b.sqm.compat_bottom ..)).bottom_unique (s.compat_clearLink m)
  refine ⟨Mask.good_blank _ _, ⟨_, (s.valid_neut ..).rebase _⟩,
    R, s.neutOf f m, _, ?_, s.valid_neutOf .., ?_⟩
  · rw [hh, Reach.up_blank]
    exact q.cert_blank ..
  · simpa only [Iso.symm_refl, Iso.trans_refl] using!
      (s.neut_neutOf f m).symm.trans ((s.neut ..).goodIso_rebase (.refl _))

theorem good_board (b : s.Flashback p.story) : (L.board b).Good where
  read := by
    intro a x y K hk H l
    obtain ⟨R⟩ := (inferInstance : Nonempty (Reach p a))
    obtain ⟨_, h, n⟩ := q.exists_draw R.g (R.h H l) (R.light hk)
    exact ⟨_, ⟨hk.good, R, h⟩, n⟩
  uniq h h' _ := by
    obtain ⟨-, R, h⟩ := h
    exact q.unique h (q.draw_reach h' R)
  pressure h _ := q.low_pressure h
  located h _ hp := by
    have ht := q.low_pressure h
    obtain ⟨-, R, h⟩ := h
    exact R.located hp ht (fun _ hg hl _ hr _ ht => q.upper h (R.pure hp) hg hl hr ht)
  via h he hf := ⟨h.1.via _, _, q.draw_reach_via h he hf (Classical.arbitrary _)⟩
  tens h h' := by
    obtain ⟨hg, R, h⟩ := h
    obtain ⟨hg', S, h'⟩ := h'
    refine ⟨hg.tens hg', R.tens S, ?_⟩
    rw [Reach.up_tens, funext (R.g_tens S), Reach.h_tens]
    exact q.draw_tens h h'
  copies h κ _ := by
    obtain ⟨hg, R, h⟩ := h
    refine ⟨hg.copies κ, R.copies κ, ?_⟩
    rw [Reach.up_copies, funext (R.g_copies κ), Reach.h_copies]
    exact q.draw_copies h κ

  supply := by
    intro a x y K f hk hp H l
    obtain ⟨R⟩ := (inferInstance : Nonempty (Reach p a))
    obtain ⟨r, _, hc, hv⟩ := q.exists_cert R.g (R.h H l) (R.light hk) (R.pure hp)
    exact ⟨r, hk.good, ⟨_, hv⟩, R, r, _, hc, hv, .refl _⟩
  blank := q.low_blank
  valid h := h.2.1
  rotate h z := by
    obtain ⟨hg, -, R, _, _, hc, -, hi⟩ := h
    refine ⟨hg.tr _, R, ?_⟩
    rw [R.up_tr hg, ← hi.form, AC.Form.transport_refl]
    exact q.draw hc z
  witness := by
    intro a x y K H l f r u h hk hp hr hl
    obtain ⟨hg, -, R, _, _, hc, hv, hi⟩ := h
    rw [← hi.form, AC.Form.transport_refl, Rep.form, AC.Bundle.form_D] at hr hl
    obtain ⟨M⟩ := hl
    let U : K.Up s.u f M.clear _ := ⟨_, M.code, M.le, M.ver, M.hor, M.close, M.lower⟩
    apply (hi.witness_iff _).mpr
    exact q.witness hc hv (R.good hg) hr (R.rel_d M.rel) (U.map p.e R.e)
  via_credit := by
    intro a x y K H l f r a' x' H' l' v e h he hf
    obtain ⟨hg, ht, R, _, _, hc, hv, hi⟩ := h
    refine ⟨hg.via _, ht, R.via v, _, _, ?_, hv, hi⟩
    rw [Reach.up_via', R.h_via he hf]
    exact hc
  tens_credit h h' := by
    obtain ⟨hg, ⟨_, ht⟩, R, _, _, hc, hv, hi⟩ := h
    obtain ⟨hg', ⟨_, ht'⟩, S, _, _, hc', hv', hi'⟩ := h'
    refine ⟨hg.tens hg', ⟨_, ht.tens ht'⟩, R.tens S, _, _, ?_, hv.tens hv', ?_⟩
    · rw [Reach.up_tens, funext (R.g_tens S), Reach.h_tens]
      exact q.cert_tens hc hc' (R.good hg) (S.good hg')
    · simpa only [Iso.refl_tens_refl] using hi.tens hi'
  copies_credit h κ _ := by
    obtain ⟨hg, ⟨_, ht⟩, R, _, _, hc, hv, hi⟩ := h
    refine ⟨hg.copies _, ⟨_, .pi (fun _ => ht)⟩, R.copies κ, _, _, ?_, .pi (fun _ => hv), ?_⟩
    · rw [Reach.up_copies, funext (R.g_copies κ), Reach.h_copies]
      exact q.cert_copies hc (R.good hg) κ
    · exact Rep.GoodIso.pi (fun _ : κ => hi)

end Good
end Ledger
end OAI.NumberTheory.BSD.C10
