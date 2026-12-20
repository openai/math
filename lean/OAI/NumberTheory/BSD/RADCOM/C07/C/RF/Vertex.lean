module
public import OAI.NumberTheory.BSD.RADCOM.C07.C.RF.Theory
public import OAI.NumberTheory.BSD.RADCOM.C07.C.RF.Across
public import OAI.NumberTheory.BSD.RADCOM.C07.C.RF.Wires
public import OAI.NumberTheory.BSD.RADCOM.C07.C.Unary.Coupon
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.NeutralLinear
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Hom
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalTensor
import OAI.NumberTheory.BSD.RADCOM.Pencil.Push

/-!
# Candidate pens on all vertices, by route to the tape

Rebased vertex pens `vote` are naturally compatible (eventually)
with every given compatible generic map, by conjugating across the
routes in both directions.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Rot.Wires
open Sheet Arr Pen Filter

variable {W : Coh} [W.Here] {P : GoodSet} [W.RRegular P]
  {T : Tower} {r : Recipe} {U : W.N.Ob}

/-- Neutral voter seen from a vertex. -/
abbrev ballot (v : Voter T (W.R P) r) (a : SlotV) :=
  v.eval (W.neutralV P (gaugeWidth a))

abbrev spec (U : W.N.Ob) := W.νη.ob U

variable (t : Wires W P) (R : Reset T r U)
  (v : Voter T (W.R P) r) (a : SlotV)

def wire (d) := (t.route a).app (v.pen.obj d)
def after (U : W.N.Ob) (d) := t.wire v a d * (spec U).id

/-- Candidate pen on generic vertex. -/
def vote : Pen T W.G :=
  (R.g W.νη (ballot v a)).relabelTo
    (fun d => (W.gv P a).ob (v.pen.obj d) * spec U) (fun d => (t.after v a U d).inv)

theorem vote_obj (d) :
    (t.vote R v a).obj d = (W.gv P a).ob (v.pen.obj d) * spec U := rfl

theorem vote_supp : (t.vote R v a).supp = v.pen.supp := R.supp (ballot v a)

theorem vote_dom : (t.vote R v a).dom = v.pen.dom := R.dom (ballot v a)

theorem wire_iso (d) : (t.wire v a d).Iso := t.iso ..

theorem wire_on (d) :
    t.wire v a d :ₒ (W.gv P a).ob (v.pen.obj d) ⟶ W.νη.ob ((ballot v a).pen.obj d) :=
  (t.route a).on _

theorem after_iso (U : W.N.Ob) (d) : (t.after v a U d).Iso :=
  (t.wire_iso ..).mul (Ob.iso_id _)

theorem vote_after :
    (t.vote R v a).IsoOn (R.g W.νη (ballot v a)) (t.after v a U) (widths r.x) := by
  have j : (R.g W.νη (ballot v a)).IsoOn (t.vote R v a)
      (fun d => (t.after v a U d).inv) (widths r.x) := by
    apply isoOn_relabelTo
    · intro d _
      rw [Reset.g_obj, push_obj]
      have := t.wire_on v a d
      unfold after spec
      wt
    · exact fun _ _ => (t.after_iso ..).inv
  exact j.symm.congr (fun _ _ => (t.after_iso ..).inv_inv)

theorem tape_vote (w) :
    (t.vote R v (.tape w)).EqOn (R.g W.νη (ballot v (.tape w))) (widths r.x) := by
  have h := t.vote_after R v (.tape w)
  have id (d) :
      t.after v (.tape w) U d = ((t.vote R v (.tape w)).obj d).id := by
    rw [vote_obj, Ob.id_mul, after, wire, tape]
  refine ⟨?_, ?_⟩
  · intro d hd
    rw [← h.tgt hd, id, Ob.tgt_id]
  · intro d d' s hd hd' hs
    have n := h.natural hd hd' hs
    have j := h.on hd
    rw [id] at j
    rwₒ [id, id, id_comp, comp_id] at n
    exact n.symm

variable [W.Linear KB] {v}

theorem ballot_valid (hv : v.Valid) (a) : (ballot v a).Valid := hv.eval _

theorem wire_across (hv : v.Valid) (a) :
    v.Across (ballot v a) (W.gv P a) W.νη (t.wire v a) := by
  have h := hv.across_trans (t.route a)
  exact ⟨⟨h.on, h.natural⟩, h.commute⟩

theorem vote_natural {a b} {w : Voter T (W.R P) r}
    {l : Filter (Reset T r U)} {Y : Tests T W.G}
    (h : Rebase W.νη Y r U l) (hv : v.Valid) (hw : w.Valid) {f}
    (hf : v.Across w (W.gv P a) (W.gv P b) f) :
    ∀ᶠ R in l, (t.vote R v a).HomOn (t.vote R w b)
      (fun d => f d * (spec U).id) (widths r.x) := by
  have h₁ := ballot_valid hv a
  have h₂ := ballot_valid hw b
  have j := (t.wire_across hw b).comp
    (hf.comp ((t.wire_across hv a).symm (fun _ _ => t.wire_iso ..) hv h₁))
  filter_upwards [h.natural h₁ h₂ (j.hom h₁)] with R H
  replace H := H.mono (E := widths r.x) (by rw [push_dom, push_dom, R.dom, R.dom,
    h₁.dom, h₂.dom, Set.inter_self])
  refine ((t.vote_after R w b).symm.toHomOn.comp
    (H.comp (t.vote_after R v a).toHomOn)).congr ?_
  intro d hd
  dsimp only [after, spec]
  have := hf.on hd
  have := t.wire_on v a d
  have := t.wire_on w b d
  rwₒ [(t.wire_iso ..).inv_mul (Ob.iso_id _), ← comp_mul_id, ← comp_mul_comp,
    (Ob.iso_id _).inv_comp, Ob.src_id,
    comp_assoc (t.wire w b d), comp_assoc (f d), (t.wire_iso ..).inv_comp, comp_id,
    ← comp_assoc, (t.wire_iso ..).inv_comp, id_comp]

end OAI.NumberTheory.BSD.RADCOM.Rot.Wires
