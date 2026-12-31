module

public import OAI.NumberTheory.Langlands.AR.TraceRow
public import OAI.NumberTheory.Langlands.HomLoose
import OAI.NumberTheory.Langlands.Panel.PanelRuleBasic

/-!
# Extending a passive tower to loose systems

`h : Z.Good L` for a ladder Z produces a new ladder `h.loose p` over
systems `(Z.R i).loose p` of segments.

* Policies `.base` or `.zero` give a ladder satisfying `Nonpos L`.
  Policy `.zero` even preserves `Good L`.
* The new generic and local transitions, including panel actions, are
  definitionally the original ones.
* Compatibility isos `gi, wi` are definitionally the identity.
* On whole intervals, the new row transition is isomorphic to the old
  via `h.looseIso p i X`. This specific iso induces, generically and
  locally, the original compatibility isos `gi, wi` (definitionally).
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.AR

open scoped Ac

variable {I Ω : Type} {n : I → ℝ} {R S T : AR n} {L : Panel.Law Ω}

theorem isIso_end_of_outer {p : Policy} {s : (R.loose p).C} {f : Mor s s}
    (h : ((R.outer p).map f).IsIso) : f.IsIso := by
  let e := R.gen.iso h.iso
  have inv (U : Sb (R.gen s.segment.x)) (h : e.hom.push U ≤ U) :
      e.inv.push U ≤ U := by
    have hu := (len_faithful _).sb_eq h ((len _).sb_push_monic e.hom_monic U)
    nth_rw 1 [← hu]
    rw [← Mor.seq_push, e.hom_inv, Mor.aid_push]
  let c := (square f).carries
  exact ⟨looseLift h.iso.inv ⟨inv _ c.lo, inv _ c.hi⟩,
    R.outer_faithful p h.iso.hom_inv, R.outer_faithful p h.iso.inv_hom⟩

namespace Passive.Valid

variable {P : Passive Ω R S} (h : P.Valid L) (sf : S.Flat) (p : Policy)

/-- Transition on intervals with induced panel action. -/
@[instance_reducible]
def loose : Passive Ω (R.loose p) (S.loose p) where
  toHom := h.toScales.loose sf p
  op g := h.toScales.endCell sf p (P.op g)

theorem outer_eval (w : Panel.Word Ω) (s : (R.loose p).C) :
    (S.outer p).map (((h.loose sf p).rowOp.eval w).app s) =
      (P.rowOp.eval w).app s.segment.x := by
  refine (Mor.seq_aid _).symm.trans ?_
  exact ((h.loose sf p).rowOp.square P.rowOp (S.outer p) (.id _) (X := s) (Y := s.segment.x)
    (aid _) (fun _ => (Mor.seq_aid _).trans (Mor.aid_seq _).symm) w).trans (Mor.aid_seq _)

theorem loose_valid (hp : p ≠ .all) : (h.loose sf p).Valid L where
  toScales := h.toScales.loose_scales sf p hp
  gen_alg := h.gen_alg
  loc_alg := h.loc_alg
  gen_prices := h.gen_prices
  loc_prices := h.loc_prices
  row_alg _ _ e s := S.outer_faithful p (by rw [outer_eval, outer_eval]; exact h.row_alg e _)
  rect_le {w c} hw {s} U := by
    rw [R.loose_d p hp, S.loose_d p hp]
    let t := (h.loose sf p).row s
    let a := (((h.loose sf p).rowOp).eval w).app s
    rw [rect, (square a).pull_push, outer_eval]
    have hm : t.segment.q.pull ((h.loose sf p).genSub U) = P.genSub (s.segment.q.pull U) :=
      (congrArg _ (h.toScales.loose_genSub sf p U)).trans (h.toScales.segment_pull sf _ _)
    rw [hm]
    refine (h.rect_le hw _).trans ?_
    have e := S.d_super t.segment.x (P.rect w (s.segment.q.pull U)) t.segment.q.lo
    rw [t.segment.ok.lo_zero hp, add_zero] at e
    exact e.trans (add_le_of_nonpos_right (sf.d_nonpos _ _))

theorem loose_hasSwap {Q : Passive Ω S T} (k : Q.Valid L) (tf : T.Flat) (e : P.HasSwap Q) :
    (h.loose sf p).HasSwap (k.loose tf p) := by
  obtain ⟨s, hs⟩ := e
  refine ⟨h.toScales.endCell₂ sf p k.toScales tf s,
    ⟨fun _ => isIso_end_of_outer (hs.iso.row _), hs.iso.gen, hs.iso.loc⟩,
    fun g x => T.outer_faithful p (hs.row g x.segment.x), hs.gen, hs.loc⟩

end Passive.Valid

namespace Ladder.Good

variable {Z : Ladder n Ω} (h : Z.Good L) (p : Policy)

@[instance_reducible]
def loose : Ladder n Ω where
  R i := (Z.R i).loose p
  clock i := (Z.clock i).loose p
  step i := (h.tower.valid i).loose (h.flat _) p

theorem loose_nonpos (hp : p ≠ .all) : (h.loose p).Nonpos L where
  nonpos i := (Z.R i).loose_nonpos p (h.flat i).d_nonpos hp
  tower := {
    valid i := (h.tower.valid i).loose_valid (h.flat _) p hp
    clocks i := (h.tower.valid i).toScales.loose_clocks (h.flat _) p (h.tower.clocks i)
    swap i := (h.tower.valid i).loose_hasSwap (h.flat _) p (h.tower.valid _) (h.flat _) (h.tower.swap i)
  }

theorem loose_good : (h.loose .zero).Good L where
  flat i := (Z.R i).loose_flat (h.flat i).d_nonpos
  tower := (h.loose_nonpos _ (by simp)).tower

@[instance_reducible]
def whole (i : ℕ) : AF (Z.R i).C ((h.loose p).R i).C :=
  (Z.R i).includeWhole p (fun _ => (h.flat i).d_top)

@[instance_reducible]
def looseIso (i : ℕ) (X : (Z.R i).C) :
    IsoA (((h.loose p).step i).row (h.whole p i X))
      (h.whole p (i+1) ((Z.step i).row X)) :=
  (h.tower.valid i).toScales.looseIso (h.flat _) p (h.flat _) X

theorem eval_looseIso (i : ℕ) (X : (Z.R i).C) (w : Panel.Word Ω) :
    (((h.loose p).step i).rowOp.eval w).app (h.whole p i X) ≫ₐ (h.looseIso p i X).hom =
      (h.looseIso p i X).hom ≫ₐ (h.whole p (i+1)).map (((Z.step i).rowOp.eval w).app X) :=
  ((h.loose p).step i).rowOp.square (Z.step i).rowOp (.id _) (h.whole p (i+1))
    (X := h.whole p i X) (Y := X) (h.looseIso p i X).hom
    (fun _ => (Z.R _).outer_faithful p ((Mor.seq_aid _).trans (Mor.aid_seq _).symm)) w

end Ladder.Good
end OAI.NumberTheory.Langlands.AR
