module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.SimultaneousTransfer
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.CutOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.AverageMore

/-!
# Transfer of spindle validity across passages
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open Arith Filter

namespace Spindle.Thread

variable [HubTransferAPI]
variable {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith}
  {p : Passage U R S} {A K B L} {r} {s : ∀ i, Spindle (R i)} {t : Spindle S}
  (q : Thread p s t L) (e : Palettes.Reaches p A K B L)
  (h : ∀ᶠ i in U.f, (s i).Valid (A i) (K i) r)

include q e h

private lemma works {w} (hw : 0 ≤ w) : (t.hub w).Works B L r w :=
  (HubTransferAPI.transfer e).works (h.mono fun _ hi => hi.holds hw) (q.trace hw)

private lemma link {w v j} (a : Hop w v j) :
    (t.node w).Link (t.node v) j (t.rad w v j) := by
  rw [← q.rad a]
  have g := (q.bridge _ a.src).GenMor_mor (q.bridge _ a.tgt)
    (fun i => (s i).rad w v j)
  refine ⟨neutral_epic (works q e h a.src).neutral (works q e h a.tgt).neutral
    (g.epic (h.mono fun i hi => ?_)), ?_, ?_⟩
  · exact Mor.Epic.seq (IsoA.inv_epic _) (((R i).exact.map_epic (hi.shaft.link a).epic).seq
      (IsoA.hom_epic _))
  · exact (g.ker.congr (h.mono fun _ hi => (hi.shaft.link a).ker)).unique
      ((q.trace _).L a.nn)
  · exact fun hk => ((g.push ((q.trace _).L (add_nonneg a.nn hk))).congr
      (h.mono fun _ hi => (hi.shaft.link a).push hk)).unique ((q.trace _).L hk)

theorem persists : t.Valid B L r where
  pos := h.exists.choose_spec.pos
  holds hw := works q e h hw
  shaft :=
    { node hw := (works q e h hw).toValid
      link a := link q e h a
      id hw := by
        rw [← q.rad (.zero hw), ← (q.bridge _ hw).mor_aid]
        exact Bridge.mor_congr _ _ (h.mono fun _ hi => hi.shaft.id hw)
      comp a b := by
        rw [← q.rad (a.trans b), ← q.rad a, ← q.rad b, ← Bridge.mor_seq]
        exact Bridge.mor_congr _ _ (h.mono fun _ hi => hi.shaft.comp a b) }
  push {w v j _} a hF f := by
    rw [← q.rad a]
    have g := (q.bridge _ a.src).GenMor_mor (q.bridge _ a.tgt) (fun i => (s i).rad w v j)
    exact ((g.push ((q.trace _).slot hF f)).congr
      ((h.and (e.fields hF)).mono fun _ hi => hi.1.push a hi.2 f)).unique
        ((q.trace _).slot hF f)

end Spindle.Thread

theorem spindleTransferAPI [HubTransferAPI] : SpindleTransferAPI where
  persists e _ _ h _ q := q.persists e h

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
