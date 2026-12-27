module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Capture
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RibbonLocal

/-!
# Strictness is local on the index

Criterion for strictness of a captured presentation by finite partition.
Coordinates pull back across a step by the Step comparison. In the reverse
direction, pullback of a saturated VP is relaxed-strict if a matched
capture is strict. Relaxed strictness is local because compatibility of
presentations is.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

open Log P4 _root_.CategoryTheory CategoryTheory

namespace Log.VP
variable {I : Type} {R : Type*} [Ring R] {L : Plot R} {b : Budget I} {S : I → Subring R}
variable {X : VP L b S}

theorem RelaxedStrict.locally
    (h : Locally (fun r => ((reparam r .rfl).obj X).RelaxedStrict)) :
    X.RelaxedStrict := by
  obtain ⟨K, _, p, hp⟩ := h.on_fibers
  intro q hq
  have g (k : K) := hp k (X.license_pull hq Subtype.val .rfl)
  constructor
  · exact Plot.Good.cover (fun k => {i | p i = k}) (fun _ => ⟨_,rfl⟩) (fun k => (g k).1)
  · exact Plot.Good.cover (fun k => {i | p i = k}) (fun _ => ⟨_,rfl⟩) (fun k => (g k).2)

end Log.VP

namespace P4.WX

variable {C : Context} {g : Glass C.R} {W V : WX C} {I : Type}

abbrev substep (W : WX C) (r : I → W.α) : W.Step (W.subwindow r) :=
  W.pullStep r (W.b.comp r) .rfl

namespace Box.CapturesG
variable {x : W.Box} {D : W.α → Dress C} (h : x.CapturesG g D)

lemma relaxed_pull {s : W.Step V} {y : V.Box}
    (e : s.MatchBox x y) (b : y.BlankG g)
    (t : (h.step e b).Strict) : ((s.pullG g).obj h.vp).RelaxedStrict := by
  refine VP.relaxedStrict_of_copy (h.stepIso s e b).symm t (fun _ => rfl) ?_
  intro i
  have k := congrArg (fun f => VP.Hom.raw f i) (h.stepIso s e b).hom_inv_id
  simp only [VP.Hom.raw_comp,VP.Hom.raw_id,h.step_raw,Category.id_comp] at k
  exact k

theorem strict_locally (p : Locally (fun r =>
    ∃ y, ∃ e : (W.substep r).MatchBox x y,
    ∃ b : y.BlankG g, (h.step e b).Strict)) :
    h.Strict :=
  VP.Saturated.concrete h.saturated (VP.RelaxedStrict.locally (p.mono (by
    rintro _ _ _ ⟨_,e,b,t⟩
    exact h.relaxed_pull e b t)))

end Box.CapturesG

end P4.WX
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
