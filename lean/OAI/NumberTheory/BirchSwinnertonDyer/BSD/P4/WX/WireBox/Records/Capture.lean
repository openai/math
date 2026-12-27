module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TreeWireValid
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Box.CapturesG.Lifts

/-!
# Capturing the wires of a window layout

The captures give presentations in specified raw coordinates. Here
we also formulate the strictness condition for a wire record (i.e.,
the raw coordinates are compatible with some tame coordinates, at
every allowed family of endpoints).

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open P2 SharedCat

open _root_.CategoryTheory CategoryTheory Log

namespace WX.WireBox.Records

variable {C : Context} {W V : WX C} {x : W.WireBox}
variable {X : W.α → TreeWire C}
variable (h : x.Records X)
include h

/-- At every point for which the section coordinates are meaningful. -/
theorem seesE (a : W.Cap) (i) (ha : (X i).High (a i)) :
    (x.boxE a).Sees i ((X i).dressE (a i)) :=
  ⟨h.valid.blank,(h.wires i).validE ha,h.support i,h.addrE i a⟩

theorem capturesE (a : W.Cap) (ha : x.High a) :
    (x.boxE a).Captures (fun i => (X i).dressE (a i)) :=
  ⟨h.valid.soundE ha,fun i => h.seesE _ _ ((h.high _).mp ha i)⟩

theorem capturesB (v : W.Plc) (k l : W.Depth) :
    (x.boxB v k l).Captures (fun i => (X i).dressB (v i) (k i) (l i)) :=
  ⟨h.valid.band ..,fun i =>
    ⟨(h.valid.band ..).blank,(h.wires i).validB ..,h.support i,h.addrB ..⟩⟩


/-- Strict over the window. -/
structure Strict : Prop where
  strictE : ∀ a ha, (h.capturesE a ha).Strict
  strictB : ∀ v k l, (h.capturesB v k l).Strict

/-- Valid and strict after all steps of windows. -/
def Polished : Prop :=
  x.Stable ∧ ∀ {V : WX C} (s : W.Step V) (hy : (s.wireBox x).Valid),
    (h.step (s.match_wireBox x) hy).Strict


variable {h}

lemma Strict.same (c : h.Strict) {y : W.WireBox}
    (e : (Step.refl W).MatchWire x y) :
    (h.step e (h.valid.same e)).Strict where
  strictE a ha :=
    have ex : x.High a := (show x.ceil = y.ceil from e.ceil).le.trans ha
    (h.capturesE a ex).strict_step _ (e.boxE a) (h.valid.same e).blank (c.strictE a ex)
  strictB v k l :=
    (h.capturesB v k l).strict_step _ (e.boxB ..) ((h.valid.same e).band ..).blank (c.strictB ..)

lemma Polished.along (p : h.Polished) {s : W.Step V} {y : V.WireBox}
    (e : s.MatchWire x y) :
    (h.step e (Stable.along p.1 e)).Strict := by
  have a : (Step.refl V).MatchWire (s.wireBox x) y :=
    ⟨Box.Same.refl_iff.mpr ((Box.Same.match_iff ..).mp e.base),e.root,e.ceil,e.floor⟩
  exact (p.2 s (p.1 s)).same a

lemma Polished.strict (p : h.Polished) : h.Strict :=
  p.along (.refl x)


lemma Polished.step (p : h.Polished) {s : W.Step V} {y : V.WireBox}
    (e : s.MatchWire x y) :
    (h.step e (Stable.along p.1 e)).Polished :=
  ⟨Stable.step p.1 e,fun t _ => p.along (e.trans (t.match_wireBox _))⟩

end WX.WireBox.Records
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
