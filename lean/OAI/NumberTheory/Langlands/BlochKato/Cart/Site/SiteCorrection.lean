module

public import OAI.NumberTheory.Langlands.BlochKato.Site
public import OAI.NumberTheory.Langlands.BlochKato.Window
public import OAI.NumberTheory.Langlands.BlochKato.Cart.Free
public import OAI.NumberTheory.Langlands.BlochKato.Section.Scope.SunBasic
import OAI.NumberTheory.Langlands.Score.ScoreAffine

/-!
# Interaction as a correction
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open Section ArithmeticIntersections.Packet Mark Lab EN

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D} [Scene F] [Gates F]

namespace Cart.Site

variable {C : Cart F} {R : Scope F.Generic F.Model} {S : C.Site R}
  [Fam.SweepAPI] [StabilizeAPI] [Scope.SunAPI]

theorem Realizes.correction (r : S.Realizes) (v : C.Valid) (l : S.J.Law) (b : C.Beam R)
    {A : Lab finiteKit} (p : Place A) (y : State S.H A) :
    C.Correction p (fun x => R.J x (S.hall p y)) where
  continuous := (b.valid.sf.lip_J_left _).continuous
  sym g hg x := by
    simpa only [(r.on p y).2.1 g hg] using b.ren.J g x (S.hall p y)
  circuit c hc x := by
    simpa only [(r.on p y).2.2 c hc] using b.gate.J c x (S.hall p y)
  constant a := by
    have e := b.valid.sf.J_add 0 (S.hall p y) a
    simp [b.valid.sf.J_zero_left, r.rank] at e
    rw [show (Score2.constant a : Score2 F.Generic) = (0 : Score2 F.Generic).addConst a by
      ext t
      change (Score.constant a).ge t = ((Score.constant 0).addConst a).ge t
      simp only [Score.ge_addConst, Score.ge_constant, sub_nonpos]]
    exact e
  line a := by
    have e t : R.J (C.amb.line p.wires t).val (S.hall p y) = t * lon y := by
      change R.J (C.core.line ..).val _ = _
      rw [← v.draw_anchor, r.value, anchor, l.warm_left, l.zero_left, zero_add]
    rw [e, e, neg_mul, add_neg_cancel]

variable [WindowAPI]

theorem Works.correction {i d} {T : C.Site (F.axisScope d F.free i)}
    (r : T.Works) (v : C.Valid) {A : Lab finiteKit} (p : Place A) (y : State T.H A)
    (hd : 0 ≤ d) :
    C.Correction p (fun x => B.D.deg d i * (F.axisScope d F.free i).J x (T.hall p y)) := by
  rcases (show 0 ≤ B.D.deg d i from B.D.deg_nonneg hd i).eq_or_lt with h|h
  · simp only [← h, zero_mul]
    exact Correction.zero ..
  exact ((r.pos hd h).correction v r.law (v.window hd h).toBeam p y).smul _

omit [Fam.SweepAPI] [StabilizeAPI] [Scope.SunAPI] [WindowAPI] in
theorem Works.value {i d} {T : C.Site (F.axisScope d F.free i)}
    (r : T.Works) {A : Lab finiteKit} (p : Place A) (x y) (hd : 0 ≤ d) :
    B.D.deg d i * (F.axisScope d F.free i).J (C.draw p x) (T.hall p y) =
    B.D.deg d i * T.J x y := by
  rcases (show 0 ≤ B.D.deg d i from B.D.deg_nonneg hd i).eq_or_lt with h|h
  · rw [← h, zero_mul, zero_mul]
  · rw [(r.pos hd h).value]

end Cart.Site

end OAI.NumberTheory.Langlands.BlochKato
