module

public import OAI.NumberTheory.BSD.C14.Separate.Spans
public import OAI.NumberTheory.BSD.Central.Arith.Defs
public import OAI.NumberTheory.BSD.C07.Pair.Horiz
public import OAI.NumberTheory.BSD.C14.Signed.Gauge

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C14.Separate

open RankCircuits RankCircuits.EC ShaFiniteness

variable (S : ArithSys) (E : Geo)

def Many {w : Word S.A} {F : Frames w} {u : Param} (s : Separator u F.B) : Prop :=
  ∀ (c : ℚ), u.X ^ 1000000000 ≤ (c : ℝ) → (c : ℝ) ≤ u.X ^ 4000000000 →
    s.Many (C07.horizObj S.coord (fun _ : Fin u.d => c))
      (fun i g => C07.horizPkt S.coord E (fun _ => c) i g)

structure Result (r : Sizes) {w : Word S.A} {F : Frames w} (G : Gauge F.B) {u : Param}
    (s : Separator u F.B) : Prop where
  cheap : s.Cheap
  absorbs : s.Absorbs G.toMeter
  detects : s.Detects r.m
  small : s.Small r.m (Horiz.Z S.coord r.f)
    (fun t => Horiz.pkt S.coord E r.f (u.asDyad t) (2 * (r.h : ℝ)))
  many : Many S E s

class Theorem : Prop where
  obtain_separator (S : ArithSys) (E : Geo) :
    ∃ r : Sizes, ∀ᶠ u in large, ∀ (w : Word S.A) (F : Frames w) (G : Gauge F.B),
      ∃ s : Separator u F.B, Result S E r G s

end OAI.NumberTheory.BSD.C14.Separate
