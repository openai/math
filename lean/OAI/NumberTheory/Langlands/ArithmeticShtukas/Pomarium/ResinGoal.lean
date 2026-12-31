module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium.SapGoal

/-! # Resin: respect of the raw splitter by the looked β-row -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium
open _root_.CategoryTheory LatticeModifications Supply PIT Emission Cuisine Stereo DG Cache

namespace Resin
variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
  {I : Type} {L : Theme I} {x : Years K L} {U : UFrame I}
  {F G : Face} {m : L.Records} {h : Perch x U F G m}
  {M : Type} [GeneralizedBooleanAlgebra M]

local notation "E" => Stand.see h.ex U F m

variable (h)

abbrev tag (v : h.seed) : h.billX.seeds.Obj :=
  (⟨v.grain, v.grown⟩, 0)

abbrev Live (v : h.seed) (p : h.tX.Packet) : Prop :=
  h.billX.roll.live (tag h v) p

abbrev lace {u v} (p : h.tX.Packet) (f : Shoot (x.machine m) u v) :=
  (f.tape.wl h.billX.stamp.batch).wr p.val.box

/-- Raw looked line from a Shoot. -/
def printLine (D : Stand.Gleaner x U m) (e : Stand.Draw h.ex U F m D) (p : h.tX.Packet)
    (v w : h.seed) (hv : Live h v p) (hw : Live h w p)
    (f : Shoot (x.machine m) v.grain w.grain) :=
  (Stand.take e (tag h v) p hv).hom ≫
    D.up.map (mealMap U (x.lamp m) (lace h p f)) ≫
      (Stand.take e (tag h w) p hw).inv

variable {h}

abbrev seed {c : Trolley h M} {v : h.seed} {q} {R} (a : c.LeaseX v q R) : h.seed :=
  ⟨_, a.here⟩

structure Hit (c : Trolley h M) (q : h.tY.Packet) (D : Stand.Gleaner x U m)
    (e : Stand.Draw h.ex U F m D) (p : h.tX.Packet) : Prop where
  bright {v R} (hv : c.HotX v p) (a : c.LeaseX v q R) :
    Sap.Bright D.metal (fun n => (E D p).map (R.cash n))
  respects {v w R S} (hv : c.HotX v p) (hw : c.HotX w p)
    (a : c.LeaseX v q R) (b : c.LeaseX w q S)
    (la : Live h (seed a) p) (lb : Live h (seed b) p)
    (f : Shoot (x.machine m) v.grain w.grain)
    (ew : v.grain.w = w.grain.w) (ed : v.grain.width = w.grain.width) :
    ∃ g, ∀ n, (E D p).map (R.cash n) ≫ g =
      ((E D p).map a.iso.hom ≫
        printLine h D e p (seed a) (seed b) la lb (Freight.haul (c.wy q) f) ≫
        (E D p).map b.iso.inv) ≫ (E D p).map (S.cash n)

def Holds (c : Trolley h M) : Prop :=
  ∀ q, c.HotY q → ∀ D : Stand.Gleaner x U m, D.Good 1 →
    ∀ e p, Hit c q D e p

end Resin

class ResinLaw : Prop where
  holds
    {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
    {I : Type} {L : Theme I} {x : Years K L} {U : UFrame I}
    {t : Twin} {m : L.Records} {h : Perch x U t.fx t.fy m}
    {M : Type} [GeneralizedBooleanAlgebra M]
    {p : x.Buttons} {s : ℕ → ℕ}
    {σ : Tide.Strait t} {r : Recipe U (x.lamp m) M} {l : Aglet I} {Ω : M} :
    h.Listed p s σ r → h.Moon l → Resin.Holds (h.cart σ r Ω l)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium
