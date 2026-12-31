module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Beacon.Oil
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Beacon.Cargo
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Beacon.Bell
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Beacon.Bank
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fanout

/-!
# Local conditions for successful transfer

Organize assembly through a local criterion stated in terms of cables
and preferably paths:
* Catalyst rack connects at angle bound 1. Rich pop epic at wide angles.
* Noise any trial: two-movement transfer to Dock after singleton.
* Each active axis has a bill. Paid broad kindled pairs regenerate
  (reach gamma).

The point: isolate the uses of Catalyst and Regen and path/non-path adapters.
The rest of Beacon will be proved directly with these inputs.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX.Beacon
open Scale Studio Twist _root_.OAI.NumberTheory.Langlands.BlochKato.TP.CX.Stream

variable {G : Type} [Group G] [TopologicalSpace G] [GalCompact G] [Stabilizers G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [HasContact G]
variable {I : Batch}


abbrev inspect (S : Finset (Place ℚ)) (x z : ℕ) (H : HS I G) : Trip I G x z :=
  ⟨H, toll S x⟩

open _root_.OAI.NumberTheory.Langlands.BlochKato.TP.CX.Path
variable {E : Point} {U P X : Hull E I G} {D ι : Type} [Fintype ι]

/-- The cost of broad testing at x = final d minus reward. The final
depth must be at a valid small angle. -/
structure Contract {l : Lantern U P X D ι}
    (p : Panel G) (S : Finset (Place ℚ)) (π : I.Blocks) (x y : ℕ)
    (m : l.Bill (reward x)) : Prop where
  ok : m.OK S
  still : m.Still
  epic : Regen.Epic p X.spin x m.x
  cash {z : ℕ} {c : Cable I G} {T K} {d : HD I G}
      (good : c.OK p) (fare : c.fare = HB.natScale ^ 5)
      (ne : x ≠ y)
      (tree : Fanout p x y T K) (angle : Angle p x y 1 T d)
      (fit : l.Fit S (c.fuse S x y z) K)
      {v : l.V K (d - reward x) d2} {w : l.V K d d2} :
    l.Kindled (c.fuse S x y z).b (mend (c.fuse S x y z).b (d - reward x)) v →
      Lands (l.bill m K d2) v w →
      w ∈ (hold p S π l x y).gamma K d d2

variable [Fintype D] [DecidableEq D] [DecidableEq ι]

structure Permit (p : Panel G) (S : Finset (Place ℚ)) (π : I.Blocks) (y : ℕ)
    (l : Lantern U P X D ι) : Prop where
  ok : p.OK
  broad : ∀ v, Place.infinite v ∈ S
  long : LongBlocks π
  leap : l.jump = Beacon.leap p y
  ready : ∃ w t, l.Ready S w t
  nat : Nation p l.dock
  connects {x T K d} : x ≠ y → Fanout p x y T K → Angle p x y 1 T d →
    (hold p S π l x y).Connect K d d2
  fills {x T K d} {c : Cable I G} : x ≠ y → Fanout p x y T K →
    Angle p x y HB.wide T d → c.Rich p →
      (hold p S π l x y).Epic c.b K d d2
  pulls {x z} {H : HS I G} {c : Cable I G} {K d} :
    x ≠ z → Trial p.P H → c.OK p → Rings π S p x z c H →
    seam x z H ∈ K → seam x z c.g ∈ K →
    Spread I.all K → Laid I.all d →
      l.Pulls (c.fuse S x y z).g (inspect S x z H) K d
  pays (x : ℕ) : ∃ m : l.Bill (reward x), Contract p S π x y m

end OAI.NumberTheory.Langlands.BlochKato.TP.CX.Beacon
