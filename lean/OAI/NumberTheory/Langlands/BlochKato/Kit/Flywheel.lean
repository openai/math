module

public import OAI.NumberTheory.Langlands.BlochKato.Tank
public import OAI.NumberTheory.Langlands.BlochKato.Kit.Tandem
public import OAI.NumberTheory.Langlands.BlochKato.Descent.Dial
public import OAI.NumberTheory.Langlands.EN.Shift

/-!
# Raw wind-loaded insertion

Input for descent erasure. Statement for arbitrary eligible ages with
steps; finite arithmetic cuts internalized (hence `Ceiling` is tested
on the interface). Unlike Tandem, only fires in direction `i`; no
horizontal remote. Also a connector to `Refuels`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open Section Fam Descent Mark Lab EN

variable {G : Type} [Group G] [TopologicalSpace G] [GalCompact G]
  {C : Reel G} {k : ℕ} {B : Surface (C.G k)}
  {F : Fam B.D} [Scene F] [Gates F]

variable {A : Lab finiteKit} {Y Z : ALab finiteKit}

namespace Kit

variable (K : Kit F)

/-- Pulse marker placement. -/
structure Dais (Y Z : ALab finiteKit) where
  y : Place Y.lab
  z : Place Z.lab
  d : Disjoint y.wires z.wires

variable (p : Pulse (C.G k) (C.A k) Y Z) (b : Dais Y Z)

/-- Placement for the right tuple. -/
def Dais.place : Place (Y.prod Z).lab := b.y.prod b.z b.d

def Dais.gate (j : C.A k) : Circuit :=
  (b.y.prod b.z b.d).gate (shear (A := Y.lab) Z ⟨p.read j,trivial⟩).toEquiv.symm

/-- The pulse base and marker scores, both ultimately unclipped. -/
def hum (b : Dais Y Z) (t : ℝ) : Score2 K.Ext :=
  (K.heat.line b.z.wires t).val

def carry (j : C.A k) := b.gate p j • K.hum b 1

def groove (j : C.A k) := p.age.mask ((C.stencil k).clopen j)
/-- The two directions of external heat according to the quotient splitting. -/
def breathe (e : Place A) {D : Lab finiteKit} (g : Piece A D) (t : ℝ) : Score2 K.Ext :=
  (K.heat.ambient.eval e (readLine K.heat.ambient.stab g t)).val

variable [Fintype B.Bad]

/-- Bare marker contribution. -/
def ringout :=
  K.reckoning b.place (groove p) (fun _ => K.hum b 1) 0

/-- Calibration of the clipped hum. -/
def dubbed (q : Dial K.Ext) :=
  q.frame.point (fun j => q.f j - q.up.mean)

/-- To suffice as criterion, test every dial trim of the bare heat.
Only the positive score `q.up` is used (recentered); trimming
relates both the positive weak and negative strict thresholds. -/
def Muffled {A : Lab finiteKit} (a : Place A) (d : Disjoint a.wires b.place.wires)
    (i : Bool) (z : K.remote.Refs A) : Prop :=
  ∀ (q : Dial K.Ext), q.Trims (K.hum b 1) (K.hum b (-1)) →
    ∀ (w : K.remote.Refs Y.lab), K.remote.OneSide i w →
      K.Ceiling a b.place d (fun j => b.gate p j • K.dubbed q) (fun _ => 1)
        (dist (K.dubbed q) 0 ^ 2) z (K.remote.tens (A' := Z.lab) w 0)

variable {ℓ : Nat.Primes}
structure FlyTest {i} (V : K.remote.Tank i)
    (p : Pulse (C.G k) (C.A k) Y Z) (b : Dais Y Z) : Prop where
  projected :
    K.ringout p b ≤
      K.reckoning b.place (groove p) (K.carry p b)
        (K.remote.tens (A' := Z.lab)
          (K.remote.fillSide i (fun s => V.project s (V.fuel s Y))) 0)
  warmed {A D : Lab finiteKit} {a : Place A} {d : Disjoint a.wires b.place.wires}
      {z : K.remote.Refs A} (hz : K.remote.OneSide i z)
      (upper : K.Muffled p b a d i z)
      {x : C.A k → Score2 K.Ext} (hx : x ∈ closure {x | K.Paved a x})
      (g : Piece (A.prod (Y.prod Z).lab) D) {t : ℝ} (ht : 0 ≤ t)
      (parallel : ∀ j, ConeParallel
        (K.breathe (a.prod b.place d) g 1)
        (K.breathe (a.prod b.place d) g (-1)) ((x + K.carry p b) j)) :
    K.reckoning a (groove p) x z + K.ringout p b ≤
      K.reckoning (a.prod b.place d) (groove p) (x + K.carry p b)
        (V.returnTrip Y Z g t z)

/-- Available for properly provisioned tanks: eligible masks actually giving
the calibration comparison and warmed insertion. -/
def Flywheel (D : ℕ → C.Encoder ℓ) (ρ : ℕ → ℝ) (L : ℝ)
    {i} (V : K.remote.Tank i) : Prop :=
  ∀ {Y Z : ALab finiteKit}, WordFree ℓ.val k Y → 1 < Nat.card Z →
  ∀ {N} {p : Pulse (C.G k) (C.A k) Y Z},
    p.Eligible (D N) i (ρ N * L) → (Set.range p.age.sig).Finite →
    ∀ b, K.FlyTest V p b

end Kit
end OAI.NumberTheory.Langlands.BlochKato
