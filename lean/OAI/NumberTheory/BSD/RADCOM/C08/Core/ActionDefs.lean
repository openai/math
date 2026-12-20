module

public import OAI.NumberTheory.BSD.RADCOM.C03.Clear.Defs
public import OAI.NumberTheory.BSD.RADCOM.ST.Z

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open OAI.NumberTheory.HeckeWeil.AR Sheet Set Filter Topology

/-- Filter of phase points of low frequency. -/
@[expose] def Z.early {G : QGroup} : Filter (Z G) := comap Z.t atBot

/-- Negative cut degree relaxed by paying the rank distance.
For neutral bundles, nonnegative with zero set exactly the clear cuts
(assuming upper semicontinuity). -/
def Coh.chargeDist (W : Coh) (A : W.C.Ob) (X : W.G.Cut) : ℝ :=
  sInf ((fun Y => dist X Y - W.deg A Y) '' {Y | W.Reg A Y})

/-- Approachable by rational cuts at vanishing cost. Use on neutral bundles. -/
@[expose] def Coh.Cheap (W : Coh) (A : W.C.Ob) {ι : Type*} (l : Filter ι) (X : ι → W.G.Cut) : Prop :=
  Tendsto (fun i => W.chargeDist A (X i)) l (𝓝 0)

/-- Data of a core action via the orbits ("core families"). -/
structure CoreAction (W : Coh) (G : QGroup) where
  Orbit : W.C.Ob → (Z G → W.G.Cut) → Prop

namespace CoreAction

variable {W : Coh} {G : QGroup} (Φ : CoreAction W G)

/-- Core cut. -/
structure Core (A : W.C.Ob) (X : W.G.Cut) : Prop where
  hasOrbit : ∃ x, Φ.Orbit A x ∧ x 1 = X

/-- Translation of a core cut by the phase group. -/
def tr (A : W.C.Ob) (X : W.G.Cut) : Z G → W.G.Cut :=
  have : Nonempty W.G.Cut := ⟨⊥⟩
  Classical.epsilon fun x => Φ.Orbit A x ∧ x 1 = X

/-- Code: rational core cut. -/
structure Code (A : W.C.Ob) (X : W.G.Cut) : Prop where
  core : Φ.Core A X
  reg : W.Reg A X

/-- Basic core action axioms. -/
class Basic : Prop where
  neutral {A x} : Φ.Orbit A x → W.Neutral A
  visible {A x} : Φ.Orbit A x → ∀ z, W.Visible A (x z)
  continuous {A x} : Φ.Orbit A x → Continuous x
  cheap {A x} : Φ.Orbit A x → W.Cheap A Z.early x
  length {A x} : Φ.Orbit A x → ∀ z, len (x z) = len (x 1)
  early {A x Y} : Φ.Orbit A x → W.Visible A Y →
    Tendsto (fun z => len (x z ⊓ Y)) Z.early (𝓝 (⨅ z, len (x z ⊓ Y)))
  closed (A) : IsClosed {X | Φ.Core A X}
  shift {A x} : Φ.Orbit A x → ∀ z, Φ.Orbit A (fun y => x (z * y))
  clear {A X} : W.Clear A X → Φ.Orbit A (fun _ => X)
  inf {A x y} : Φ.Orbit A x → Φ.Orbit A y → Φ.Orbit A (fun z => x z ⊓ y z)
  sup {A x y} : Φ.Orbit A x → Φ.Orbit A y → Φ.Orbit A (fun z => x z ⊔ y z)
  mul {A B x y} : Φ.Orbit A x → Φ.Orbit B y → Φ.Orbit (A * B) (fun z => x z * y z)
  map {A B x f} : Φ.Orbit A x → W.Integral A B f → W.Neutral B →
    Φ.Orbit B (fun z => f.map (x z))
  comap {A B y f} : Φ.Orbit B y → W.Integral A B f → W.Neutral A →
    Φ.Orbit A (fun z => f.comap (y z))

/-- Scaling on codes. -/
class Scaling : Prop where
  reg {A X} : Φ.Code A X → ∀ z, W.Reg A (Φ.tr A X z)
  deg {A X} : Φ.Code A X → ∀ z, W.deg A (Φ.tr A X z) = z.R * W.deg A X

variable {Φ} {A : W.C.Ob} {X : W.G.Cut}

private lemma tr_spec (h : Φ.Core A X) :
    Φ.Orbit A (Φ.tr A X) ∧ Φ.tr A X 1 = X :=
  Classical.epsilon_spec h.hasOrbit

lemma Core.orbit (h : Φ.Core A X) : Φ.Orbit A (Φ.tr A X) := (tr_spec h).1

lemma Core.tr_one (h : Φ.Core A X) : Φ.tr A X 1 = X := (tr_spec h).2

end CoreAction

lemma Coh.chargeDist_def (W : Coh) (A : W.C.Ob) (X : W.G.Cut) :
    W.chargeDist A X = sInf ((fun Y => dist X Y - W.deg A Y) '' {Y | W.Reg A Y}) := by
  unfold chargeDist
  exact Eq.refl _

end OAI.NumberTheory.BSD.RADCOM
