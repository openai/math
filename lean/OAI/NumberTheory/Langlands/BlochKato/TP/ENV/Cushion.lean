module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Lantern
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Forge

/-!
# License with lattice matrices; column notation

A cushioned coat is one whose probes are licensed by the lattice matrices.
We record the consequent column equation.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace ENV

open Studio Local Fabric DC

variable {K R : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K] [Ring R]
  {X : Warp R (Paint K)}
  {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]

variable (S : Shader p I) {T : Staff X I}
  (ρ : AbsGal ℚ →* Matrix I I ℤ_[p])
  (g : Gleam p X (tack K))
  (x : ℕ) (A C : ℝ) (m : ℕ)

local notation "e" => timer p (tack K x)
local notation "s" => Fabric.powSpokes (X.F m) I

variable {J : List (ℝ →+o Paint K)} {L : Set (Paint K)} {d t : Paint K}

namespace Shader

def rollP : (X.pow I).Roll (X.pow I) e :=
  g.lantern x (X.powSpokes I) (X.powSpokes I) (S.steep ρ A)

def rollQ : (X.pow I).Roll (X.pow I) e :=
  g.lantern x (X.powSpokes I) (X.powSpokes I) (fun _ => S.Q C • 1)

theorem rollP_OK (hc : Continuous ρ) (f : X.Flat p) : (S.rollP ρ g x A).OK :=
  g.lantern_OK _ _ _ _ f (S.steep_coherent hc A)

theorem rollQ_OK (f : X.Flat p) : (S.rollQ g x C).OK :=
  g.lantern_OK _ _ _ _ f (fun _ => .refl)

theorem rollP_extend (h : (X.F m).CapGuard e J L) (d z) :
    (s).capCol J L d (((S.rollP ρ g x A m).extend ((s).capGuard h) d).f z) =
      glide ((g.lit m x).capAct (h.capSeen d)) (S.steep ρ A m) ((s).capCol J L d z) :=
  Lit.lantern_extend _ _ _ _ h _ _

theorem rollQ_extend (h : (X.F m).CapGuard e J L) (d z) :
    (s).capCol J L d (((S.rollQ g x C m).extend ((s).capGuard h) d).f z) =
      across ((g.lit m x).capAct (h.capSeen d) (S.Q C)) ((s).capCol J L d z) := by
  refine (Lit.lantern_extend (g.lit m x) s s (S.Q C • 1) h d z).trans ?_
  rw [glide_smul, glide_one]

theorem tech_iff_roll (h : (X.F m).CapGuard e J L) (i : d ≤ t) (v z) :
    S.Tech ρ A C m ((g.lit m x).capAct (h.capSeen t))
      (across ((X.F m).capUp J L i) ((s).capCol J L d v)) ((s).capCol J L t z) ↔
    ((S.rollP ρ g x A m).extend ((s).capGuard h) t).f z =
      (((X.F m).pow I).capUp J L i).f (((S.rollQ g x C m).extend ((s).capGuard h) d).f v) := by
  rw [← ((s).capCol_bij J L t).1.eq_iff, S.rollP_extend _ _ _ _ _ h,
    (s).capCol_up, S.rollQ_extend _ _ _ _ h, Tech]
  have eq : ((X.F m).capUp J L i).comp ((g.lit m x).capAct (h.capSeen d) (S.Q C)) =
      ((g.lit m x).capAct (h.capSeen t) (S.Q C)).comp ((X.F m).capUp J L i) :=
    Hom.ext_apply ((g.lit m x).cap_up (h.capSeen d) (h.capSeen t) i (S.Q C))
  rw [← across_comp _ ((X.F m).capUp J L i), ← eq, across_comp]

end Shader

namespace Coat

variable {S}

structure Cushioned (O : Coat S T) (ρ : AbsGal ℚ →* Matrix I I ℤ_[p])
    (g : Gleam p X (tack K)) : Prop where
  license (x : ℕ) (A C : ℝ) :
    (O.probe x A C).Licensed (S.rollP ρ g x A) (S.rollQ g x C)

/-- Peek-column maps. -/
def glance (O : Coat S T) (x A C m J L) {d t} (k : d + O.due x A C m ≤ t) (i : I) :=
  (((X.F m).powSpokes I).capPr J L t i).comp ((O.peekAt x A C m L).capMap J k)

theorem glance_col (O : Coat S T) (k : d + O.due x A C m ≤ t) (z) :
    (fun i => (O.glance x A C m J L k i).f z) =
      (s).capCol J L t (((O.peekAt x A C m L).capMap J k).f z) := rfl


variable {ρ g x A C m} {O : Coat S T}

namespace Cushioned

variable (c : O.Cushioned ρ g)

include c

theorem tech (h : (X.F m).CapGuard e J L)
    (k : d + O.due x A C m ≤ t) (i : d ≤ t) (z) :
    S.Tech ρ A C m ((g.lit m x).capAct (h.capSeen t))
      (across ((X.F m).capUp J L i) (O.cabin x A C m h d z))
      (fun j => (O.glance x A C m J L k j).f z) :=
  (S.tech_iff_roll ρ g x A C m h i _ _).mpr <|
    ((c.license x A C).level m).law_cap ((s).capGuard h) k z

theorem tech_cab (k : d + O.due x A C m ≤ t) (i : d ≤ t) (z) :
    S.Tech ρ A C m ((g.lit m x).capOne L t)
      (across ((X.F m).capUp [e] L i) (O.cab x A C m L d z))
      (fun j => (O.glance x A C m [e] L k j).f z) :=
  c.tech ((X.F m).capGuard_one e L) k i z

end Cushioned
end Coat
end ENV
end OAI.NumberTheory.Langlands.BlochKato.TP
