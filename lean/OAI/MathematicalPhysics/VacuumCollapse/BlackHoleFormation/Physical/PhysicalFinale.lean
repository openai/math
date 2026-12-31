module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Deck

/-!
# Raw late and boundary package

Here `m` is used on the late cylinder only (and is the input for optics);
`h` is the conformal metric in the FF chart, covering that cylinder and
the whole face. A Finale populates the late/boundary part of the deck
once that chart is embedded.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical

set_option autoImplicit false
noncomputable section

open SmoothBranching

open Set Filter Topology SmoothBranching.Cau.Plus Kerr

structure Stamps where
  e : ℝ × sph 2 → V 4
  scale : V 4 → ℝ
  lab : sph 2 ≃ₜ sph 2
  tau : sph 2 → ℝ ≃o ℝ

namespace Stamps

/-- Dummy collar for stating frame compatibility (only `h.mat` and
normal along the face are used). -/
def collar (R : ℝ) (h : Lor (flat 4)) : Collar (flat 4) :=
  ⟨h, h, fun z => x z / R, ∅, {z | x z = 0}⟩

def bondi (s : Stamps) : Bondi (flat 4) :=
  ⟨s.e, fun _ => ⊤, s.scale⟩

structure Valid (s : Stamps) (R : ℝ) (h : Lor (flat 4)) : Prop where
  frame : s.bondi.Frame (collar R h)
  coord (p : ℝ × sph 2) :
    s.e p = Scri.toFace h.mat 0 (s.tau p.2 p.1) (s.lab p.2).val
  zero (n) : s.tau n 0 = 0
  rest_rate (ε : ℝ) : 0 < ε → ∀ᶠ t in atTop, ∀ n,
    |(s.tau n).symm t / t - R| ≤ ε
  rest_angle (ε : ℝ) : 0 < ε → ∀ᶠ t in atTop, ∀ n,
    ‖ang (s.e ((s.tau n).symm t, n)) - n.val‖ ≤ ε

def choice (R : ℝ) (h : Lor (flat 4)) : Stamps :=
  have : Nonempty Stamps := ⟨⟨0, 0, .refl _, fun _ => .refl _⟩⟩
  Classical.epsilon (Valid · R h)

end Stamps

structure Finale (R : ℝ) (m : V 4 → Mat 4 4) (h : Lor (flat 4)) : Prop where
  R_pos : 0 < R
  agree (z) : z ∈ (stage m).dom → h.cone =ᶠ[𝓝 z] (stage m).lor.cone
  ambient : (stage m).dom ⊆ (stage m).ambient
  out : (stage m).Outflow
  air : ∃ M, Scri.Air 2 M h.mat univ
  future (z) : x z = 0 → h.causal z (Scri.normal h.mat z)
  stamps : ∃ s : Stamps, s.Valid R h

namespace Finale

variable (S : Scene)
  (R : ℝ) (m : V 4 → Mat 4 4) (h : Lor (flat 4))
  (c : OpenPartialHomeomorph S.N (V 4)) (f : V 3 → ℝ)

def deck : Deck S where
  c := c
  m := m
  f := f
  R := R
  e := c.symm ∘ (Stamps.choice R h).e
  scale := (Stamps.choice R h).scale ∘ c
  lab := (Stamps.choice R h).lab
  tau := (Stamps.choice R h).tau

/-- FF embedded on the face. -/
structure Face (S : Scene) (R : ℝ) (h : Lor (flat 4))
    (c : OpenPartialHomeomorph S.N (V 4)) : Prop where
  chart : IsChart S.N 41 c
  target (z : V 4) : x z = 0 → z ∈ c.target
  metric (z) : x z = 0 → (S.h.inChart c).cone =ᶠ[𝓝 z] h.cone
  omega (z) : x z = 0 →
    S.Ω ∘ c.symm =ᶠ[𝓝 z] fun p => x p / R

class API : Prop where
  light {S : Scene} {R m h c} :
    Finale R m h → Face S R h c →
    ∀ z, x z = 0 →
      let p := c.symm z
      (S.h.cone p).Good →
      S.h.causal p (S.normal p) ∧ bil (S.h.mat p) (S.normal p) (S.normal p) = 0 ∧ S.normal p ≠ 0
  ok {S : Scene} {R m h c f} :
    Finale R m h → Face S R h c → S.Shape → (deck S R m h c f).Late →
    S.scri = c.symm '' {z | x z = 0} →
    S.scri ∩ S.E ⊆ S.E0 →
    (deck S R m h c f).Ok

end Finale

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical
