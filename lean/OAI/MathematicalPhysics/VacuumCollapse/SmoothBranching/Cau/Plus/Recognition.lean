module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TipEnds

/-!
# Recognition in continuous extensions

Conclusion as in the causal reduction theorem (4), “Exhaustion in a continuous
extension” in §3.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cau.Plus

set_option autoImplicit false
@[expose] public section

open Set Filter
open scoped ContDiff Topology

variable {N X : Mfd 4}

/-- An embedding into another spacetime; not necessarily proper image. Even
allow a C¹ atlas in the target and embedding of class C¹. As throughout,
work with Hausdorff second countable manifolds and require time orientation
and that embeddings respect it. -/
structure Extension (g : Lor N) (M : Set N) (G : Lor X) (i : N → X) : Prop where
  continuous : G.GoodOn univ
  iso : g.IsoEmb G 0 M univ i

/-- Locally Hölder for all exponents less than one in charts. Formulated
existentially (chart transitions locally bi-Lipschitz). -/
def AlmostLip (X N : Mfd 4) (S : Set X) (F : X → N) : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 → ∀ x ∈ S,
    ∃ U ∈ 𝓝[S] x, ∃ e f, IsChart X 1 e ∧ IsChart N 1 f ∧ U ⊆ e.source ∧
      MapsTo F U f.source ∧
      ∃ C : ℝ, ∀ y ∈ U, ∀ z ∈ U, dist (f (F y)) (f (F z)) ≤ C * dist (e y) (e z) ^ α

/-- The closure is identified with a relatively open subset
of `P ∩ closure M` containing `M`. -/
structure Recognition (M P : Set N) (i : N → X) (S : Set N)
    (F : X → N) (J : N → X) : Prop where
  subset : S ⊆ P ∩ closure M
  nhds : ∀ x ∈ S, S ∈ 𝓝[P ∩ closure M] x
  id : LeftInvOn F i M
  mapsTo : MapsTo F (closure (i '' M)) S
  mapsTo_inv : MapsTo J S (closure (i '' M))
  inv : InvOn J F (closure (i '' M)) S
  continuous : ContinuousOn F (closure (i '' M))
  continuous_inv : ContinuousOn J S
  almostLip : AlmostLip X N (closure (i '' M)) F
  almostLip_inv : AlmostLip N X S J

/-- Coverage in every extension, and accessibility: for every boundary point
every timelike approach is contained (before its endpoint) in the interior image. -/
def Recognized (g : Lor N) (M P : Set N) : Prop :=
  ∀ {X : Mfd 4} {G : Lor X} {i : N → X}, Extension g M G i →
    (∃ S F J, Recognition M P i S F J) ∧
    G.chronPast univ (closure (i '' M)) ⊆ i '' M

class RecognitionAPI : Prop where
  recognized {N : Mfd 4} {g : Lor N} {M P D : Set N} :
    g.Regular 2 P → g.StronglyCausal P →
    M.Nonempty → IsOpen M → M ⊆ P → g.PastSet P M →
    g.GH M → g.PastComplete M → g.Ends M P D →
    Recognized g M P

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cau.Plus
