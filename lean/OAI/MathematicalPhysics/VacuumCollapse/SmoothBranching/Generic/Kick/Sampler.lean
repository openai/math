module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Entrance
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Kick.Song
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Cover

/-!
# Firing cap with a pool of sample rays

Use a volley a little before a link cut for the sensor test.
On each of a finite set of rays sampled from this firing cap,
we can *again* test by a private volley a little earlier. This
second test supports genericity properties of the label map.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Kick

set_option autoImplicit false

@[expose] public section
noncomputable section

open Stab Code Hb Bichar Set Filter Topology

def LinkRest (u : Arena) (p : Page) (l : Link) (A : ℝ) : Backdrop :=
  fun S =>
    Cover u.panel.j (u.star p).site.program {Socket.link l .unstable}ᶜ (u.star p).I S ∧
    ∀ t, t ≤ A → (u.star p).site.program.point (u.star p).I (.link l) t ∈ S

def SampleRest (u : Arena) (p : Page) (e : V 4) (Q : Finset (V 3)) (target : V 3)
    (B : ℝ) : Backdrop :=
  fun S =>
    Cover u.panel.j (u.star p).site.program univ (u.star p).I S ∧
    ∀ q ∈ Q, ∀ t, t ≤ e 0 → (q = target → t ≤ B) →
      tx t (ray (u.star p).I (e 0) (sp e, q) t).1 ∈ S

section
variable [Tracks]

structure Batch (u : Arena) (p : Page) (e : V 4) (Q : Finset (V 3)) : Prop where
  spot : ∀ q ∈ Q, Spot (u.star p).toTake u.R e q
  past : ∀ q ∈ Q, ∀ t ≤ e 0, Through (u.star p).I keyhole (e 0) (sp e, q) t
  sample : ∀ q ∈ Q, ∀ᶠ B in 𝓝[<] (e 0), ∃ t U,
    SkyVolley u p (SampleRest u p e Q q B) ⟨(u.star p).I, e 0, B, (sp e, q), t⟩ U

def Pool (u : Arena) (p : Page) (e : V 4) (U : Set (V 3)) : Prop :=
  ∀ Q : Finset (V 3), InjOn dir (Q : Set (V 3)) →
    (∀ q ∈ Q, dir q ∈ dir '' U) → Batch u p e Q

end

class SamplerAPI [Tracks] [Stadium] : Prop where
  link {u : Arena} {p : Page} {l : Link} :
    u.Good → u.Has p → l ∈ u.panel.j.c.links →
      let v := u.star p
      let w := Cord.link l
      let B := v.site.program.time w
      ∀ᶠ A in 𝓝[<] B, ∀ z : Bichar.Phase, normed z = v.site.program.along v.I w A →
        ∃ t U,
          let d : Passage := ⟨v.I, A, B, z, t⟩
          SkyVolley u p (LinkRest u p l A) d U ∧ Pool u p d.event U

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Kick
