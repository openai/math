module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.RPieces
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalRInfinityLands

/-!
# AF collapse: from bridge to infinity

Interface to infinity results (V R2.5–R5).

Having reached the horizon (`Bridge`), in AF we additionally have the
far piece (map `water`), leading to Scri.

Some fields of `Sea`:
* `level_far`: level J on the expanded band off the gate;
* `future`: the far piece keeps all its future, with clock;
* `height`: uniform lower bound on retarded time in the far piece
  in the future of each compact set;
* `compact`: single compact set with the core in its future;
* `access`: can send to the far edge;
* `lands`: timelike launches reach edge or tip;
* `light`: complete null geodesics approach Scri (possibly corner).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter Topology
open Cyl (rad)

namespace Far

/-- Far piece off gate. Width d beyond horizon. -/
def strip (F : Far) (d : ℝ) : Set (X 4) :=
  {x | x 0 ∈ Ioo (-F.gate) 0 ∧ 1 - d < rad x}

/-- Far piece off gate, up to and including the horizon. -/
def incl (F : Far) : Set (X 4) :=
  {x | x 0 ∈ Ioo (-F.gate) 0 ∧ 1 ≤ rad x}

end Far

namespace Bridge

variable {S : ST} (B : Bridge S)

/-- Exhaustion plus geometry and access to the final piece. -/
structure Sea (base : Set S) (P : CollapsePatch S) (J : ℕ) (ev : S → ℝ → Prop)
    (F : Far) (d : ℝ) (water : X 4 → B.world) : Prop extends B.Portal base 0 J, B.Reaches ev where
  exhaust : B.region = S.J base
  far : F.OK d
  level_far : (ST.coord (F.strip d) F.g).Level J
  closedPiece : (F.world preBand).ClosedPiece B.world 40 water
  open_far : RelOpen B.world.pts (water '' F.incl)
  edge_far : ∀ x ∈ F.region preBand, water x ∈ B.edge ↔ rad x = 1
  offFoot : ∀ x ∈ F.region preBand, water x ∉ B.foot
  future : ∀ ⦃x q⦄, x ∈ F.region preBand → B.world.Le (water x) q →
    ∃ y ∈ F.region preBand, water y = q ∧ x 0 ≤ y 0
  height : ∀ K ⊆ S.pts, IsCompact K →
    ∃ c, ∀ p ∈ K, ∀ x ∈ F.region preBand, 1 < rad x → S.Le p (B.into (water x)) → c ≤ ret x
  located : ∀ ⦃p τ⦄, ev p τ → P.Located p τ
  compact : ∃ K ⊆ base, IsCompact K ∧ ∀ p τ, P.Located p τ → p ∈ S.J K
  escape : P.Escape
  not_far : ∀ x ∈ F.region preBand, 1 < rad x → ∀ τ, ¬ P.Located (B.into (water x)) τ
  access : ∀ p ∈ B.inside, ∃ x ∈ F.incl, rad x = 1 ∧ B.world.Lt p (water x)
  lands : ∀ u ∈ S.launch base, B.Lands u B.edge ∨
    P.ToTip (S.shoot u.base u.vec) (S.times u.base u.vec)
  light : ∀ {I : Set ℝ} {x : ℝ → S} {v : ℝ → X 4}, I.OrdConnected → ¬ BddAbove I →
    S.Geodesic x v I → (∀ t ∈ I, S.Lightlike (x t) (v t)) →
    ∃ p ∈ F.domain 0, p 0 = 0 ∧ ∃ z, Tendsto z atTop (𝓝 p) ∧
      ∀ᶠ t in atTop, z t ∈ F.strip 0 ∧ B.into (water (z t)) = x t

end Bridge

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global
