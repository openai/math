module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRSOutwardExactCoreRooms
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.OutwardExactSleeve
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRSOutwardExactShape

/-!
# Shape-gauge estimates for the passage between cylinder and chambers

The maps `sector` and `sleeve` viewing a spacetime field from a chamber or vice
versa. On echoed fields, or unit-multiplier twisted fields, these transport
Sobolev norms up to losses polynomial in period. Support and inverse-on-band
facts for these maps are separate.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section
noncomputable section

section
namespace PRS.Outward.Exact

open Set Filter Ultra Cyl
open scoped ContDiff Topology FastInstances

class Pane : Prop where
  room_sector
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {R b} [GRel R b] {a : Hy ℝ} {p : Hy ℕ} {s : ℕ} {S : Hy (Set (V 4))}
    {f : Hy (V 4 → E)} (h : GBound R (room p S s) f a)
    (hp : Ev (0 < p)) (hc : Nat.cast p ≲[b] 1) (hs : 8 ≤ s) (d : Bool) :
    GBound R (shapeR (shift p) s) (sector d f) a
  room_sleeve
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {R b} [GRel R b] {a : Hy ℝ} {p : Hy ℕ} {s : ℕ}
    {u : Hy (Ground E)} (h : GBound R (shapeR (shift p) s) u a)
    (hp : Ev (0 < p)) (hc : Nat.cast p ≲[b] 1) (hs : 8 ≤ s) (d : Bool) :
    GBound R (room p univ s) (sleeve d u) a
  rooms_sector
    {ι : Type} [Fintype ι] {R b} [GRel R b] {a : Hy ℝ} {p : Hy ℕ} {s : ℕ}
    {z : Hy Circle} {S : Hy (Set (V 4))}
    {f : Hy (Fin 2 → V 4 → ι → ℝ)} (h : GBound R (rooms p z S s) f a)
    (hp : Ev (0 < p)) (hc : Nat.cast p ≲[b] 1) (hs : 8 ≤ s) (d : Bool) :
    GBound R (shape (shift p) z s) (spin (fun i => sector d (f i))) a
  rooms_sleeve
    {ι : Type} [Fintype ι] {R b} [GRel R b] {a : Hy ℝ} {p : Hy ℕ} {s : ℕ}
    {z : Hy Circle} {u : Hy (Ground (ι → ℂ))} (h : GBound R (shape (shift p) z s) u a)
    (hp : Ev (0 < p)) (hc : Nat.cast p ≲[b] 1) (hs : 8 ≤ s) (d : Bool) :
    GBound R (rooms p z univ s) (fun i => sleeve d (spin.symm u i)) a

end PRS.Outward.Exact
end

namespace Ultra.GBound

export PRS.Outward.Exact.Pane (room_sector room_sleeve rooms_sector rooms_sleeve)

end Ultra.GBound

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
