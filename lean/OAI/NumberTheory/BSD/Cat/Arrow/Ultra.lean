module
public import OAI.NumberTheory.BSD.Cat.Arrow.Rank
public import OAI.NumberTheory.BSD.Cat.Ultra.Limit

public section
namespace OAI.NumberTheory.ShaFiniteness.Stage.Transport.Limit
open Obj Filter
open scoped Topology

variable {ι : Type*} {C : ι → Stage} {D : Stage} {P : Transport C D} [P.Exact]
variable {X Y : ∀ i, (C i).Obj} {x y : D.Obj} {l : P.Link X x} {m : P.Link Y y}
variable {u : Ultrafilter ι} {s : ι → ℝ}
variable {f : ∀ i, X i ⟶ₒ Y i} {g : x ⟶ₒ y}

/-- Ranks of linked arrows converge, after any scaling. -/
theorem tendsto_rk (h : P.Limit u s) (k : l.relHom m f g) :
    Tendsto (fun i => s i * (f i).rk) u (𝓝 g.rk) :=
  h.tendsto_len k.range

theorem tendsto_rk_unscaled (h : P.Limit u) (k : l.relHom m f g) :
    Tendsto (fun i => (f i).rk) u (𝓝 g.rk) := by
  simpa only [Pi.one_apply, one_mul] using h.tendsto_rk k

end OAI.NumberTheory.ShaFiniteness.Stage.Transport.Limit
