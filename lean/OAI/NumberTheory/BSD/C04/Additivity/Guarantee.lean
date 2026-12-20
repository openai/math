module
public import OAI.NumberTheory.BSD.C04.E.Vertical
public import OAI.NumberTheory.BSD.C04.Cells.TapeLim
public import OAI.NumberTheory.BSD.C04.Down.Limit

@[expose] public section
noncomputable section
open Filter Topology OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC

namespace OAI.NumberTheory.BSD.C04.Additivity

open C02

/-- Both price guarantees on every fixed age rectangle, box, tint,
and vertical labels defined over the tint field. The box rank for
CostAdd counts the full untinted box. -/
def Guarantee (E : Geo) (C₀ C : ℝ) (T : AgeError.Input) : Prop :=
  ∀ {ι : Type} {u : Ultrafilter ι} [UFree u] {k : ι → ℝ} {K : ι → NF}
    {s : ι → Scale} {H : ∀ i, Hub C₀ (s i) (K i)} {X : ∀ i, Coord (s i)} {w V}
    (M : TapeLim u H X w k)
    (_hv : Tendsto (fun i => k i * (X i).vol (K i)) u (𝓝 V))
    {α : Type} [Fintype α] {a : α → ℝ}
    (l : ∀ i, Layout (X i) a)
    (B : Box) (c : Tint) (P : α → Pt)
    (_hw : B.m ≤ w)
    (_hP : ∀ j, P j ∈ ShaFiniteness.Defined E c.F.field),
      let D := M.r₁.down fun i => (H i).vdown E (l i) w B c P
      D.CostBound M.a.ht (fun x => ageBound E C w B.band x c.F.field a P) ∧
      D.CostAdd M.a.ht (V * B.m) w (T a P c.F.field B)

class AddAPI : Prop where
  guarantee (E : Geo) (C₀ : ℝ) (hC₀ : 0 ≤ C₀) :
    ∃ C ≥ 0, ∃ T, Guarantee E C₀ C T

export AddAPI (guarantee)

end OAI.NumberTheory.BSD.C04.Additivity
