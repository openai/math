module

public import OAI.Geometry.PlaneColoring.CornerDisk.CarrierTree
public import OAI.Geometry.PlaneColoring.Cover.TieSignatures

/-! Interface: local resolution of a corner. -/

@[expose] public section
open Set Filter _root_.Topology

namespace OAI.Geometry.PlaneColoring.Cover.CarrierBuild
open CornerDisk

/-- Color palette in a corner disk, empty outside. -/
structure Resolution (H : Cover) (v : ℂ) (r : ℝ) where
  south : Color
  narrow : south ∈ H.narrow v
  pal : ℂ → Palette
  occupied {x} : (pal x).Nonempty ↔ dist x v ≤ 2*r
  closed (a) : IsClosed {x | a ∈ pal x}
  legal (x) : H.Legal v (pal x)
  rim {a t} : a ∈ H.M v → H.Hull v a t → a ∈ pal (v + (2*r) • ray t)
  connected : IsConnected {x | south ∈ pal x}
  junction {b c} : H.narrow v = {south,b} → c ∈ H.wide v →
    ∃! x, south ∈ pal x ∧ b ∈ pal x ∧ c ∈ pal x
  cross {b c x} : H.narrow v = {south,b} → c ∈ H.wide v →
    south ∈ pal x → b ∈ pal x → c ∈ pal x →
    dist x v < 2*r ∧ Cross (fun y a => a ∈ pal y) x south b c

end OAI.Geometry.PlaneColoring.Cover.CarrierBuild
