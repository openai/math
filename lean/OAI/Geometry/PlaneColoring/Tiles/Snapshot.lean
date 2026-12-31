module

public import OAI.Geometry.PlaneColoring.Carrier.Properties
public import OAI.Geometry.PlaneColoring.CarrierSampling

/-!
# Snapshot

A snapshot is one sample of stamps (comparison rows) on the grid. Every
face is *authenticated* at one site by three token representatives in its
palette. This is enough even near centers provided we additionally recover
the actual center junctions with multiplicity exactly one, and know which
vertices sampled center stamps.
-/

@[expose] public section
noncomputable section

namespace OAI.Geometry.PlaneColoring.Tiles

open Grid Set

variable {P : Post}

def Corner (C : Carrier P) (x : ℂ) : Prop :=
  ∃ c ∈ C.pal x, P.Center c ∧ ∃ s ∈ C.pal x, ∃ t ∈ C.pal x,
    P.color c ≠ P.color s ∧ P.color c ≠ P.color t ∧ P.color s ≠ P.color t

/-- Patches and comparison. -/
structure Prep (C : Carrier P) (δ : ℝ) where
  patches : Set (Set ℂ)
  patch_open {u} : u ∈ patches → IsOpen u
  patch_unique {u v x} : u ∈ patches → v ∈ patches → x ∈ u → x ∈ v → u = v
  B : P.Comparison δ
  controls : P.Controls B C.pal (⋃₀ patches)
  patch_diam {u x y} : u ∈ patches → x ∈ u → y ∈ u → dist (C.proj x) (C.proj y) < δ
  patch_palette {u} : u ∈ patches → ∃ I : Finset Color, I.card ≤ 3 ∧
    ∀ ⦃x t⦄, x ∈ u → t ∈ C.pal x → P.color t ∈ I
  patch_firm {u x y s t w} : u ∈ patches → x ∈ u → y ∈ u →
    s ∈ C.pal x → t ∈ C.pal y → P.color s = P.color t → P.Firm w →
    B.b s w = B.b t w

structure Snapshot (C : Carrier P) (δ : ℝ) extends Prep C δ where
  posδ : 0 < δ
  smallδ : δ < 1/100000
  close : C.Close δ
  h : ℂ ≃ₜ ℂ
  radial (x) : ∃ t : ℝ, 0 < t ∧ h x = t • x
  mesh {x y} : dist x y ≤ 8 → dist (h x) (h y) < δ
  tok : V → P.Token
  site : Face → ℂ
  site_near (f i) : dist (h (pt (f.vert i))) (C.proj (site f)) < 2*δ
  site_patch {f u} : u ∈ patches → site f ∈ u → ∀ i, h (pt (f.vert i)) ∈ u
  rep : Face → Fin 3 → P.Token
  rep_mem (f i) : rep f i ∈ C.pal (site f)
  row (f i) : B.b (rep f i) = B.b (tok (f.vert i))
  center_box {c} : P.Center c → ∀ v, tok v = c ↔ ∃ y ∈ box v, c ∈ C.pal (h y)
  light_box {v y} : y ∈ box v → h y ∈ C.light → P.Light (tok v)
  corner {x} : Corner C x →
    ∃! f, site f = x ∧ Function.Injective (fun i => P.color (tok (f.vert i)))

end OAI.Geometry.PlaneColoring.Tiles
