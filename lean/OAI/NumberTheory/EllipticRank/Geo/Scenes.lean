module

public import OAI.NumberTheory.EllipticRank.Geo.Cast

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

open FW Housing
open scoped Stage Layer Shape Rise Classical

variable {p : Stage}

open Rise
namespace Step
variable (f : Step p)

variable {σ : Design p} {b : Batch p}
  {i i' : f.Columns} {r r' : f.Rows} {j j' : f.Patch} {u : f.r.YID}
  {x x' z z' : Slot p} {y y' : Label p}

theorem tiles_west (h : x ∈ f.tilesX σ b i j) : f.west σ b x := by
  obtain ⟨o,s,d,a,k⟩ := h
  have e : f.pass x.node.tape = j.1.1 := congrArg Prod.fst a
  refine ⟨o,⟨s, d.trans_lt i.isLt⟩,j.2,?_⟩
  rw [e]; exact k

theorem tiles_east (h : z ∈ f.tilesZ σ b r j) : f.east σ b z := by
  obtain ⟨o,s,d,-,k⟩ := h
  exact ⟨o,⟨s,d.trans_lt r.isLt⟩, f.r.keepZ_iff.mpr ⟨j.2,k⟩⟩

theorem west_tiles (h : f.west σ b x) : ∃ i j, x ∈ f.tilesX σ b i j := by
  obtain ⟨o,⟨s,d⟩,j,k⟩ := h
  exact ⟨⟨_,d⟩,(f.strand x.node,j),o,s,rfl,rfl,k⟩

theorem interchange_x (h : x ∈ f.tilesX σ b i j) (h' : x' ∈ f.tilesX σ b i j)
    (e : f.Passes σ b x y z) : f.Passes σ b x' y z := by
  obtain ⟨v,p,d,t⟩ := e.address
  exact ⟨f.tiles_west h', e.right,
    h'.2.2.2.1.trans (h.2.2.2.1.symm.trans e.shared),
    v,p,h'.2.2.1.trans (h.2.2.1.symm.trans d),t⟩

theorem interchange_z (h : z ∈ f.tilesZ σ b r j) (h' : z' ∈ f.tilesZ σ b r j)
    (e : f.Passes σ b x y z) : f.Passes σ b x y z' := by
  obtain ⟨v,p,d,t⟩ := e.address
  exact ⟨e.left,f.tiles_east h',
    e.shared.trans (h.2.2.2.1.trans h'.2.2.2.1.symm),
    v,p,d,h'.2.2.1.trans (h.2.2.1.symm.trans t)⟩

theorem interchange_y (h : y ∈ f.tilesY b r i u) (h' : y' ∈ f.tilesY b r i u)
    (e : f.Passes σ b x y z) : f.Passes σ b x y' z := by
  obtain ⟨d,rfl⟩ := h
  obtain ⟨d',rfl⟩ := h'
  obtain ⟨v,p,vx,vz⟩ := e.address
  cases f.fuel_inj b p
  exact ⟨e.left,e.right,e.shared,_,rfl,vx,vz⟩

theorem match_tile (hx : x ∈ f.tilesX σ b i j) (hy : y ∈ f.tilesY b r i u)
    (hz : z ∈ f.tilesZ σ b r j) : f.Passes σ b x y z := by
  obtain ⟨d,rfl⟩ := hy
  exact ⟨f.tiles_west hx,f.tiles_east hz,hx.2.2.2.1.trans hz.2.2.2.1.symm,_,rfl,
    hx.2.2.1,hz.2.2.1⟩

/-- Contributing groups force same strand and consistent columns and rows. -/
theorem compatibility (h : (f.lamp σ b).Touches (f.beam σ b) i j r i' u r' j') :
    i = i' ∧ r = r' ∧ j.1 = j'.1 := by
  obtain ⟨x,hx,y,⟨d,rfl⟩,z,hz,e⟩ := h
  obtain ⟨v,p,vx,vz⟩ := e.address
  cases f.fuel_inj b p
  exact ⟨Fin.ext (hx.2.2.1.symm.trans vx), Fin.ext (vz.symm.trans hz.2.2.1),
    hx.2.2.2.1.symm.trans (e.shared.trans hz.2.2.2.1)⟩

/-- Thus can apply a score argument within a strand; panel selection. -/
theorem select
    (h : (f.lamp σ b).Touches (f.beam σ b) i j r i' u r' j')
    (a d)
    (ha : (((f.lamp σ b).rx j).core p.e.margin).Mem a)
    (hd : (((f.lamp σ b).ry u).core p.e.margin).Mem d)
    (hz : (((f.lamp σ b).rz j').core p.e.margin).Mem (a+d))
    (le : (f.lamp σ b).fx j a + (f.lamp σ b).fy u d ≤ (f.lamp σ b).fz j' (a+d)) :
    i = i' ∧ r = r' ∧ j = j' ∧ f.tile j = u := by
  obtain ⟨e1,e2,st⟩ := f.compatibility h
  refine ⟨e1,e2,?_⟩
  have z : Inside f.r.row (f.r.cz σ j'.2) (f.normZ b.1.1 (a+d)) := by
    intro m
    apply (f.core_z σ b hz m).trans
    gcongr
    exact mul_le_of_le_one_left (by rises) (sub_le_self _ (by rises))
  dsimp only [lamp] at le
  rw [←st] at le
  obtain ⟨pair,tile⟩ := f.r.select (f.core_x σ b ha) (f.core_y σ b hd) z (f.norm_sum ..)
    (by linarith only [le])
  exact ⟨Prod.ext st pair,tile⟩

theorem score_add (σ b) (j : f.Patch) (a d) :
    (f.lamp σ b).fx j a + (f.lamp σ b).fy (f.tile j) d = (f.lamp σ b).fz j (a+d) := by
  dsimp only [lamp,tile]
  rw [f.norm_sum _ a d, f.r.xScore_add]
  abel

end Step
end OAI.NumberTheory.EllipticRank.Geo
