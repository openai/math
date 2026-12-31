module

public import OAI.Geometry.PlaneColoring.Carrier
public import OAI.Geometry.PlaneColoring.AlgebraicSkeleton
import OAI.Geometry.PlaneColoring.Post.Seed.SkeletonSurvival
import OAI.Geometry.PlaneColoring.SkeletonShield
import OAI.Geometry.PlaneColoring.GridSampling

namespace OAI.Geometry.PlaneColoring
open Filter _root_.Topology

private theorem assemble {P : Post} {t} {C : Carrier P} {A : Atlas} (m : Sampling C A)
    (R : Radials A (P := P) t) (s : A.Stable R.hub) (p : R.star.period = 5) :
    Nonempty Skeleton := by
  obtain ⟨l,inj,miss,ok⟩ := R.pentagon s p
  obtain ⟨df,_⟩ := A.edge_inc (R.ray s 0).2
  exact ⟨{
    V := A.Tile
    F := A.Sys
    color := A.label
    Adj := A.Edge
    Inc := A.Inc
    Near := A.Near
    colors := A.colors
    wt := A.wt
    finite_adj v := (A.finite_link v).subset (fun _ h => h.1)
    finite_inc f := (A.finite_occurs f).subset (fun _ h => h.1)
    finite_faces v := (A.finite_systems v).subset (fun _ h => h.1)
    finite_near := A.finite_near
    adj_symm := A.edge_symm
    adj_color h := A.link_label h.1
    adj_inc := A.edge_inc
    card_colors := A.card_colors
    mem_colors := A.mem_colors
    near_refl := A.near_refl
    near_symm := A.near_symm
    near_color := A.near_label
    wt_ne := A.wt_ne
    wt_anti := A.wt_anti
    wt_vertex := A.wt_vertex
    wt_edge := A.wt_edge

    Center := A.CenterS
    turn c := Equiv.ofBijective _ (m.turn_bij c)
    opp c := (m.opp_invol c).toPerm
    fan := A.face df
    center_neighbor h := by
      obtain ⟨v,hv⟩ := A.stable_active h.2
      exact ⟨v,hv,h.2⟩
    center_near h := A.center_near h.1
    no_center h e h' := A.center_link h.1 e.1 h'.1
    turn_fixed h := A.turn_fixed (fun r => h r.2)
    turn_adj := A.turn_adj
    turn_trans := m.turn_trans
    turn_neighbor h e := A.turn_neighbor ⟨h,e⟩
    turn_color := m.turn_color
    turn_two := m.turn_two
    opp_fixed h := A.opp_fixed (fun r => h r.2)
    opp_adj := A.opp_adj
    opp_ne := m.opp_ne
    opp_invol := m.opp_invol
    opp_color := A.opp_color
    opp_turn := m.opp_turn
    fan_inc h e := (A.face_fan df ⟨h,e⟩).inc _
    fan_wt h e := (A.face_fan df ⟨h,e⟩).wt
    is_fan := m.is_fan df

    compare e hx hy a b := ⟨m.adjusted e hx hy a b,m.adjusted (A.edge_symm e) hy hx b a⟩
    shield := m.excludes
    seed := ⟨R.hub,l,⟨R.center,s⟩,inj,miss,ok⟩
    infinite h := A.infinite_edge h.2
  }⟩

/-- Skeleton for the Voice/Orbit argument. -/
public theorem Post.Seed.skeleton {P : Post} {c} (seed : P.Seed c) (hc : P.HasCarriers) :
    Nonempty Skeleton := by
  have small : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ ∧ δ < 1/100000 :=
    Ioo_mem_nhdsGT (by norm_num)
  obtain ⟨δ,⟨pos,lt⟩,survives⟩ :=
    (small.and (seed.survives.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨C,hC⟩ := hc δ pos
  obtain ⟨A,scale,⟨m⟩⟩ := C.sample pos lt hC
  exact assemble m (m.fan c seed.center) (survives m scale) (seed.period _)

/-- Bounded light components for the two-hole argument. -/
public theorem Carrier.light_diam {P} (C : Carrier P) (hc : C.Close (1/1000000))
    (s : Set ℂ) (hs : IsPreconnected s) (hl : ∀ x ∈ s, ∃ t ∈ C.pal x, P.Light t) :
    ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ 3 := by
  obtain ⟨A,_,⟨m⟩⟩ := C.sample (by norm_num) (by norm_num) hc
  apply A.diam_misses hs
  intro x hx
  obtain ⟨t,mem,lt⟩ := hl x hx
  exact m.light mem lt

end OAI.Geometry.PlaneColoring
