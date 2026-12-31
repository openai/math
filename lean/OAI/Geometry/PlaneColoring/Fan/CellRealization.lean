module

public import OAI.Geometry.PlaneColoring.Fan.NeighborRealization
public import OAI.Geometry.PlaneColoring.Fan.SplittingAtRail
public import OAI.Geometry.PlaneColoring.Fan.Frame.ProofSemicircles
public import OAI.Geometry.PlaneColoring.Fan.Schema.Cell

/-! # Realizing the cell rules -/

open OAI.Tactic

@[expose] public section
noncomputable section
namespace OAI.Geometry.PlaneColoring.Fan
open Set Filter _root_.Topology
open scoped InnerProductSpace

open FiniteModel Schema

variable {H : Cover} {l : Lot} {d : D}

lemma D.ok.back (hd : d.ok l) (t : Bool) : (Schema.back d t).ok l :=
  hd.flip _

namespace Frame

variable (f : Frame H l)

def trial (x : ℂ) (d : D) (t : Bool) : Filter ℂ :=
  scan x ((f.phase d.j).ultra t) (fun ε => shift (f.angle d) t ε + 3/2)

def part (x : ℂ) (d : D) (h : Tag) : Filter ℂ :=
  if h = thin then Cut.thin x (f.angle d)
  else if h.getLsbD 2 then f.trial x d (h.getLsbD 0)
  else Cut.half x (f.angle d) (h.getLsbD 1) (h.getLsbD 0)

def patch (x : ℂ) (k : Bin) (h : Tag) : Filter ℂ :=
  if h = whole then wedge x (f.bin k) else f.part x k.dir h

lemma patch_ok (x : ℂ) {k : Bin} (hk : k.ok l) (h : Tag) : Patch x (f.patch x k h) := by
  rw [patch]
  split
  · exact wedge_patch x ⟨f.bin_nonempty hk,f.bin_preconnected k⟩
  rw [part]
  split
  · exact .thin ..
  split
  · exact scan_patch ..
  · exact .half ..

lemma patch_broad (x : ℂ) {k : Bin} (hk : k.ok l) {h} (nt : h ≠ thin) :
    Broad x (f.patch x k h) := by
  rw [patch]
  split
  · exact wedge_broad x (f.bin_nonempty hk)
  rw [part, ite_eq_right nt]
  split
  · exact scan_broad _ _ _
  · exact Cut.broad_half _ _ _ _

lemma part_half (x d t u) : f.part x d (half t u) = Cut.half x (f.angle d) t u := by
  cases t <;> cases u <;> rfl

lemma part_thin (x d) : f.part x d thin = Cut.thin x (f.angle d) := rfl

lemma part_test (x d t) : f.part x d (test t) = f.trial x d t := by cases t <;> rfl

lemma patch_whole (x k) : f.patch x k whole = wedge x (f.bin k) := rfl

lemma patch_even (x) (d : D) :
    f.patch x d.even whole = beam x (f.angle d + 3/2) := by
  rw [patch_whole, bin_even, wedge_singleton]

lemma patch_half (x) (d : D) (t u) :
    f.patch x d.even (half t u) = Cut.half x (f.angle d) t u := by
  rw [patch, ite_eq_right (by cases t <;> cases u <;> decide), D.even_dir, part_half]

lemma patch_thin (x) (d : D) :
    f.patch x d.even thin = Cut.thin x (f.angle d) := by
  rw [patch, ite_eq_right (by decide), D.even_dir, part_thin]

lemma patch_test (x) (d : D) (t) :
    f.patch x d.even (test t) = f.trial x d t := by
  rw [patch, ite_eq_right (by cases t <;> decide), D.even_dir, part_test]

lemma ray_flip (hd : d.ok l) (t) :
    ray (f.angle (d.flip t)) = if t then -ray (f.angle d) else ray (f.angle d) := by
  cases t
  · rfl
  · exact f.ray_angle_opp hd

lemma ray_back (hd : d.ok l) (t) :
    ray (f.angle (back d t)) = if t then ray (f.angle d) else -ray (f.angle d) := by
  cases t
  · exact f.ray_angle_opp hd
  · rfl

end Frame

namespace Model
variable {s : Stage} (m : Model H s) {v : V}

def cell : Cell s where
  toNeighbor := m.neighbor
  partY i v d h a := Seen H ((m.frame i).part (m.point i v) d h) (color a)
  partH i v d h a := Runs H (m.point i v) ((m.frame i).part (m.point i v) d h) (color a)
  patchE i v k h p := Meets H ((m.frame i).patch (m.point i v) k h) (palette p)
  mixed i v k h := Mixed H ((m.frame i).patch (m.point i v) k h)

lemma patchY_eq :
    m.cell.patchY = fun i v k h a =>
      Seen H ((m.frame i).patch (m.point i v) k h) (color a) := by
  funext i v k h a
  rw [Cell.patchY, Frame.patch]
  split
  · rw [Seen,frequently_wedge]; rfl
  · rfl

lemma patchH_eq :
    m.cell.patchH = fun i v k h a =>
      Runs H (m.point i v) ((m.frame i).patch (m.point i v) k h) (color a) := by
  funext i v k h a
  rw [Cell.patchH, Frame.patch]
  split
  · rw [Runs,frequently_wedge]; rfl
  · rfl

lemma part_fixed (i i') (hd : d.fixed s.lot) (x h) :
    (m.frame i).part x d h = (m.frame i').part x d h := by
  unfold Frame.part Frame.trial
  rw [m.angle_fixed i i' hd, m.phase_fixed i i' hd]

lemma patch_fixed (i i') {k : Bin} (he : k.gap = false) (hk : k.dir.fixed s.lot) (x h) :
    (m.frame i).patch x k h = (m.frame i').patch x k h := by
  have hb : (m.frame i).bin k = (m.frame i').bin k := by
    simp [Frame.bin,he,m.angle_fixed i i' hk]
  rw [Frame.patch,Frame.patch,hb,m.part_fixed i i' hk]

lemma arrives_cut (i) (hs : Step s.lot v d) (t) :
    Arrives (m.point i (v.step (d.flip t))) ((m.frame i).angle (back d t)) t
      (m.point i v) ((m.frame i).angle d) := by
  rw [m.point_step i hs.1 (hs.2.flip t), (m.frame i).ray_flip hs.2]
  refine ⟨?_,rfl⟩
  rw [(m.frame i).ray_back hs.2]
  split <;> abel

private lemma inner_def (f : Frame H l) (k p) :
    f.InInner k p ↔ ∃ b : Bin, (b.ok l ∧ k.inner b) ∧ f.InBin b p := by
  simp only [Frame.InInner,and_assoc]

private lemma only_if {l : Filter ℂ} {a : C}
    (hn : ¬ AnyOther a (fun b => Seen H l (color b))) :
    ∀ b, Seen H l b → b = color a := by
  intro b h
  by_contra ne
  exact hn (.intro b ne (by simpa))

private lemma mem_iff_tangent {x a} :
    a ∈ H.M x ↔ ∃ t, H.Tangent x a t :=
  ⟨Cover.tangent_of_mem,fun ⟨_,h⟩ => h.mem⟩

lemma cell_rules [H.Good] : CellRules m.cell := by
  constructor
  case prev => exact m.neighbor_rules
  all_goals
    try rw [patchY_eq]
    try rw [patchH_eq]
    dsimp only [Stage.Rigid,Stage.All,cell,Cell.core,Cell.arrivingE,neighbor,vertex,view,rail]
  case rigid_partY | rigid_partH =>
    rintro v d h a ⟨hv,hd⟩ i j
    rw [m.point_fixed i j hv, m.part_fixed i j hd.1]
  case rigid_patchE =>
    rintro v k h p ⟨hv,he,hk⟩ i j
    rw [m.point_fixed i j hv, m.patch_fixed i j he hk.1]
  case rigid_mixed =>
    rintro v k h ⟨hv,he,hk⟩ i j
    rw [m.point_fixed i j hv, m.patch_fixed i j he hk.1]

  case patch_nonempty =>
    intro v k h g i
    obtain ⟨a,ha⟩ := ((m.frame i).patch_ok (m.point i v) g.1 h).exists_seen H
    exact .intro a (by simpa)
  case patch_through_color => exact fun _ _ _ _ _ _ => Runs.seen
  case patch_color_mem =>
    exact fun _ _ _ _ g i h => h.mem ((m.frame i).patch_ok _ g.1 _).tends
  case patch_thru =>
    exact fun _ _ _ _ g i h => h.through ((m.frame i).patch_ok _ g.1 _).tends
  case patch_incident =>
    exact fun _ _ _ _ _ g _ h => h.seen g.2.pair_eq
  case patch_subedge =>
    exact fun _ _ _ _ g i h => h.edge ((m.frame i).patch_ok _ g.1 _).tends
  case patch_multi =>
    exact fun _ _ _ _ _ g _ ha hb => ⟨_,_,g.2.ne,ha,hb⟩
  case patch_partner =>
    intro v k h a g i hm ha
    obtain ⟨b,ne,hb⟩ := ((m.frame i).patch_ok _ g.1.1 _).partner hm ha
    refine .intro b ne ?_
    rwa [palette_pair g.2 (codeC_lt _),color_codeC]
  case patch_single =>
    exact fun _ _ _ _ g i => or_iff_not_imp_right.mpr fun hn =>
      ((m.frame i).patch_ok _ g.1.1 _).runs (only_if hn)
  case patch_solid =>
    exact fun _ _ _ _ g i => or_iff_not_imp_right.mpr fun hn =>
      ((m.frame i).patch_broad _ g.1.1 g.2.1).solid (only_if hn)

  case split_Y =>
    intro v d t a _ i
    rw [Frame.inBin_even,Frame.part_half,Frame.part_half]
    exact (Split.first ..).seen
  case split_H =>
    intro v d t a hs i
    rw [Frame.inBin_even,Frame.part_half,Frame.part_half]
    exact (Split.first ..).runs (m.arrives_cut i hs t)
  case split_E =>
    intro v d t p hs i
    rw [Frame.patch_even,Frame.patch_half,Frame.patch_half]
    exact (Split.first ..).meets (m.arrives_cut i hs t)
  case resplit_Y =>
    intro v d t a _ i
    rw [Frame.part_half,Frame.part_half,Frame.part_thin]
    exact (Split.second ..).seen
  case resplit_H =>
    intro v d t a hs i
    rw [Frame.part_half,Frame.part_half,Frame.part_thin]
    exact (Split.second ..).runs (m.arrives_cut i hs t)
  case resplit_E =>
    intro v d t p hs i
    rw [Frame.patch_half,Frame.patch_half,Frame.patch_thin]
    exact (Split.second ..).meets (m.arrives_cut i hs t)
  case edge_recovered =>
    intro v p i h
    obtain ⟨θ,hθ⟩ := meets_of_edge h
    obtain ⟨k,hk,φ,hφ,e⟩ := (m.frame i).exists_bin m.valid.1 θ
    refine ⟨k,hk,?_⟩
    rw [Frame.patch_whole,Meets,frequently_wedge]
    exact ⟨φ,hφ,by rw [beam_congr_ray e]; exact hθ⟩

  case innerY_def | innerH_def => exact fun _ _ _ _ => inner_def ..
  case fuzzyY_def | fuzzyH_def =>
    exact fun _ _ _ _ hd i => (m.frame i).inFuzzy_def hd
  case fuzzyY_cover =>
    intro v d t a hd i
    rw [mem_iff_tangent]
    exact (m.frame i).inFuzzy_cover hd (fun _ _ e h => h.congr e)
  case fuzzyH_cover =>
    exact fun _ _ _ _ hd i => (m.frame i).inFuzzy_cover hd (fun _ _ e h => h.congr e)
  case tame_missing => exact fun _ _ i => (m.frame i).tame_missing m.valid.1
  case contact_missing =>
    exact fun _ _ i ⟨_,h⟩ => (m.frame i).contact_missing m.valid.1 h
  case tame_of_missing => exact fun _ _ _ hd i => (m.frame i).tame_of_missing hd
  case solid_inner => exact fun _ _ _ hk i => (m.frame i).solid_inner hk
  case solid_cover => exact fun _ _ _ hd i => (m.frame i).solid_cover hd

end Model
end OAI.Geometry.PlaneColoring.Fan
