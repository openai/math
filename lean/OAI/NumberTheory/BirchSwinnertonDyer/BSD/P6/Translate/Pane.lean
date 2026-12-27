module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.TranslateAction
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Tuning
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.BoardAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SpinCrown
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Station.Shows

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SatHigh


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

open _root_.CategoryTheory CategoryTheory Limits SharedCat Log P2 P3.Vol P4 BSD.Bound

namespace P6.Translate

set_option maxHeartbeats 30000
open Divide LegTwist Time

variable {X : Stage} {A B : Spot X}

/-! The unmarked test pane has rays and a peep edge. At sensors its
board is an ordinary spoke board. -/
namespace Spot.Peep
variable {I : Type} {b : Bgt I} (p : B.Peep b)

abbrev pane := p.edge :: B.ribs b

lemma ribs_pane : B.ribs b ⊆ p.pane :=
  fun _ => List.mem_cons_of_mem _

lemma pane_stack : p.pane ⊆ p.stack :=
  List.cons_subset_cons _ (B.ribs_sub b)

variable (s : (X.W b).Probe)

abbrev strip := Divide.strip p.s s.i
abbrev ribs := (B.lay b false).thorn s

def board : WBoard X.axes where
  pins := []
  edges := (X.center, B.pivot, p.strip s) ::
    (B.pose b).nodes.map (fun x => (x,B.pivot,ribs (B := B) s x))

lemma board_nodes :
    (p.board s).edges.map Prod.fst = X.center :: (B.pose b).nodes := by
  simp [board, Function.comp_def]

lemma entries {x r e} (h : (x,r,e) ∈ (p.board s).edges) :
    r = B.pivot ∧ e.val.Compact := by
  rcases List.mem_cons.mp h with h|h
  · cases h; exact ⟨rfl,p.short.compact s.i⟩
  · obtain ⟨_,_,e⟩ := List.mem_map.mp h
    cases e; exact ⟨rfl, (B.lay b false).thorn_edge _ _⟩

lemma wf : (p.board s).WFAt s.p where
  pin h := (List.not_mem_nil h).elim
  edge h := (p.entries s h).2
  nodup := by
    rw [p.board_nodes]
    exact (B.pose b).nodup_nodes.cons (B.center_free b)
  levels := by
    apply WBoard.Levels.star
    intro i r e h
    rw [p.board_nodes,(p.entries s h).1]
    exact List.not_mem_cons_of_ne_of_not_mem B.ne_center (B.pose b).root_notMem_nodes

lemma tip : (X.center,B.pivot,p.strip s) ∈ (p.board s).edges :=
  List.mem_cons_self

lemma branch {x} (hx : x ∈ (B.pose b).nodes) :
    (x,B.pivot,ribs (B := B) s x) ∈ (p.board s).edges :=
  List.mem_cons_of_mem _ (List.mem_map_of_mem hx)

lemma scuts :
    s.cuts (X.W b).dial p.pane = (p.board s).scuts s.p := by
  unfold pane
  rw [← B.ribs_eq b false]
  let cuts := (B.pose b).nodes
  let lay := B.lay b false
  change (p.edge :: cuts.map lay.cut).map _ =
    edgeCut X.center B.pivot (p.strip s) :: (cuts.map _).map _
  rw [List.map_cons,List.map_map,List.map_map]
  exact congr (congrArg List.cons ((X.W b).tw_edgeCut s X.center B.pivot p.s))
    (List.map_congr_left fun _ _ => lay.cut_probe s _)

lemma solid {w} (hw : (X.W b).Valid w) : (X.W b).station.Slot p.pane w where
  valid := hw
  reg := by
    have h := p.rooted.forest
    rw [stack,B.cuts_eq] at h
    exact ((X.W b).loose_ord _).regular hw (h.perm (List.Perm.swap ..)) |>.tail
  regSense s := by rw [p.scuts]; exact s.sense.regular_board (p.wf s) _

lemma accuracy :
    s.sense.Accurate (p.board s).Fits (s.cuts (X.W b).dial p.pane) (p.board s).Labels :=
  s.sense.accurate_board (p.wf s) (by rw [p.scuts]; simp)

end Spot.Peep

/-- The peep board sees a beacon relevant for transporting at A. -/
structure Flare (p : B.Peep Trial.b) (A : Spot X) where
  a : Edge (X.W Trial.b).b.u
  pulse : Beacon (A.coast Trial.b).q a
  tips : A.pivot ∈ Spot.Peep.watch B Trial.b
  fits (s : (X.W Trial.b).Probe) :
    (p.board s).Fits (.edge X.center A.pivot (strip a s.i))

namespace Flare
variable {p : B.Peep Trial.b} (f : Flare p A)

abbrev hit := (A.lane Trial.b).e f.a

private lemma hitRestr {C : Context} {W : WX C} {x y : W.I}
    {a : Edge W.b.u} {ps : List (Cut W.T)}
    {D : W.Probe → WBoard W.I}
    (k : Cut W.T) (hk : k = edgeCut x y a)
    (cuts : ∀ s, s.cuts W.dial ps = (D s).scuts s.p)
    (wf : ∀ s, (D s).WFAt s.p)
    (fits : ∀ s, (D s).Fits (.edge x y (strip a s.i))) :
    W.station.Restr [k] ps := by
  intro s
  rw [cuts,Sense.restr_iff, Sonde.cuts,List.map_singleton,List.forall_mem_singleton,hk,W.tw_edgeCut]
  exact Sense.listens_edge.mp (s.sense.listens_board (wf s) (by simp) (fits s))

lemma restr : (X.W Trial.b).station.Restr [f.hit] p.pane :=
  hitRestr (W := X.W Trial.b) f.hit rfl p.scuts p.wf f.fits

lemma restrict {w} (hw : (X.W Trial.b).Valid w) :
    QSlot.Restr ((X.W Trial.b).trunk w) [f.hit] p.pane :=
  (p.solid hw).restr f.restr

lemma sea {w} (hw : (X.W Trial.b).Valid w) :
    QSlot.Restr ((X.W Trial.b).trunk w) ((A.coast Trial.b).atSea f.a) p.stack := by
  intro k hk
  rcases List.mem_cons.mp hk with rfl|h
  · exact ((f.restrict hw).trans (QSlot.killed_of_subset _ p.pane_stack)) _ List.mem_cons_self
  · rw [List.mem_singleton.mp h]
    exact QSlot.killed _ (List.mem_cons_of_mem _ (B.marked_mem Trial.b))

/-- Shared peep for direct and changed pivot. -/
structure Duo (A B : Spot X) where
  p : B.Peep Trial.b
  here : Flare p A
  there : Flare p B

def direct (h : Beacon (B.coast Trial.b).q p.s) : Flare p B :=
  ⟨_,h,List.mem_cons_self,fun s => .spoke (p.tip s) le_rfl⟩

end Flare

namespace Passage

variable (e : Passage A B)
variable (n : A.pivot ≠ B.pivot)

abbrev branchCut (_ : Passage A B) := ((B.lay Trial.b false).edge (A.pose Trial.b)).seamCut

include e in
lemma booth_fits (i : Bool) (p : B.Peep Trial.b) (s : (X.W Trial.b).Probe) :
    (p.board s).Fits ((A.turnstile B Trial.b i).key s.i) := by
  by_cases n : A.pivot = B.pivot
  · rw [Spot.turnstile, WX.Pose.Lays.gate_same _ _ n]
    exact .glob
  · erw [Spot.turnstile, WX.Pose.Lays.gate, Spoke.Ctrl.gate_move _ n]
    exact .spoke (p.branch s (e.pivot_node n)) le_rfl

include n in
lemma branch_span :
    ∃ c : ℝ, ∀ i z, 0 < e.branchCut.val i z → c ≤ z.t ∧ z.t ≤ c + 0.5 := by
  let Y := B.single false
  have h := e.leaf false n
  obtain ⟨c,g⟩ := Y.arc h (Classical.ofNonempty)
  refine ⟨c, fun i z hz => ?_⟩
  have eq : e.branchCut.val i = (Y.ray h).p i :=
    (B.lay Trial.b false).seam_apply ((NodePose.mem_leaves _ _).mpr (e.pivot_node n)) i
  rw [eq] at hz
  have w := (Y.ray_times h i z.t).mp ⟨z.g,hz⟩
  rw [Y.lag_zero (x := A.root) (fun _ => rfl), Pi.zero_apply, add_zero] at w
  obtain ⟨l,u⟩ := g _ w
  exact ⟨l,u.le.trans (by norm_num)⟩

include e in
lemma duo (v : Ctrl (X.W Trial.b).b.u ℝ) :
    ∃ d : Flare.Duo A B, v ≤ mass (rev d.p.s.val) := by
  by_cases n : A.pivot = B.pivot
  · obtain ⟨p,h,k⟩ := beacon_mass ((A.coast Trial.b).lin.max (B.coast Trial.b).lin) v
    have ha : Beacon (A.coast Trial.b).q p := h.mono le_sup_left le_rfl
    have hb : Beacon (B.coast Trial.b).q p := h.mono le_sup_right le_rfl
    let x : B.Peep Trial.b := ⟨p,hb.short⟩
    exact ⟨⟨x,⟨p,ha,e.pivot_watched, fun s => by rw [n]; exact .spoke (x.tip s) le_rfl⟩,
        .direct hb⟩,k⟩
  obtain ⟨c,h⟩ := e.branch_span n
  obtain ⟨p,a,hb,ha,k,t⟩ := beacon_triangle (B.coast Trial.b).lin (A.coast Trial.b).lin
    e.branchCut (.const _ c) h v
  let x : B.Peep Trial.b := ⟨p,hb.short⟩
  exact ⟨⟨x,⟨a,ha,e.pivot_watched,fun s => .triangle (x.tip s) (x.branch s (e.pivot_node n))
    A.ne_center.symm (ha.short.compact _) (t s.i)⟩, .direct hb⟩,k⟩

private lemma check_test
    {C : Context} {W : WX C} {D : Type*} [Category.{0} D] [Preadditive D]
    (p : W.Paint D) {x y} {ps qs}
    (hx : (W.shelf ps x).Blank) (hy : (W.shelf qs y).Blank)
    {ι : Type*} (t : ι → List (Cut W.T))
    (r : ∀ i, QSlot.Restr (p.pa y) qs (t i))
    (reg : ∀ i, Mer.Regular W.punct (p.slot y (t i)))
    (h : ∀ d, ∃ i, Sees (p.pa y) qs (t i) d (r i))
    {f g : p.Tent x ps y qs}
    (k : ∀ i, f.comp (.res _ (r i)) = g.comp (.res _ (r i))) :
    f = g := by
  have : Nonempty ι := (h 0).nonempty
  refine Mer.detect (fun i => QSlot.res _ _ _ (r i)) reg ?_ k
  intro d a b u
  apply Sat.ext_Γ_high (p.trayPM hx).toIsSheaf (p.trayPM hy).toIsSheaf
  refine Filter.Eventually.of_forall fun z => ?_
  obtain ⟨i,m⟩ := h (z+d)
  unfold Sees at m
  rw [← cancel_mono ((Γmap (QSlot.res _ _ _ (r i))).app (z+d)),← Sat.append_app,← Sat.append_app,
     ← Sat.Γ_append,← Sat.Γ_append,u i]

abbrev lens (B : Spot X) (p : B.Peep Trial.b) (i : Bool) :=
  Mer.res (X.W Trial.b).punct
    (QSlot.killed_of_subset ((Trial.p.rail.paint X.zone).pa ((B.atTag i).score Trial.b)) p.cuts_sub)

include e in
lemma detect {f g : (A.atTag false).Plan (B.atTag true) Trial.p}
    (k : ∀ d : Flare.Duo A B, f.comp (lens B d.p true) = g.comp (lens B d.p true)) :
    f = g := by
  refine check_test (Trial.p.rail.paint X.zone)
    ((A.atTag false).blank Trial.b) ((B.atTag true).blank Trial.b)
    (fun d : Flare.Duo A B => d.p.stack) (fun d => QSlot.killed_of_subset _ d.p.cuts_sub)
    (fun d => d.p.regular Trial.p.rail ((B.atTag true).valid _)) (fun i => ?_) k
  obtain ⟨v,G⟩ := (Trial.p.rail.paint X.zone).detector ((B.atTag true).valid Trial.b)
    (B.cuts_rooted _)
    ⟨_,B.marked_mem _,.pin _⟩ B.ne_center.symm
    (List.not_mem_cons_of_ne_of_not_mem B.ne_center (B.pose Trial.b).root_notMem_nodes) i
  obtain ⟨d,l⟩ := e.duo v
  exact ⟨d,G d.p.s d.p.rooted.forest l⟩

end Passage
end P6.Translate
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
