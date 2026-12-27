module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Long.Setting.Savory
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Alignment
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Slice.Completion.RenameFace

/-!
# Evaluating formal faces on the market

In a Brine with laws and a completion, there is an induced
ordinary Rope expansion. Each of its formal faces evaluates
on the market with probe vertex added. We prove compatibility
of removals, on the active range, by evaluating on an even
broader star.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Long.Setting

open CategoryTheory P3.Stars P4

open SharedCat Relay

variable (g : Setting)

/-- A broad ordinary test. -/
def gallery (D : g.Knot) {I : Plaza} {r} (hr : r ∈ I) : Rope.Test g.P :=
  g.P.test I ⟨r,hr⟩ (fun _ => D.w) (fun _ _ _ => D.short)

lemma gallery_wind (D : g.Knot) {I : Plaza} {r} (hr : r ∈ I)
    {k} (l : ((g.gallery D hr).rename g.route).Leaf k) :
    ((g.gallery D hr).rename g.route).wind k = D.w := by
  obtain ⟨i,-,rfl⟩ := Finset.mem_map.mp l.1
  exact Slice.Test.wind_rename g.route (g.gallery D hr) i

variable {I J : Plaza} {j r : ℕ}

/-- A further clip at the attachment for taking broad comparisons. -/
abbrev quarter (ξ : Rack.Gate) (I r) := ξ.test (g.stall I r) (g.ordinary r)
abbrev sill (ξ : Rack.Gate) := ξ.wind (g.wetGate.wind g.shape.V)

variable (ξ : Rack.Gate)

lemma quarter_wind (I r) : (g.quarter ξ I r).wind (g.ordinary r) = g.sill ξ := by
  rw [quarter,ξ.test_wind,g.stall_wind]

lemma quarter_other (I r) {k} (ne : k ≠ g.ordinary r) :
    (g.quarter ξ I r).wind k = g.shape.V :=
  (ξ.test_ne _ ne).trans (g.stall_other I r ne)

lemma quarter_le (I r) : g.global (g.stall I r) ≤ g.global (g.quarter ξ I r) :=
  (ξ.test_shrink _ _).le

lemma quarter_graft (e : Adds j I J) (r) :
    (g.quarter ξ I r).Graft (g.quarter ξ J r) (g.ordinary j) :=
  ξ.test_graft (g.stall_graft e r) _

lemma quarter_ok (e : Adds j I J) (hr : r ∈ I) :
    g.Ok j (g.ordinary r) g.middle .all (g.quarter ξ J r) := by
  have ne : g.ordinary r ≠ g.ordinary j :=
    fun h => ne_of_mem_of_not_mem hr e.notMem (g.ordinary.injective h)
  refine .at_leaf (g.market_leaf e.mem) (g.sheet_aux J j)
    (g.market_leaf (e.subset hr)) ne ?_ ?_
  · rw [Rack.Gate.wind_all,g.quarter_wind]
    intro x y hx hy
    have le := ξ.wind_le (g.wetGate.wind g.shape.V) x
    exact (add_le_add (mul_le_mul_of_nonneg_left le (Real.exp_pos _).le) le_rfl).trans
      (g.middle_head x y (hx.trans_le le) hy)
  · rw [g.quarter_other _ _ _ ne.symm]
    exact g.middle_tail

abbrev lowGate : Rack.Gate := .intervalCut (2*g.T-4) (3*g.T) 1 zero_lt_one
abbrev highGate : Rack.Gate := .intervalCut (3*g.T) (4*g.T+1) 1 zero_lt_one

lemma quarter_cover (hr : r ∈ I) :
    ∃ s, (g.stall I r).Clip (g.quarter g.lowGate I r) s ∧
      (g.stall I r).Clip (g.quarter g.highGate I r) sᶜ := by
  have p := g.lowGate.test_clip (g.stall I r) (g.here hr)
  have q := g.highGate.test_clip (g.stall I r) (g.here hr)
  refine ⟨_,p,q.toShrink,p.sector.compl,fun t ht i hi => ?_⟩
  obtain (h | h) := le_or_gt ((g.stall I r).wind i (t i - t (g.stall I r).center)) 0
  · exact le_antisymm (q.wind hi _) (h.trans (Window.nonneg ..))
  by_cases e : i = g.ordinary r
  · subst i
    refine q.plateau t ?_ _ hi
    rw [stall_wind] at h
    let x := g.time r t
    obtain ⟨a,b⟩ := padGate_bound (x:=x) h
    have hle : ¬ x ≤ 3*g.T := fun le => ht ⟨by show _ ≤ x; linarith,le⟩
    change x ∈ Set.Icc (3*g.T) (4*g.T+1)
    exact ⟨le_of_not_ge hle,by linarith⟩
  · rw [quarter,Rack.Gate.test_ne _ _ e]

abbrev Roomy := ∃ U D, g.Wide (g.sill ξ) U D

private lemma roomy (p q) (hp : p ≤ 4*g.T) (hq : 2*g.T ≤ q) (gap : q-p ≤ g.T+4) :
    g.Roomy (.intervalCut p q 1 zero_lt_one) := by
  refine g.exists_wide _ (p:=p-1) (q:=q+1)
    (by linarith) (by linarith) (by linarith [g.large]) (fun {x} hx => ?_)
  have pos : 0 < Window.plateau p q 1 x :=
    pos_of_mul_pos_right hx ((g.wetGate.wind g.shape.V).nonneg _)
  exact Set.Ioo_subset_Icc_self ((Window.plateau_pos zero_lt_one).mp pos)

lemma low_roomy : g.Roomy g.lowGate := by apply roomy <;> linarith [g.large]
lemma high_roomy : g.Roomy g.highGate := by apply roomy <;> linarith [g.large]

variable {U D : g.Knot} {ξ} (h : g.Wide (g.sill ξ) U D)

include h in
lemma gallery_quarter (hr : r ∈ I) :
    (g.gallery D hr).rename g.route ≤ g.global (g.quarter ξ I r) := by
  exact Swing.le
    ⟨g.ordinary_probe r, g.map_sheet _, fun h => (g.probe_fresh _ h).elim, fun k l _ => by
      rw [g.gallery_wind D hr l]
      change Through ((g.quarter ξ I r).wind (g.ordinary r)) ((g.quarter ξ I r).wind k) _
      rw [g.quarter_wind ξ, g.quarter_other ξ I r l.2]
      exact h.ordinary⟩

include h in
lemma gallery_reach (I r) :
    Reach (g.ordinary r) (g.global (g.quarter ξ I r)) U.w g.middle.w :=
  .moving (g.ordinary_probe r) (by
    change Through ((g.quarter ξ I r).wind (g.ordinary r)) _ _
    rw [g.quarter_wind ξ]
    exact h.aux)

include h in
lemma gallery_rem (e : Adds j I J) (hr : r ∈ I) :
    (g.gallery D hr).Rem (g.gallery D (e.subset hr)) j where
  face := e.insert_eq.symm
  fresh := e.notMem
  center := rfl
  wind _ _ := rfl
  le_win := h.le

lemma dom : Domain g.base g.domain :=
  .short _ (mul_pos (by norm_num) g.pos)

structure Ledger (g : Setting) (C : Type*) [Category* C] [Preadditive C] where
  X : g.Brine C
  law : X.Laws
  book : Slice.Completion law.toLaws

namespace Ledger

variable {g} {C : Type*} [Category* C] [Preadditive C] (L : Ledger g C)

abbrev Y : g.Venue C := g.localize g.probe L.X
lemma y : L.Y.Laws := g.fixed_laws _ L.law
abbrev bank : Packet C := Venue.packet L.y

abbrev Sys : Rope.Sys g.P C := g.splice.sys L.X
lemma valid : L.Sys.Laws := g.splice_valid L.law

lemma axes (g : Setting) : Rope.base.axes = g.route.e ⁻¹' g.base.axes :=
  Set.ext fun i => ⟨fun _ => g.live i, fun _ => Set.mem_univ _⟩

/-- Rope expansion. -/
abbrev file : Rope.Expansion L.valid :=
  L.book.rename g.route (Rope.domain _) g.dom (axes g)

abbrev wide : Packet C := L.file.packet
abbrev fine : Packet C := L.file.clipped

variable {a b : g.Test}

/-- Evaluate at any test adding vertices. -/
def q {I : Plaza} (a : g.Test) (m : I.map g.ordinary ⊆ a.face) :
    L.wide.X I ⟶ L.X.obj a :=
  L.book.eval a m

@[reassoc] lemma q_arr (m : I.map g.ordinary ⊆ a.face) (f : a ≤ b) :
    L.q a m ≫ L.X.arr f = L.q b (m.trans f.1) :=
  L.book.eval_arr _ _

@[reassoc] lemma cut_q {s} (hs : IsSector I s) (m : I.map g.ordinary ⊆ a.face) :
    L.wide.cut I s ≫ L.q a m = L.q a m ≫ L.X.cut a (g.read s) := by
  have e : L.wide.cut I s = (L.book.sector (I.map g.ordinary)).cut (g.read s) :=
    L.book.rename_sector g.route (Rope.domain _) g.dom (axes g) hs
  rw [e]
  exact L.book.sector_eval (hs.rename g.ordinary) _ _

lemma fine_root (I r) : L.fine.root I r = L.wide.cut I (g.P.zone I r) :=
  L.wide.cut_mul (sector_chamber ..) (sector_spanCut I g.T)

@[reassoc] lemma fine_q (hr : r ∈ I) (m : I.map g.ordinary ⊆ a.face) :
    L.fine.root I r ≫ L.q a m = L.q a m ≫ L.X.cut a (g.zone I r) := by
  rw [L.fine_root]
  exact L.cut_q (g.rectZone hr).isSector m

/-- Market evaluation. -/
def read (I) : L.wide.X I ⟶ L.Y.spot I :=
  L.q (g.global (g.market I)) (g.map_sheet _)

@[reassoc] lemma cut_read {s} (hs : IsSector I s) :
    L.wide.cut I s ≫ L.read I = L.read I ≫ L.Y.pr I (g.read s) :=
  L.cut_q hs _

@[reassoc] lemma fine_read (hr : r ∈ I) :
    L.fine.root I r ≫ L.read I = L.read I ≫ L.Y.pr I (g.zone I r) :=
  L.fine_q hr _

@[reassoc] lemma read_arr (f : g.global (g.market I) ≤ a) :
    L.read I ≫ L.X.arr f = L.q a ((g.map_sheet _).trans f.1) :=
  L.q_arr _ f

@[reassoc] lemma ins_read (e : Adds j I J) :
    L.wide.ins e ≫ L.read J = L.read I ≫ L.Y.add e :=
  (L.book.map_eval (homOfLE (Finset.map_subset_map.mpr e.subset))
    (g.global (g.market J)) (g.map_sheet _)).trans (L.read_arr (g.market_graft e).le).symm

abbrev strike (e : Adds j I J) (hr : r ∈ I) : L.wide.X J ⟶ L.wide.X I :=
  L.file.anchor e hr

/-- At a broad test centered at r the formal anchor evaluates
by the two-stage pull (even with a wider inner spoke). -/
lemma strike_lift (e : Adds j I J) (hr : r ∈ I)
    {a b : Rope.Test g.P} {U : g.Knot}
    (sub : I ⊆ a.face) (ha : a.center = r) (f : a.Rem b j)
    (ok : g.Ok j (g.ordinary r) U .all (g.lift b (f.center.trans ha)))
    (le : g.W .head ≤ U.w) :
    L.strike e hr ≫ L.q (g.global (g.lift a ha)) (Finset.map_subset_map.mpr sub) =
      L.q (g.global (g.lift b (f.center.trans ha)))
          (Finset.map_subset_map.mpr (Rope.Test.Graft_sub f.toGraft e sub)) ≫
        pull L.X ok (g.lift_graft f.toGraft ha) := by
  rw [g.descends_direct L.law f.toGraft ha ok le f.direct f.shrink.le]
  exact (L.file.anchor_eval e hr sub ha f.direct).trans
    (L.file.eval_arr_assoc (Rope.Test.Graft_sub f.toGraft e sub) f.shrink.le _).symm

lemma strike_quarter (e : Adds j I J) (hr : r ∈ I) (rmy : g.Roomy ξ) :
    L.strike e hr ≫ L.q (g.global (g.quarter ξ I r)) (g.map_sheet _) =
      L.q (g.global (g.quarter ξ J r)) (g.map_sheet _) ≫
        pull L.X (g.quarter_ok ξ e hr) (g.quarter_graft ξ e r) := by
  obtain ⟨U,D,w⟩ := rmy
  let f := g.gallery_rem w e hr
  have ha : (g.gallery D hr).center = r := rfl
  let ok := g.lift_center_ok f.toGraft ha w.head w.tail
  have u : g.global (g.lift _ ha) ≤ g.global (g.quarter ξ I r) := g.gallery_quarter w hr
  have v : g.global (g.lift _ (f.center.trans ha)) ≤ g.global (g.quarter ξ J r) :=
    g.gallery_quarter w (e.subset hr)
  rw [← L.q_arr (I:=I) Finset.Subset.rfl u, ← Category.assoc, L.strike_lift e hr Finset.Subset.rfl ha f ok w.head,
    Category.assoc, square L.law ok (g.quarter_ok ξ e hr) (g.lift_graft f.toGraft ha)
      (g.quarter_graft ξ e r) u v (g.gallery_reach w I r), L.q_arr_assoc]

lemma strike_stall_quarter (e : Adds j I J) (hr : r ∈ I) (rmy : g.Roomy ξ) :
    (L.strike e hr ≫ L.q (g.global (g.stall I r)) (g.map_sheet _)) ≫ L.X.arr (g.quarter_le ξ I r) =
      (L.q (g.global (g.stall J r)) (g.map_sheet _) ≫
        pull L.X (g.stall_ok e hr) (g.stall_graft e r)) ≫ L.X.arr (g.quarter_le ξ I r) := by
  rw [Category.assoc, L.q_arr, Category.assoc, square_stationary L.law (g.stall_ok e hr)
    (g.quarter_ok ξ e hr) (g.stall_graft e r) (g.quarter_graft ξ e r)
    (g.quarter_le ξ I r) (g.quarter_le ξ J r) rfl le_rfl, L.q_arr_assoc]
  exact L.strike_quarter e hr rmy

@[reassoc]
lemma strike_stall (e : Adds j I J) (hr : r ∈ I) :
    L.strike e hr ≫ L.q (g.global (g.stall I r)) (g.map_sheet _) =
      L.q (g.global (g.stall J r)) (g.map_sheet _) ≫
        pull L.X (g.stall_ok e hr) (g.stall_graft e r) := by
  obtain ⟨s,p,q⟩ := g.quarter_cover hr
  refine L.y.toLaws.cut_ext p.sector (L.y.toLaws.cut_eq_of_arr p ?_) (L.y.toLaws.cut_eq_of_arr q ?_)
  · exact (Category.assoc ..).symm.trans ((congrArg (· ≫ _) (L.strike_stall_quarter e hr g.low_roomy)).trans
      (Category.assoc ..))
  · exact (Category.assoc ..).symm.trans ((congrArg (· ≫ _) (L.strike_stall_quarter e hr g.high_roomy)).trans
      (Category.assoc ..))

open Venue

/-- Local reading. -/
@[reassoc] lemma read_gate {a : g.Local g.probe} (f : g.market I ≤ a) :
    L.read I ≫ L.Y.arr f = L.q (g.global a) ((g.map_sheet _).trans f.1) :=
  L.read_arr f

@[reassoc] lemma strike_read (e : Adds j I J) (hr : r ∈ I) :
    L.strike e hr ≫ L.read I ≫ L.Y.pr I (g.wet r) =
      L.read J ≫ L.Y.pay e hr := by
  have h : L.strike e hr ≫ L.read I ≫ L.Y.pr I (g.wet r) ≫ L.Y.arr (g.stall_clip hr).le =
      L.read J ≫ L.Y.pay e hr ≫ L.Y.arr (g.stall_clip hr).le := by
    rw [pr, L.y.toLaws.cut_arr _ (g.stall_clip hr).sector,
      L.read_gate_assoc, pay_clip L.y, L.read_gate_assoc]
    exact L.strike_stall_assoc e hr _
  have k := congrArg (· ≫ L.Y.inv (g.stall_clip hr)) h
  simp only [Category.assoc,L.y.arr_inv] at k
  change _ ≫ _ ≫ _ ≫ L.Y.pr I (g.wet r) = _ ≫ _ ≫ L.Y.pr I (g.wet r) at k
  rwa [pr_idem L.y (g.rect_wet hr).isSector,pay_wet L.y] at k

@[reassoc] lemma read_open {s} (hs : IsSector I s) :
    L.wide.cut I s ≫ L.read I ≫ L.Y.pr I (g.openCut I) =
      L.read I ≫ L.bank.cut I s := by
  change _ = _ ≫ L.Y.keep I s
  rw [L.cut_read_assoc hs, Venue.swap L.y (g.read_sector hs) (g.sector_open I), keep_sep L.y hs]

@[reassoc] lemma root_open (I r) :
    L.wide.root I r ≫ L.read I ≫ L.Y.pr I (g.openCut I) =
      L.read I ≫ L.bank.root I r :=
  L.read_open (sector_chamber ..)

@[reassoc] lemma strike_root (e : Adds j I J) (hr : r ∈ I) :
    L.strike e hr ≫ L.read I ≫ L.bank.root I r =
      L.read J ≫ L.Y.pay e hr ≫ L.bank.root I r := by
  rw [← L.strike_read_assoc e hr, root_eq L.y hr,
    pr_super L.y (g.rect_floor hr).isSector (g.rect_wet hr).isSector (fun _ h => h.2)]

lemma rm_eq (e : Adds j I J) :
    L.wide.rm e = ∑ r : I, L.strike e r.property ≫ L.wide.root I r := rfl

/-- Removal compatibility on the open range. -/
@[reassoc] lemma rm_read (e : Adds j I J) :
    L.wide.rm e ≫ L.read I ≫ L.Y.pr I (g.openCut I) =
      L.read J ≫ L.bank.rm e := by
  rw [L.rm_eq e, Preadditive.sum_comp, Venue.rm_eq L.y, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Category.assoc, L.root_open, L.strike_root e r.property]

end Ledger
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Long.Setting
