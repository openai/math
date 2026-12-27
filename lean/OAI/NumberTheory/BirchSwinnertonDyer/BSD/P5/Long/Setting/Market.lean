module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Long.Setting.Square
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relay.Attach


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Long.Setting

open CategoryTheory P3.Stars P4

open SharedCat
open Relay (chamber earlier spanCut)

abbrev Plaza := Relay.Face

variable (g : Setting)

def sheet (I : Plaza) : Finset ℝ :=
  insert g.probe (I.map g.ordinary)

lemma probe_sheet (I) : g.probe ∈ g.sheet I :=
  Finset.mem_insert_self ..

lemma probe_fresh (I : Plaza) : g.probe ∉ I.map g.ordinary := by
  intro h
  obtain ⟨i,-,e⟩ := Finset.mem_map.mp h
  exact g.ordinary_probe i e

lemma map_sheet (I) : I.map g.ordinary ⊆ g.sheet I := Finset.subset_insert ..

lemma ordinary_sheet {I} {i} : g.ordinary i ∈ g.sheet I ↔ i ∈ I := by
  simp [sheet,g.ordinary_probe]

lemma sheet_aux (I) (j) : g.aux j ∉ g.sheet I := by
  simp [sheet,g.aux_probe,Finset.mem_map,Ne.symm (g.aux_ordinary _ _)]


lemma sheet_axes (I) : ↑(g.sheet I) ⊆ g.axes := by
  intro i hi
  rcases Finset.mem_insert.mp hi with rfl|h
  · exact g.live_probe
  · obtain ⟨j,-,rfl⟩ := Finset.mem_map.mp h
    exact g.live j

lemma sheet_card (I) : (g.sheet I).card = I.card + 1 := by
  simp [sheet,g.probe_fresh]

lemma sheet_mono : Monotone g.sheet :=
  fun _ _ h => Finset.insert_subset_insert _ (Finset.map_subset_map.mpr h)

variable {I J : Plaza} {i j r : ℕ}

lemma here (hi : i ∈ I) : g.ordinary i ∈ g.sheet I :=
  g.ordinary_sheet.mpr hi

/-- Star at the probe, ordinary spokes. -/
def market (I : Plaza) : g.Local g.probe :=
  .mk _ (g.sheet I) (g.probe_sheet I) (g.sheet_axes I)
    (fun _ => g.shape.V) (fun _ _ _ => g.short_V)

lemma market_face (I) : (g.market I).face = g.sheet I := rfl
lemma market_wind (I i) : (g.market I).wind i = g.shape.V := rfl

lemma market_stock {n : ℤ} (h : I ⊆ Relay.initial (n+1)) :
    g.Stock n (g.market I) :=
  ⟨Finset.insert_subset_insert _ ((Finset.map_subset_map.mpr h).trans
    Finset.subset_union_left), fun _ _ => .probe⟩

lemma market_leaf (hi : i ∈ I) : (g.market I).Leaf (g.ordinary i) :=
  ⟨g.here hi,g.ordinary_probe i⟩

lemma market_sprout (h : I ⊆ J) : (g.market I).Sprout (g.market J) :=
  ⟨g.sheet_mono h, fun _ _ => rfl⟩


lemma market_graft (e : Adds j I J) : (g.market I).Graft (g.market J) (g.ordinary j) where
  fresh m := e.notMem (g.ordinary_sheet.mp m)
  face := by
    have eq : J = insert j I := Finset.ext fun _ => e.mem_iff.trans Finset.mem_insert.symm
    rw [g.market_face,g.market_face,sheet,sheet,eq,Finset.map_insert,Finset.insert_comm]
  center := rfl
  wind _ _ := rfl

/-- Always valid after gating the attachment to the wet range. -/
lemma market_ok (hj : j ∈ J) (hr : r ∈ J) (ne : r ≠ j) :
    g.Ok j (g.ordinary r) g.middle g.wetGate (g.market J) :=
  .at_leaf (g.market_leaf hj) (g.sheet_aux J j) (g.market_leaf hr)
    (fun eq => ne (g.ordinary.injective eq))
    g.middle_head g.middle_tail

lemma market_job (e : Adds j I J) (hr : r ∈ I) :
    g.Ok j (g.ordinary r) g.middle g.wetGate (g.market J) :=
  g.market_ok e.mem (e.subset hr) (ne_of_mem_of_not_mem hr e.notMem)

/-! ### Sectors -/

abbrev Sector := Set (ℝ → ℝ)

/-- Absolute time of ordinary vertex i. -/
def time (i : ℕ) (z : ℝ → ℝ) := z (g.ordinary i) - z g.probe

/-- Sector in the ordinary variables. -/
abbrev read := renameSector g.ordinary

def early (i j : ℕ) := g.read {t | earlier t i j}

def room (I : Plaza) (r : ℕ) := g.read (chamber I r)
def span (I : Plaza) := g.read (spanCut I g.T)

def zone (I : Plaza) (r : ℕ) := g.room I r ∩ g.span I


lemma time_diff (i j z) :
    g.time i z - g.time j z = z (g.ordinary i) - z (g.ordinary j) :=
  sub_sub_sub_cancel_right ..

lemma read_sector {s} (hs : IsSector I s) : IsSector (g.sheet I) (g.read s) :=
  (hs.rename g.ordinary).mono (g.map_sheet _)

lemma rectEarlier (hi : i ∈ I) (hj : j ∈ I) :
    RectSector I {t | earlier t i j} := by
  rcases le_or_gt i j with le|gt
  · simpa only [Relay.earlier_iff_le le, sub_nonpos] using RectSector.le hi hj 0
  · simpa only [Relay.earlier_iff_lt gt, sub_neg] using RectSector.lt hi hj 0

lemma rectChamber (hr : r ∈ I) : RectSector I (chamber I r) := by
  rw [show chamber I r = ⋂ i ∈ I, {t | earlier t r i} by ext; simp [chamber,hr]]
  exact .biInter fun _ hi => rectEarlier hr hi

lemma rectSpan (I : Plaza) (T : ℝ) : RectSector I (spanCut I T) := by
  rw [show spanCut I T = ⋂ i ∈ I, ⋂ j ∈ I, {t | t i - t j ≤ T} by ext; simp [spanCut]]
  exact .biInter fun _ hi => .biInter fun _ hj => .le hi hj T

lemma rectZone (hr : r ∈ I) : RectSector I (g.P.zone I r) :=
  (rectChamber hr).inter (rectSpan ..)

lemma rect_read {s} (hs : RectSector I s) : RectSector (g.sheet I) (g.read s) :=
  (hs.rename g.ordinary).mono (g.map_sheet _)

lemma rect_room (hr : r ∈ I) : RectSector (g.sheet I) (g.room I r) :=
  g.rect_read (rectChamber hr)


lemma rect_early (hi : i ∈ I) (hj : j ∈ I) : RectSector (g.sheet I) (g.early i j) :=
  g.rect_read (rectEarlier hi hj)

lemma rect_span (I) : RectSector (g.sheet I) (g.span I) :=
  g.rect_read (rectSpan ..)

lemma rect_zone (hr : r ∈ I) : RectSector (g.sheet I) (g.zone I r) :=
  g.rect_read (g.rectZone hr)

variable {z : ℝ → ℝ}

lemma time_spec (hz : z ∈ (g.market I).times) (hi : i ∈ I) :
    g.time i z ∈ Set.Icc (2*g.T - 3) (5*g.T + 2) :=
  g.shape.V_spec (hz _ (g.market_leaf hi))

lemma early_le (h : z ∈ g.early i j) : g.time i z ≤ g.time j z :=
  sub_le_sub_right (Relay.earlier.le h) _

lemma room_early (h : z ∈ g.room I r) (hi : i ∈ I) : z ∈ g.early r i :=
  h.2 _ hi

lemma room_le (h : z ∈ g.room I r) (hi : i ∈ I) : g.time r z ≤ g.time i z :=
  g.early_le (g.room_early h hi)

lemma zone_diff (h : z ∈ g.zone I r) (hi : i ∈ I) :
    g.time i z - g.time r z ∈ Set.Icc 0 g.T :=
  ⟨sub_nonneg.mpr (g.room_le h.1 hi), by rw [time_diff]; exact h.2 _ hi _ h.1.1⟩

def wet (r : ℕ) : Sector :=
  g.time r ⁻¹' Set.Icc (2*g.T-3) (4*g.T)

def dry (I : Plaza) : Sector :=
  {z | ∀ r ∈ I, 4*g.T < g.time r z}

def openCut (I : Plaza) := (g.dry I)ᶜ


def floor (I : Plaza) (r : ℕ) : Sector :=
  g.room I r ∩ g.wet r

lemma rect_wet (hr : r ∈ I) : RectSector (g.sheet I) (g.wet r) :=
  .Icc (g.here hr) (g.probe_sheet I) ..

lemma rect_floor (hr : r ∈ I) : RectSector (g.sheet I) (g.floor I r) :=
  (g.rect_room hr).inter (g.rect_wet hr)

lemma rect_dry (I) : RectSector (g.sheet I) (g.dry I) := by
  simp only [dry,_root_.Set.ofPred_forall]
  exact .biInter fun _ hr => .gt (g.here hr) (g.probe_sheet I) _

lemma sector_open (I) : IsSector (g.sheet I) (g.openCut I) :=
  (g.rect_dry I).isSector.compl

lemma mem_open :
    z ∈ g.openCut I ↔ ∃ r ∈ I, g.time r z ≤ 4*g.T := by
  simp [openCut,dry]

lemma open_mono (h : I ⊆ J) : g.openCut I ⊆ g.openCut J := by
  intro z hz
  obtain ⟨r,hr,k⟩ := g.mem_open.mp hz
  exact g.mem_open.mpr ⟨r,h hr,k⟩

lemma wet_open (hr : r ∈ I) : g.wet r ⊆ g.openCut I :=
  fun _ h => g.mem_open.mpr ⟨r,hr,h.2⟩

lemma open_wet (hz : z ∈ (g.market I).times) (ho : z ∈ g.openCut I)
    (h : z ∈ g.room I r) :
    z ∈ g.wet r := by
  obtain ⟨i,hi,k⟩ := g.mem_open.mp ho
  exact ⟨(g.time_spec hz h.1).1, (g.room_le h hi).trans k⟩


/-! ### The packet -/

abbrev Venue (C : Type*) [Category* C] := g.fixed g.probe C


/-- Use at horizon `10T` in MS; already fits within `4T`,
so we set the fuel for that. No change in sector. -/
def clock : Relay.Scale where
  lo := g.P.lo
  hi := g.T - 20
  horizon := 4 * g.T
  pos := by linarith [g.P.min_le]
  lo_le_hi := g.P.le_max
  hi_le := by linarith [g.large]

variable {g} {C : Type*} [Category* C]

namespace Venue

variable (Y : g.Venue C)

abbrev spot (I) := Y.obj (g.market I)

def pr (I) (s : Sector) : Y.spot I ⟶ Y.spot I :=
  Y.cut (g.market I) s

/-- Full insertion. -/
def add (e : Adds j I J) : Y.spot I ⟶ Y.spot J :=
  Y.arr (g.market_graft e).le

def enter (e : Adds j I J) : Y.spot I ⟶ Y.spot J :=
  Y.pr I (g.openCut I) ≫ Y.add e

def pay (e : Adds j I J) (hr : r ∈ I) : Y.spot J ⟶ Y.spot I :=
  Rack.Chain.run Y (g.market_job e hr) (g.market_graft e)

def keep (I) (s : Set Relay.Times) : Y.spot I ⟶ Y.spot I :=
  Y.pr I (g.openCut I ∩ g.read s)

lemma keep_univ (I) : Y.keep I Set.univ = Y.pr I (g.openCut I) :=
  congrArg (Y.pr I) (Set.inter_univ _)

variable [Preadditive C]
variable {Y} (l : Y.Laws)

@[instance_reducible]
def boolean (I) : SectorProj (g.sheet I) (Y.spot I) :=
  l.toLaws.proj (g.market I)


include l
variable {s t : Sector}

@[reassoc]
lemma fuse (hs : IsSector (g.sheet I) s) (ht : IsSector (g.sheet I) t) :
    Y.pr I s ≫ Y.pr I t = Y.pr I (s ∩ t) :=
  ((boolean l I).inter hs ht).symm

@[reassoc]
lemma swap (hs : IsSector (g.sheet I) s) (ht : IsSector (g.sheet I) t) :
    Y.pr I s ≫ Y.pr I t = Y.pr I t ≫ Y.pr I s :=
  (boolean l I).commute hs ht

@[reassoc]
lemma pr_sub (hs : IsSector (g.sheet I) s) (ht : IsSector (g.sheet I) t) (h : s ⊆ t) :
    Y.pr I s ≫ Y.pr I t = Y.pr I s :=
  (boolean l I).comp_of_subset hs ht h

@[reassoc]
lemma pr_super (hs : IsSector (g.sheet I) s) (ht : IsSector (g.sheet I) t) (h : s ⊆ t) :
    Y.pr I t ≫ Y.pr I s = Y.pr I s :=
  (boolean l I).comp_of_superset hs ht h

@[reassoc]
lemma pr_idem (hs : IsSector (g.sheet I) s) :
    Y.pr I s ≫ Y.pr I s = Y.pr I s :=
  pr_sub l hs hs Set.Subset.rfl

lemma pr_eq (hs : IsSector (g.sheet I) s) (ht : IsSector (g.sheet I) t)
    (h : ∀ z ∈ (g.market I).times, z ∈ s ↔ z ∈ t) :
    Y.pr I s = Y.pr I t :=
  l.toLaws.cut_congr hs ht h

lemma pr_univ (I) : Y.pr I Set.univ = 𝟙 _ := l.cut_univ _

lemma pr_empty (I) : Y.pr I ∅ = 0 := l.cut_empty _


lemma pr_compl (hs : IsSector (g.sheet I) s) :
    Y.pr I sᶜ = 𝟙 _ - Y.pr I s :=
  l.cut_compl hs

lemma keep_sep {s} (hs : IsSector I s) :
    Y.keep I s = Y.pr I (g.openCut I) ≫ Y.pr I (g.read s) :=
  (fuse l (g.sector_open I) (g.read_sector hs)).symm

lemma keep_floor (hr : r ∈ I) :
    Y.keep I (chamber I r) = Y.pr I (g.floor I r) :=
  pr_eq l ((g.sector_open I).inter (g.rect_room hr).isSector) (g.rect_floor hr).isSector
    (fun _ hz => ⟨fun h => ⟨h.2,g.open_wet hz h.1 h.2⟩,fun h => ⟨g.wet_open hr h.2,h.1⟩⟩)

@[instance_reducible]
def keepProj (I) : PartialSectorProj I (Y.spot I) where
  cut := Y.keep I
  empty := by
    rw [keep_sep l .empty, show g.read ∅ = ∅ from rfl, pr_empty l,Limits.comp_zero]
  inter hs ht := by
    simp only [keep]
    rw [fuse l ((g.sector_open I).inter (g.read_sector hs))
      ((g.sector_open I).inter (g.read_sector ht))]
    congr 1
    ext
    exact ⟨fun ⟨a,b,c⟩ => ⟨⟨a,b⟩,a,c⟩, fun ⟨⟨a,b⟩,_,c⟩ => ⟨a,b,c⟩⟩
  compl {s} hs := by
    rw [keep_univ, keep_sep l hs.compl, show g.read sᶜ = (g.read s)ᶜ from rfl,
      pr_compl l (g.read_sector hs), Preadditive.comp_sub, Category.comp_id, keep_sep l hs]


@[reassoc]
lemma add_pr (e : Adds j I J) (hs : IsSector (g.sheet I) s) :
    Y.add e ≫ Y.pr J s = Y.pr I s ≫ Y.add e :=
  l.arr_cut _ hs

@[reassoc]
lemma pr_add (e : Adds j I J) (hs : IsSector (g.sheet I) s) :
    Y.pr I s ≫ Y.add e = Y.add e ≫ Y.pr J s :=
  (add_pr l e hs).symm

@[reassoc]
lemma enter_open (e : Adds j I J) :
    Y.enter e ≫ Y.pr J (g.openCut J) = Y.enter e := by
  rw [enter,pr_add l e (g.sector_open _),Category.assoc,
    pr_sub l ((g.sector_open _).mono (g.sheet_mono e.subset))
      (g.sector_open _) (g.open_mono e.subset)]

@[reassoc]
lemma open_enter (e : Adds j I J) :
    Y.pr I (g.openCut I) ≫ Y.enter e = Y.enter e := by
  rw [enter,pr_idem_assoc l (g.sector_open _)]

@[reassoc]
lemma enter_pr (e : Adds j I J) (hs : IsSector (g.sheet I) s) :
    Y.enter e ≫ Y.pr J s = Y.pr I s ≫ Y.enter e := by
  rw [enter,Category.assoc,add_pr l e hs,swap_assoc l (g.sector_open _) hs]

@[reassoc]
lemma pay_pr (e : Adds j I J) (hr : r ∈ I) (hs : IsSector (g.sheet I) s) :
    Y.pay e hr ≫ Y.pr I s = Y.pr J s ≫ Y.pay e hr :=
  Rack.Chain.run_cut l _ _ hs

@[reassoc]
lemma pay_wet (e : Adds j I J) (hr : r ∈ I) :
    Y.pay e hr ≫ Y.pr I (g.wet r) = Y.pay e hr :=
  Rack.Chain.run_region l _ _


@[reassoc]
lemma wet_pay (e : Adds j I J) (hr : r ∈ I) :
    Y.pr J (g.wet r) ≫ Y.pay e hr = Y.pay e hr := by
  rw [← pay_pr l _ _ (g.rect_wet hr).isSector,pay_wet l]

@[reassoc]
lemma pay_open (e : Adds j I J) (hr : r ∈ I) :
    Y.pay e hr ≫ Y.pr I (g.openCut I) = Y.pay e hr := by
  rw [← pay_wet l e hr,Category.assoc,
    pr_sub l (g.rect_wet hr).isSector (g.sector_open I) (g.wet_open hr)]

@[reassoc]
lemma open_pay (e : Adds j I J) (hr : r ∈ I) :
    Y.pr J (g.openCut J) ≫ Y.pay e hr = Y.pay e hr := by
  rw [← wet_pay l e hr,
    pr_super_assoc l (g.rect_wet (e.subset hr)).isSector
      (g.sector_open J) (g.wet_open (e.subset hr))]

@[reassoc]
lemma add_pay (e : Adds j I J) (hr : r ∈ I) :
    Y.add e ≫ Y.pay e hr = Y.pr I (g.wet r) :=
  Rack.Chain.section_run l _ _

@[reassoc]
lemma enter_pay (e : Adds j I J) (hr : r ∈ I) :
    Y.enter e ≫ Y.pay e hr = Y.pr I (g.wet r) := by
  rw [enter,Category.assoc,add_pay l]
  exact pr_super l (g.rect_wet hr).isSector (g.sector_open I) (g.wet_open hr)

end Venue

def late (g : Setting) (r j : ℕ) : Sector :=
  g.read {t | t j - t r ∈ Set.Icc (0.089*g.T) (0.961*g.T)}

lemma rect_late (g : Setting) (hr : r ∈ I) (hj : j ∈ I) :
    RectSector (g.sheet I) (g.late r j) :=
  g.rect_read (.Icc hj hr ..)


lemma late_bound (h : z ∈ g.late r j) :
    g.time j z - g.time r z ∈ Set.Icc (0.089*g.T) (0.961*g.T) := by
  rw [time_diff]; exact h

namespace Venue
variable [Preadditive C] {Y : g.Venue C} (l : Y.Laws)
include l

@[reassoc]
lemma late_pay (e : Adds j I J) (hr : r ∈ I) :
    Y.pr J (g.late r j) ≫ Y.pay e hr = Y.pay e hr :=
  Rack.Chain.support l (g.market_job e hr) (g.market_graft e)
    (fun _ hx => g.shape.tail_spec hx) (fun _ hx => g.shape.head_spec hx)
    (show 0.089*g.T < _ from by linarith [g.large])
    (show _ < 0.961*g.T from by linarith [g.large])

lemma add_pay_square {K L}
    (e : Adds i I J) (e' : Adds j J L)
    (f : Adds j I K) (f' : Adds i K L) (hr : r ∈ I) :
    Y.add e' ≫ Y.pay f' (f.subset hr) = Y.pay e hr ≫ Y.add f :=
  (Rack.Chain.run_arr l (g.market_job e hr) (g.market_job f' (f.subset hr))
    (g.market_graft e) (g.market_graft f') (g.market_graft e').restrict).symm

@[instance_reducible]
def basis : Relay.Attach C g.clock.lo g.clock.hi where
  X := Y.spot
  proj := keepProj l
  ins := Y.enter
  anchor e _ hr := Y.pay e hr
  pos := g.clock.pos
  void := by
    change Y.keep _ _ = _
    rw [keep_univ,show g.openCut ∅ = ∅ by simp [openCut,dry],pr_empty l]
  unit_ins e := by
    change Y.keep _ _ ≫ _ = _
    rw [keep_univ,open_enter l]

  cut_ins e hs := by
    change Y.keep _ _ ≫ _ = _ ≫ Y.keep _ _
    rw [keep_sep l hs, keep_sep l (hs.mono e.subset), Category.assoc,
      enter_open_assoc l, swap_assoc l (g.sector_open _) (g.read_sector hs),
      open_enter l, enter_pr l _ (g.read_sector hs)]
  cut_anchor e hr hs := by
    change Y.keep _ _ ≫ _ = _ ≫ Y.keep _ _
    rw [keep_sep l hs, keep_sep l (hs.mono e.subset), Category.assoc,
      pay_open_assoc l, pay_pr l _ _ (g.read_sector hs),
      swap_assoc l (g.sector_open _) (g.read_sector (hs.mono e.subset)), open_pay l]
  support e hr := by
    change Y.keep _ _ ≫ _ = _
    rw [keep_sep l (.Icc e.mem (e.subset hr) ..), Category.assoc]
    refine (congrArg (_ ≫ ·) ?_).trans (open_pay l e hr)
    rw [← late_pay l e hr]
    exact pr_super_assoc l (g.rect_late (e.subset hr) e.mem).isSector
      (g.read_sector (.Icc e.mem (e.subset hr) ..))
      (fun _ h => Set.Icc_subset_Icc
        (show 0.08*g.T ≤ _ from by linarith [g.large])
        (show _ ≤ g.T-20 from by linarith [g.large]) h) _
  retract e hr := by
    change _ ≫ _ ≫ Y.keep _ _ = Y.keep _ _
    rw [keep_floor l hr, enter_pay_assoc l]
    exact pr_super l (g.rect_floor hr).isSector (g.rect_wet hr).isSector (fun _ h => h.2)
  ins_ins e e' f f' := by
    conv_lhs => arg 2; rw [enter]
    conv_rhs => arg 2; rw [enter]
    rw [enter_open_assoc l, enter_open_assoc l, enter, enter, Category.assoc, Category.assoc]
    simp only [add,l.toLaws.arr_arr]
  ins_anchor e e' f f' hr := by
    rw [enter,enter,Category.assoc,add_pay_square l e e' f f' hr,
      open_pay_assoc l,pay_open_assoc l]

  anchor_anchor e e' f f' hr :=
    Rack.Chain.run_run l
      (g.market_job f hr) (g.market_job e' (e.subset hr))
      (g.market_job e hr) (g.market_job f' (f.subset hr))
      (fun eq => ne_of_mem_of_not_mem e.mem e'.notMem (g.aux.injective eq.symm))
      (g.market_graft f) (g.market_graft e')
      (g.market_graft e) (g.market_graft f')

abbrev packet : Relay.Packet C := (basis l).packet

lemma fits : (packet l).FitsRange g.clock where
  window := (basis l).window
  horizon I := by
    change Y.keep I _ = Y.keep I _
    rw [keep_univ]
    apply pr_eq l ((g.sector_open I).inter (g.read_sector (Relay.sector_spanCut ..)))
      (g.sector_open I)
    refine fun z hz => ⟨fun h => h.1, fun h => ⟨h, fun i hi j hj => ?_⟩⟩
    change z (g.ordinary i) - z (g.ordinary j) ≤ 4*g.T
    rw [← time_diff]
    linarith [(g.time_spec hz hi).2,(g.time_spec hz hj).1,g.large]

end Venue
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Long.Setting
