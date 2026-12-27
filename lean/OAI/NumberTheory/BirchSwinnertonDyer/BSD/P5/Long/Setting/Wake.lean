module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Long.Setting.Savory
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relay.Packet.LatchMap

/-!
# Pulling back the exit cut

Working back through the operator at the probe, first the exit
cut on the new removal forces the validity of a cut on absolute
star time (`halo`). With star present this cut commutes through
all the layer operations. Further we retain span ≤ T, even though
there is no such cutoff internally.

At the entrance this lets us change the packet star-swap
(with market input already active) to an ordinary insertion
followed by a zone cut, and remove the field requirement.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Long.Setting

open CategoryTheory P3.Stars P4

open SharedCat Relay

variable (g : Setting)

def spanClock : Scale where
  lo := g.P.lo
  hi := g.T - 20
  horizon := g.T
  pos := g.clock.pos
  lo_le_hi := g.clock.lo_le_hi
  hi_le := sub_le_self _ (by norm_num)

def halo (k : ℕ) : Sector :=
  g.time k ⁻¹' Set.Icc (2*g.T - 0.25 + 0.089*g.T) (2*g.T + 0.961*g.T)

def cone (I : Plaza) (k : ℕ) : Sector :=
  g.halo k ∩ g.span I

variable {I J : Plaza} {r k : ℕ} {n : ℤ}

lemma sector_halo (hk : k ∈ I) : IsSector (g.sheet I) (g.halo k) :=
  .Icc (g.here hk) (g.probe_sheet I) ..

lemma sector_cone (hk : k ∈ I) : IsSector (g.sheet I) (g.cone I k) :=
  (g.sector_halo hk).inter (g.rect_span I).isSector

lemma halo_wet (k) : g.halo k ⊆ g.wet k :=
  Set.preimage_mono (Set.Icc_subset_Icc (by linarith [g.large]) (by linarith [g.large]))

lemma halo_open (hk : k ∈ I) : g.halo k ⊆ g.openCut I :=
  (g.halo_wet k).trans (g.wet_open hk)

lemma mouth_open (j : Rope.Center n) : g.mouth j ⊆ g.openCut (initial n) :=
  fun _ h => g.wet_open j.property (g.mouth_floor _ h).2

lemma total_open (i : Rope.Center n) : g.total i ⊆ g.openCut (initial n) :=
  fun _ h => g.wet_open i.property (g.total_floor _ h).2

lemma mouth_late (j : Rope.Center n) (k) :
    g.mouth j ∩ g.late j k ⊆ g.halo k := by
  rintro z ⟨⟨-,d⟩,l⟩
  obtain ⟨a,b⟩ : g.time j z ∈ Set.Icc (2*g.T-0.25) (2*g.T) := d
  obtain ⟨c,e⟩ := late_bound l
  change g.time k z ∈ Set.Icc _ _
  constructor <;> linarith [g.large]

lemma interchange (i : Rope.Center n) (e : Adds k (initial n) J) :
    g.zone (initial n) i ∩ (g.zone J k ∩ g.cone J k) =
      g.total i ∩ (g.floor J k ∩ g.cone J k) := by
  ext z
  constructor
  · rintro ⟨hi,hk,c⟩
    refine ⟨⟨hi,?_⟩, ⟨hk.1,g.halo_wet k c.1⟩, c⟩
    obtain ⟨a,b⟩ := g.zone_diff hk (e.subset i.property)
    obtain ⟨s,t⟩ : g.time k z ∈ Set.Icc _ _ := c.1
    change g.time i z ∈ Set.Icc (2.08*g.T + 3) (4*g.T-18)
    constructor <;> linarith [g.large]
  · rintro ⟨hi,hk,c⟩
    exact ⟨hi.1, ⟨hk.1,c.2⟩, c⟩

lemma new_eq (i : Rope.Center n) : (n.toNat : ℤ) = (n+1)-1 := by have := live_n i; omega

namespace Venue
variable {g} {C : Type*} [Category* C] [Preadditive C] {Y : g.Venue C} (l : Y.Laws)

lemma advert : (packet l).Window g.spanClock.lo g.spanClock.hi := (fits l).window

@[reassoc] lemma cut_pr {s t} (hs : IsSector I s) (ht : IsSector (g.sheet I) t) :
    (packet l).cut I s ≫ Y.pr I t = Y.pr I t ≫ (packet l).cut I s :=
  swap l ((g.sector_open I).inter (g.read_sector hs)) ht

@[reassoc] lemma rm_pr (e : Adds k I J) {s} (hs : IsSector (g.sheet I) s) :
    (packet l).rm e ≫ Y.pr I s = Y.pr J s ≫ (packet l).rm e := by
  rw [rm_eq l, Preadditive.sum_comp, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [root_eq l r.property, Category.assoc, swap l (g.rect_floor r.property).isSector hs,
      pay_pr_assoc l _ _ hs]

@[instance_reducible]
def haloMap (k) : (packet l).Tether (packet l) k where
  f _ := Y.pr _ (g.halo k)
  cut_f hk _ hs := cut_pr l hs (g.sector_halo hk)
  ins_f hk e := enter_pr l e (g.sector_halo hk)
  rm_f hk e := rm_pr l e (g.sector_halo hk)

@[reassoc] lemma rm_root (e : Adds k I J) (hr : r ∈ I) :
    (packet l).rm e ≫ (packet l).root I r = Y.pay e hr ≫ (packet l).root I r :=
  (basis l).rm_root e hr

variable (j : Rope.Center n)

/-- Final star removal and mouth. -/
def aft : Y.spot (initial (n+1)) ⟶ Y.spot (initial n) :=
  (packet l).rm (last j) ≫ Y.pr (initial n) (g.mouth j)

lemma aft_pay :
    aft l j = Y.pay (last j) j.property ≫ Y.pr (initial n) (g.mouth j) := by
  have h : (packet l).root (initial n) j ≫ Y.pr (initial n) (g.mouth j) =
      Y.pr (initial n) (g.mouth j) := by
    rw [root_eq l j.property]
    exact pr_super l (g.rect_mouth j).isSector (g.rect_floor j.property).isSector (g.mouth_floor j)
  rw [aft, ← h, rm_root_assoc l (last j) j.property]

@[reassoc] lemma span_aft :
    (packet l).spanProj g.spanClock.horizon _ ≫ aft l j = aft l j := by
  rw [aft, Packet.Window.span_rm_assoc (advert l) g.spanClock.hi_le]
  congr 1
  exact pr_super l (g.rect_mouth j).isSector
    ((g.sector_open _).inter (g.rect_span (initial n)).isSector)
    (fun _ h => ⟨g.mouth_open j h,h.1.2⟩)

@[reassoc] lemma halo_aft :
    Y.pr _ (g.halo n.toNat) ≫ aft l j = aft l j := by
  rw [aft_pay, pay_pr l _ _ (g.rect_mouth j).isSector,
    ← late_pay l (last j) j.property]
  have hm := (g.rect_mouth j).isSector.mono (g.sheet_mono (last j).subset)
  have hb := (g.rect_late ((last j).subset j.property) (last j).mem).isSector
  rw [fuse_assoc l hm hb, pr_super_assoc l (hm.inter hb) (g.sector_halo (last j).mem)
    (g.mouth_late j n.toNat)]

def wake : Y.spot (initial (n+1)) ⟶ Y.spot (initial n) :=
  (packet l).latch g.clock (n+1) ≫ aft l j

@[reassoc] lemma halo_wake :
    Y.pr _ (g.halo n.toNat) ≫ wake l j = wake l j :=
  ((haloMap l n.toNat).latch_f_assoc (fits l) (fits l) (last j).mem (new_eq j) _).symm.trans
    (congrArg (_ ≫ ·) (halo_aft l j))

@[reassoc] lemma span_wake :
    (packet l).spanProj g.spanClock.horizon _ ≫ wake l j = wake l j :=
  Packet.span_latch (fits l) (advert l) (by have := live_n j; omega) (span_aft l j)

@[reassoc] lemma cone_wake :
    Y.pr _ (g.cone (initial (n+1)) n.toNat) ≫ wake l j = wake l j := by
  rw [cone, ← fuse_assoc l (g.sector_halo (last j).mem) (g.rect_span _).isSector]
  have h : Y.pr _ (g.span (initial (n+1))) ≫ wake l j = wake l j := by
    rw [← span_wake l j]
    exact pr_super_assoc l ((g.sector_open _).inter (g.rect_span _).isSector)
      (g.rect_span _).isSector Set.inter_subset_right _
  rw [h, halo_wake]

lemma block_wake (i : Rope.Center n) :
    liftBlock i j l =
      Y.pr _ (g.openCut (initial n)) ≫ Y.add (last i) ≫
        Y.pr _ (g.floor (initial (n+1)) n.toNat) ≫ wake l j := by
  rw [wake,aft_pay,liftBlock, Ops.swap, root_eq l (last i).mem]
  exact (Category.assoc ..).trans (Category.assoc ..)

/-- Entrance compatibility. -/
@[reassoc] lemma front (i : Rope.Center n) :
    Y.pr _ (g.zone (initial n) i) ≫ Y.add (last i) ≫
        Y.pr _ (g.zone (initial (n+1)) n.toNat) ≫ wake l j =
      Y.pr _ (g.total i) ≫ liftBlock i j l := by
  have t := (g.rect_total i).isSector
  have a := (g.rect_zone i.property).isSector
  have b := (g.rect_zone (last i).mem).isSector
  have c := g.sector_cone (last i).mem
  have v := (g.rect_floor (last i).mem).isSector
  have sub := g.sheet_mono (last i).subset
  rw [block_wake, pr_sub_assoc l t (g.sector_open _) (g.total_open i),
      pr_add_assoc l _ a, pr_add_assoc l _ t,
      ← cone_wake l j,
      fuse_assoc l b c, fuse_assoc l (a.mono sub) (b.inter c),
      fuse_assoc l v c, fuse_assoc l (t.mono sub) (v.inter c),
      g.interchange i (last i)]

end Venue
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Long.Setting
