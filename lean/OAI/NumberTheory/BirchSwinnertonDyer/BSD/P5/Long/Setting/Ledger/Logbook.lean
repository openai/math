module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Long.Setting.Ledger
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Long.Setting.Wake

/-!
# Formal-vs-probe pivot comparison

An absolute-time halo around the layer's last vertex (*)
remains in force throughout the middle computation.
With this cut the market evaluation intertwines all
the anchor operations in the layer.

This proves the probe identity for the pivot entries
of any aligned script. Here we express the answer in
terms of evaluations directly at the relevant stars.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Long.Setting

open CategoryTheory P3.Stars P4

open SharedCat Relay Venue
namespace Ledger

variable {g : Setting} {C : Type*} [Category* C] [Preadditive C]
    (L : Ledger g C) {I J : Plaza} {n : ℤ}

/-- Formal-to-probe comparison, on the halo. -/
@[instance_reducible]
def radio (k : ℕ) : L.wide.Tether L.bank k where
  f {_} _ := L.read _ ≫ L.Y.pr _ (g.halo k)
  cut_f hk _ hs := by
    rw [Category.assoc, ← cut_pr L.y hs (g.sector_halo hk),
      ← L.read_open_assoc hs,
      pr_super L.y (g.sector_halo hk) (g.sector_open _) (g.halo_open hk)]
  ins_f hk e := by
    rw [L.ins_read_assoc, add_pr L.y e (g.sector_halo hk), Category.assoc]
    change _ = _ ≫ _ ≫ L.Y.enter e
    rw [enter, pr_sub_assoc L.y (g.sector_halo hk) (g.sector_open _) (g.halo_open hk)]
  rm_f hk e := by
    rw [Category.assoc, ← Venue.rm_pr L.y e (g.sector_halo hk),
      ← L.rm_read_assoc,
      pr_super L.y (g.sector_halo hk) (g.sector_open _) (g.halo_open hk)]

/-- The latch evaluation at the exit. -/
@[reassoc] lemma latch_out (j : Rope.Center n) :
    L.fine.latch g.P.range (n+1) ≫ L.read _ ≫ aft L.y j =
      L.read _ ≫ wake L.y j := by
  have h := (L.radio n.toNat).latch_clip (s := g.spanClock)
    (fits L.y) L.file.packet_window (advert L.y)
    (last j).mem (new_eq j) (span_aft L.y j)
  change _ ≫ (L.read _ ≫ L.Y.pr _ (g.halo _)) ≫ aft L.y j =
    (L.read _ ≫ L.Y.pr _ (g.halo _)) ≫ wake L.y j at h
  rw [Category.assoc (L.read _), halo_aft, Category.assoc (L.read _), halo_wake] at h
  exact h

/-- Probe evaluation at an endpoint. -/
def atCell (i : Rope.Center n) : L.fine.lane n ⟶ L.X.obj (g.cell n i) :=
  L.q (g.cell n i) Finset.Subset.rfl

def zone (i : Rope.Center n) : L.fine.lane n ⟶ L.X.obj (g.cell n i) :=
  L.fine.root _ i ≫ L.atCell i

lemma zone_eq (i : Rope.Center n) :
    L.zone i = L.file.probe 0 n i ≫ L.Sys.zone 0 n i :=
  L.fine_q i.property (a := g.cell n i) Finset.Subset.rfl

/-- The exit move. -/
def finish (j : Rope.Center n) : L.Y.spot (initial n) ⟶ L.X.obj (g.cell n j) :=
  L.X.arr (g.leave j).le ≫ L.X.remove _ (g.global_cover (g.landing_cover j))

@[reassoc] lemma cell_arr (i : Rope.Center n) {a : g.Test} (f : g.cell n i ≤ a) :
    L.atCell i ≫ L.X.arr f = L.q a f.1 :=
  L.q_arr Finset.Subset.rfl _

section
variable (j : Rope.Center n)

@[reassoc] lemma dock_finish :
    L.Y.pr _ (g.dock j) ≫ L.finish j = L.finish j := by
  have hz := (g.rect_dock j).isSector
  change L.X.cut (g.global (g.depart n)) _ ≫ _ = _
  rewrite (config := { transparency := .default }) [finish, L.law.toLaws.cut_arr_assoc (g.leave j).le hz,
      L.law.toLaws.cut_eq_id (a := g.global (g.landing j)) hz (g.landing_dock j),
      Category.id_comp]
  rfl

@[reassoc] lemma read_finish :
    L.read _ ≫ L.finish j = L.atCell j := by
  have leg : g.cell n j ≤ g.global (g.landing j) :=
    (g.landing_cover j).le
  erw [finish, L.read_arr_assoc, ← L.cell_arr_assoc j leg]
  exact (congrArg (_ ≫ ·) (L.law.section_remove _ (g.global_cover (g.landing_cover j)))).trans
    (Category.comp_id _)

@[reassoc] lemma mouth_finish :
    L.read _ ≫ L.Y.pr _ (g.mouth j) ≫ L.finish j = L.zone j := by
  rw [mouth, ← fuse_assoc L.y (g.rect_zone j.property).isSector (g.rect_dock j).isSector,
    L.dock_finish, ← L.fine_read_assoc j.property, L.read_finish, zone]

end

lemma fine_ins {k} (e : Adds k I J) :
    L.fine.ins e = L.wide.ins e ≫ L.fine.unit J :=
  congrArg (_ ≫ ·) (L.wide.clip_unit g.P.range L.file.packet_window J).symm

lemma fine_rm {k} (e : Adds k I J) :
    L.fine.rm e = L.wide.rm e ≫ L.fine.unit I :=
  congrArg (_ ≫ ·) (L.wide.clip_unit g.P.range L.file.packet_window I).symm

@[reassoc] lemma out (j : Rope.Center n) :
    L.fine.rm (last j) ≫ L.zone j = L.read _ ≫ aft L.y j ≫ L.finish j := by
  rw [L.fine_rm, Category.assoc, zone, L.fine.unit_root_assoc]
  change _ ≫ L.zone j = _
  rw [aft, Category.assoc, ← L.rm_read_assoc,
    pr_super_assoc L.y (g.rect_mouth j).isSector (g.sector_open _) (g.mouth_open j),
    L.mouth_finish]

lemma turn (i j : Rope.Center n) :
    L.fine.root _ i ≫
      L.fine.swap (last i) ≫ L.fine.latch g.P.range (n+1) ≫ L.fine.rm (last i) ≫ L.zone j =
    L.read _ ≫ L.Y.pr _ (g.total i) ≫ liftBlock i j L.y ≫ L.finish j := by
  rw [L.out j, L.latch_out_assoc,
    Ops.swap, L.fine_ins, Category.assoc, Category.assoc, L.fine.unit_root_assoc,
    L.fine_read_assoc (last i).mem, L.ins_read_assoc, L.fine_read_assoc i.property, front_assoc]

variable (i j : Rope.Center n)

/-- Beginning entrance arc. -/
def beginLeg (t : g.Tags) : L.X.obj (g.cell n i) ⟶ L.Y.spot (initial n) :=
  L.X.arr (g.entrance i t).le ≫ L.Y.inv (g.arrival_clip i t) ≫ L.Y.pr _ (g.net i t)

@[reassoc] lemma cell_arc (t : g.Tags) :
    L.atCell i ≫ L.X.arr (g.entrance i t).le =
      L.read _ ≫ L.Y.arr (g.arrival_clip i t).le :=
  (L.cell_arr _ _).trans (L.read_gate (g.arrival_clip i t).le).symm

lemma begin_read (t : g.Tags) :
    L.atCell i ≫ L.beginLeg i t = L.read _ ≫ L.Y.pr _ (g.net i t) := by
  erw [beginLeg, ← Category.assoc (L.atCell _), L.cell_arc, Category.assoc, L.y.arr_inv_assoc]
  exact congrArg (_ ≫ ·) (pr_idem L.y (g.rect_net i t).isSector)

lemma sum_net :
    L.Y.pr (initial n) (g.total i) = ∑ t, L.Y.pr _ (g.net i t) := by
  rw [g.total_iUnion]
  simpa only [Finset.mem_univ, Set.iUnion_true] using!
    (Venue.boolean L.y (initial n)).biUnion (A := Finset.univ)
      (fun t _ => (g.rect_net i t).isSector)
      (fun _ _ _ _ ne => g.net_disjoint i ne)

@[reassoc] lemma begin_sum :
    L.zone i ≫ ∑ t, L.beginLeg i t = L.read _ ≫ L.Y.pr _ (g.total i) := by
  rw [zone, Category.assoc, Preadditive.comp_sum]
  simp_rw [L.begin_read]
  rw [← Preadditive.comp_sum, ← L.sum_net, L.fine_read_assoc i.property,
    pr_super L.y (g.rect_total i).isSector (g.rect_zone i.property).isSector (fun _ h => h.1)]

/-- Formula for any aligned script. -/
lemma aligned {s : Rope.Script g.P} (h : s.Aligned L.file) (he : L.file.Epic) :
    L.Sys.run (s.delta .p n) i j =
      L.Sys.active 0 n i ≫
        (∑ t, L.beginLeg i t) ≫ liftBlock i j L.y ≫ L.finish j := by
  have e : L.file.probe 0 n i ≫ L.Sys.active 0 n i =
      (Recipe.residual n).eval L.fine ≫ L.zone i := by
    rw [L.zone_eq]
    exact h.residual ..
  have ee : Epi (L.file.probe 0 n i) := he _
  apply (cancel_epi (L.file.probe 0 n i)).mp
  rw [h.deltaP, L.fine.deltaP_block _ (live_n i)]
  simp only [Category.assoc]
  erw [← Category.assoc (L.file.probe ..), e, Category.assoc _ (L.zone i),
    L.begin_sum_assoc]
  exact congrArg (_ ≫ ·) (L.turn i j)

end Ledger
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Long.Setting
