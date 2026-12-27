module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Deal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Negative
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Pose.Lays.Record

/-!
# A negative insertion cube in a window

Fix a negative sweep of ribbons. Assume each of them as a constant
family has a pose in our window. Then there are fixed positions for
the inserted leaves, and we have a diagram of wire boxes, with a new
cut (independent of the other directions) for each direction.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD
open _root_.CategoryTheory CategoryTheory Limits P2 SharedCat

namespace P4.WX
open Ribbon

variable {C : Context} {ι : Type} {J : Finset ι}

structure Table (W : WX C) (X : Corners J → Ribbon) (f : ι → ℝ) where
  neg : Negative X f
  pose : Corners J → W.Pose
  lays : ∀ s, (pose s).Lays (fun _ => X s)

namespace Table

variable {W : WX C} {X : Corners J → Ribbon} {f : ι → ℝ}
variable (d : W.Table X f)
variable {i : ι} {s t : Corners J}

abbrev root := (d.pose (start J)).root
abbrev wire (s) := (d.lays s).wireBox
abbrev box (s) := (d.lays s).box

include d in
lemma spoke_same (s) {b} (hb : b ∈ (X s).leaves) :
    (X (finish J)).star.spoke b = (X s).star.spoke b := by
  refine (d.neg.toFinish s).spoke _ hb ?_
  rintro ⟨i,⟨hi,h⟩,rfl⟩
  exact h ((d.neg.toBloom.leaves s hi).mp hb)

variable [Nonempty W.α]

lemma pose_root (s t) : (d.pose s).root = (d.pose t).root := by
  let u := Classical.ofNonempty (α := W.α)
  exact (W.k u).injective <|
    ((d.lays s).root u).trans ((d.neg.root s t).trans ((d.lays t).root u).symm)

lemma leaves (h : s ≤ t) : (d.pose s).leaves ⊆ (d.pose t).leaves := by
  let u := Classical.ofNonempty (α := W.α)
  intro a ha
  exact ((d.lays t).mem_leaves u _).mp ((d.neg.trim _ _ h).subset
    (((d.lays s).mem_leaves u _).mpr ha))

lemma cut_finish {a} (ha : a ∈ (d.pose s).leaves) :
    (d.lays s).cut a = (d.lays (finish J)).cut a :=
  (d.lays s).cut_eq (d.lays (finish J)) ha
    (d.leaves (show s ≤ finish J from s.property) ha)
    (fun _ => d.neg.root ..) (fun u =>
      (d.spoke_same s (((d.lays s).mem_leaves u _).mpr ha)).symm)

lemma cuts (s) :
    (d.box s).ps = (d.pose s).nodes.map (d.lays (finish J) |>.cut) :=
  List.map_congr_left (fun _ ha => d.cut_finish (((d.pose s).mem_leaves _).mpr ha))

omit [Nonempty W.α] in
lemma deg (s t) : (d.box s).d = (d.box t).d :=
  (d.lays s).twist_eq (d.lays t).toSample (fun _ => d.neg.base s t)

lemma refines (h : s ≤ t) : (d.wire s).Refines (d.wire t) := by
  refine ⟨d.pose_root s t, ?_⟩
  change (d.box s).Refines (d.box t)
  refine ⟨(d.lays s).w_eq (d.lays t) (fun _ => (d.neg.trim _ _ h).word),
    (d.deg s t).le, fun p hp => ⟨p, ?_, sub_le_sub_right ?_ _⟩⟩
  · rw [d.cuts s] at hp
    rw [d.cuts t]
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hp
    exact List.mem_map.mpr ⟨a, ((d.pose t).mem_leaves a).mp (d.leaves h
      (((d.pose s).mem_leaves a).mpr ha)),rfl⟩
  · exact (d.deg s t).le

def deal : W.Deal (Corners J) where
  x := d.wire
  X s _ := (X s).wire C
  records s := (d.lays s).records
  refines _ _ := d.refines

include d in
lemma locate (i : ι) : ∃ a, i ∈ J → ∀ u, W.k u a = f i := by
  classical
  by_cases hi : i ∈ J
  · let s : Corners J := ⟨{i}, Finset.singleton_subset_iff.mpr hi⟩
    have ht : f i ∈ (X s).leaves := d.neg.mem_leaf (Finset.mem_singleton.mpr rfl)
    let u := Classical.ofNonempty (α := W.α)
    have e : (d.pose s).leaves.map (W.k u) = (X s).leaves := (d.lays s).leaves u
    rw [← e] at ht
    obtain ⟨a,ha,ea⟩ := Finset.mem_map.mp ht
    refine ⟨a, fun _ v => ?_⟩
    rcases ((d.neg.fromStart s).mem _).mp (((d.lays s).mem_leaves v a).mpr ha) with hb | ⟨j,hj,w⟩
    · have hb' := ((d.lays (start J)).mem_leaves u a).mpr
        (((d.lays (start J)).mem_leaves v a).mp hb)
      exact (d.neg.fresh i hi (ea ▸ hb')).elim
    · have : j = i := Finset.mem_singleton.mp hj
      exact this ▸ w.symm
  · exact ⟨d.root, fun h => (hi h).elim⟩

def loc (i : ι) : W.I := (d.locate i).choose

lemma loc_name (hi : i ∈ J) (u) : W.k u (d.loc i) = f i :=
  (d.locate i).choose_spec hi u

lemma inj : Set.InjOn d.loc J := by
  let u := Classical.ofNonempty (α := W.α)
  intro i hi j hj h
  exact d.neg.inj hi hj (by rw [← d.loc_name hi u, ← d.loc_name hj u, h])

lemma loc_mem (hi : i ∈ J) (s) :
    d.loc i ∈ (d.pose s).leaves ↔ i ∈ s.val := by
  let u := Classical.ofNonempty (α := W.α)
  rw [← (d.lays s).mem_leaves u (d.loc i), d.loc_name hi]
  exact d.neg.toBloom.leaves s hi

lemma loc_fresh (hi : i ∈ J) : d.loc i ∉ (d.pose (start J)).leaves :=
  fun h => Finset.notMem_empty _ ((d.loc_mem hi (start J)).mp h)

lemma loc_finish (hi : i ∈ J) : d.loc i ∈ (d.pose (finish J)).leaves :=
  (d.loc_mem hi (finish J)).mpr hi

lemma loc_ne (hi : i ∈ J) : d.loc i ≠ d.root := by
  unfold root
  rw [d.pose_root (start J) (finish J)]
  exact (d.pose _).ne_root (d.loc_finish hi)

lemma step_leaves (e : AddsFr i s t) (a) :
    a ∈ (d.pose t).leaves ↔ a = d.loc i ∨ a ∈ (d.pose s).leaves := by
  classical
  let u := Classical.ofNonempty (α := W.α)
  constructor
  · intro h
    rcases ((d.neg.step e.notMem e.insert_eq.symm).mem _).mp
        (((d.lays t).mem_leaves u a).mpr h) with h | h
    · exact .inr (((d.lays s).mem_leaves u a).mp h)
    exact .inl ((W.k u).injective (by rw [d.loc_name e.mem_base]; exact h))
  · rintro (rfl|h)
    · exact (d.loc_mem e.mem_base t).mpr e.mem
    · exact d.leaves e.le h

/-- Cut inserted in direction `i`. -/
def cut (i : ι) : Cut W.T := (d.lays (finish J)).cut (d.loc i)

lemma step_cuts (e : AddsFr i s t) :
    (d.box t).ps.Perm (d.cut i :: (d.box s).ps) := by
  rw [d.cuts, d.cuts, cut, ← List.map_cons]
  apply List.Perm.map
  have hn : d.loc i ∉ (d.pose s).nodes := by
    rw [← NodePose.mem_leaves, d.loc_mem e.mem_base]
    exact e.notMem
  rw [List.perm_ext_iff_of_nodup (d.pose t).nodup_nodes
    (List.nodup_cons.mpr ⟨hn,(d.pose s).nodup_nodes⟩)]
  intro a
  rw [List.mem_cons, ← NodePose.mem_leaves, ← NodePose.mem_leaves, d.step_leaves e]

private lemma deg_pole (s t) (a) :
    ((d.wire s).boxE a).d = ((d.wire t).boxE a).d := by
  change (d.box s).d + W.pole (d.pose s).root a =
    (d.box t).d + W.pole (d.pose t).root a
  rw [d.deg s t, d.pose_root s t]

variable {a : W.Cap}

lemma insertionsE (ha : d.deal.High a) :
    Folio.Insertions J (d.deal.E ha).book d.cut where
  edge _ _ _ e := ⟨d.deg_pole _ _ a, d.step_cuts e⟩

lemma insertionsB (v k l) :
    Folio.Insertions J (d.deal.B v k l).book d.cut where
  edge i s t e := by
    refine ⟨d.deg_pole _ _ (v.single (-k)), ?_⟩
    change (W.pin (d.pose t).root v (l-k) :: (d.box t).ps).Perm
      (d.cut i :: W.pin (d.pose s).root v (l-k) :: (d.box s).ps)
    rw [d.pose_root t s]
    exact ((d.step_cuts e).cons _).trans (.swap ..)

/-- Sum of additional edges to charge negatively. -/
def bill : W.T := ∑ i ∈ J, (d.cut i).val

abbrev owed (b : W.Box) := b.book.lowered d.bill

variable [LinearOrder ι]

lemma reductionE (ha : d.deal.High a) :
    Folio.Reduction (cubeFr J) (d.deal.E ha).book
      (d.owed ((d.wire (start J)).boxE a)) :=
  (d.insertionsE ha).reduces

lemma reductionB (v k l) :
    Folio.Reduction (cubeFr J) (d.deal.B v k l).book
      (d.owed ((d.wire (start J)).boxB v k l)) :=
  (d.insertionsB v k l).reduces

/-- Reading as insertion of the mark. Its negative kernel
calculation uses the cap lowered at this place. -/
lemma reductionPrism (ha : d.deal.High a) (v : W.Plc) {k} (l) (e : v.get a = -k) :
    Folio.Reduction (Cell.arrow.prod (cubeFr J)) (d.deal.prism ha v l e).book
      (d.owed ((d.wire (start J)).boxE (v.set a (-(max l k))))) := by
  let x := d.wire (start J)
  let m := x.mark v (l-k)
  have eq :
      d.owed (x.boxE (v.set a (-(max l k)))) =
      (x.boxE a).book.lowered (m.val + d.bill) := by
    change (⟨x.base.ps, (x.boxE _).d - d.bill⟩ : Folio W.T) =
      ⟨x.base.ps, (x.boxE a).d - ((x.mark v (l-k)).val + d.bill)⟩
    rw [sub_add_eq_sub_sub, x.d_sub_mark v e, x.boxE_d]
  rw [eq]
  refine Folio.Insertions.prism (Deal.ray (cubeFr J)) (p := d.cut) m ?_ (d.insertionsE ha)
  intro s
  refine ⟨rfl, ?_⟩
  change (W.pin (d.pose s).root v (l-k) :: (d.box s).ps).Perm (m :: (d.box s).ps)
  rw [d.pose_root s (start J)]
  exact .refl _

end Table
end P4.WX
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
