module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Arrow
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rec.Prism
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Frozen

/-! # Activated pane cubes and their splittings -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open Category Preadditive



namespace BSD.P4.Basin
open Rect Rec Rect.Backdrop SharedCat SplitCube Seat

variable (B : Basin) (Y : Primary)
variable {I J K : Slab} {i j : Face}

def anchor (i : Face) : Finset ℝ :=
  if i.Nonempty then i.map B.axis else {B.axis 0}

lemma anchor_eq (n : i.Nonempty) : B.anchor i = i.map B.axis := ite_eq_left n

lemma anchor_ne (i) : (B.anchor i).Nonempty := by
  unfold anchor
  split
  · exact Finset.Nonempty.map ‹_›
  · simp

lemma anchor_sub (i) : i.map B.axis ⊆ B.anchor i := by
  rcases i.eq_empty_or_nonempty with rfl|n
  · exact Finset.empty_subset _
  · exact (B.anchor_eq n).ge

lemma anchor_park (i) : (B.anchor i : Set ℝ) ⊆ B.park := by
  unfold anchor
  split
  · rintro _ m
    obtain ⟨k,_,rfl⟩ := Finset.mem_map.mp m
    exact B.axis_park k
  · exact fun _ m => Finset.mem_singleton.mp m ▸ B.axis_park 0

/-- Slab with a fixed empty fallback on the empty face. -/
def liftSlab (I : Slab) (i : Face) : Slab :=
  if i.Nonempty then I else ⟨100*T₀,100*T₀⟩

lemma liftSlab_eq (n : i.Nonempty) : liftSlab I i = I := ite_eq_left n

@[instance_reducible] def sail (I : Slab) (i : Face) : Plate :=
  ⟨_,B.anchor_ne i, fun _ => liftSlab I i⟩

lemma sail_singleton (I) k : B.sail I {k} = .single (B.axis k) I := rfl

lemma sail_berthed (I i) : B.berthed (.placed (B.sail I i)) := B.anchor_park _

lemma liftSlab_mono (h : I ≤ J) (i) : liftSlab I i ≤ liftSlab J i := by
  unfold liftSlab
  split <;> first | assumption | exact le_rfl

lemma sail_narrow (h : I ≤ J) (i) : B.sail I i ≤ B.sail J i :=
  ⟨le_rfl, fun _ _ => liftSlab_mono h i⟩

lemma sail_grow (I) (n : i.Nonempty) (f : i ≤ j) : B.sail I i ≤ B.sail I j := by
  have m := n.mono f
  refine ⟨?_,fun _ _ => ((liftSlab_eq n).trans (liftSlab_eq m).symm).le⟩
  change B.anchor i ⊆ B.anchor j
  rw [B.anchor_eq n,B.anchor_eq m]
  exact Finset.map_subset_map.mpr f

lemma sail_above (h : 100*T₀ ≤ I.lo) (i) : (B.sail I i).Above (fun _ => 100*T₀) := by
  intro _ _
  change _ ≤ (liftSlab I i).lo
  unfold liftSlab
  split
  · exact h
  · exact le_rfl

lemma sail_empty (I) : IsZero (B.canopy.cell Y (B.sail I ∅)) :=
  cell_empty _ _ _ (fun h =>
    (lt_irrefl (100*T₀)) (h (B.axis 0) (Finset.mem_singleton_self _)))

def ferrySail (I) {i j : Face} (f : i ≤ j) :
    B.canopy.cell Y (B.sail I i) ⟶ B.canopy.cell Y (B.sail I j) :=
  if n : i.Nonempty then B.canopy.act Y (B.sail_grow I n f) else 0

/-- A constant-slab unaugmented pane cube. -/
@[instance_reducible] def kite (I : Slab) : Face ⥤ QA B.toContext where
  obj i := B.canopy.cell Y (B.sail I i)
  map f := B.ferrySail Y I f.le
  map_id i := by
    rcases i.eq_empty_or_nonempty with rfl|n
    · exact (B.sail_empty Y I).eq_of_src ..
    rw [ferrySail, dite_eq_left n]
    exact go_id ..
  map_comp {i j} _ f _ := by
    rcases i.eq_empty_or_nonempty with rfl|n
    · exact (B.sail_empty Y I).eq_of_src ..
    rw [ferrySail, dite_eq_left n, ferrySail, dite_eq_left n,
      ferrySail, dite_eq_left (n.mono f.le)]
    exact (go_go ..).symm

lemma kite_map (I) (n : i.Nonempty) (f : i ⟶ j) :
    (B.kite Y I).map f = B.canopy.act Y (B.sail_grow I n f.le) :=
  dite_eq_left n

@[instance_reducible] def nip (h : I ≤ J) : B.kite Y I ⟶ B.kite Y J where
  app i := B.canopy.act Y (B.sail_narrow h i)
  naturality i j f := by
    rcases i.eq_empty_or_nonempty with rfl|n
    · exact (B.sail_empty Y I).eq_of_src ..
    rw [kite_map _ _ _ n, kite_map _ _ _ n]
    exact (go_go ..).trans (go_go ..).symm

lemma nip_id (I) : B.nip Y (le_refl I) = 𝟙 _ :=
  NatTrans.ext (funext fun _ => go_id ..)

lemma nip_nip (h : I ≤ J) (k : J ≤ K) :
    B.nip Y h ≫ B.nip Y k = B.nip Y (h.trans k) :=
  NatTrans.ext (funext fun _ => go_go ..)

/-- Window overlap geometry: kite terms. -/
def tuck (h : I ≤ J) : FaceMap (B.kite Y J) (B.kite Y I) :=
  fun i => B.canopy.inset Y (B.sail_narrow h i) rfl

lemma tuck_nip (h : I ≤ J) (i) :
    B.tuck Y h i ≫ (B.nip Y h).app i = 𝟙 _ :=
  B.canopy.inset_act Y _ _


def leap (I i) : (payQ _).obj (B.pool.J Y) ⟶ (B.kite Y I).obj i :=
  (truss _ _).point _

@[reassoc] lemma leap_map (I) (n : i.Nonempty) (f : i ⟶ j) :
    B.leap Y I i ≫ (B.kite Y I).map f = B.leap Y I j := by
  rw [kite_map _ _ _ n]
  exact Awning.point_act _ _ (B.sail_berthed ..).aloft

@[reassoc] lemma leap_nip (h : I ≤ J) (i) :
    B.leap Y I i ≫ (B.nip Y h).app i = B.leap Y J i :=
  Awning.point_act _ (B.sail_narrow h i) (B.sail_berthed ..).aloft

lemma tuck_nip_inter {L} (a : I ≤ J) (b : I ≤ K) (c : J ≤ L) (d : K ≤ L)
    (h : L.set = J.set ∩ K.set) (i) :
    B.tuck Y a i ≫ (B.nip Y b).app i =
    (B.nip Y c).app i ≫ B.tuck Y d i := by
  rcases i.eq_empty_or_nonempty with rfl|n
  · exact (B.sail_empty Y J).eq_of_src ..
  refine (B.canopy.sight_law Y).inset_act_inter (B.sail_narrow a i) rfl
    (B.sail_narrow b i) (B.sail_narrow d i) rfl (B.sail_narrow c i) ?_
  ext u
  simp only [Plate.set,sail,liftSlab_eq n,h,Set.mem_ofPred_eq, Set.mem_inter_iff,forall_and]

/-! ## Augmentation -/

@[instance_reducible] def bench (I : Slab) (i : Face) :=
  if i.Nonempty then Seat.placed (B.sail I i) else Seat.blank

lemma bench_eq (I) (n : i.Nonempty) : B.bench I i = .placed (B.sail I i) := ite_eq_left n

lemma bench_lay (I) (i) :
    B.bench I i = Seat.lay (i.map B.axis) (fun _ => I) := by
  rcases i.eq_empty_or_nonempty with rfl|n
  · simp [bench]
  rw [bench_eq _ _ n,lay_pos n.map]
  simp only [sail,B.anchor_eq n,liftSlab_eq n]

lemma bench_le (I) (f : i ≤ j) :
    B.bench I i ≤ B.bench I j := by
  rw [bench_lay,bench_lay]
  exact lay_le (Finset.map_subset_map.mpr f) fun _ _ => le_rfl

lemma bench_berthed (I i) : B.berthed (B.bench I i) := by
  unfold bench
  split
  · exact B.sail_berthed ..
  · simp [berthed]

lemma bench_drop (h : I ≤ iris) {k} (a : Adds k i j) :
    Drop (B.axis k) iris (B.bench I i) (B.bench I j) := by
  rw [bench_lay,bench_lay]
  exact Drop.lay (by simpa using a.notMem)
    (by rw [← a.insert_eq,Finset.map_insert]) h

lemma bench_sail (I i) : B.bench I i ≤ .placed (B.sail I i) := by
  unfold bench
  split
  · exact le_rfl
  · exact blank_le _

@[instance_reducible] def glider (I : Slab) : Face ⥤ QA B.toContext where
  obj i := B.canopy.seat Y (B.pool.J Y) (B.bench I i)
  map f := (truss _ _).up (B.bench_le I f.le)
  map_id _ := Awning.up_id ..
  map_comp _ _ := (Awning.up_up _ _ _ (B.bench_berthed ..).aloft).symm

def unhook (I) : Down (B.glider Y I).obj :=
  fun {k} {_ _} _ => (truss _ _).undo B.poolAux (B.axis k) iris _ _

def wheels (h : I ≤ iris) : SplitCube (B.glider Y I).obj :=
  SplitCube.of _ (B.unhook Y I)
    (fun e => Awning.up_undo _ (B.bench_drop h e) ((B.bench_berthed ..).span _))
    (fun e _ _ f => (Awning.undo_up _ (B.bench_drop h e) (B.bench_drop h f)
      _ _ ((B.bench_berthed ..).span _)).symm)

def walk (I) : B.kite Y I ⟶ B.glider Y I where
  app i := if n : i.Nonempty then (truss _ _).up (B.bench_eq I n).ge else 0
  naturality i j f := by
    rcases i.eq_empty_or_nonempty with rfl|n
    · exact (B.sail_empty Y I).eq_of_src ..
    rw [dite_eq_left n, dite_eq_left (n.mono f.le), B.kite_map Y I n f,
      ← (truss B.pool Y).placed_up]
    exact (Awning.up_up _ _ _ (B.bench_berthed ..).aloft).trans
      (Awning.up_up _ _ (B.bench_le I f.le) (B.bench_berthed ..).aloft).symm

lemma walk_eq (I) (n : i.Nonempty) :
    (B.walk Y I).app i = (truss B.pool Y).up (B.bench_eq I n).ge := dite_eq_left n

def dismount (I) : FaceMap (B.glider Y I) (B.kite Y I) :=
  fun i => (truss _ _).up (B.bench_sail I i)

/-- Split augmentation at any slab carrying the iris. -/
@[instance_reducible] def prism (h : I ≤ iris) :
    Prism (B.kite Y I) ((payQ _).obj (B.pool.J Y)) where
  zero := B.sail_empty Y _
  aug := B.glider Y I
  join := B.walk Y I
  drop := B.dismount Y I
  retr i := by
    rcases i.eq_empty_or_nonempty with rfl|n
    · exact (B.sail_empty Y I).eq_of_src ..
    rw [walk_eq _ _ _ n]
    exact (Awning.up_up _ _ (B.bench_sail I i) (B.sail_berthed ..).aloft).trans
      (Awning.up_id ..)
  retr' {i} m := by
    rw [walk_eq _ _ _ (Finset.nonempty_iff_ne_empty.mpr m)]
    exact (Awning.up_up _ (B.bench_sail I i) _ (B.bench_berthed ..).aloft).trans
      (Awning.up_id ..)
  head := Iso.refl _
  cut := B.wheels Y h
  unit _ := rfl
  ins := rfl

lemma prism_point (h : I ≤ iris) (i) : (B.prism Y h).point i = B.leap Y I i :=
  (id_comp _).trans (Awning.up_up _ (B.bench_le I (Finset.empty_subset i))
    (B.bench_sail I i) (B.sail_berthed ..).aloft)

/-- Low singleton removal. -/
def slice :
    (B.kite Y iris).obj {0} ⟶ (payQ _).obj (B.pool.J Y) :=
  (truss _ _).undo B.poolAux (B.axis 0) iris .blank (.placed (B.sail iris {0}))

lemma prism_eye (h : I ≤ iris) :
    (B.prism Y h).eye = (B.nip Y h).app {0} ≫ B.slice Y := by
  have w : (B.walk Y I).app {0} = 𝟙 _ := by
    rw [walk_eq _ _ _ (Finset.singleton_nonempty _)]
    exact Awning.up_id ..
  change _ = B.canopy.act Y (B.sail_narrow h {0}) ≫ _
  rw [← (truss B.pool Y).placed_up]
  exact (w =≫ _).trans ((id_comp _).trans ((comp_id _).trans
    (Awning.restrict_undo _ (.single _ h) (.single _ le_rfl) _
      ((B.berthed_single _).span _)).symm))


lemma slice_wick :
    B.canopy.showCell Y (thick_single (B.axis 0) iris) ≫ B.slice Y = B.wick Y :=
  rfl

lemma leap_skim (I) :
    B.leap Y I {0} ≫ B.canopy.skim Y (gen_single (B.axis 0) I) =
      B.lightUp Y I :=
  point_skim _ _ _ (B.berthed_single _).aloft

end BSD.P4.Basin

end OAI.NumberTheory.BirchSwinnertonDyer
