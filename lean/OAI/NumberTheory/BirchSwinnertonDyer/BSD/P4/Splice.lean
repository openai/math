module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rec.Venue.Spray
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Badge.Clip

/-! # Sharp reading intervals through cubical kites -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open Category Preadditive



namespace BSD.P4
open SharedCat SplitCube Rect Shore Rope P3.Stars Rec

namespace Rec

variable {I : Slab}

abbrev skirt (I : Slab) : Slab := ⟨I.lo-2*T₀,I.hi+T₀⟩

lemma halo_le (I) : halo I ≤ I := ⟨sub_le_self _ T₀_pos.le,le_rfl⟩

lemma skirt_le (I) : skirt I ≤ halo I :=
  ⟨show I.lo-2*T₀ ≤ I.lo-T₀ from by linarith [T₀_pos],
   le_add_of_nonneg_right T₀_pos.le⟩

def Hot (I : Slab) := r₀.z ≤ I.lo

lemma Hot.skirt (h : Hot I) : Venue.Tall (skirt I) := by
  change 100*T₀ ≤ I.lo-2*T₀
  unfold Hot at h
  radii₀

lemma Hot.halo (h : Hot I) : Venue.Tall (halo I) :=
  h.skirt.trans (skirt_le I).1

end Rec

namespace Basin

variable (B : Basin) (Y : Primary)
variable {I J K : Slab}

lemma front_ne (n : ℤ) (j : Center n) : (front n).Nonempty := ⟨_, j.prop⟩

abbrev tent (n j) := (B.dock 1 n j).val

def flagPlate (n : ℤ) (j : Center n) (I J : Slab) : Plate :=
  (B.sail J (front n)).replace (B.tent n j).root I

section
variable (n : ℤ) (j : Center n)

lemma flagPlate_face (I J) : (B.flagPlate n j I J).face = B.curb n :=
  B.anchor_eq (front_ne n j)

lemma flagPlate_root (I J) : (B.flagPlate n j I J).slab (B.tent n j).root = I :=
  Plate.replace_slab_same ..

lemma flagPlate_leaf (I J) {i} (ne : i ≠ (B.tent n j).root) :
    (B.flagPlate n j I J).slab i = J :=
  (Plate.replace_slab_ne _ ne _).trans (liftSlab_eq (front_ne n j))

lemma flagPlate_sail (h : J ≤ I) :
    B.sail J (front n) ≤ B.flagPlate n j I J :=
  Plate.le_replace _ ((liftSlab_eq (front_ne n j)).le.trans h)

lemma flagPlate_narrow (I) (h : J ≤ K) :
    B.flagPlate n j I J ≤ B.flagPlate n j I K := by
  refine ⟨le_rfl,fun i _ => ?_⟩
  by_cases e : i = (B.tent n j).root
  · rw [e,flagPlate_root,flagPlate_root]
  rw [flagPlate_leaf _ _ _ _ _ e,flagPlate_leaf _ _ _ _ _ e]; exact h

lemma flag_gen (h : Hot I) : Gen (B.tent n j) (B.flagPlate n j I (skirt I)) where
  face := (B.flagPlate_face n j _ _).symm
  thin := by rw [flagPlate_root]; exact (B.dock_clear n j).thin.mono h
  generous i hi := by
    rw [flagPlate_root,flagPlate_leaf _ _ _ _ _ hi.2,B.dock_wind _ _ _ _ hi]
    intro x hx
    obtain ⟨_,_⟩ := endpoint_support _ hx
    change I.lo-2*T₀ < _ ∧ _ < I.hi + T₀
    constructor <;> linarith [T₀_large]

lemma flag_skim {k : ℕ} (h : Hot I) :
    Contact k (.cell (B.flagPlate n j I (skirt I))) (.step (B.tent n j) I) := by
  have c := Contact.skim (n:=k) (B.flag_gen n j h)
  rwa [flagPlate_root] at c

abbrev camp := renameSector B.axis (P₀.zone (front n) j)

lemma camp_sector : IsSector (B.curb n) (B.camp n j) :=
  (P₀.sector_zone ..).rename _

lemma camp_range {t} (ht : t ∈ B.camp n j) {i} (hi : i ∈ B.curb n) :
    t i - t (B.axis j) ∈ Set.Icc 0 T₀ := by
  obtain ⟨k,hk,rfl⟩ := Finset.mem_map.mp hi
  constructor
  · exact sub_nonneg.mpr (ht.1.2 _ hk).le
  · exact (ht.2 _ hk _ ht.1.1).trans P₀.T_eq.le

/-- Short-window beheading. No sector cut here: after postcomposing
the reader, one can always insert a chamber cut on the step. -/
def chop (h : Hot I) : (B.kite Y (halo I)).obj (front n) ⟶
    B.canopy.step Y (B.tent n j) I :=
  B.canopy.act Y (B.flagPlate_sail n j (halo_le I)) ≫
  B.canopy.inset Y (B.flagPlate_narrow n j I (skirt_le I)) rfl ≫
  B.canopy.go Y (B.flag_skim n j h)

lemma tuck_chop (h : Hot I) (l : halo I ≤ J) (off : Disjoint J.set I.set) :
    B.tuck Y l (front n) ≫ B.chop Y n j h = 0 := by
  have d : Disjoint (B.sail J (front n)).set (B.flagPlate n j I (halo I)).set := by
    have hw : (B.tent n j).root ∈ B.anchor (front n) :=
      B.anchor_sub _ (B.tent n j).root_mem
    refine Set.disjoint_left.mpr fun u hx hy => ?_
    have x : u _ ∈ (liftSlab J (front n)).set := hx _ hw
    have y := hy _ hw
    rw [liftSlab_eq (front_ne n j)] at x
    rw [flagPlate_root] at y
    exact Set.disjoint_left.mp off x y
  rw [tuck,chop, ← assoc,B.canopy.inset_act_off _ _ _ _ d,zero_comp]
end

lemma tuck_nip_off (a : I ≤ J) (b : I ≤ K) (off : Disjoint J.set K.set) (i) :
    B.tuck Y a i ≫ (B.nip Y b).app i = 0 := by
  rcases i.eq_empty_or_nonempty with rfl|n
  · exact (B.sail_empty Y J).eq_of_src ..
  refine B.canopy.inset_act_off Y (B.sail_narrow a i) rfl (B.sail_narrow b i) ?_
  refine Set.disjoint_left.mpr fun z hx hy => ?_
  obtain ⟨k,h⟩ := B.anchor_ne i
  have x : z k ∈ (liftSlab J i).set := hx k h
  have y : z k ∈ (liftSlab K i).set := hy k h
  rw [liftSlab_eq n] at x y
  exact Set.disjoint_left.mp off x y


end Basin

namespace Rec.Venue
variable {C : Type*} [Category.{1} C] [Abelian C] (E : Venue C)

variable {A B : Plate} {I J : Slab}

/-- Sharp support of the probe reader. -/
lemma bearing_fac (n j) (g : Gen (E.pole n j).val A)
    (e : A.slab (E.pole n j).val.root = I)
    (f : Contact E.Y.height (.cell A) (.step (E.pole n j).val I))
    (ab : A ≤ B) (face : A.face = B.face)
    (root : B.slab (E.pole n j).val.root = I)
    (cover : ∀ i, (E.pole n j).val.Leaf i → B.slab i ≤ halo I)
    (h : Hot I) (k : I.lo ≤ I.hi) :
    ∃ w, E.vqa.map (E.B.canopy.go E.Y f) ≫ E.bearing I n j =
      E.vqa.map (E.B.canopy.act E.Y ab) ≫ w := by
  have z :
      ∃ w, (cabinAQ _).map (E.B.canopy.go E.Y f) ≫ E.stop 1 n j I =
        (cabinAQ _).map (E.B.canopy.act E.Y ab) ≫ w := by
    subst I
    exact Badge.sharp_skim E.Y (E.B.rim_here (E.pole n j)) g ab face
      root.symm cover (E.B.camp_sector n j)
      (fun _ ht _ hi => E.B.camp_range n j ht hi.1)
  obtain ⟨w,eq⟩ := z
  refine ⟨E.visor.map w ≫ E.bearing I n j, ?_⟩
  calc
    _ = _ := congrArg (E.vqa.map (E.B.canopy.go E.Y f) ≫ ·)
      (E.bearing_stop (z_pos.trans h) k n j).symm
    _ = _ := by
      erw [Functor.comp_map,← Functor.map_comp_assoc,eq,Functor.map_comp_assoc]; rfl

lemma haul_flag (n j) (g : Gen (E.pole n j).val A)
    (e : A.slab (E.pole n j).val.root = I)
    (f : Contact E.Y.height (.cell A) (.step (E.pole n j).val I))
    (h : Hot I) (t : E.Bare n A) :
    E.haul t ≫ E.vqa.map (E.B.canopy.go E.Y f) = E.flag h n j := by
  subst I
  exact E.haul_skim n j t g h

lemma bare_flag (n j) (t : Tall J) (l : J ≤ I) :
    E.Bare n (E.B.flagPlate n j I J) where
  above := (E.B.sail_above t _).mono (E.B.flagPlate_sail n j l) rfl
  face := E.B.anchor_sub _


private lemma chop_aux {U : Type*} {D : Type*} [Category* U] [Category* D]
    (F : U ⥤ D) {A B K S : U} {X Y : D}
    {ab : A ⟶ B} {kb : K ⟶ B} {s : A ⟶ S} {ι : B ⟶ A}
    {a : X ⟶ F.obj A} {b : X ⟶ F.obj B} {k : X ⟶ F.obj K}
    {x : X ⟶ F.obj S} {y : F.obj S ⟶ Y} {w : F.obj B ⟶ Y}
    (h : ι ≫ ab = 𝟙 _) (r : F.map s ≫ y = F.map ab ≫ w)
    (l : a ≫ F.map s = x)
    (u : a ≫ F.map ab = b) (v : k ≫ F.map kb = b) :
    k ≫ F.map (kb ≫ ι ≫ s) ≫ y = x ≫ y := by
  rw [← l,assoc,Functor.map_comp_assoc,Functor.map_comp_assoc,r,
    reassoc_of% u,reassoc_of% v,← Functor.map_comp_assoc,h,F.map_id,id_comp]

lemma chop_sighting (h : Hot I) (k : I.lo ≤ I.hi) (n j) :
    E.peek h.halo n ≫ E.vqa.map (E.B.chop E.Y n j h) ≫ E.bearing I n j =
      E.flag h n j ≫ E.bearing I n j := by
  have t := E.bare_flag n j h.skirt ((skirt_le I).trans (halo_le I))
  have u := E.bare_flag n j h.halo (halo_le I)
  have ab := E.B.flagPlate_narrow n j I (skirt_le I)
  have f := E.B.flag_skim (k := E.Y.height) n j h
  have g := E.B.flag_gen n j h
  have e := E.B.flagPlate_root n j I (skirt I)
  obtain ⟨w,r⟩ := E.bearing_fac n j g e f ab rfl (E.B.flagPlate_root n j _ _)
    (fun i hi => (E.B.flagPlate_leaf n j _ _ hi.2).le) h k
  rw [E.peek_haul]
  exact chop_aux E.vqa (E.B.canopy.inset_act E.Y ab rfl) r
    (E.haul_flag n j g e f h t) (E.haul_act t u ab)
    (E.haul_act _ u (E.B.flagPlate_sail n j (halo_le I)))

/-- Right or left window reader. -/
def script (h : Hot I) (n) :
    (E.foil (halo I)).obj (front n) ⟶ E.D.A n :=
  ∑ j, E.vqa.map (E.B.chop E.Y n j h) ≫ E.bearing I n j

lemma peek_script (h : Hot I) (k : I.lo ≤ I.hi) (n) :
    E.peek h.halo n ≫ E.script h n = E.optic.part I.lo I.hi n := by
  rw [script,comp_sum,E.part_sighting h k]
  exact Finset.sum_congr rfl fun j _ => E.chop_sighting h k n j

lemma tuck_script (h : Hot I) (l : halo I ≤ J) (off : Disjoint J.set I.set) (n) :
    E.tuck l _ ≫ E.script h n = 0 := by
  rw [tuck,script,comp_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  have := Functor.preservesZeroMorphisms_of_additive E.vqa
  erw [← Functor.map_comp_assoc,E.B.tuck_chop _ _ _ _ l off, E.vqa.map_zero, zero_comp]

lemma script_factor (h : Hot I) (k : I.lo ≤ I.hi) (n) :
    ∃ b, (E.hang h.halo).f n ≫ b = E.optic.part I.lo I.hi n :=
  ⟨_ ≫ E.script h n,(assoc ..).symm.trans (E.peek_script h k n)⟩

lemma testRow {u} (hu : r₀.ν ≤ u) :
    E.optic.TestRow E.merIn u := by
  let I : Slab := ⟨u-11*T₀,u+T₀⟩
  have h : Hot I := by change r₀.z ≤ u-11*T₀; radii₀
  have m : Modest (halo I) := by change (u+T₀)-(u-11*T₀-T₀) < _; radii₀
  have := E.epi_mer_hang h.halo m
  exact ⟨_,_,fun i => (HomologicalComplex.eval _ _ i).map_epi (E.merIn ≫ E.hang h.halo),
    E.script_factor h (by change u-11*T₀ ≤ u+T₀; radii₀)⟩

lemma clearOptic : E.optic.Clear :=
  Deck.Optic.clear E.oar.reads E.oar.links E.sep fun _ => E.testRow

@[reassoc] lemma hang_down_f (h : Tall I) (l : I ≤ J) (n) :
    (E.hang h).f n ≫ (E.down l).f n = (E.hang (h.trans l.1)).f n := by
  rw [← E.hang_down h l];rfl

instance (h : Tall I) (n) : Epi ((E.hang h).f n) :=
  (HomologicalComplex.eval _ _ n).map_epi (E.hang h)

lemma overlap {L} (h : Tall I) (k : Tall J)
    (a : I ≤ L) (b : J ≤ L) (w : L.set = I.set ∩ J.set) :
    Overlap (E.hang h) (E.hang k) (E.hang (k.trans b.1)) (grid (E.tuck b)) := by
  let p : I ⊓ J ≤ I := inf_le_left
  let q : I ⊓ J ≤ J := inf_le_right
  have m : Tall (I ⊓ J) := le_min h k
  intro n T f g e
  have c : grid (E.tuck p) n ≫ (E.down q).f n =
      (E.down a).f n ≫ grid (E.tuck b) n := by
    apply box.π_ext
    intro i _
    rw [assoc,assoc,down_π,grid_π_assoc,grid_π,down_π_assoc,E.tuck_inter p q a b w]
  have d : grid (E.tuck p) n ≫ (E.down p).f n = 𝟙 _ := by
    apply box.π_ext
    intro i _
    rw [assoc,down_π,grid_π_assoc,id_comp,E.tuck_narrow,comp_id]
  have l : (E.down p).f n ≫ f = (E.down q).f n ≫ g := by
    rwa [← cancel_epi ((E.hang m).f n),E.hang_down_f_assoc,E.hang_down_f_assoc]
  rw [← E.hang_down_f_assoc h a, ← reassoc_of% c, ← l,reassoc_of% d,e]

end Rec.Venue

namespace Rec

abbrev baseBand : Slab := ⟨r₀.z,r₀.ν⟩

lemma beam_hot : Hot beam := by change r₀.z ≤ r₀.ν; radii₀
lemma beam_le : beam.lo ≤ beam.hi := by change r₀.ν ≤ r₀.ell; radii₀
lemma base_hot : Hot baseBand := le_refl _
lemma base_le : baseBand.lo ≤ baseBand.hi := beam_hot

lemma sounder_lake : sounder ≤ lakeBed := ⟨le_rfl,beam_le⟩
lemma sounder_beam : sounder ≤ beam := halo_le beam
lemma base_lake : halo baseBand ≤ lakeBed :=
  ⟨sub_le_sub base_le le_rfl,le_rfl⟩

lemma off_beam : Disjoint lakeBed.set beam.set :=
  Set.disjoint_left.mpr fun _ h k => h.2.not_ge k.1

lemma overlap_lake : lakeBed.set = (halo baseBand).set ∩ sounder.set :=
  le_antisymm (Set.subset_inter (Slab.set_anti base_lake) (Slab.set_anti sounder_lake))
    fun _ ht => ⟨ht.2.1,ht.1.2⟩

namespace Venue

lemma sounder_tall : Tall sounder := beam_hot.halo
lemma lake_tall : Tall lakeBed := sounder_tall

variable {C : Type*} [Category.{1} C] [Abelian C] (E : Venue C)

abbrev low := E.hang lake_tall

@[reassoc] lemma tuck_down_off {I J K : Slab} (a : I ≤ J) (b : I ≤ K)
    (off : Disjoint J.set K.set) (n) :
    grid (E.tuck a) n ≫ (E.down b).f n = 0 := by
  apply box.π_ext
  intro i _
  have := Functor.preservesZeroMorphisms_of_additive E.vqa
  have t : E.tuck a i ≫ (E.Narrow b).app i = 0 :=
    (E.vqa.map_comp ..).symm.trans
      ((congrArg E.vqa.map (E.B.tuck_nip_off E.Y a b off i)).trans (E.vqa.map_zero ..))
  rw [assoc,down_π,grid_π_assoc,t,zero_comp,comp_zero]

lemma read_script {I : Slab} (h : Hot I) (w : I.lo ≤ I.hi) (i) :
    (E.hang h.halo).f i ≫ Rec.peek _ _ ≫ E.script h i =
      E.optic.part I.lo I.hi i :=
  (assoc ..).symm.trans (E.peek_script h w i)

/-- Nothing in the crossing term reaches the strong high cutoff. -/
lemma extinct (i) :
    grid (E.tuck sounder_lake) i ≫ (co (E.foil sounder)).d i (i+1) ≫
      Rec.peek _ _ ≫ E.script beam_hot (i+1) ≫ (E.D.s _).tail r₀.a = 0 := by
  let I : Slab := ⟨r₀.ν + T₀,r₀.ell⟩
  have w : I.lo ≤ I.hi := by change r₀.ν + T₀ ≤ r₀.ell; radii₀
  have lo : beam.lo ≤ I.lo := by change r₀.ν ≤ r₀.ν + T₀; radii₀
  have l : sounder ≤ halo I := ⟨sub_le_sub lo le_rfl,le_rfl⟩
  have h : Hot I := le_trans beam_hot lo
  have off : Disjoint lakeBed.set (halo I).set := by
    have u : lakeBed.hi ≤ (halo I).lo := by change r₀.ν ≤ r₀.ν+T₀-T₀; simp
    exact Set.disjoint_left.mpr fun x p q => p.2.not_ge (u.trans q.1)
  have e (j) : Rec.peek _ _ ≫ E.script beam_hot j ≫ (E.D.s _).tail r₀.a =
      (E.down l).f j ≫ Rec.peek _ _ ≫ E.script h j ≫ (E.D.s _).tail r₀.a := by
    rw [← cancel_epi ((E.hang sounder_tall).f j), E.hang_down_f_assoc,
        reassoc_of% (E.read_script beam_hot beam_le j), reassoc_of% (E.read_script h w j)]
    have k := ((E.optic.ray_below lo j).mono (show I.lo + 4*r₀.T ≤ r₀.a by
      change r₀.ν + T₀ + _ ≤ _; radii₀)).tail
    rw [sub_comp,sub_eq_zero] at k
    rw [Deck.Optic.part,Deck.Optic.part,sub_comp,sub_comp,k]
  rw [e, ← (E.down l).comm_assoc, E.tuck_down_off_assoc _ _ off, zero_comp]

/-- Completing the correction window by sharp beam reading. -/
@[instance_reducible] def pane : E.optic.Window E.low (E.hang sounder_tall) where
  write := E.script beam_hot
  read := E.read_script beam_hot beam_le
  inset := E.tuck sounder_lake
  zero := E.tuck_script beam_hot sounder_lake off_beam
  left := ⟨_,_,E.script_factor base_hot base_le,
    E.overlap base_hot.halo sounder_tall base_lake sounder_lake overlap_lake⟩
  epic _ := inferInstance
  extinct := E.extinct

end Venue
end Rec
end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer
