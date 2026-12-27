module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rec.Repair
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.SplitCube.SplitContraction
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.CubeEnds


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open Category Preadditive

namespace BSD.P4.Rec

variable {C : Type*} [Category C] [Preadditive C]


open SharedCat SplitCube

abbrev box := cube ℕ
abbrev co (L : Face ⥤ C) [box.HasCochain C] := box.cochain L

abbrev FaceMap (L M : Face ⥤ C) := ∀ I, L.obj I ⟶ M.obj I

section
variable [box.HasCochain C] {L M : Face ⥤ C}

def grid (f : FaceMap L M) (n) : (co L).X n ⟶ (co M).X n :=
  box.lift M n (fun I _ => box.π L n I ≫ f I)

@[reassoc]
lemma grid_π (f : FaceMap L M) (n I) :
    grid f n ≫ box.π M n I = box.π L n I ≫ f I := by
  by_cases h : box.deg I = n
  · exact box.lift_π M _ I h
  rw [box.π_zero M h, box.π_zero L h, zero_comp, comp_zero]

lemma co_zero (h : IsZero (L.obj ∅)) : IsZero ((co L).X 0) :=
  box.isZero_cochain_X L 0 (by rintro I hi; obtain rfl := (Cube.solo_empty I).mp hi; exact h)
end

/-- Low plates together with a split augmentation. -/
structure Prism (L : Face ⥤ C) (J : C) where
  zero : IsZero (L.obj ∅)
  aug : Face ⥤ C
  join : L ⟶ aug
  drop : FaceMap aug L
  retr (I) : join.app I ≫ drop I = 𝟙 _
  retr' {I} (h : I ≠ ∅) : drop I ≫ join.app I = 𝟙 _
  head : J ≅ aug.obj ∅
  cut : SplitCube aug.obj
  unit : ∀ I, cut.u I = 𝟙 _
  ins : @cut.ins = @edges _ _ aug

namespace Prism

attribute [reassoc] retr retr'

variable {L : Face ⥤ C} {J : C} (P : Prism L J)

def point (I) : J ⟶ L.obj I :=
  P.head.hom ≫ P.aug.map (homOfLE (Finset.empty_subset I)) ≫ P.drop I

omit [Preadditive C] in
@[reassoc]
lemma point_map {I J} (h : I ≠ ∅) (f : I ⟶ J) :
    P.point I ≫ L.map f = P.point J := by
  rw [point, ← Category.comp_id (L.map f), ← P.retr J, P.join.naturality_assoc,
    assoc, assoc, P.retr'_assoc h, ← P.aug.map_comp_assoc]
  rfl

def eye : L.obj {0} ⟶ J :=
  P.join.app _ ≫ P.cut.rm (Adds.of_notMem (j := 0) (I := ∅) (by simp)) ≫ P.head.inv

def coeff {i I K} (e : Adds i I K) : L.obj K ⟶ L.obj I :=
  P.join.app K ≫ P.cut.coeff e ≫ P.drop I

variable [box.HasCochain C]

abbrev inc : co L ⟶ co P.aug := box.cochainMap P.join

@[reassoc] lemma inc_π (n I) :
    P.inc.f n ≫ box.π _ n I = box.π _ n I ≫ P.join.app I :=
  box.cochainMap_π ..

@[reassoc] lemma inc_drop (n) : P.inc.f n ≫ grid P.drop n = 𝟙 _ := by
  apply box.π_ext
  intro I hi
  rw [assoc, grid_π, inc_π_assoc, P.retr, comp_id, id_comp]

instance (n) : Mono (P.inc.f n) := mono_of_mono_fac (P.inc_drop n)

@[reassoc] lemma drop_inc {n} (h : n ≠ 0) :
    grid P.drop n ≫ P.inc.f n = 𝟙 _ := by
  apply box.π_ext
  intro I hi
  have he : I ≠ ∅ := by rintro rfl; exact h hi.symm
  rw [assoc, inc_π, grid_π_assoc, P.retr' he, comp_id, id_comp]

def root : J ≅ (co P.aug).X 0 where
  hom := P.head.hom ≫ box.ι _ 0 ∅
  inv := box.π _ 0 ∅ ≫ P.head.inv
  hom_inv_id := by rw [assoc, box.ι_π_assoc _ Cube.solo_empty.deg, P.head.hom_inv_id]
  inv_hom_id := by rw [assoc, P.head.inv_hom_id_assoc, Cube.solo_empty.π_ι]

def seed : J ⟶ (co L).X 1 :=
  P.root.hom ≫ (co P.aug).d 0 1 ≫ grid P.drop 1

@[reassoc] lemma seed_single (i) :
    P.seed ≫ box.π L 1 {i} = P.point {i} := by
  simp only [seed,root,assoc,grid_π,Cube.d_π_singleton_assoc]
  rw [box.ι_π_assoc _ Cube.solo_empty.deg]
  rfl

@[reassoc] lemma seed_cycle : P.seed ≫ (co L).d 1 2 = 0 := by
  rw [← cancel_mono (P.inc.f 2), assoc, ← P.inc.comm]
  rw [seed, assoc, assoc, drop_inc_assoc _ (by decide)]
  simp

def back : (co L).X 1 ⟶ J :=
  P.inc.f 1 ≫ P.cut.h P.aug 1 0 ≫ P.root.inv

@[reassoc] lemma back_single :
    P.back = box.π L 1 {0} ≫ P.eye := by
  simp only [back,root]
  rw [← assoc (P.cut.h ..), P.cut.h_π P.aug Cube.solo_empty.deg]
  simp [SplitCube.coeff,P.unit, SplitCube.zip_zero,Cube.sign, eye]
  rw [inc_π_assoc]

@[reassoc] lemma seed_back : P.seed ≫ P.back = 𝟙 _ := by
  have : (co P.aug).d 0 1 ≫ P.cut.h P.aug 1 0 = 𝟙 _ := by
    have e := P.cut.h_comm P.aug P.unit P.ins (-1) 0 1 (by decide) (by decide)
    have z := box.isZero_cochain_X P.aug (-1) (by
      intro I h; rw [box,cube_deg] at h; omega)
    rw [z.eq_of_src ((co P.aug).d (-1) 0) 0, comp_zero, add_zero] at e
    exact e
  rw [seed, back, assoc, assoc, P.drop_inc_assoc (by decide),
      reassoc_of% this, P.root.hom_inv_id]

def h (i j) : (co L).X i ⟶ (co L).X j :=
  P.inc.f i ≫ P.cut.h P.aug i j ≫ grid P.drop j

variable {H : Head C} (e : J ≅ H.val 1)

def v : co L ⟶ H.cx :=
  CochainComplex.ofHom
    (fun i => if h : i = 1 then h.symm.rec (P.back ≫ e.hom) else 0)
    (by
      intro i
      by_cases hi : i = 0
      · subst i; exact (co_zero P.zero).eq_of_src ..
      rw [Head.d, comp_zero, _root_.dite_eq_right (by omega : i + 1 ≠ 1), comp_zero])

def j : H.cx ⟶ co L :=
  CochainComplex.ofHom
    (fun i => if h : i = 1 then h.symm.rec (e.inv ≫ P.seed) else 0)
    (by
      intro i
      rw [Head.d, zero_comp]
      split
      · subst i
        change (e.inv ≫ P.seed) ≫ (co L).d 1 2 = 0
        rw [assoc, seed_cycle, comp_zero]
      · exact zero_comp ..)

lemma v_one : (P.v e).f 1 = P.back ≫ e.hom := rfl
lemma j_one : (P.j e).f 1 = e.inv ≫ P.seed := rfl

open HomologicalComplex in
def collapse : Collapse (co L) H where
  zero := co_zero P.zero
  v := P.v e
  j := P.j e
  retr i hi := by
    by_cases h : i = 1
    · subst i; rw [j_one,v_one, assoc, seed_back_assoc,e.inv_hom_id]
      rfl
    · exact (H.sparse i hi h).eq_of_src ..
  h := {
    hom := P.h
    zero i j h := by rw [Prism.h, P.cut.h_zero _ h, zero_comp, comp_zero]
    comm i := by
      by_cases hi : i = 0
      · subst i; exact (co_zero P.zero).eq_of_src ..
      rw [← cancel_mono (P.inc.f i),
        id_f, id_comp, dNext_eq _ (i' := i+1) rfl, prevD_eq _ (j' := i-1) (by simp),
        add_comp, add_comp, comp_f]
      have k := P.inc.f i ≫= (P.cut.h_comm P.aug P.unit P.ins (i-1) i (i+1) (by simp) rfl).symm
      rw [comp_id, comp_add] at k
      refine k.trans ?_
      rw [assoc, Prism.h, assoc,assoc,drop_inc _ hi,comp_id,
        ← P.inc.comm_assoc, add_assoc]
      congr 1
      by_cases h : i = 1
      · subst i
        erw [(co_zero P.zero).eq_of_tgt (P.h 1 0) 0, zero_comp, zero_comp, zero_add,
          j_one, v_one]
        rw [back,seed]
        simp only [assoc, e.hom_inv_id_assoc, Iso.inv_hom_id_assoc, P.drop_inc (show (1:ℤ) ≠ 0 by decide), comp_id]
        rfl
      · rw [(H.sparse i hi h).eq_of_tgt ((P.v e).f i) 0, zero_comp, zero_comp, add_zero,
          assoc, ← P.inc.comm, Prism.h, assoc, assoc, drop_inc_assoc _ (by omega)]
  }

/-- For a codimension-one face of [n] the contraction reads only
from [n], via its corresponding coefficient. -/
@[reassoc]
lemma h_erase {I K : Face} {j} (a : Adds j I K) (i : ℤ)
    (hr : K = Finset.range (i+1).toNat) :
    P.h (i+1) i ≫ box.π L i I =
      box.π L (i+1) K ≫ P.coeff a := by
  obtain rfl : K = insert j I := a.insert_eq.symm
  have hi : box.deg I = i := by
    rw [box,cube_deg]
    have := a.card_eq
    rw [hr, Finset.card_range] at this
    omega
  rw [h,assoc,assoc,grid_π, ← assoc (P.cut.h ..), P.cut.h_π _ hi]
  have mem := a.mem
  rw [hr] at mem
  rw [Finset.sum_eq_single_of_mem _ mem]
  · rw [_root_.dite_eq_right a.notMem, assoc, inc_π_assoc]
    rfl
  · intro k hk ne
    rw [_root_.dite_eq_left (a.pred_mem_iff.mpr ⟨ne,hr.symm ▸ hk⟩)]

variable {B : Face ⥤ C}

/-- Apply each contraction coefficient, apply an entrywise (not
necessarily natural) map, and insert back. -/
def twine (w : FaceMap L B) (K : Face) : L.obj K ⟶ B.obj K :=
  ∑ j : {j // j ∈ K}, (let a := Adds.of_mem j.2
    P.coeff a ≫ w _ ≫ (box.inc (K.erase j) K • B.map a.hom))

lemma faces_range (K) :
    box.faces K = (Finset.univ : Finset {j // j ∈ K}).image (fun (j : {j // j ∈ K}) => K.erase j) := by
  ext I
  rw [Cell.mem_faces,box,cube_inc_ne_zero,Finset.mem_image]
  constructor
  · rintro ⟨j,h,rfl⟩
    have a := Adds.of_notMem h
    exact ⟨⟨j,a.mem⟩,Finset.mem_univ _,a.erase_eq⟩
  · rintro ⟨j,-,rfl⟩
    exact ⟨j,(Adds.of_mem j.2).notMem,(Adds.of_mem j.2).insert_eq⟩

@[reassoc]
lemma h_grid_d (w : FaceMap L B) (i : ℤ) {K : Face}
    (hr : K = Finset.range (i+1).toNat) :
    P.h (i+1) i ≫ grid w i ≫ (co B).d i (i+1) ≫ box.π B (i+1) K =
      box.π L (i+1) K ≫ P.twine w K := by
  rw [Cell.d_π,Cell.δ,faces_range, Finset.sum_image, twine, comp_sum, comp_sum, comp_sum]
  · refine Finset.sum_congr rfl fun j _ => ?_
    have a := Adds.of_mem j.2
    rw [Cell.edge_of_le _ _ a.subset,grid_π_assoc,P.h_erase_assoc a i hr]
  · intro i _ j _ eq
    dsimp only at eq
    exact Subtype.ext ((Adds.of_mem i.2).index_unique (eq.symm ▸ Adds.of_mem j.2))

end Prism

namespace Prism

variable {L : Face ⥤ C} {J : C} (P : Prism L J)
variable {D : Type*} [Category D] [Preadditive D] (F : C ⥤ D) [F.Additive]

@[instance_reducible]
def map : Prism (L ⋙ F) (F.obj J) where
  zero := F.map_isZero P.zero
  aug := P.aug ⋙ F
  join := Functor.whiskerRight P.join F
  drop I := F.map (P.drop I)
  retr I := by simpa using! congrArg F.map (P.retr I)
  retr' h := by simpa using! congrArg F.map (P.retr' h)
  head := F.mapIso P.head
  cut := P.cut.map F
  unit I := by change F.map (P.cut.u I) = 𝟙 _; rw [P.unit, F.map_id]
  ins := by
    funext i I K a
    change F.map (P.cut.ins a) = _
    rw [P.ins]
    rfl

lemma map_point (I) : F.map (P.point I) = (P.map F).point I := by
  rw [point,F.map_comp,F.map_comp]
  rfl

lemma map_eye : F.map P.eye = (P.map F).eye := by rw [eye,F.map_comp,F.map_comp]; rfl

lemma map_coeff {i I K} (a : Adds i I K) : F.map (P.coeff a) = (P.map F).coeff a := by
  rw [coeff,F.map_comp,F.map_comp,P.cut.map_coeff F]
  rfl

lemma map_twine {B} (w : FaceMap L B) (K) :
    F.map (P.twine w K) =
      (P.map F).twine (B := B ⋙ F) (fun I => F.map (w I)) K := by
  simp only [twine,F.map_sum,F.map_comp,F.map_zsmul,P.map_coeff]
  rfl

end Prism
end BSD.P4.Rec

end OAI.NumberTheory.BirchSwinnertonDyer
